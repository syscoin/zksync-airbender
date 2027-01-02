"""Independent replay of the standalone CPU searches in launch order.

The deterministic build uses two configured cores. Search widths up to
16 use a serial loop even though the start records both configured cores.
Completion tickets refer to the entire observation stream. Do not reset
their offsets or merge repeated work checks.
"""
import argparse
from hashlib import blake2s
from pathlib import Path
from struct import Struct

from check_app_work import (
    ATOMIC, BLOCK, EMPTY, MARK, NONCE, PREFIX, PROBE, REPORT, START,
    VERIFY, WORD, exact, expect, read, require,
)

# Native140 standalone lookup, batching, then fold, OOD and query checks.
WIDTHS = (0, 11, 7, 11, 21, *([19] * 5), 10, 18, *([19] * 5), 8, 17,
          *([19] * 5), 7, 17, *([19] * 4), 5, 17, *([19] * 3), 17)
RAW = Struct("<II32s")


def search(stream, pos, index, seed, bits, records, winner):
    serial = bits <= 16
    lanes = 1 if serial else 2
    require(len(records) == lanes, "Unexpected worker count")
    counts = [0] * lanes
    passed = [None] * lanes
    phase = ["issue" if serial else "poll"] * lanes
    pending = {}
    best = EMPTY
    initial = blake2s(seed)
    while phase != ["done"] * lanes:
        tag, = read(stream, WORD)
        if tag == 3:
            job, w, nonce, value, flag = read(stream, PROBE)
            require(job == index and w < lanes and phase[w] == "issue", "Issue order")
            chunk, offset = divmod(counts[w], BLOCK)
            require(nonce == (chunk * lanes + w) * BLOCK + offset, "Worker nonce")
            h = initial.copy()
            h.update(NONCE.pack(nonce))
            word, = WORD.unpack_from(h.digest())
            require(word == value and flag == int(word < (1 << (32-bits))), "Candidate")
            counts[w] += 1
            pending[pos] = w, flag, nonce
            phase[w] = "busy"
        elif tag == 4:
            ticket, = read(stream, NONCE)
            require(ticket in pending, "Unknown or repeated completion")
            w, flag, nonce = pending.pop(ticket)
            require(phase[w] == "busy", "Completion order")
            if flag:
                passed[w] = nonce
                if serial:
                    best = nonce
                    phase[w] = "done"
                else:
                    phase[w] = "publish"
            else:
                phase[w] = "poll" if not serial and counts[w] % BLOCK == 0 else "issue"
        elif tag in (1, 2):
            job, w, nonce, old = read(stream, ATOMIC)
            require(not serial and index == job and w < lanes and best == old, "Atomic order")
            if tag == 1:
                base = counts[w] * lanes + w * BLOCK
                require(phase[w] == "poll" and nonce == base, "Poll position")
                phase[w] = "done" if best <= base else "issue"
            else:
                require(phase[w] == "publish" and nonce == passed[w], "Publication")
                best = min(best, nonce)
                phase[w] = "done"
        else:
            raise ValueError(f"Unexpected observation {pos} for search {index}")
        pos += 1
    require(not pending and best != EMPTY and best == winner, "Wrong winner")
    require(records == [(n, int(p is not None), p or 0) for n, p in zip(counts, passed)],
            "Worker prefixes")
    return pos, sum(counts), sum(p is not None for p in passed)


# The first block at each gate reuses its checked winner digest.
BLOCKS = (2, 1, 1, 1, 31, *([1] * 6), 12, *([1] * 6), 4, *([1] * 6), 3,
          *([1] * 5), 2, *([1] * 3), 2)
FRESH = {4, 11, 18, 25, 31}
GKR = (4, *([2] * 20), 1, 1, 1)


def draw(stream, blocks, initial, links):
    expect(stream, WORD.pack(1))
    index, count, digest = read(stream, RAW)
    require(index == 0 and count == blocks, "Draw start")
    if initial is not None:
        require(digest == initial, "First block mismatch")
    for i in range(1, blocks):
        links.append(digest)
        digest = blake2s(digest).digest()
        expect(stream, WORD.pack(1) + RAW.pack(i, blocks, digest))
    return digest


def draws(stream):
    """The Lean verifier separately binds the 24 absorbed GKR starting states."""
    records, gated, separate = [], [], []
    require(len(BLOCKS) == len(WIDTHS) == 36 and sum(BLOCKS) == 85, "Gate layout")
    for i, (bits, count) in enumerate(zip(WIDTHS, BLOCKS)):
        record = exact(stream, VERIFY.size)
        tag, seed, winner, width = VERIFY.unpack(record)
        require(tag == 0 and width == bits, "Work occurrence")
        digest = blake2s(seed + NONCE.pack(winner)).digest()
        expect(stream, digest)
        records.append(record + digest)
        last = draw(stream, count, digest, gated)
        if i == 0:
            for n in GKR:
                draw(stream, n, None, separate)
        if i in FRESH:
            separate.append(last)
            draw(stream, 1, blake2s(last).digest(), separate)
    require(not stream.read(1), "Additional draw or verification")
    require(len(gated) == 49 and len(separate) == 28, "Link count")
    return records, gated, separate


def include_prefixes(prefixes, seed, records):
    """Each lane visits an initial segment within each of its nonce blocks."""
    for lane, (count, _, _) in enumerate(records):
        for offset in range(0, count, BLOCK):
            block = (offset // BLOCK) * len(records) + lane
            key = (seed, block)
            prefixes[key] = max(prefixes.get(key, 0), min(count - offset, BLOCK))


def replay(directory):
    require((directory / "complete").is_file(), "Incomplete capture")
    with (directory / "starts.le32").open("rb") as starts, \
            (directory / "events.le32").open("rb") as events, \
            (directory / "observations.le32").open("rb") as stream, \
            (directory / "reads.le32").open("rb") as reads:
        stops = []
        pos = total = successes = 0
        prefixes, winners = {}, set()
        verified, gated, separate = draws(reads)
        verifications = iter(verified)
        for i, bits in enumerate(WIDTHS):
            idx, seed, width, cores, check, report = read(starts, START)
            require((idx, width, cores, check, report) == (i, bits, 2, 2*i, 2*i+1), "Start")
            tag, root, winner, work = read(events, VERIFY)
            require((tag, root, work) == (0, seed, bits), "Finalization")
            lanes = 1 if bits <= 16 else 2
            expect(events, REPORT.pack(1, seed, bits, winner, lanes))
            records = [read(events, PREFIX) for _ in range(lanes)]
            expect(stream, MARK.pack(0, i))
            pos, candidates, passed = search(stream, pos+1, i, seed, bits, records, winner)
            digest = blake2s(seed + NONCE.pack(winner)).digest()
            expect(stream, MARK.pack(5, check) + MARK.pack(6, check) + digest + MARK.pack(5, report))
            pos += 3
            stops.append(pos)
            expected = VERIFY.pack(0, seed, winner, bits) + digest
            require(next(verifications, None) == expected, "Verifier work occurrence")
            include_prefixes(prefixes, seed, records)
            winners.add((seed, winner))
            total += candidates
            successes += passed
        require(next(verifications, None) is None, "Additional verifier work")
        require(all(not file.read(1) for file in (starts, events, stream, reads)), "Trailing data")
    for seed, winner in winners:
        block, offset = divmod(winner, BLOCK)
        require(offset < prefixes.get((seed, block), 0), "Missing winning key")
    partial = sum(prefixes.values())
    words = partial + 7 * len(winners)
    require(words <= total + 7 * len(WIDTHS), "Work word count")
    print(f"PASS {partial} distinct probe keys, {len(winners)} full keys, {words} distinct work words")
    combined = words + 8 * len(set(gated))
    require(combined <= total + 644, "Gated word count")
    print(f"PASS {len(gated)} gated links, {len(set(gated))} distinct, {combined} work and gated words")
    print(f"PASS {len(separate)} additional links, {len(set(gated + separate))} distinct links overall")
    print(f"PASS {len(WIDTHS)} searches and verifier work checks, {pos} observations")
    print(f"PASS {total} candidate hashes, {total-len(WIDTHS)} discarded, {successes} passing")
    return stops


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    replay(parser.parse_args().directory)
