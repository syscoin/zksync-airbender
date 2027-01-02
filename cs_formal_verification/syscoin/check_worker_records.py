"""Independently replay the public, one-worker pow_chain export.

The first 56 searches are synthetic. The following 68 use inputs from a
historical proof. This does not validate a release or a caller's coverage.
"""
import argparse
from hashlib import blake2s, sha256
from pathlib import Path
from struct import Struct

START = Struct("<I32s4I")
VERIFY = Struct("<I32sQI")
REPORT = Struct("<I32sIQIQIQ")
MARK = Struct("<II")
ATOMIC = Struct("<IIIQQ")
PAIR = Struct("<IIIQIIIQ")
SUFFIX = Struct("<5I")
WORD = Struct("<I")
NONCE = Struct("<Q")
CHUNK = 1 << 16
EMPTY = (1 << 64) - 1


def require(ok, message):
    if not ok:
        raise ValueError(message)


def exact(path, count):
    with path.open("rb") as src:
        data = src.read(count + 1)
    require(len(data) == count, f"Unexpected size of {path.name}")
    return data


def pinned(path, count, expected):
    data = exact(path, count)
    require(sha256(data).hexdigest() == expected, f"Unexpected {path.name}")
    return data


def expect(stream, data, position):
    if stream.read(len(data)) != data:
        raise ValueError(f"Record mismatch at observation {position}")


def checked_job(stream, pos, index, seed, bits, winner):
    """Compare one complete start and the absolute issue/completion tickets."""
    require(0 <= bits <= 32 and winner >= 0, "Invalid work inputs")
    expect(stream, MARK.pack(0, index), pos)
    pos += 1
    prefix = blake2s(seed)
    parallel = bits > 16
    threshold = 0xFFFFFFFF >> bits
    for nonce in range(winner + 1):
        if parallel and nonce % CHUNK == 0:
            expect(stream, ATOMIC.pack(1, index, 0, nonce, EMPTY), pos)
            pos += 1
        h = prefix.copy()
        h.update(NONCE.pack(nonce))
        digest = h.digest()
        word = WORD.unpack_from(digest)[0]
        passed = word <= threshold
        if passed != (nonce == winner):
            raise ValueError(f"Incorrect first pass for start {index}")
        expect(stream, PAIR.pack(3, index, 0, nonce, word, passed, 4, pos), pos)
        pos += 2
    if parallel:
        expect(stream, ATOMIC.pack(2, index, 0, winner, EMPTY), pos)
        pos += 1
    final = 2 * index
    expect(stream, MARK.pack(5, final) + MARK.pack(6, final) + digest +
           MARK.pack(5, final + 1), pos)
    return pos + 3, digest


def reads(raw):
    """Preserve the absolute order of work calls among other reader operations."""
    pos = 0
    records = []
    for _ in range(350):
        require(pos + 4 <= len(raw), "Truncated reader")
        tag = WORD.unpack_from(raw, pos)[0]
        require(tag < 3, "Unknown reader operation")
        end = pos + (80, 44, 40)[tag]
        require(end <= len(raw), "Partial read")
        if tag == 0:
            records.append(raw[pos + 4:end])
        pos = end
    require(pos == len(raw) and len(records) == 68, "Reader length")
    return records


def terminal(stream, pos, events, jobs, reader, suffix):
    # The prover searches memory first. The verifier reads it last.
    order = jobs[57:] + jobs[56:57]
    require(len(order) == 68 and pos == 22_329_414, "Terminal position")
    calls = b"".join(record for record, _ in order)
    require(events == calls, "Incorrect verifier call order")
    require(reads(reader) == [record[4:] + d for record, d in order], "Reader mismatch")
    fields = SUFFIX.pack(316, 0, 248, 1, 316)
    fields += b"".join(record[4:] for record, _ in order)
    for i, (_, digest) in enumerate(order, 248):
        expect(stream, MARK.pack(5, i) + MARK.pack(6, i) + digest, pos)
        fields += MARK.pack(i, i) + digest
        pos += 2
    require(fields == suffix, "Terminal suffix mismatch")
    require(stream.read(1) == b"", "Trailing observations")
    return pos


def check(directory):
    # These are the two inputs of EventWire.compareFiles checked in Lean.
    # No observation digest substitutes for checking each recorded work word.
    starts = pinned(directory / "starts.bin", 124 * START.size,
                    "c5735c05ec5aca687cf7838e1439445697e2e93fb87071844a0adb724073f0ee")
    events = pinned(directory / "events.bin", 18144,
                    "bbddd4a87c523e83dd8ff1eca0ed3d3e78261a9b181d97d5621376d2f7214a67")
    jobs = []
    offset = pos = count = 0
    with (directory / "observations.bin").open("rb", buffering=1 << 20) as stream:
        for i, (ordinal, seed, bits, cores, v, r) in enumerate(START.iter_unpack(starts)):
            require((ordinal, cores, v, r) == (i, 1, 2*i, 2*i + 1), "Start identity")
            record = events[offset:offset+VERIFY.size]
            tag, key, winner, width = VERIFY.unpack(record)
            require((tag, key, width) == (0, seed, bits), "Verification inputs")
            offset += VERIFY.size
            report = REPORT.unpack_from(events, offset)
            require(report == (1, seed, bits, winner, 1, winner + 1, 1, winner), "Report")
            offset += REPORT.size
            pos, digest = checked_job(stream, pos, i, seed, bits, winner)
            jobs.append((record, digest))
            count += winner + 1
            if i == 55:
                require(count == 2_775_318, "Synthetic prefix count")
        pos = terminal(stream, pos, events[offset:], jobs,
                       exact(directory / "reader.bin", 17676),
                       exact(directory / "suffix.bin", 5732))
    require(pos == 22_329_550 and count == 11_164_355, "Unexpected replay totals")
    print(f"PASS {len(jobs)} starts, {count} probes, {count-len(jobs)} discarded, "
          f"{pos} observations, 192 digests and 68 terminal work calls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    check(parser.parse_args().directory)
