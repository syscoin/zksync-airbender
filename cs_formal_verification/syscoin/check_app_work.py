"""Independent replay of the two-worker registered application diagnostic.

Use alongside the Lean owner, delivery, start and transcript checks. No
assumption about worker completion order or which lane published first.
"""
import argparse
from hashlib import blake2s, sha256
from pathlib import Path
from struct import Struct

START = Struct("<I32s4I")
VERIFY = Struct("<I32sQI")
REPORT = Struct("<I32sIQI")
PREFIX = Struct("<QIQ")
MARK = Struct("<II")
NONCE = Struct("<Q")
ATOMIC = Struct("<IIQQ")
PROBE = Struct("<IIQII")
WORD = Struct("<I")
DRAW = Struct("<42I")
EMPTY = 2**64 - 1
BLOCK = 65536
LIMIT = 1 << 24


def require(ok, message):
    if not ok:
        raise ValueError(message)


def exact(stream, size):
    data = stream.read(size)
    require(len(data) == size, "Truncated input")
    return data


def read(stream, fmt):
    return fmt.unpack(exact(stream, fmt.size))


def expect(stream, data):
    require(exact(stream, len(data)) == data, "Unexpected record")


def replay(directory):
    require((directory / "complete").is_file(), "Incomplete capture")
    index, seed, width, lanes, check, report = START.unpack(
        (directory / "starts.le32").read_bytes())
    require((index, width, lanes, check, report) == (0, 19, 2, 0, 1), "Start metadata")
    with (directory / "events.le32").open("rb") as events:
        tag, root, winner, bits = read(events, VERIFY)
        require((tag, root, bits) == (0, seed, width), "Finalization")
        expect(events, REPORT.pack(1, seed, width, winner, lanes))
        records = [read(events, PREFIX) for _ in range(lanes)]
        expect(events, VERIFY.pack(0, seed, winner, width))
        require(not events.read(1), "Trailing event")

    initial = blake2s(seed)
    counts = [0] * lanes
    passed = [None] * lanes
    pending = {}
    phase = ["poll"] * lanes
    best = EMPTY
    with (directory / "observations.le32").open("rb") as stream:
        expect(stream, MARK.pack(0, 0))
        position = 1
        while phase != ["done"] * lanes:
            tag, = read(stream, WORD)
            if tag == 4:
                ticket, = read(stream, NONCE)
                require(ticket in pending, "Unknown or repeated completion")
                worker, match, nonce = pending.pop(ticket)
                require(phase[worker] == "busy", "Unexpected completion")
                if match:
                    passed[worker] = nonce
                    phase[worker] = "publish"
                else:
                    phase[worker] = "poll" if counts[worker] % BLOCK == 0 else "issue"
            elif tag == 3:
                job, worker, nonce, value, match = read(stream, PROBE)
                require(job == 0 and worker < lanes and phase[worker] == "issue", "Issue order")
                block, offset = divmod(counts[worker], BLOCK)
                require(nonce == (block * lanes + worker) * BLOCK + offset, "Worker nonce")
                h = initial.copy()
                h.update(NONCE.pack(nonce))
                word, = WORD.unpack_from(h.digest())
                require(word == value and match == int(word < 8192), "Probe result")
                counts[worker] += 1
                require(sum(counts) <= LIMIT, "Recorder capacity")
                pending[position] = worker, match, nonce
                phase[worker] = "busy"
            elif tag in (1, 2):
                job, worker, nonce, old = read(stream, ATOMIC)
                require(job == 0 and worker < lanes and old == best, "Atomic history")
                if tag == 1:
                    require(phase[worker] == "poll", "Unexpected poll")
                    base = counts[worker] * lanes + worker * BLOCK
                    require(nonce == base, "Poll base")
                    phase[worker] = "done" if best <= base else "issue"
                else:
                    require(phase[worker] == "publish" and nonce == passed[worker], "Publish")
                    best = min(best, nonce)
                    phase[worker] = "done"
            else:
                raise ValueError(f"Unexpected tag {tag} at observation {position}")
            position += 1
        require(not pending and best != EMPTY and best == winner, "Wrong winner")
        require(records == [(n, int(p is not None), p or 0)
                            for n, p in zip(counts, passed)], "Worker report")
        digest = blake2s(seed + NONCE.pack(best)).digest()
        expect(stream, MARK.pack(5, 0) + MARK.pack(6, 0) + digest +
               MARK.pack(5, 1) + MARK.pack(5, 2) + MARK.pack(6, 2) + digest)
        require(not stream.read(1), "Trailing observation")

    chain = digest
    for _ in range(5):
        chain += blake2s(chain[-32:]).digest()
    output = DRAW.pack(*(x % 2013265921 for x in DRAW.unpack_from(chain, 4)))
    require((directory / "challenges.le32").read_bytes() == output, "External challenges")
    print(f"PASS {position + 5} observations, prefixes {counts}, {sum(counts)} probes, "
          f"{sum(counts)-1} discarded, {sum(p is not None for p in passed)} passing, "
          "two verification digests and 42 reduced words")


def inputs(guest, words):
    checks = [
        (guest / "app.bin", "42b99d0cfe51688ad200d0d9d804810b959f8af153892e7a9dda2b437a26ab7c"),
        (guest / "app.text", "eeef798d4bccd6aa639fed7f3fd52911ee4be79bda1411e75cf5153ef177e82f"),
        (words, "9ae594ce12277962848f81d348488ba805a403cc4cb22ae9931787ca0041d688"),
    ]
    for path, digest in checks:
        require(sha256(path.read_bytes()).hexdigest() == digest, f"Wrong input {path.name}")
    print("PASS registered guest image, text and input tape")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("guest", type=Path)
    parser.add_argument("words", type=Path)
    parser.add_argument("directory", type=Path, nargs="?")
    args = parser.parse_args()
    inputs(args.guest, args.words)
    if args.directory is not None:
        replay(args.directory)
