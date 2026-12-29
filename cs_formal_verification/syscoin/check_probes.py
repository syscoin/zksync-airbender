"""Check every five-word probe of a fresh public FF09 terminal search."""
import argparse
from hashlib import blake2s, sha256
from pathlib import Path
from runpy import run_path
from struct import Struct

ARCHIVE = run_path(str(Path(__file__).with_name("archive_work.py")))
PIN, RAW, digest = (ARCHIVE[k] for k in ("PIN", "RAW", "digest"))

PACKET = Struct("<5I")
CHUNK = 1 << 16


def inputs(role, w):
    header, tops = w[227:269], w[271:273]
    if role == "memory":
        msg = (w[128:227] + (0,) * 13 + (128,) + tops + (0,) * 13 + w[401:529]
               + (0x7C7,) + (0,) * 15 + w[186274:186402])
        return digest(msg), 19, 327954
    if role == "unified":
        return digest(tops + header + w[273:657]), 5, 15
    return digest(header + w[186146:186530]), 3, 0


def check(path, role, workers):
    raw = (Path(__file__).resolve().parents[2] / "fixtures/native/erc20_320.le32").read_bytes()
    if sha256(raw).hexdigest() != PIN:
        raise ValueError("Expected the pinned terminal fixture")
    seed, bits, recorded = inputs(role, RAW.unpack(raw))
    if not 1 <= workers <= 192 or (bits <= 16 and workers != 1):
        raise ValueError("Expected the active worker count, one for serial lookup")
    prefix = blake2s(Struct("<8I").pack(*seed))
    counts = [0] * workers
    passed = {}
    with path.open("rb") as stream:
        while data := stream.read(PACKET.size):
            if len(data) != PACKET.size:
                raise ValueError("Partial probe")
            lane, lo, hi, word, ok = PACKET.unpack(data)
            if lane >= workers or lane in passed:
                raise ValueError("Unexpected worker or continuation after a match")
            block, offset = divmod(counts[lane], CHUNK)
            nonce = (block * workers + lane) * CHUNK + offset
            if lo + (hi << 32) != nonce:
                raise ValueError("Unexpected nonce or worker-local order")
            h = prefix.copy()
            h.update(data[4:12])
            actual = int.from_bytes(h.digest()[:4], "little")
            if actual != word or ok != int(actual < (1 << (32 - bits))):
                raise ValueError("Wrong BLAKE2s word or pass flag")
            counts[lane] += 1
            if ok:
                passed[lane] = nonce
    if not passed or any(n % CHUNK for i, n in enumerate(counts) if i not in passed):
        raise ValueError("Missing success or partial losing block")
    if workers == 1 and passed[0] != recorded:
        raise ValueError("Serial winner differs from the pinned fixture")
    print(f"PASS {role} workers={workers} probes={sum(counts)} passes={len(passed)} "
          f"discarded={sum(counts)-1} prefixes={counts}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("role", choices=["memory", "unified", "blake"])
    parser.add_argument("workers", type=int)
    parser.add_argument("packets", type=Path)
    args = parser.parse_args()
    check(args.packets, args.role, args.workers)
