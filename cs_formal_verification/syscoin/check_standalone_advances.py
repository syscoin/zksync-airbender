"""Compare actual prover advances with verified worker and reader positions."""
import argparse
from hashlib import blake2s
from pathlib import Path
from struct import Struct

from check_app_work import require
from check_standalone_work import BLOCKS, FRESH, GKR, WIDTHS, draws, replay

ROW = Struct("<I32s32s")


def ordered(path, stops):
    with (path / "reads.le32").open("rb") as stream:
        _, gated, extra = draws(stream)
    require(len(stops) == len(WIDTHS), "Worker boundary count")
    result = []
    base = other = 0
    for i, (tick, blocks) in enumerate(zip(stops, BLOCKS, strict=True)):
        end = base + blocks - 1
        result.extend((tick, key) for key in gated[base:end])
        base = end
        if i == 0:
            n = sum(count - 1 for count in GKR)
            result.extend((tick, key) for key in extra[:n])
            other = n
        if i in FRESH:
            result.append((tick, extra[other]))
            other += 1
    require(base == len(gated) and other == len(extra), "Unused verifier links")
    return result


def check(data, want):
    require(len(data) == len(want) * ROW.size, "Draw file length")
    for i, ((tick, key, digest), (boundary, expected)) in enumerate(
            zip(ROW.iter_unpack(data), want, strict=True)):
        require(tick == boundary, f"Advance {i} at the wrong worker position")
        require(key == expected, f"Advance {i} has the wrong input")
        require(digest == blake2s(key).digest(), f"Advance {i} has the wrong output")


def controls(data, want):
    def reject(edited):
        try:
            check(edited, want)
        except ValueError:
            return
        raise AssertionError("Accepted an altered prover trace")

    size = ROW.size
    for i in range(0, len(data), size):
        for j in range(i, i + size, 4):
            edited = bytearray(data)
            edited[j] ^= 1
            reject(edited)
        reject(data[:i] + data[i + size:])
        reject(data[:i] + data[i:i + size] + data[i:])
    reject(data[:-1])
    reject(data + b"\x00")
    require(data[:size] != data[size:2*size], "Need two different advances")
    reject(data[size:2*size] + data[:size] + data[2*size:])
    print(f"PASS {len(want)*19+3} altered advance streams rejected")


def run(path):
    stops = replay(path)
    want = ordered(path, stops)
    data = (path / "advances.le32").read_bytes()
    check(data, want)
    require(len(want) == 77, "Expected all verifier advances")
    require(sum(tick < stops[4] for tick, _ in want) == 24, "Earlier advances")
    require(want[53][0] == want[54][0] == stops[4], "Correction boundary")
    print("PASS 77 prover advances at the exact worker offsets, 24 before search five")
    print("PASS first correction at advance 54 after 30 query links")
    controls(data, want)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    run(parser.parse_args().directory)
