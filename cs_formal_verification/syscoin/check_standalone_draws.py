"""Regression checks on a private standalone read log, without changing any capture."""
import argparse
from io import BytesIO
from pathlib import Path

from check_app_work import VERIFY, WORD, require
from check_standalone_work import BLOCKS, FRESH, GKR, RAW, draws


def rejected(data):
    try:
        draws(BytesIO(data))
    except ValueError:
        return
    raise AssertionError("Altered reader accepted")


def main(directory):
    data = (directory / "reads.le32").read_bytes()
    records, gated, other = draws(BytesIO(data))
    require(len(records) == 36 and len(gated) == 49 and len(other) == 28, "Trace")
    size = WORD.size + RAW.size
    pos = 0
    checks = 0

    def change(at):
        altered = bytearray(data)
        altered[at] ^= 1
        rejected(altered)

    for i, n in enumerate(BLOCKS):
        change(pos + VERIFY.size)
        pos += VERIFY.size + 32
        checks += 1
        for j in range(n):
            for offset in (0, 4, 8, 12, 43):
                change(pos + offset)
                checks += 1
            pos += size
        if i == 0:
            for blocks in GKR:
                for j in range(blocks):
                    change(pos + 8)
                    checks += 1
                    # A singleton GKR origin requires the separate absorption evidence.
                    if blocks > 1:
                        change(pos + 12)
                        checks += 1
                    pos += size
        if i in FRESH:
            change(pos + 12)
            checks += 1
            pos += size
    require(pos == len(data), "End position")
    rejected(data[:-1])
    rejected(data + data[-size:])
    print(f"PASS {checks} verifier or draw edits rejected, plus truncated and extra records")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    main(parser.parse_args().directory)
