"""Replay the terminal lookup and memory work in the archived FF09 ERC-20 fixture.

This checks selected transcripts only. Earlier recursive winners, discarded
candidates and total hash calls cannot be recovered from these nonce values.
"""
import argparse
from hashlib import blake2s, sha256
from pathlib import Path
import struct

# Raw LE32 fixture in docs/native_ext6.md. Offsets below are specific to this archive.
PIN = "db83923d1011c2ed33ac5d75dde678899e0bcdbc493278efba0048e3e036ce94"
RAW = struct.Struct("<351541I")


def digest(words):
    data = struct.pack(f"<{len(words)}I", *words)
    return struct.unpack("<8I", blake2s(data).digest())


def work(name, message, limbs, bits, expected_nonce, expected_lane):
    nonce = limbs[0] + (limbs[1] << 32)
    seed = digest(digest(message) + limbs)
    if nonce != expected_nonce or seed[0] != expected_lane or seed[0] >= 1 << (32 - bits):
        raise SystemExit(f"{name} archive work mismatch")
    print(f"{name} nonce={nonce} bits={bits} first_word={seed[0]}")
    return seed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path, help="path to fixtures/native/erc20_320.le32")
    try:
        with parser.parse_args().fixture.open("rb") as f:
            raw = f.read(RAW.size + 1)
    except OSError as error:
        parser.error(str(error))
    if len(raw) != RAW.size or sha256(raw).hexdigest() != PIN:
        parser.error("expected the pinned FF09 ERC-20 320-transfer LE32 archive")
    w = RAW.unpack(raw)
    if w[269:271] != (1, 1) or w[186145] != 1:
        raise SystemExit("expected one unified instance carrying I/T and one delegation")

    # NativeUnified.Initial.message includes the two top bits only for the machine.
    header, tops = w[227:269], w[271:273]
    work("unified lookup", tops + header + w[273:657], w[657:659], 5, 15, 23029400)
    work("BLAKE lookup", header + w[186146:186530], w[186530:186532], 3, 0, 382661363)

    # NativeStatement tags each memory cap after the registers and padded PC block.
    state = w[128:227] + (0,) * 13
    machine = (128,) + tops + (0,) * 13 + w[401:529]
    delegation = (0x7C7,) + (0,) * 15 + w[186274:186402]
    seed = work("shared memory", state + machine + delegation, w[-66:-64], 19, 327954, 1859)
    draws = seed
    for _ in range(5):
        draws += digest(draws[-8:])
    if tuple(x % 2013265921 for x in draws[1:43]) != header:
        raise SystemExit("external challenge mismatch")
    print("FF09 archive matched 42 external challenge words. Total attempts unknown.")


if __name__ == "__main__":
    main()
