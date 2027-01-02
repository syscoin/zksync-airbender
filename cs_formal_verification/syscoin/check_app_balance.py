#!/usr/bin/env python3
"""Compare the two physical multisets exactly after running inspect_app_columns.lean."""
import argparse
from array import array
from collections import Counter
from pathlib import Path
from struct import Struct
import sys

P = 2013265921
R = pow(2, 32, P)
INV = pow(R, -1, P)
LITERAL = 0xffffffff
BLOCK = 4096
PACK = Struct("<7I")
TAGS = [1, 2, 3, 4, 16, 17, 255, 1991, 1996, 1997, 1998]


def words(path):
    v = array("I", path.read_bytes())
    assert v.itemsize == 4
    if sys.byteorder == "big":
        v.byteswap()
    return v


def column(data):
    c, n = next(data), next(data)
    assert c < P and n <= 2
    terms = []
    for _ in range(n):
        k, pos = next(data), next(data)
        assert k < P
        terms.append((k * INV % P, pos))
    return c * INV % P, terms


def schedule(path):
    slots = {tag: [] for tag in TAGS}
    for line in path.read_text().splitlines():
        src = iter(map(int, line.split()))
        tag, lane, side = next(src), next(src), next(src)
        assert (lane, side) == divmod(len(slots[tag]), 2)
        cols = [column(src)] + [(0, [])] * 6
        prev = -1
        for part in src:
            assert prev < part < 6
            prev = part
            cols[1+part] = column(src)
        slots[tag].append(cols)
    assert [len(x) for x in slots.values()] == [8]*6 + [0, 88, 34, 30, 26]
    return slots


def blocks(tape, ptr, width, height):
    assert height % BLOCK == 0
    cols = []
    for c in range(width):
        assert tape[ptr] == c
        ptr += 1
        col = []
        for _ in range(height // BLOCK):
            v = tape[ptr]
            ptr += 1
            if v == LITERAL:
                chunk = tape[ptr:ptr+BLOCK]
                assert len(chunk) == BLOCK and max(chunk) < P and min(chunk) != max(chunk)
                ptr += BLOCK
                col.append(chunk)
            else:
                assert v < P
                col.append(v)
        cols.append(col)
    assert ptr == len(tape)
    return cols


def expand(x, n):
    if isinstance(x, int):
        return [x * INV % P] * n
    return [v * INV % P for v in x[:n]]


def evaluate(col, vals, n):
    k, terms = col
    if not terms:
        return [k] * n
    if len(terms) == 1:
        m, i = terms[0]
        if m == 1 and not k:
            return vals[i]
        return [(k + m*x) % P for x in vals[i]]
    (a, i), (b, j) = terms
    return [(k + a*x + b*y) % P for x, y in zip(vals[i], vals[j], strict=True)]


def accumulate(diff, cols, used, desc, height, idx):
    for start in range(0, height, BLOCK):
        n = min(BLOCK, max(0, used-start))
        block = start // BLOCK
        assert expand(cols[idx][block], BLOCK) == [1]*n + [0]*(BLOCK-n)
        if not n:
            continue
        vals = [expand(c[block], n) for c in cols]
        for j, form in enumerate(desc):
            fields = [evaluate(c, vals, n) for c in form]
            items = (PACK.pack(*t) for t in zip(*fields, strict=True))
            if j % 2 == 0:
                diff.update(items)
            else:
                diff.subtract(items)
    return used * (len(desc)//2)


def dense(diff, cols, height, tops):
    assert len(cols) == 32 and height == 1 << 24
    assert len(set(tops)) == 8 and max(tops) < 32
    skipped = 0
    for win, top in enumerate(tops):
        for b, cells in enumerate(zip(*cols[4*win:4*win+4], strict=True)):
            if all(x == 0 for x in cells):
                skipped += BLOCK
                continue
            for r, (vl, vh, tl, th) in enumerate(zip(*(expand(x, BLOCK) for x in cells), strict=True)):
                addr = (top << 26) + 4*(b*BLOCK+r)
                lo, hi = addr % 65536, addr // 65536
                diff[PACK.pack(1, lo, hi, tl, th, vl, vh)] += 1
                diff[PACK.pack(1, lo, hi, 0, 0, 0, 0)] -= 1
    print("PASS standalone identical all-zero block pairs cancelled at", skipped, "positions")
    return height * 8


def check(layout, fresh, directory):
    slots = schedule(layout)
    assert (directory / "complete").is_file()
    all_words = words(fresh)
    assert len(all_words) == 3085
    owner = all_words[1496:]
    tops = owner[111:119]
    diff = Counter()
    total = 0
    for i, tag in enumerate(TAGS):
        tape = words(directory / f"{tag}.le32")
        hdr = all_words[i*136:(i+1)*136]
        assert list(tape[:3]) == [0x31433946, 0x50607080, 0x10203040]
        assert tape[3:11] == hdr[:8] and hdr[0] == tag and tape[13:141] == hdr[8:]
        rows, width = hdr[2:4]
        idx, used = tape[11:13]
        assert rows in (2**20, 2**22, 2**23, 2**24) and 0 < width <= 225 and used <= rows
        cols = blocks(tape, 149 if tag == 255 else 141, width, rows)
        if tag == 255:
            assert idx == LITERAL and used == 0 and tape[141:149] == tops
            total += dense(diff, cols, rows, tops)
        else:
            total += accumulate(diff, cols, used, slots[tag], rows, idx)
        print("PASS processed family", tag, "active", used)
    for i in range(33):
        value, low, high = owner[9+3*i:12+3*i]
        ts = low + (high << 32)
        assert ts < 2**38
        addr = (0, i, 0) if i < 32 else (2, 0, 0)
        diff[PACK.pack(*addr, ts % 524288, ts // 524288, value % 65536, value // 65536)] += 1
        diff[PACK.pack(*addr, 0 if i < 32 else 4, 0, 0, 0)] -= 1
    assert total+33 == 137198300
    mismatches = sum(abs(v) for v in diff.values())
    print("Unmatched positions across both multisets", mismatches)
    assert mismatches == 0
    print("PASS exact seven-field multiset equality for", total+33, "positions per side")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    opts = argparse.ArgumentParser(description=__doc__)
    for name in ("layout", "fresh", "directory"):
        opts.add_argument(name, type=Path)
    check(**vars(opts.parse_args()))
