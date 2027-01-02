"""Compare the file-backed ELF load images of two trusted Linux x86-64 test builds."""

from hashlib import sha256
from pathlib import Path
from struct import unpack_from
import sys


def require(ok, label):
    if not ok:
        raise ValueError(label)


# Source locations are part of the loaded Rust panic data. Only the four
# observed assertion line moves are eligible. The paths, columns, addresses,
# relocations and assertion sites must match. Independently verify the
# ELF section-table pointer when symbol names change length.
FILE = "transcript/src/blake2s.rs"
MOVES = {267: 272, 268: 273, 357: 378, 381: 417}


class Image:
    def __init__(self, raw):
        self.raw = raw
        require(raw[:7] == b"\x7fELF\x02\x01\x01" and unpack_from("<HH", raw, 16) == (3, 62),
                "expected x86-64 ELF64 little-endian PIE")
        ph, sh = unpack_from("<QQ", raw, 32)
        size, stride, count, row, n, names = unpack_from("<6H", raw, 52)
        require((size, stride, row) == (64, 56, 64) and 0 < names < n, "header shape")
        require(sh + row * n == len(raw), "section table must end at EOF")
        self.header_offset = sh
        self.headers = raw[:40], raw[48:size], raw[ph:ph + count * stride]
        self.loads = []
        for i in range(count):
            kind, flags, off, va, _, length, mem, _ = unpack_from("<II6Q", raw, ph + i * stride)
            if kind == 1:
                require(off == va and length <= mem and off + length <= len(raw), "load layout")
                self.loads.append((flags, off, off + length))
        require([f for f, _, _ in self.loads] == [4, 5, 4, 6], "unexpected load flags")
        rows = [unpack_from("<II4QII2Q", raw, sh + i * row) for i in range(n)]
        offset, length = rows[names][4:6]
        strings = raw[offset:offset + length]
        self.sections = {}
        # Explicit-addend relocations with SHF_ALLOC, no section-specific target and 24-byte entries.
        dynamic = []
        for name, kind, flags, _, off, length, _, info, _, width in rows:
            key = strings[name:strings.index(0, name)].decode()
            require(key not in self.sections and off + length <= len(raw), "section layout")
            self.sections[key] = (off, off + length)
            if kind == 4 and flags & 2 and info == 0 and width == 24:
                dynamic.append(key)
        require(len(dynamic) == 1, "dynamic relocation table")
        self.dynamic = dynamic[0]

        # Only the final two non-allocated string tables may move the
        # section header array. Neither is mapped by a PT_LOAD segment.
        start, end = self.sections[".strtab"]
        first, last = self.sections[".shstrtab"]
        require(start == self.sections[".symtab"][1] and end == first and
                start >= max(e for _, _, e in self.loads) and sh == (last + 7) // 8 * 8 and
                not any(raw[last:sh]), "unaccounted section-table displacement")
        self.fixed = {k: v for k, v in self.sections.items() if k not in (".strtab", ".shstrtab")}

    def section(self, key):
        start, end = self.sections[key]
        return self.raw[start:end]

    def build_id(self):
        key = ".note.gnu.build-id"
        note = self.section(key)
        require(len(note) == 36 and unpack_from("<III4s", note) == (4, 20, 3, b"GNU\0"),
                "GNU build ID")
        a, b = self.sections[key]
        require(self.loads[0][1] <= a and b <= self.loads[0][2], "build ID placement")
        return set(range(a + 16, b))

    def locations(self, path):
        lo, hi = self.sections[".data.rel.ro"]
        start, end = self.sections[".rodata"]
        begin, stop = self.sections[self.dynamic]
        locations = {}
        for k in range(begin, stop, 24):
            pos, kind, addr = unpack_from("<QQq", self.raw, k)
            if kind != 8 or not lo <= pos <= hi - 24 or not start <= addr <= end - len(path):
                continue
            ptr, length, line, col = unpack_from("<QQII", self.raw, pos)
            if length == len(path) and self.raw[addr:addr + length] == path:
                require(ptr == addr and col == 9 and line not in locations, "source location")
                locations[line] = pos + 16
        return locations


def compare(left, right, path, sources):
    require(left.headers == right.headers and left.loads == right.loads, "ELF headers")
    require(left.fixed == right.fixed and left.section(".shstrtab") == right.section(".shstrtab"),
            "section offsets or names")
    ids = left.build_id()
    require(ids == right.build_id(), "build ID offsets")
    old, new = left.locations(path), right.locations(path)
    require(set(old) == set(MOVES) and set(new) == set(MOVES.values()), "location set")
    exceptions = ids | set(range(40, 48))  # Independently derived e_shoff.
    for a, b in MOVES.items():
        before = sources[0][a - 1]
        require(before == sources[1][b - 1] and before.startswith("        assert"), "assertion")
        require(old[a] == new[b], "location offset")
        exceptions.update(range(old[a], old[a] + 4))
    total = moved = code = 0
    for flags, start, end in left.loads:
        x, y = left.raw[start:end], right.raw[start:end]
        total += len(x)
        if flags & 1:
            require(x == y and len(x) > 0, "executable segment")
            code += len(x)
        if x != y:
            changes = {i for i, (a, b) in enumerate(zip(x, y), start) if a != b}
            require(changes <= exceptions, "unexpected loaded bytes")
            moved += len(changes - ids - set(range(40, 48)))
    return total, code, moved


def main(root):
    dirs = (root / "release", root / "candidate")
    sources = [(d / "airbender" / FILE).read_text().splitlines() for d in dirs]
    path = bytes(root / "airbender" / FILE)
    left, right = (Image((d / "control").read_bytes()) for d in dirs)
    total, code, moved = compare(left, right, path, sources)
    print(f"PASS {total} loaded bytes, {code} executable bytes, {moved} changed location bytes")
    print("Section header offsets", left.header_offset, right.header_offset)
    print("Both .text sections", sha256(left.section(".text")).hexdigest())
    for key in ("e_shoff", ".text", ".rodata", ".data.rel.ro", right.dynamic, ".note.gnu.build-id"):
        copy = bytearray(right.raw)
        copy[40 if key == "e_shoff" else right.sections[key][0]] ^= 1
        try:
            compare(left, Image(copy), path, sources)
        except ValueError:
            continue
        raise ValueError(f"missed changed byte in {key}")
    print("PASS header offset, executable, constant, data, relocation and note header controls")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
