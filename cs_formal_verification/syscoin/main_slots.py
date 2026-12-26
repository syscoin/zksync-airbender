#!/usr/bin/env python3
"""Check MainSlot index correspondence in the pinned native140 verifier, without evaluating coefficients."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import runpy
import sys
from types import SimpleNamespace

# Use the sibling parser even under -I, where importing profile would load the standard library.
HERE = Path(__file__).resolve().parent
profile = SimpleNamespace(**runpy.run_path(str(HERE / "profile.py")))
only, vector, require = profile.only, profile.vector, profile.require
# Ordered gate and row support from the independent 06ce4450 symbolic expansion.
# The full export hashes to b9c78fbe3b0950ad59ecd1dfaf88357d330d16d5f67d0a1a7e7898362dd8c20a.
EXPECTED = "7a3b1afdc66da3288c2ed87eeaf2db7a28e2a0c604f21624b01d8270aa880162"


def array(src, key, stride=1):
    length, body = only(r"const " + key + r":\s*\[[^;]+;\s*(\d+)(?:usize)?\]\s*=\s*\[(.*?)\];", src)
    values = vector(body)
    require(len(values) == stride * int(length), key)
    return values if stride == 1 else [values[i:i + stride] for i in range(0, len(values), stride)]


def checked(indices, width):
    require(all(i < width for i in indices), "Index aliases or exceeds the constant wire")
    return indices


def pairs(indices):
    # Collapse repeated pairs within a slot. Equal slots still carry distinct batching powers.
    return sorted({(min(i, j), max(i, j)) for i, j in indices})


def gates(block, one):
    # The symbol z represents an index-free coefficient. Product pairs ignore signs and weights.
    if "const SIMPLE_GATES:" in block:
        for tag, item in re.findall(r"SimpleGateType::(\w+),\s*\[([^\]]+)\]", block):
            a, b, c, d = vector(item)
            require(max(a, b, c, d) < one, tag)
            names = dict(a=a, b=b, c=c, d=d, z=one)
            spec = {
                "Copy": ["az"], "Product": ["ab"], "MaskToIdentity": ["zz ab bz"],
                "LookupInitialPair": ["az bz zz", "ab az bz zz"],
                "LookupWithSetup": ["cz zz ab bz", "ac az cz zz"],
                "LookupUnbalanced": ["ac az bz", "bc bz"],
                "LookupAggregatePair": ["ad cb", "bd"],
                "LookupInitialWithCachedDenominators": ["ad az cb cz", "bd bz dz zz"],
            }[tag]
            yield tag, [pairs((names[i], names[j]) for i, j in row.split()) for row in spec]
        return

    def reads(s):
        return checked([int(i) for i in re.findall(r"evals\.get_unchecked\((\d+)usize\)", s)], one)

    if "VAL_COLS" in block:
        cols, terms = array(block, "VAL_COLS", 2), array(block, "VAL_VL_TERMS", 2)
        require(sum(n for _, n in cols) == len(terms), "Vector columns")
        refs = checked([i for i, c in terms if c], one) + ([one] if any(c for c, _ in cols) else [])
        yield "Vector", [pairs((i, one) for i in refs)]
    elif "let mut lhs" in block:
        lhs, rhs = block.split("let mut rhs")
        yield "InitTeardown", [pairs(product(reads(lhs) + [one], reads(rhs) + [one]))]
    else:
        # An inner sum is multiplied by the final read in its block.
        inner = r"\{\s*let mut inner = [^{}]+\}"
        terms = [(i, one) for i in reads(re.sub(inner, "", block))]
        for group in re.findall(inner, block):
            *left, right = reads(group)
            terms.extend((i, right) for i in left)
        if int(re.search(r"from_reduced_raw_repr\((\d+)u32\)", block)[1]):
            terms.append((one, one))
        yield "Explicit", [pairs(terms)]


def caches(section, width, inputs):
    def linear(tag, columns):
        terms = array(section, tag + "_TERMS", 2)
        rows = []
        for c, start, size in columns:
            require(start + size <= len(terms), tag + " terms")
            refs = checked([i for k, i in terms[start:start + size] if k], inputs)
            rows.append(refs + ([width] if c else []))
        return rows

    out = []
    if "const SC_DESCS:" in section:
        indices, cols = zip(*[(i, col) for i, *col in array(section, "SC_DESCS", 4)])
        out.extend(("SC", i, row) for i, row in zip(indices, linear("SC", cols), strict=True))
    for tag in ("VL", "VS"):
        if "const " + tag + "_DESCS:" in section:
            cols = linear(tag, array(section, "VL_COLS", 3)) if tag == "VL" else [
                [i] for i in checked(array(section, "VS_DEPS"), inputs)]
            for i, start, n in array(section, tag + "_DESCS", 3):
                require(start + n <= len(cols), tag + " columns")
                out.append((tag, i, [x for row in cols[start:start + n] for x in row]))
    for block in re.findall(r"^            \{\n.*?^            \}", section, re.M | re.S):
        if "external_challenges.permutation_argument_additive_part;" in block:
            *deps, i = map(int, re.findall(r"state\.prev_claims\.get_unchecked\((\d+)usize\)", block))
            out.append(("MEM", i, checked(deps, inputs) + [width]))
    return [(tag, i, sorted(set(js))) for tag, i, js in sorted(out, key=lambda row: row[1])]


def position(section, layer, d, x):
    # The generated gather maps canonical positions to physical addresses. MainSlot needs its inverse.
    if layer == 0:
        layout = list(zip(array(section, "LAYOUT_KIND"), array(section, "LAYOUT_POS"), strict=True))
        require(sorted(layout) == [(0, i) for i in range(d)] + [(1, i) for i in range(x)], "Base gather")
        order = [kind * d + p for kind, p in layout]
    else:
        extra = dict(array(section, "EXTRA_POS", 2)) if x else {}
        require(list(extra) == sorted(extra) and sorted(extra.values()) == list(range(x)), "Extra gather")
        wire = iter(range(d))
        order = [d + extra[i] if i in extra else next(wire) for i in range(d + x)]
    require(sorted(order) == list(range(d + x)), "Gather permutation")
    return sorted(range(d + x), key=order.__getitem__)


def base(gkr, constants):
    cols = array(constants, "ORACLE_NUM_COLS")
    require(sum(cols) == int(only(r"const TOTAL_ORACLE_COLS: usize = (\d+)usize;", constants)), "Columns")
    unpacked = cols
    if "const PACK_LOG2:" in constants:
        unpacked = array(constants, "PACKED_CLAIM_SET_LENS")
        pack = 1 << int(only(r"const PACK_LOG2: usize = (\d+)usize;", constants))
        require([(n + pack - 1) // pack for n in unpacked] == cols, "Packing")
    virtual = []
    for key, body in re.findall(r"^fn check_virtual_setup_(\w+)<(.*?)^}", gkr, re.M | re.S):
        labels = {"range_check_16bits": ["Range16"], "range_check_timestamp": ["Timestamp"],
                  "inits_and_teardowns": ["ITlow", "IThigh"]}[key]
        require("check_virtual_setup_" + key + "::<E>(&state)?;" in gkr, "Missing virtual check")
        reads = list(map(int, re.findall(r"!= \*state\.prev_claims\.get_unchecked\((\d+)usize\)", body)))
        start = sum(unpacked) + len(virtual)
        require(reads == list(range(start, start + len(labels))), key)
        virtual.extend(labels)
    return cols, unpacked, virtual


def family(root, name):
    constants = (root / "constants.rs").read_text()
    gkr = (root / "gkr.rs").read_text()
    cols, unpacked, virtual = base(gkr, constants)
    bottom = sum(unpacked) + len(virtual)
    n = int(only(r"const GKR_ROUNDS: usize = (\d+)usize;", constants))
    # The following layer consumes only its active prefix. Its declared array still includes caches.
    width = profile.reductions(root, name, n)[3]
    details, output = [], []
    shapes, _ = profile.main_schedule(root, width, details=details)
    sections = gkr.split("let initial_claim = layer_")[1:]
    for j, (section, shape, part) in enumerate(zip(sections, shapes, details, strict=True)):
        layer, declared, blocks, widths = part
        active, length = shape
        u = shapes[j + 1][0] if layer else bottom
        loc = f"{name} layer {layer}"
        require(section.startswith(f"{layer}_compute_claim("), loc)
        require(f"let f = layer_{layer}_final_step_accumulator(" in section, loc + " accumulator")
        require(f"verify_final_step_check::<E>(f[0], final_eq_prefactor, final_claim, {layer}usize)" in section,
                loc + " final check")
        require(declared == width == int(only(r"as_array::<(\d+)usize>", section)), loc + " claim width")
        d = int(only(r"NUM_AT_POINT_EVALS: usize = (\d+)usize", section))
        x = 0
        if "const NUM_EXTRA_EVALS:" in section:
            x = int(only(r"NUM_EXTRA_EVALS: usize = (\d+)usize", section))
        width = d + x
        route = position(section, layer, d, x)
        cache = caches(section, u, u if layer else sum(unpacked))
        require([i for _, i, _ in cache] == list(range(u, width)), loc + " cache suffix")
        wires = [[i] for i in range(u)] + [js for _, _, js in cache]
        # Each raw gate consumes only the first d physical wires. The final index represents one.
        wires = [wires[i] for i in route[:d]] + [[u]]
        gs = [gate for block in blocks for gate in gates(block, d)]
        require([len(rows) for _, rows in gs] == widths, loc + " gate width")
        raw = [slot for _, rows in gs for slot in rows]
        projected = [pairs((a, b) for i, k in slot for a in wires[i] for b in wires[k]) for slot in raw]
        for slots, bound in ((raw, d), (projected, u)):
            used = {i for row in slots for pair in row for i in pair if i != bound}
            require(len(slots) == length and used == set(range(bound)), loc + " term indices")
        output.append([layer, declared, active, d, x, u, route, cache,
                       [[tag, len(rows)] for tag, rows in gs], raw, projected])
    return cols, unpacked, virtual, output


if __name__ == "__main__":
    tree = profile.TREE if len(sys.argv) == 1 else Path(sys.argv[1]).resolve(strict=True)
    profile.check_sources(tree)
    names = json.loads((HERE / "inputs.json").read_text())["component_shapes"]
    index = {k: family(tree / "verifier/src/generated" / k / "native140", k) for k in sorted(names)}
    digest = sha256(json.dumps(index, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    require(digest == EXPECTED, "Main slot correspondence changed " + digest)
    rows = [r for entry in index.values() for r in entry[-1]]
    terms = sum(len(slot) for row in rows for slot in row[-1])
    print(f"MainSlot {len(index)} families, {len(rows)} layers, {terms} projected pairs, {digest}")
