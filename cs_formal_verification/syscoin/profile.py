"""Connect the counted native profile's Lean tables to its generated constants."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
TREE = ROOT.parent.parent


def require(condition, message):
    if not condition:
        sys.exit(message)


def vector(s):
    return [int(x) for x in re.findall(r"(\d+)(?:usize|u32)", s)]


def reductions(root, name, trace_log):
    # A reduction preserves the number of physical slots. Only the last may reorder them.
    gkr = (root / "gkr.rs").read_text()
    perm = re.findall(
        r"const DIM_REDUCE_INDICES_(\d+): \[usize; (\d+)usize\] =\s*\[([^\]]+)\];", gkr
    )
    order = re.findall(r"&DIM_REDUCE_INDICES_(\d+)\b", gkr)
    calls = list(map(int, re.findall(r"verify_sumcheck_rounds::<I, E, (\d+)usize,", gkr)))
    require(len(perm) == trace_log - 4 and len(order) == len(perm), name + " dimension count")
    require(order == [k for k, _, _ in reversed(perm)], name + " reduction order")
    main = int(perm[0][0])
    require(calls == list(range(4, trace_log)) + [trace_log] * main, name + " rounds")
    require(gkr.count("verify_final_step_check::<E>") == len(calls), name + " final checks")
    size = int(perm[0][1])
    require(size in {2, 6, 8, 10}, name + " width")
    require((size == 10) == (name == "unified_reduced_machine"), name + " IT group")
    identity = list(range(size))
    for i, (k, n, items) in enumerate(perm):
        expected = identity if i else sorted(vector(items))
        require(int(k) == i + main and int(n) == size and expected == identity, name + " order")
        require(not i or vector(items) == identity, name + " interior slots")

    def gates(row):
        output = [f".product {row[0]}", f".product {row[1]}"]
        for i in range(2, len(row), 2):
            if i == 8:
                output.extend(f".product {x}" for x in row[i : i + 2])
            else:
                output.append(f".fraction {row[i]} {row[i + 1]}")
        return "[" + ", ".join(output) + "]"

    return len(perm), gates(identity), gates(vector(perm[0][2])), size


def only(pattern, data):
    matches = re.findall(pattern, data, re.M | re.S)
    require(len(matches) == 1, "Expected one occurrence of " + pattern)
    return matches[0]


def main_schedule(root, first_width, *, details=None):
    gkr = (root / "gkr.rs").read_text()
    selectors = re.findall(r"let initial_claim = layer_(\d+)_compute_claim\(", gkr)
    require(list(map(int, selectors)) == list(reversed(range(len(selectors)))), "Main layer order")
    schedule = []
    gates = 0

    def slots(body):
        steps = body.count("field_ops::add_assign_product(&mut h, &acc[j], &batch_base);")
        require(steps in (1, 2) and steps == body.count("acc[j] = h;"), "Horner width")
        return steps

    for layer in selectors:
        claim = only(r"^unsafe fn layer_" + layer + r"_compute_claim\(.*?^}", gkr)
        declared = int(only(r"output_claims: &\[BabyBearExt6; (\d+)usize\]", claim))
        descs = re.findall(r"\((\d+)usize,\s*(\d+)usize,\s*(\d+)usize\)", claim)
        require(len(descs) == int(only(r"const DESCS:\s*\[\(usize, usize, usize\); (\d+)usize\]", claim)),
                "Claim descriptor count")
        acc = only(r"^unsafe fn layer_" + layer + r"_final_step_accumulator\(.*?^}", gkr)
        body = only(r"let mut acc = \[BabyBearExt6::ZERO; 2\];\n(.*?)^    acc\n}", acc)
        parts = re.findall(r"^    \{\n.*?^    \}\n", body, re.M | re.S)
        require("".join(parts) == body, "Unclassified accumulator block")
        widths = []
        # Both the outer Horner blocks and the simple tables are consumed in reverse.
        for block in reversed(parts):
            if "const SIMPLE_GATES:" not in block:
                widths.append(slots(block))
                continue
            table = only(r"const SIMPLE_GATES:.*?=\s*\[(.*?)\];", block)
            tags = re.findall(r"SimpleGateType::(\w+)", table)
            arms = re.findall(r"^                SimpleGateType::(\w+) => \{\n(.*?)^                \}",
                              block, re.M | re.S)
            values = {tag: slots(arm) for tag, arm in arms}
            require(len(values) == len(arms) and len(tags) == int(only(r"let mut _sg = (\d+)usize;", block)),
                    "Simple gate table")
            widths.extend(values[tag] for tag in tags)
        # Implicit higher terms are claims of zero. Their powers are still used by the accumulator.
        indices = []
        require(0 < len(descs) <= len(widths), "Missing accumulator outputs")
        for i, width in enumerate(widths):
            n, a, b = map(int, descs[i]) if i < len(descs) else (0, 0, 0)
            require(width == max(1, n) and n <= 2, "Claim width")
            indices.extend([a, b][:n] if n else [None])
        active = sum(idx is not None for idx in indices)
        require(active <= declared and indices == list(range(active)) + [None] * (len(indices) - active),
                "Claims must be an active prefix with zero padding")
        if details is not None:
            details.append((int(layer), declared, parts[::-1], widths))
        schedule.append((active, len(indices)))
        gates += len(widths)
    require(schedule and schedule[0][0] == first_width, "Reduction to main width")
    return schedule, gates


def render(tree):
    data = json.loads((ROOT / "inputs.json").read_text())
    program = tree / "full_statement_verifier/src/native_count.rs"
    require("MAX_COMPONENTS: u32 = (1 << 12) - 1;" in program.read_text(), "NC1 component cap")
    require("MAX_PROGRAMS: u32 = 10;" in program.read_text(), "NC1 program cap")
    groups = []
    folds = []
    shapes = []
    counters = []
    for name, info in sorted(data["component_shapes"].items()):
        root = tree / "verifier/src/generated" / name / "native140"
        txt = (root / "constants.rs").read_text()

        def value(k):
            match = re.search(r"^pub const " + k + r": [^=]+ = ([^;]+);", txt, re.M)
            require(match, name + " missing " + k)
            return vector(match.group(1))

        depth, = value("GKR_ROUNDS")
        require(value("TOTAL_ORACLE_COLS") == [info["columns"]], name + " column count")
        require(value("LOOKUP_CHALLENGES_POW_BITS") == [info["ff09"]], name + " lookup work")
        # The two-bit extra margin applies to every positive lookup degree, including Chi5.
        degree = info["lookup_degree"]
        work = max(0, 152 + (729-1).bit_length() + (degree-1).bit_length() - 192) if degree else 0
        require(work == info["public"] and info["ff09"] == work + 2 * bool(degree), name + " lookup charge")
        if name == "sha256_group4":
            require(value("WHIR_QUERIES") == data["profiles"]["ff09"]["sha_queries"], name + " queries")
        count, interior, last, width = reductions(root, name, depth)
        layers, gates = main_schedule(root, width)
        total = sum(slots for _, slots in layers)
        rounds = sum(range(4, depth)) + depth * len(layers)
        packing, = value("PACK_LOG2") if "const PACK_LOG2:" in txt else [0]
        charged = 4 * rounds + 4 + count * (width + 1) + 2 * gates + packing
        require(charged == info["layer_degree"], name + " layer cost")
        shapes.append(f"  | .{name} => {layers}")
        counters.append(f"  | .{name} => ({rounds}, {2 * gates - total}, {packing})")
        groups.append(f"  | .{name} =>\n    List.replicate {count - 1} {interior} ++\n      [{last}]")
        schedule = list(zip(value("WHIR_FOLD_STEPS"), value("WHIR_FOLDING_POW_BITS"), strict=True))
        folds.append(f"  | .{name} => {schedule}")
    return (
        "import Cascade\nimport WhirProgress\nset_option autoImplicit false\n\n"
        "/-! Generated by profile.py from the counted native verifier. -/\n"
        "namespace NativeSampler.Layer\n\n"
        "def routing : Ledger.Kind → List (List Gate)\n"
        + "\n".join(groups)
        + "\n\ndef foldSchedule : Ledger.Kind → List (Nat × Nat)\n"
        + "\n".join(folds)
        + "\n\ndef mainShapes : Ledger.Kind → List (Nat × Nat)\n"
        + "\n".join(shapes)
        + "\n\n/-- Equality factors, unused batching allowance and packing coordinates. -/\n"
        "def reserves : Ledger.Kind → Nat × Nat × Nat\n"
        + "\n".join(counters)
        + "\n\nend NativeSampler.Layer\n"
    )


def check_sources(tree):
    pins = json.loads((ROOT / "source_hashes.json").read_text())
    for path, expected in pins.items():
        actual = sha256((tree / path).read_bytes()).hexdigest()
        require(actual == expected, "Refresh source correspondence for " + path)


if __name__ == "__main__":
    tree = TREE if len(sys.argv) == 1 else Path(sys.argv[1]).resolve(strict=True)
    check_sources(tree)
    print(render(tree), end="")
