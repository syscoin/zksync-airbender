"""Reconstruct the FF09 WHIR schedules and optionally replay the pinned calculator."""
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
TREE = ROOT.parent.parent
WRAPPER = TREE / "prover/src/gkr/prover_config/example_configs/soundcalc/whir_schedule_search.py"
REGIMES = {
    "20/2x": [None, 3, 3, 3, 3],
    "22/2x": [None, 8, 3, 3, 3],
    "22/8x": [None, 6, 3, 3, 3, 3],
    "23/2x": [None, 8, 3, 3, 3],
    "24/2x": [None, 12, 3, 3, 3, 3],
    "24/4x": [None, 8, 3, 3, 3, 3],
}


def constant(source, key):
    pattern = r"\bconst " + key + r":[^=]+=\s*(\[[^\]]*\]|\d+(?:usize|u32))\s*;"
    value, = re.findall(pattern, source)
    return json.loads(re.sub(r"(?<=\d)(?:usize|u32)\b", "", value))


def schedule(name):
    root = TREE / "verifier/src/generated" / name / "native140"
    constants = (root / "constants.rs").read_text()
    whir = (root / "whir.rs").read_text()

    def c(key):
        return constant(constants, key)

    def w(key):
        return constant(whir, key)

    queries, work = c("WHIR_QUERIES"), c("WHIR_POW_BITS")
    folds, folding_work = c("WHIR_FOLD_STEPS"), c("WHIR_FOLDING_POW_BITS")
    assert queries[0] == w("INITIAL_NUM_QUERIES") and queries[-1] == w("FINAL_NUM_QUERIES")
    assert work[0] == w("INITIAL_POW_BITS") and work[-1] == w("FINAL_POW_BITS")
    assert folding_work[-1] == w("FINAL_FOLDING_POW_BITS")
    width = c("CLAIM_POINT_CAPACITY")
    lde = w("INITIAL_RS_DOMAIN_LOG2") - width
    base = dict(num_queries=queries[0], queries_pow_bits=work[0], fold_log2=folds[0],
                folding_pow_bits=folding_work[0], batching_pow_bits=c("BATCHED_PROXIMITY_POW_BITS"),
                physical_packing_log2=width-c("GKR_ROUNDS"), lde_factor_log2=lde)
    rates = w("INTERNAL_NUM_COSETS_LOG2") + [w("FINAL_NUM_COSETS_LOG2")]
    fields = ("num_queries", "queries_pow_bits", "folding_log2", "folding_pow_bits",
              "lde_factor_log2", "num_ood_samples", "ood_pow_bits")
    rounds = zip(queries[1:], work[1:], folds[1:], folding_work[1:], rates,
                 c("WHIR_NUM_OOD_SAMPLES"), c("WHIR_OOD_POW_BITS"), strict=True)
    return f"{width}/{1 << lde}x", dict(
        cap_size=c("WHIR_CAP_SIZE"), base_round=base,
        internal_rounds=[dict(zip(fields, values, strict=True)) for values in rounds])


def check_lean(data, schedules):
    """Bind the certificate to the six generated schedules and the budget row order."""
    def tag(k):
        return "l" + k.replace("/", "_")

    def round_row(r, m, folds):
        row = [r["lde_factor_log2"], m or 0, folds, r["folding_pow_bits"],
               r["num_queries"], r["queries_pow_bits"], r.get("ood_pow_bits", 0)]
        return "⟨" + ", ".join(map(str, row)) + "⟩"

    keys = sorted(schedules)
    lines = ["inductive Layout where"] + ["  | " + tag(k) for k in keys]
    lines += ["", "def config : Layout → Schedule"]
    for k in keys:
        base, inner = schedules[k]["base_round"], schedules[k]["internal_rounds"]
        width, columns = int(k.split("/")[0]), data["column_ceilings"][k]
        rounds = [base, *inner]
        counts = [base["fold_log2"], *(r["folding_log2"] for r in inner)]
        rows = [round_row(*row) for row in zip(rounds, REGIMES[k], counts, strict=True)]
        lines.append(f"  | .{tag(k)} => ⟨{width}, {columns}, {base['batching_pow_bits']}, {rows[0]},")
        lines.append("      [" + ",\n       ".join(rows[1:]) + "]⟩")
        # input_table.py sorts labels. The Lean formula builds the list in this order.
        labels = [f"{family}(i={i})" for family in ("OOD", "Shift") for i in range(1, len(rows))]
        labels += ["batching", "fin"]
        labels += [f"fold(i={i},s={j})" for i, n in enumerate(counts) for j in range(1, n+1)]
        assert labels == sorted(data["profiles"]["ff09"]["whir_floor_bits"][k]), k
    lines += ["", "def saved : Layout → List Nat"]
    lines += [f"  | .{tag(k)} => ff09_{k.replace('/', '_')}" for k in keys]
    lines += ["", "def layout : Kind → Layout"]
    lines += [f"  | .{name} => .{tag(row['profile'])}"
              for name, row in sorted(data["component_shapes"].items())]
    lines += ["", "def all : List Layout := [" + ", ".join("." + tag(k) for k in keys) + "]"]
    lean = (ROOT / "proofs/WhirCertificate.lean").read_text()
    assert lean.count("\n".join(lines) + "\n") == 1, "Refresh the Lean WHIR schedule"


def calculator(path, data):
    checkout = path.resolve(strict=True)
    git = ["git", "--no-optional-locks", "-C", checkout]
    assert subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip() == data["calculator_commit"]
    assert not subprocess.check_output(git + ["status", "--porcelain", "--untracked-files=all", "--", "soundcalc"])
    assert sha256(WRAPPER.read_bytes()).hexdigest() == data["calculator_wrapper_sha256"]
    sys.path[:0] = [str(WRAPPER.parent), str(checkout)]
    import whir_schedule_search as model

    assert Path(model.__file__).samefile(WRAPPER) and model.soundcalc_root == checkout
    assert model.soundcalc_revision == data["calculator_commit"] and model.F.p == 2013265921
    model.TARGET = 152
    # Use the conservative inverse maximum point mass for six reduced 32-bit words.
    field = model.FieldParams("BabyBear6", model.F.p, 6, 2**192 / 729, 27)
    return model.certify_baby_bear, field


def main():
    if not __debug__ or len(sys.argv) > 2:
        sys.exit("Use python3 -IB whir_terms.py [path-to-soundcalc]")
    runpy.run_path(str(ROOT / "profile.py"))["check_sources"](TREE)
    data = json.loads((ROOT / "inputs.json").read_text())
    floors = data["profiles"]["ff09"]["whir_floor_bits"]
    schedules = {}
    for name, row in data["component_shapes"].items():
        key, params = schedule(name)
        assert key == row["profile"] and schedules.setdefault(key, params) == params, name
        assert 0 < row["columns"] <= data["column_ceilings"][key], name
        assert params["cap_size"] == 16 and len(REGIMES[key]) == len(params["internal_rounds"]) + 1
        assert all(r["num_ood_samples"] == 1 for r in params["internal_rounds"])
    assert schedules.keys() == floors.keys() == REGIMES.keys()
    assert sum(map(len, floors.values())) == 188
    check_lean(data, schedules)
    print("Matched 16 generated schedules to six Lean layouts and 188 term labels")
    if len(sys.argv) == 2:
        certify, field = calculator(Path(sys.argv[1]), data)
        for key, params in sorted(schedules.items()):
            size = int(key.split("/")[0])
            terms = certify(params, size, data["column_ceilings"][key], REGIMES[key], field)
            assert terms == floors[key], key
            print(f"{key} matched {len(terms)} terms with minimum {min(terms.values())} bits")


if __name__ == "__main__":
    main()
