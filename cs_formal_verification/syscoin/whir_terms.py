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
    # Locate the work sites as well as their constants. The generated
    # initial round omits its entire fold loop on layouts with no base fold.
    sites = re.findall(r"read_and_verify_pow::<I>\(ts, ([^,]*), nd_source\);|"
                       r"read_ood_samples::<I>\(ts, ([^,]*),|"
                       r"\n +((?:WHIR_FOLDING_POW_BITS\[\w+\]|FINAL_FOLDING_POW_BITS)),", whir)
    initial = ["WHIR_FOLDING_POW_BITS[0]"] if folds[0] else []
    assert ["".join(site) for site in sites] == [
        "ood_pow_bits", *initial, "0", "INITIAL_POW_BITS",
        "WHIR_FOLDING_POW_BITS[round_idx]", "round_idx", "WHIR_POW_BITS[round_idx]",
        "FINAL_FOLDING_POW_BITS", "FINAL_POW_BITS",
    ], f"WHIR work order for {name}"
    assert "if ood_pow_bits > 0 {" in whir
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


def check_work_schedule(data, schedules):
    """Check the ordered CPU work widths against the same generated schedules."""
    def tag(key):
        return "L" + key.replace("/", "_").upper()

    rust = (TREE / "prover_pipeline/src/work_schedule.rs").read_text()
    constants = re.findall(r"\bconst\s+(L\d+_\d+X)\s*:\s*&\s*\[\s*u32\s*\]\s*"
                           r"=\s*&\s*\[([\d,\s]*)\]\s*;", rust)
    assert sorted(k for k, _ in constants) == sorted(map(tag, schedules)), "CPU WHIR layouts"
    arrays = dict(constants)
    lean = ["def ff09 : Schedule"]
    rows = {}
    for key, params in sorted(schedules.items()):
        base, inner = params["base_round"], params["internal_rounds"]
        widths = [base["batching_pow_bits"]]
        for i, row in enumerate([base, *inner]):
            folds = row["folding_log2" if i else "fold_log2"]
            if row["folding_pow_bits"]:
                widths.extend([row["folding_pow_bits"]] * folds)
            # The next round's OOD check precedes this round's queries.
            if i < len(inner) and inner[i]["ood_pow_bits"]:
                widths.append(inner[i]["ood_pow_bits"])
            widths.append(row["queries_pow_bits"])
        raw = arrays[tag(key)].rstrip().removesuffix(",")
        assert min(widths) > 0 and json.loads(f"[{raw}]") == widths, f"CPU WHIR widths for {key}"

        rounds = []
        for i, row in enumerate([base, *inner]):
            fields = (row["folding_log2" if i else "fold_log2"], row["folding_pow_bits"],
                      row["queries_pow_bits"], row.get("ood_pow_bits", 0))
            rounds.append("⟨" + ",".join(map(str, fields)) + "⟩")
        rows[key] = f"widths {widths[0]} [" + ",".join(rounds) + "]"
    for name, row in sorted(data["component_shapes"].items()):
        lean.append(f"  | .{name} => {rows[row['profile']]}")
    module = (ROOT / "proofs/NativeWorkWidths.lean").read_text()
    assert module.count("\n".join(lean) + "\n") == 1, "CPU Lean schedule"

    # Bind each tuple to its dispatch arm, including kinds sharing a layout.
    families = {
        "inits_and_teardowns": "Family::Standalone if program < 2",
        "add_sub_lui_auipc_mop": "ADD_SUB_LUI_AUIPC_MOP_CIRCUIT_FAMILY_IDX",
        "jump_branch_slt": "JUMP_BRANCH_SLT_CIRCUIT_FAMILY_IDX",
        "shift_binop": "SHIFT_BINARY_CIRCUIT_FAMILY_IDX",
        "unsigned_mul_div": "MUL_DIV_CIRCUIT_FAMILY_IDX if program == 0",
        "mem_word_only": "LOAD_STORE_WORD_ONLY_CIRCUIT_FAMILY_IDX",
        "mem_subword_only": "LOAD_STORE_SUBWORD_ONLY_CIRCUIT_FAMILY_IDX if program == 0",
        "unified_reduced_machine": "Family::Machine(id) if id == u32::from(REDUCED_MACHINE_CIRCUIT_FAMILY_IDX)",
        "blake2_with_extended_control": "Family::Delegation(BLAKE2S_DELEGATION_CSR_REGISTER)",
        "bigint_with_extended_control": "BIGINT_OPS_WITH_CONTROL_CSR_REGISTER",
        "blake2_g_function": "BLAKE2S_G_FUNCTION_DELEGATION_CSR_REGISTER",
        "keccak_special5": "KECCAK_SPECIAL5_CSR_REGISTER",
        "keccak_theta_rho": "KECCAK_THETA_RHO_CSR_REGISTER",
        "keccak_column_parity": "KECCAK_COLUMN_PARITY_CSR_REGISTER",
        "keccak_chi5": "KECCAK_CHI5_CSR_REGISTER",
        "sha256_group4": "SHA256_GROUP4_CSR_REGISTER",
    }
    # rustfmt wraps long match arms in braces.
    arms = re.findall(r'^\s*([\w():\s<=]+?)\s*=>\s*\{?\s*'
                      r'\(\s*"(\w+)"\s*,\s*(\d+)\s*,\s*(L\d+_\d+X)\s*,?\s*\)', rust, re.M)
    actual = [("".join(lhs.split()), name, bits, layout) for lhs, name, bits, layout in arms]
    expected = [("".join(families[name].split()), name, str(row["ff09"]), tag(row["profile"]))
                for name, row in data["component_shapes"].items()]
    assert sorted(actual) == sorted(expected), "CPU family, lookup width or WHIR layout"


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
    check_work_schedule(data, schedules)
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
