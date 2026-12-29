"""Render the conditional FF09 ledger. All comparisons use exact units of 2^-209."""
from decimal import Decimal, localcontext
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
UNIT = 1 << 209
TARGET = UNIT >> 140
MASS = Fraction(729, 1 << 192)
MEMORY = 4 * MASS * ((1 << 40) + (1 << 30) + 33)
PIN = "9f7b7ee438d966d509f357b271ee7c36857a7423fc91442e17fdd279a9f40238"


def bits(units):
    with localcontext() as ctx:
        ctx.prec = 64
        return format(209 - Decimal(units).ln() / Decimal(2).ln(), ".6f")


def exact(probability):
    units = probability * UNIT
    assert units.denominator == 1
    return units.numerator


def charges(data, profile, credit):
    rows = {}
    terms = data["profiles"][profile]["whir_floor_bits"]
    for name, row in sorted(data["component_shapes"].items()):
        floors = terms[row["profile"]].values()
        layer, lookup = row["layer_degree"], row["lookup_degree"]
        work = row[profile] if credit != "off" else 0
        if credit == "extra" and lookup:
            work += 4
        assert 0 <= work <= 17 and (lookup or not work)
        whir = sum(1 << (209 - b) for b in floors)
        gkr = 729 * (layer << 17)
        table = 729 * (lookup << (17 - work))
        total = whir + gkr + table
        check = sum(Fraction(1, 1 << b) for b in floors) + MASS * (layer + Fraction(lookup, 1 << work))
        assert total == exact(check)
        rows[name] = (whir, gkr, table, total)
    return rows


def main():
    if not __debug__:
        sys.exit("Enable Python assertions")
    raw = (ROOT / "inputs.json").read_bytes()
    assert sha256(raw).hexdigest() == PIN
    data = json.loads(raw)
    profile = data["profiles"]["ff09"]
    assert (profile["count_limit"], profile["program_limit"]) == (4095, 10)
    print("""# FF09 conditional error budget

**140.403488 modeled bits** at the cap with the scheduled work credit.
Removing only lookup credit gives **138.144399**. The same WHIR terms
and shared memory assumptions apply to both numbers. These are algebraic
subtotals. See [how to report v33 security](../../docs/native_ext6.md#how-to-report-v33-security)
and the [nonce search bounds](README.md#what-a-prover-can-choose-by-searching-nonces).

Each component contributes once across the whole statement. The program
count scales the shared memory charge only. Counts include every terminal
callback and the program being proved. The observed pair has one
Unified and one Blake call. The [measured-count proof](proofs/NativeSubmissionWeights.lean)
keeps other layouts separate. The final CPU check adds no program.
For every count pair we charge every component at the most expensive
complete row, even when that mix cannot occur. The 54 / 5 row
is a count example from the transfer benchmark. It uses the same conservative
envelope as the cap rows.

## Sensitivity to work assumptions

| Profile | Components / programs | Lookup credit | Memory credit | Peak row | Exact units | Multiple of 2⁻¹⁴⁰ | Bits |
| --- | ---: | --- | --- | --- | ---: | ---: | ---: |""")
    totals = {}
    for name, n, p, credit, memory in [
        ("public", 1024, 10, "on", True),
        ("public", 1024, 10, "off", True),
        ("ff09", 54, 5, "on", True),
        ("ff09", 54, 5, "off", True),
        ("ff09", 1024, 10, "on", True),
        ("ff09", 4095, 10, "on", True),
        ("ff09", 4095, 10, "off", True),
        ("ff09", 4095, 10, "extra", True),
        ("ff09", 4095, 10, "on", False),
        ("ff09", 4095, 10, "off", False),
    ]:
        costs = charges(data, name, credit)
        worst = max(costs, key=lambda key: costs[key][-1])
        shared = exact(MEMORY / (1 << 19) if memory else MEMORY)
        subtotal = n * costs[worst][-1] + p * shared
        if n == 4095:
            totals[credit, memory] = subtotal
        label = "Earlier" if name == "public" else "FF09"
        work = {"on": "scheduled", "off": "none", "extra": "+4 hypothetical"}[credit]
        print(f"| {label} | {n:,} / {p} | {work} | {'19 bits' if memory else 'none'} | "
              f"`{worst}` | {subtotal} | {Decimal(subtotal)/TARGET:.6f} | {bits(subtotal)} |")
    assert totals == {
        ("on", True): 446280248749810232250,
        ("off", True): 2136295024442506193850,
        ("extra", True): 360105059889107676090,
        ("on", False): 4652775015060992163840,
        ("off", False): 6342789790753688125440,
    }
    print(f"""
At the cap, the scheduled peak is the combined ADD/SUB/LUI/AUIPC/MOP
family. Its contributions as fractions of the target are shown below.
The two error sources with the largest totals are WHIR and lookup.

| Source | Exact units across the cap | Multiple of 2⁻¹⁴⁰ |
| --- | ---: | ---: |""")
    row = charges(data, "ff09", "on")["add_sub_lui_auipc_mop"]
    breakdown = dict(WHIR=4095*row[0], Layer=4095*row[1], Lookup=4095*row[2],
                     Memory=10*exact(MEMORY / (1 << 19)))
    assert sum(breakdown.values()) == totals["on", True]
    for label, value in breakdown.items():
        print(f"| {label} | {value} | {Decimal(value) / TARGET:.12f} |")
    print(f"""
The extra four bits multiply the expected number of independent nonce
trials per affected component by 16. The modeled gain is 0.309532 bits
at the cap. Ignoring lookup work removes that entire gain. The largest
term changes with the assumption, so subtracting a fixed number of bits
from the subtotal would give the wrong answer.

## How to read the ledger

Each unit is 2⁻²⁰⁹. The target is {TARGET} units. The scheduled
subtotal leaves {TARGET-totals['on', True]} units for all omitted
additive errors combined. This margin is conditional.

- For each WHIR term with whole-bit floor b, add 2^(209 − b) units.
  We sum all named terms for the layout at its column ceiling.
- Let L be the layer degree, D the lookup degree and w the credited lookup
  work. One component costs Σ 2^(209 − b) + 729 × (L × 2¹⁷ + D × 2^(17 − w))
  in these same integer units. Use w = 0 for the no-credit column. The
  hypothetical +4 case adds four to w only where D is positive.
- Equivalently, with q = 729 / 2¹⁹², the probability subtotal for a component
  is Σ 2^(−b) + q × L + q × D / 2ʷ.
- Each program adds 4q × (2⁴⁰ + 2³⁰ + 33) / 2¹⁹, or {exact(MEMORY / (1 << 19))} units.
  Without this work credit it adds {exact(MEMORY)} units. The factor of
  four preserves the shared permutation argument's two-bit margin.
  The [memory work setting](../../verifier_common/src/lib.rs) and
  [degree calculation](../../prover/src/gkr/prover_config/pow_bits/native_ext6.rs)
  are pinned separately.
- Multiply the peak row total by the cumulative component count and add
  the program count times that shared charge. Bits equal 209 − log₂(units).
  Only the displayed logarithms and ratios are rounded.

## All 16 FF09 component families

| Family | Layout | L | D | w | WHIR | Layer | Lookup | Lookup without credit | Total | Total without lookup credit |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |""")
    full = charges(data, "ff09", "on")
    raw_lookup = charges(data, "ff09", "off")
    for name, (whir, gkr, lookup, total) in full.items():
        row = data["component_shapes"][name]
        raw = raw_lookup[name]
        assert raw[:2] == (whir, gkr) and raw[2] == lookup << row["ff09"]
        print(f"| `{name}` | {row['profile']} | {row['layer_degree']} | {row['lookup_degree']} | "
              f"{row['ff09']} | {whir} | {gkr} | {lookup} | {raw[2]} | {total} | {raw[3]} |")
    print("""
## All 188 named WHIR floors

The plain native base uses unique decoding. The calculator uses
Johnson bounds for the internal rounds with the multiplicities in
[whir_terms.py](whir_terms.py). The [WHIR adapter](../../prover/src/gkr/prover_config/example_configs/soundcalc/whir_schedule_search.py)
selects the regime separately at each rate. Neither choice here uses
the [up-to-capacity conjecture](https://eprint.iacr.org/2025/2046).
The NC4 byte encoding keeps the plain native WHIR schedule. The SHA query counts are 328, 52, 44, 38 and
34. The lookup comparisons hold the WHIR schedule and all WHIR work fixed.
A dash means that the layout has no such term.
""")
    terms = profile["whir_floor_bits"]
    keys = sorted(terms)
    names = sorted({term for floors in terms.values() for term in floors})
    assert len(keys) == 6 and sum(map(len, terms.values())) == 188

    def line(label, values):
        print("| " + " | ".join([label, *map(str, values)]) + " |")

    line("Term", keys)
    line("---", ["---:"] * len(keys))
    line("Column ceiling", [data["column_ceilings"][k] for k in keys])
    line("Terms", [len(terms[k]) for k in keys])
    for term in names:
        line(f"`{term}`", [terms[k].get(term, "—") for k in keys])
    print("""
## Scope and reproduction

The native verifier uses the [counted profile](../../full_statement_verifier/src/native_count.rs)
at [e39610a6](https://github.com/syscoin/zksync-airbender/commit/e39610a689442d72f86576f8684bf3753fe11019).
Earlier refers to [cec8f156](https://github.com/syscoin/zksync-airbender/commit/cec8f1567e3242776b6d63fa5d324750503583bb).
The [input table](inputs.json) records both sets of floors, the degree inputs
and work settings. The comparison does not change the verifier.

The [SHA lookup code](../../verifier/src/generated/sha256_group4/native140/gkr.rs)
checks the nonce before drawing the challenge pair. The [draw helper](../../verifier/src/generated/common_native140/mod.rs)
skips the checked word. In the ideal independent-word model a fresh trial
passes the work check with probability 2⁻ʷ. Among trials that already
passed, the challenge distribution has no such discount. More attempts
cost more in the bound. The [Lean count](proofs/LookupWork.lean) makes
the distinction explicit. This leaves the full Fiat–Shamir analysis open.

The ledger assumes the stated polynomial degrees, nonzero discrepancies,
regular denominators, sampler model and WHIR estimates. It charges every
counted recursion component. Any additional error from recursion composition,
statement binding, hash commitments or transcript reductions remains outside
this subtotal. For a 256-bit digest the generic
[classical birthday scale](https://csrc.nist.gov/Projects/Hash-Functions)
for finding a collision is 2¹²⁸. That scale alone gives no cost for forging
a proof. There is no end-to-end 140-bit security claim here.

Run the following in this directory with Python 3.11 or later.

1. Recompute the arithmetic from the frozen inputs and compare this document.
2. Check the schedules against all 16 generated FF09 verifiers.
3. Supply a clean local [ethereum/soundcalc checkout](https://github.com/ethereum/soundcalc/tree/2af5e7dfc01e4aef1bc0e544a3b75c1940b1dded)
   to recalculate the 188 named FF09 floors. The earlier profile's 190 floors
   are archived comparison inputs.

```sh
python3 -IB sensitivity.py | diff -u LOOKUP_BUDGET.md -
python3 -IB whir_terms.py
python3 -IB whir_terms.py /path/to/soundcalc
```

[Lean integer ledger](proofs/Budget.lean) · [Lookup sensitivity](proofs/Sensitivity.lean) · [Work and lookup equations](proofs/LookupCost.lean) · [Memory sensitivity](proofs/SharedCharge.lean)""")


if __name__ == "__main__":
    main()
