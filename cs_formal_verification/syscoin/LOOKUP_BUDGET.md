# FF09 conditional error budget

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
| --- | ---: | --- | --- | --- | ---: | ---: | ---: |
| Earlier | 1,024 / 10 | scheduled | 19 bits | `sha256_group4` | 2125579067721332796346 | 3.600871 | 138.151654 |
| Earlier | 1,024 / 10 | none | 19 bits | `sha256_group4` | 2229754135278411557818 | 3.777350 | 138.082625 |
| FF09 | 54 / 5 | scheduled | 19 bits | `add_sub_lui_auipc_mop` | 5888920101572957661 | 0.009976 | 146.647291 |
| FF09 | 54 / 5 | none | 19 bits | `unified_reduced_machine` | 28174829231586530781 | 0.047730 | 144.388959 |
| FF09 | 1,024 / 10 | scheduled | 19 bits | `add_sub_lui_auipc_mop` | 111603324584571677626 | 0.189063 | 142.403058 |
| FF09 | 4,095 / 10 | scheduled | 19 bits | `add_sub_lui_auipc_mop` | 446280248749810232250 | 0.756028 | 140.403488 |
| FF09 | 4,095 / 10 | none | 19 bits | `unified_reduced_machine` | 2136295024442506193850 | 3.619025 | 138.144399 |
| FF09 | 4,095 / 10 | +4 hypothetical | 19 bits | `blake2_with_extended_control` | 360105059889107676090 | 0.610042 | 140.713020 |
| FF09 | 4,095 / 10 | scheduled | none | `add_sub_lui_auipc_mop` | 4652775015060992163840 | 7.882107 | 137.021419 |
| FF09 | 4,095 / 10 | none | none | `unified_reduced_machine` | 6342789790753688125440 | 10.745104 | 136.574392 |

At the cap, the scheduled peak is the combined ADD/SUB/LUI/AUIPC/MOP
family. Its contributions as fractions of the target are shown below.
The two error sources with the largest totals are WHIR and lookup.

| Source | Exact units across the cap | Multiple of 2⁻¹⁴⁰ |
| --- | ---: | ---: |
| WHIR | 347160768924226682880 | 0.588113218546 |
| Layer | 700397184614400 | 0.000001186519 |
| Lookup | 99110756161054310400 | 0.167900151791 |
| Memory | 8023267344624570 | 0.000013591944 |

The extra four bits multiply the expected number of independent nonce
trials per affected component by 16. The modeled gain is 0.309532 bits
at the cap. Ignoring lookup work removes that entire gain. The largest
term changes with the assumption, so subtracting a fixed number of bits
from the subtotal would give the wrong answer.

## How to read the ledger

Each unit is 2⁻²⁰⁹. The target is 590295810358705651712 units. The scheduled
subtotal leaves 144015561608895419462 units for all omitted
additive errors combined. This margin is conditional.

- For each WHIR term with whole-bit floor b, add 2^(209 − b) units.
  We sum all named terms for the layout at its column ceiling.
- Let L be the layer degree, D the lookup degree and w the credited lookup
  work. One component costs Σ 2^(209 − b) + 729 × (L × 2¹⁷ + D × 2^(17 − w))
  in these same integer units. Use w = 0 for the no-credit column. The
  hypothetical +4 case adds four to w only where D is positive.
- Equivalently, with q = 729 / 2¹⁹², the probability subtotal for a component
  is Σ 2^(−b) + q × L + q × D / 2ʷ.
- Each program adds 4q × (2⁴⁰ + 2³⁰ + 33) / 2¹⁹, or 802326734462457 units.
  Without this work credit it adds 420650278957852655616 units. The factor of
  four preserves the shared permutation argument's two-bit margin.
  The [memory work setting](../../verifier_common/src/lib.rs) and
  [degree calculation](../../prover/src/gkr/prover_config/pow_bits/native_ext6.rs)
  are pinned separately.
- Multiply the peak row total by the cumulative component count and add
  the program count times that shared charge. Bits equal 209 − log₂(units).
  Only the displayed logarithms and ratios are rounded.

## All 16 FF09 component families

| Family | Layout | L | D | w | WHIR | Layer | Lookup | Lookup without credit | Total | Total without lookup credit |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `add_sub_lui_auipc_mop` | 24/2x | 1790 | 2026373120 | 3 | 84776744548040704 | 171037163520 | 24202870857400320 | 193622966859202560 | 108979786442604544 | 278399882444406784 |
| `bigint_with_extended_control` | 22/2x | 2260 | 1692051456 | 3 | 82164304920444928 | 215946362880 | 20209754299170816 | 161678034393366528 | 102374275165978624 | 243842555260174336 |
| `blake2_g_function` | 22/2x | 1686 | 1517772096 | 3 | 82164304920444928 | 161099808768 | 18128172777209856 | 145025382217678848 | 100292638797463552 | 227189848237932544 |
| `blake2_with_extended_control` | 22/8x | 2734 | 1774682112 | 3 | 86610729943171072 | 261237768192 | 21196689566072832 | 169573516528582656 | 107807680747012096 | 256184507709521920 |
| `inits_and_teardowns` | 24/2x | 1460 | 0 | 0 | 84776744548040704 | 139505172480 | 0 | 0 | 84776884053213184 | 84776884053213184 |
| `jump_branch_slt` | 24/2x | 1786 | 2913075200 | 4 | 84776744548040704 | 170654957568 | 17396791875993600 | 278348670015897600 | 102173707078991872 | 363125585218895872 |
| `keccak_chi5` | 22/2x | 1632 | 893912371 | 2 | 82164304920444928 | 155940028416 | 21353664297664512 | 85414657190658048 | 103518125158137856 | 167579118051131392 |
| `keccak_column_parity` | 22/2x | 1694 | 1757939616 | 3 | 82164304920444928 | 161864220672 | 20996718265368576 | 167973746122948608 | 103161185050034176 | 250138212907614208 |
| `keccak_special5` | 22/2x | 2168 | 2396553224 | 4 | 82164304920444928 | 207155625984 | 14312139164024832 | 228994226624397312 | 96476651240095744 | 311158738700468224 |
| `keccak_theta_rho` | 22/2x | 1854 | 1972963458 | 3 | 82164304920444928 | 177152458752 | 23564949272690688 | 188519594181525504 | 105729431345594368 | 270684076254429184 |
| `mem_subword_only` | 24/2x | 1808 | 2549809161 | 4 | 84776744548040704 | 172757090304 | 15227378715598848 | 243638059449581568 | 100004296020729856 | 328414976754712576 |
| `mem_word_only` | 24/2x | 1778 | 1987117065 | 3 | 84776744548040704 | 169890545664 | 23733999048867840 | 189871992390942720 | 108510913487454208 | 274648906829529088 |
| `sha256_group4` | 20/2x | 3272 | 2129395712 | 3 | 76526009293209600 | 312644468736 | 25433366102802432 | 203466928822419456 | 101959688040480768 | 279993250760097792 |
| `shift_binop` | 24/2x | 1832 | 2705984010 | 4 | 84776744548040704 | 175050326016 | 16160049916231680 | 258560798659706880 | 100936969514598400 | 343337718258073600 |
| `unified_reduced_machine` | 24/4x | 2038 | 4567207690 | 5 | 85278121850306560 | 194733932544 | 13637609087016960 | 436403490784542720 | 98915925671256064 | 521681807368781824 |
| `unsigned_mul_div` | 23/2x | 1715 | 1904615424 | 3 | 81407840920535040 | 163870801920 | 22748604728868864 | 181988837830950912 | 104156609520205824 | 263396842622287872 |

## All 188 named WHIR floors

The plain native base uses unique decoding. The calculator uses
Johnson bounds for the internal rounds with the multiplicities in
[whir_terms.py](whir_terms.py). The [WHIR adapter](../../prover/src/gkr/prover_config/example_configs/soundcalc/whir_schedule_search.py)
selects the regime separately at each rate. Neither choice here uses
the [up-to-capacity conjecture](https://eprint.iacr.org/2025/2046).
The NC4 byte encoding keeps the plain native WHIR schedule. The SHA query counts are 328, 52, 44, 38 and
34. The lookup comparisons hold the WHIR schedule and all WHIR work fixed.
A dash means that the layout has no such term.

| Term | 20/2x | 22/2x | 22/8x | 23/2x | 24/2x | 24/4x |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Column ceiling | 1024 | 512 | 512 | 128 | 128 | 128 |
| Terms | 27 | 31 | 32 | 30 | 35 | 33 |
| `OOD(i=1)` | 162 | 161 | 161 | 161 | 162 | 161 |
| `OOD(i=2)` | 162 | 163 | 162 | 162 | 163 | 162 |
| `OOD(i=3)` | 162 | 164 | 164 | 164 | 164 | 163 |
| `OOD(i=4)` | 163 | 166 | 165 | 165 | 166 | 165 |
| `OOD(i=5)` | — | — | 167 | — | 167 | 166 |
| `Shift(i=1)` | 154 | 156 | 155 | 156 | 157 | 155 |
| `Shift(i=2)` | 159 | 159 | 156 | 159 | 159 | 157 |
| `Shift(i=3)` | 159 | 160 | 159 | 160 | 160 | 157 |
| `Shift(i=4)` | 158 | 160 | 157 | 160 | 160 | 160 |
| `Shift(i=5)` | — | — | 160 | — | 161 | 159 |
| `batching` | 155 | 162 | 159 | 162 | 163 | 160 |
| `fin` | 160 | 161 | 159 | 161 | 161 | 160 |
| `fold(i=0,s=1)` | 164 | — | — | 166 | 167 | 164 |
| `fold(i=1,s=1)` | 158 | 156 | 155 | 156 | 156 | 156 |
| `fold(i=1,s=2)` | 159 | 157 | 156 | 157 | 157 | 157 |
| `fold(i=1,s=3)` | 160 | 158 | 157 | 158 | 158 | 158 |
| `fold(i=1,s=4)` | 161 | 159 | 158 | 159 | 159 | 159 |
| `fold(i=1,s=5)` | — | 160 | — | 160 | 160 | — |
| `fold(i=1,s=6)` | — | 161 | — | — | — | — |
| `fold(i=2,s=1)` | 158 | 156 | 157 | 156 | 156 | 156 |
| `fold(i=2,s=2)` | 159 | 157 | 158 | 157 | 157 | 157 |
| `fold(i=2,s=3)` | 160 | 158 | 159 | 158 | 158 | 158 |
| `fold(i=2,s=4)` | 161 | 159 | 160 | 159 | 159 | 159 |
| `fold(i=2,s=5)` | — | 160 | — | 160 | 160 | — |
| `fold(i=3,s=1)` | 158 | 156 | 158 | 156 | 156 | 157 |
| `fold(i=3,s=2)` | 159 | 157 | 159 | 157 | 157 | 158 |
| `fold(i=3,s=3)` | 160 | 158 | 160 | 158 | 158 | 159 |
| `fold(i=3,s=4)` | 161 | 159 | 161 | 159 | 159 | 160 |
| `fold(i=3,s=5)` | — | 160 | — | 160 | 160 | — |
| `fold(i=4,s=1)` | 158 | 156 | 159 | 156 | 156 | 157 |
| `fold(i=4,s=2)` | 159 | 157 | 160 | 157 | 157 | 158 |
| `fold(i=4,s=3)` | 160 | 158 | 161 | 158 | 158 | 159 |
| `fold(i=4,s=4)` | 161 | 159 | 162 | 159 | 159 | 160 |
| `fold(i=4,s=5)` | — | 160 | — | — | — | — |
| `fold(i=5,s=1)` | — | — | 159 | — | 157 | 158 |
| `fold(i=5,s=2)` | — | — | 160 | — | 158 | 159 |
| `fold(i=5,s=3)` | — | — | 161 | — | 159 | 160 |
| `fold(i=5,s=4)` | — | — | 162 | — | — | 161 |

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

[Lean integer ledger](proofs/Budget.lean) · [Lookup sensitivity](proofs/Sensitivity.lean) · [Work and lookup equations](proofs/LookupCost.lean) · [Memory sensitivity](proofs/SharedCharge.lean)
