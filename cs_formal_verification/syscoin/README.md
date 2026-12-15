# Native verification for zkSYS

**The largest scheduled FF09 subtotal is 140.403488 modeled bits.** Charging
lookups at full cost gives 138.144399 with the same WHIR and memory assumptions.
The [term-by-term ledger](LOOKUP_BUDGET.md) gives all six WHIR layouts, all
16 circuit families, the shared memory term and the limits of this calculation.

This directory supplements the [Airbender formalization](../README.md). It
covers selected mathematical models of the native, counted proof path.
The [upstream scope](../docs/VERIFICATION_STATUS.md) still applies. No result
here derives a full execution or security guarantee from acceptance of a
production proof.

## What to check

| Area | Checked result | Remaining premises |
| --- | --- | --- |
| [Decoder](proofs/AppDecoder.lean) and [public rows](proofs/AppRows.lean) | The four-round SHA instruction has a distinct encoding. The decoder projection preserves the existing entries and gives the selected public rows. | The actual program, row export, memory semantics and guest execution must match that projection. |
| [SHA worker](proofs/SHA4Worker.lean), [caller](proofs/SHA4Caller.lean) and [streaming](proofs/SHA4Prefix.lean) | The selected round equations, carry and byte constraints, grouped compression and cached prefix agree under their input relations. | Correct table membership, memory routing, padding and transcript callers. |
| [Challenge sampling](proofs/Sampler.lean) and [field](proofs/BabyBear6.lean) | Six reduced words have at most 729 preimages for a field point. The field model and its encoding are explicit. | Uniform fresh source words and agreement with the implementation. |
| [Main layers](proofs/NativeCircuit.lean), [implicit zero slots](proofs/ImplicitZero.lean) and [packing](proofs/Packed4Stage.lean) | Bounds on the reduction and layer games, including adaptive messages, slot order, zero claims and the four-way packing term. | Gate and coefficient interpretation, initial discrepancy and the commitment continuation. |
| [Lookup families](proofs/LookupFamily.lean), [power check](proofs/LookupWork.lean) and [memory charge](proofs/SharedCharge.lean) | A nonzero signed field weight gives a nonzero cleared polynomial. The regular-pair count and the fresh work-word count are separate. | A fixed list with a genuine field mismatch, degree bounds, behavior at poles, the input bound for the memory argument and the Fiat–Shamir reduction. |
| [NC1](proofs/NC1.lean), [recursion](proofs/NativeChain.lean) and [billing](proofs/NativeWeights.lean) | A modeled valid chain charges each component once, including the final pair. Repeated programs count. The cumulative caps are 4,095 and ten. | Each execution and its links must be valid. The projection from the verifier must cover every occurrence. The ledger leaves additional errors explicit. |
| [NC4](proofs/NC4Wire.lean), [raw replay](proofs/NC4RawReplay.lean) and [WHIR rows](proofs/WhirProgress.lean) | The modeled sparse wire and omitted coefficient replay preserve the specified input and state transitions. | Canonical decoding, exact setup, deterministic callbacks, Merkle binding, the WHIR estimates and correspondence to the Rust reader. |

The [source manifest](source_hashes.json) fixes the verifier files used by
the checks. [profile.py](profile.py) reads the generated constants and
reconstructs the reduction and layer routing, columns, degree charges and
lookup work. [main_slots.py](main_slots.py) checks the indexing of 81
main layers, including 49,617 projected pairs. These are structural
correspondence tests. They do not prove the Rust compiler or the value of
every generated coefficient.

## Reproduce

Use the pinned Lean 4.35.0 workspace and Python 3.11 or later. From the
repository root, follow the [normal setup](../README.md). After building
the main workspace, run the supplemental check.

```sh
cd cs_formal_verification
./verify.sh
cd lean
export PATH="$(lean --print-prefix)/bin:$PATH"
python3 ../ci/dep_targets.py | grep ':olean$' | xargs lake build
python3 -IB ../syscoin/check.py . --kernel
```

The check requires an exact match for the [declaration inventory](roots.json),
builds the modules into a fresh directory, treats warnings as errors, checks
each printed axiom report and runs `leanchecker` on every module. The
allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The
inventory counts checks, including repeated references to declarations.

[lookup_inputs.py](lookup_inputs.py) recomputes the 16 lookup degrees from
the [layout counts](layouts.json). It reads 14 layouts from the checkout.
For the two remaining families it checks the native trace sizes, recorded
SHA counts and the unified export identity. The imported 2²³-row layout
and the 2²⁴-row native export have the same per-row counts.

To also check the two original layouts, supply the SHA circuit's
[build output](../../circuit_defs/sha256_group4/build.rs) and the uncached
[native setup export](../lean/artifacts/setup/README.md#syscoin-unified-profiles).

```sh
cd ../syscoin
python3 -IB lookup_inputs.py --sha-layout /path/to/out/layout.json \
  --unified-setup /path/to/unified-native.json | diff -u proofs/LookupInputs.lean -
```

The [tuple argument](proofs/LookupTuple.lean) binds width and degree to
fixed field tuples, padded to the declared width. A discrepancy must remain
after padding, grouping and reduction modulo the field characteristic.
The verified field relation alone does not establish this for arbitrary
integer multiplicities.

The standard run uses the saved [WHIR floors](inputs.json). To recompute
them with the pinned calculator, use the [replay instructions](LOOKUP_BUDGET.md#scope-and-reproduction).
Exact integer arithmetic begins after these floors have been supplied.
Review any changes to the source manifest, term inputs and generated tables
together. No verifier parameter is selected from a submitted proof.
