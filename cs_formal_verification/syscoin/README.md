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
| [Decoder](proofs/AppDecoder.lean) and [public rows](proofs/AppRows.lean) | The four-round SHA instruction has a distinct encoding. The decoder projection preserves the existing entries and gives the selected public rows. | The exported rows and the executing guest must match the model. |
| [SHA step](proofs/SHA4Execution.lean), [memory history](proofs/SHA4History.lean) and [guest inventory](proofs/SHA4Guest.lean) | On a valid call the active worker equations and frame conditions characterize the entire successor. The 24 word updates have an RV memory history. | Valid addresses, group selector, prior stamps, global ordering and correspondence with the emitted rows. |
| [SHA ports](proofs/SHA4Ports.lean), [pointer guards](proofs/SHA4Guards.lean) and [row projection](proofs/SHA4Columns.lean) | The decoded selector and pointer constraints give the group and valid buffer ranges. A matching slice of the memory history fixes the input and output words and the unchanged part of the state. | Active row, canonical register and buffer limbs, lookup membership, RAM upper bounds, worker relation, and a contiguous realization of the 27 accesses in the global history. |
| [SHA worker](proofs/SHA4Worker.lean), [caller](proofs/SHA4Caller.lean) and [streaming](proofs/SHA4Prefix.lean) | The selected round equations, carry and byte constraints, grouped compression and cached prefix agree under their input relations. | Correct table membership, memory routing, padding and transcript callers. |
| [Challenge sampling](proofs/Sampler.lean) and [field](proofs/BabyBear6.lean) | Six reduced words have at most 729 preimages for a field point. The field model and its encoding are explicit. | Uniform fresh source words and agreement with the implementation. |
| [Main layers](proofs/NativeCircuit.lean), [implicit zero slots](proofs/ImplicitZero.lean) and [packing](proofs/Packed4Stage.lean) | Bounds on the reduction and layer games, including adaptive messages, slot order, zero claims and the four-way packing term. | Gate and coefficient interpretation, initial discrepancy and the commitment continuation. |
| [Lookup families](proofs/LookupFamily.lean), [power check](proofs/LookupWork.lean) and [memory charge](proofs/SharedCharge.lean) | A nonzero signed field weight gives a nonzero cleared polynomial. The regular-pair count and the fresh work-word count are separate. | A fixed list with a genuine field mismatch, degree bounds, behavior at poles, the input bound for the memory argument and the Fiat–Shamir reduction. |
| [Adaptive trials](proofs/FreshTrials.lean) | An adaptive schedule of ideal lookup and memory trials pays for each fresh draw through its first exceptional event. | Bind the real transcript and query count to those trials. The component limit counts included proofs only. |
| [Consistent queries](proofs/QueryOracle.lean) | Over all finite uniform answer tables, even adaptive or discarded calls are covered by charging each distinct input once. | The test must be fixed by its input. Match the protocol to that oracle and bound all distinct queries, including final verification. |
| [NC1](proofs/NC1.lean), [recursion](proofs/NativeChain.lean) and [billing](proofs/NativeWeights.lean) | A modeled valid chain charges each component once, including the final pair. Repeated programs count. The cumulative caps are 4,095 and ten. | Each execution and its links must be valid. The projection from the verifier must cover every occurrence. The ledger leaves additional errors explicit. |
| [NC4](proofs/NC4Wire.lean), [raw replay](proofs/NC4RawReplay.lean) and [WHIR rows](proofs/WhirProgress.lean) | The modeled sparse wire and omitted coefficient replay preserve the specified input and state transitions. | Canonical decoding, exact setup, deterministic callbacks, Merkle binding, the WHIR estimates and correspondence to the Rust reader. |

The [source manifest](source_hashes.json) pins the verifier, field arithmetic,
the CPU lookup helper, SHA constants and selected VM, replay and witness
sources used for correspondence checks. [profile.py](profile.py) reads the generated constants and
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

### Compiled guest and SHA execution

For the release guest at zkOS `fe795895`, pass the directory containing
`app.bin` and `app.text`. From `cs_formal_verification/lean` run

```sh
python3 -IB ../syscoin/check.py . --kernel --guest /path/to/canonical_frame_5757
```

The checker pins both SHA-256 digests and passes copies of the checked
bytes to [the driver](inspect_guest.lean). It tests that the text is a
word-aligned prefix of the loaded image and scans its 310,676 words for
the exact 64 ordered instruction sites. Both CI replay jobs require the
guest built from the pinned zkOS revision. A local run without `--guest`
reports a skipped inventory and cannot qualify the release image.
The driver runs Lean code outside the kernel. The
kernel checks what follows when that predicate holds for a given image.

For an instruction fetched at a listed site, the extension reads x10–x12
and checks both memory ranges and the group number. Its step preserves
existing successful RV steps. With valid inputs it advances the PC by
four, preserves the register file, ROM and input, and confines stores
to the state and schedule words. Given an aligned instruction tick, the
write occurs at tick + 3. The event time includes the initialization
offset and equals tick + 4. Recovering every bit of a previous stamp
requires a value below 2⁴⁸. The upstream memory history checks addresses
and values. Its clock labels require the separate clock theorem.

For one active row, `V33.Group4.Columns.guest_step` connects the decoded
columns to a supplied instruction site and matching history slice. It sets
the boundary program counters explicitly. Reaching that site during a
full execution remains a separate requirement.

The selector constraints imply
that x12 is below 16. The pointer equations and range lookups establish
the ROM floor, 32-byte state alignment, 64-byte schedule alignment and
nonoverlap, given the machine's aligned upper memory bound. The history
slice consists of three register reads, eight state accesses and sixteen
schedule accesses. These events can appear in any order within that slice.

[The export check](sha4_layout.py) compares the port map, 58 polynomials
and four range expressions with the pinned Rust layout. It resolves
variable placements and compares coefficients in Montgomery form. This
external check covers the selected equations. Lean starts from decoded
field elements and assumes the worker relation and matching history.
Deriving those hypotheses from an accepted proof, connecting every clock
to that history and checking the entire guest execution remain open.

#### Replaying SHA rows

The [Rust test](../../circuit_defs/sha256_group4/tests/proof.rs) encodes
the padded `abc` block as 16 records of 440 bytes each and checks the
SHA-256 digest after feed-forward. The [semantic replay](proofs/SHA4Replay.lean)
checks four rounds per record, including the state and schedule between
groups. The [field replay](proofs/SHA4Fields.lean) pairs these records
with one pinned compression from the Rust witness evaluator. Each row
contains 159 memory words and 648 local witness words in little-endian
canonical field representation.

The field check covers the memory projection, selector and pointer gates.
It checks only the range of W53–647 and omits the global multiplicities
W648–650. The drivers run outside the kernel. The kernel checks what follows
from acceptance of the supplied bytes. These tests do not establish their
provenance from a recursive proof or a global memory history.

### From the receipt to the application

[The receipt model](proofs/NativeReceipt.lean) follows the byte order in
[Core](https://github.com/syscoin/syscoin/blob/cdb93e3b9c3fd20e5c27eca28c82926692b8bee5/src/native/src/lib.rs#L6-L22)
and the comparison in the
[Era adapter](https://github.com/syscoin/era-contracts/blob/6f0b81cd4255aec5b6141ad16239997abe65440f/l1-contracts/contracts/state-transition/verifiers/ZKsyncOSGkrVerifier.sol#L28-L34).
The 64 input bytes contain eight little-endian words of recursion identity
followed by eight of application output. Core checks the counter registers
separately. The carrier prefixes the 32-byte digest with `0x02`.

`NativeChain.Boundary.indexed` assumes the nonzero result at the chosen
block came from the modeled NC4 check. It recovers the full replay and
shows that the two output words of the ABI query match those of that replay
or the hash has a collision on these inputs. Correct decoding of the two
32-byte ABI values, the specified replay plan and canonical index provenance
are external. A successful index read alone cannot establish these premises.

[Unwinding](proofs/NativeUnwind.lean) starts with one admitted output and
a supplied projection of the run. Each invocation has an occurrence key,
an entry and a receipt. A parent entry specifies exactly which child it
checks. Unwinding follows these entries using the decoded depth cap. Depth
falls by one and component count decreases strictly even when a program
repeats. The resulting layer list uses the actual bins of those entries.

Given an admitted root with the expected digest and statement, a decoded
counter and a matching profile, the proof gives three alternatives for
that projection.

1. A reached entry fails the local opening obligation.
2. Two different recursion images give the same digest among at most 20
   positions, including the expected profile.
3. The approved application has a base check for the claimed statement,
   with an accounted chain for the supplied entries.

The third alternative still needs base soundness to establish the intended
batch semantics. We need an extraction argument for the local
entries, a binding argument for the digests and correspondence between the
deployed verifier and the modeled checks. The number of image positions
does not bound how many hashes a prover can evaluate. Requiring the
specific final pair also needs the `pairBins` premise in
[NativeChain](proofs/NativeChain.lean).

### Challenges and query accounting

[Lookup flattening](proofs/LookupFlatten.lean) proves that grouping terms
by address and including the column constants preserves the ordered
polynomial plus the initial additive challenge (zero when disabled).
Every occurrence contributes, including repeats within and across
columns. The theorem assumes the field embedding and
represents missing map entries by zero. It does not check the Rust compiler
or implementation of field arithmetic.

[Draw layout](proofs/DrawLayout.lean) checks nonce order, work-word
placement, the chained digest iterator and the six-word coefficient
groups at the word level. The lookup draw consumes 13 of 16 words. The
19-bit memory draw consumes 43 of 48. With a fixed hash, every chained
stream is determined by its first 256-bit digest. The raw lookup pair
therefore has support of size at most 2²⁵⁶ versus 2³⁸⁴ for twelve independent
words. This rules out a direct uniformity argument for a fixed function.
It gives no concrete false-proof cost.

[The finite experiment](proofs/NativeExperiment.lean) counts false claims
satisfying the outer checks over all uniformly sampled answer tables.
It charges every distinct queried input once, including discarded inputs.
The retained set can depend on the answers. Each test must be fixed by
its input before sampling. The residual counts every table with a modeled
fault and no priced hit, even if that table produces no false claim.
Faults include missing openings, recursion-image collisions and failed
base soundness. The residual probability remains unbounded here.
The separate receipt boundary is outside this experiment.

The 4,095 cap counts accepted components. Bounding the terms above still
needs a reduction from the actual transcript to the ideal oracle,
including shared queries and discarded work, and a bound for failures
outside that reduction. These lemmas do not turn the FF09 subtotal into a
security level for the whole system.

### Layouts and work accounting

[lookup_inputs.py](lookup_inputs.py) recomputes the 16 lookup degrees from
the [layout counts](layouts.json). It reads 14 layouts from the checkout.
For the two remaining families it checks the native trace sizes, recorded
SHA counts and the unified export identity. The imported 2²³-row layout
and the 2²⁴-row native export have the same per-row counts.

The native setup CI job also checks the two fresh layouts when it runs.
It finds the SHA layout in the exporter's Cargo build messages, checks
the uncached unified export and compares the resulting counts with the
Lean table. For a standalone check, supply the SHA circuit's
[build output](../../circuit_defs/sha256_group4/build.rs) and the uncached
[native setup export](../lean/artifacts/setup/README.md#syscoin-unified-profiles).

```sh
cd ../syscoin
python3 -IB sha4_layout.py /path/to/out/layout.json
python3 -IB lookup_inputs.py --sha-layout /path/to/out/layout.json \
  --unified-setup /path/to/unified-native.json | diff -u proofs/LookupInputs.lean -
```

For the ideal trial bound, choose a lookup family, memory test or idle
step using only earlier replies. The exceptional set must already meet
its uncredited bound. A fresh draw supplies independent uniform work
and challenge coordinates. The [path budget](proofs/FreshTrials.lean)
charges each live branch through its first hit, including discarded
candidates. On nonempty support with one test per fresh trial,
the probability of any hit in `q` trials is at most
`q × 25433366102802432 / 2^209`. This bound covers the two specified
event classes. It charges every fresh try up to the first hit,
including a try that failed its work check.

[QueryOracle](proofs/QueryOracle.lean) samples a whole finite table
of independent uniform reply vectors. Fix the strategy's random coins.
It can repeat a query, abandon a candidate, or choose its next input
from all previous replies. Each input fixes a single test in advance.
Swapping the reply at an input cannot change whether it is ever
queried. Double counting gives the same bound for up to `q` calls,
including final verification. Repeats consume calls but reuse replies.
If every table leads to at most `r` distinct inputs within those calls,
`r` can replace `q` in the multiplier. The weighted bound averages
the total price of distinct inputs across the uniform tables.

The 4,095 accepted-component cap supplies no such query bound. Neither
model discounts an event conditioned on already passing its work
check. Applying these results to the real Fiat–Shamir transcript still
requires binding the tests to their inputs, analyzing chained digest
expansion and shared prefixes, and connecting acceptance to the events.
Both models use classical queries.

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
