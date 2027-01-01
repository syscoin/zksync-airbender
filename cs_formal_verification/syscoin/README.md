# Native verification for zkSYS

**The scheduled FF09 algebraic subtotal at the cap is 140.403488 modeled bits.**
See [how to report v33 security](../../docs/native_ext6.md#how-to-report-v33-security)
for the distinction between committed batch inputs, proof choices and system targets.
Charging lookups at full cost gives 138.144399 with the same WHIR and
memory assumptions.
The [term-by-term ledger](LOOKUP_BUDGET.md) gives all six WHIR layouts, all
16 circuit families, the shared memory term and the limits of this calculation.

This directory supplements the [Airbender formalization](../README.md). It
covers selected mathematical models of the native, counted proof path.
The [upstream scope](../docs/VERIFICATION_STATUS.md) still applies. No result
here derives a full execution or security guarantee from acceptance of a
production proof.

## What a prover can choose by searching nonces

The prover can inspect multiple passing candidates and choose which one to
submit. The memory work word and field challenges come from the same hash
stream. The verifier checks the submitted result. It cannot infer discarded
attempts from that nonce. Three counts have different roles.

| Count | Meaning |
| --- | --- |
| [19 work bits](../../verifier_common/src/lib.rs#L109-L128) | The shared memory and delegation check accepts a fraction 2⁻¹⁹ of uniform work words. |
| [201 initial WHIR queries](../../verifier/src/generated/unified_reduced_machine/native140/whir.rs#L165-L171) | The unified verifier draws this set of opening indices after its own initial work check. These indices do not repeat the memory test. |
| [4,095 components](proofs/Budget.lean) | The receipt limits the scheduled component count. A prover can try many candidates for one component. |

### Selecting any memory candidate

[`Selection.shared`](proofs/NativeSearchSelection.lean) counts **any**
passing memory trial where different read and write multisets yield equal
products. The strategy can use all earlier replies to choose the next key
and the trace to test at its first visit. It can continue after passing
work, revisit keys and choose a result after seeing the entire log.
For `q` total modeled requests the bound is

`Pr[any such match] ≤ (q × 802326734462457 + overlapUnits(q)) / 2^209`.

The [per-trial term](proofs/SharedCharge.lean) includes both work and a
false product match. With a fixed budget of 524,288 requests the product
of the trial count and that term exactly equals the conservative memory
charge without work credit. The overlap charge rounds up to one additional
unit. [`example_bound`](proofs/NativeSearchSelection.lean) proves the sum
is at most 2⁻¹⁴⁰ **for this event alone**. A search averaging that many
trials has no such deterministic limit. Charging one trial for the eventual
winner would omit the rest of the search.

[`selected_bound`](proofs/NativeSearchSelection.lean) gives the selection
function the entire history. It can pick a reread or any earlier candidate.
For up to 2⁶⁴ total modeled requests the probability of selecting a false
memory match is at most `q / 2^159`, including overlap. At 2¹⁹ requests
this gives 2⁻¹⁴⁰. At 2⁶⁴ requests it gives 2⁻⁹⁵. These are upper bounds.
The 64-bit nonce space does not impose a global budget across different
seeds. The preceding trial formula applies to larger budgets too.

The theorem uses a uniform word-list table with an injective seed and nonce
mapping and a fixed lookup or memory role for each key. It requires that
the trace being tested is fixed before its first answer. If a later step
can attach a different trace to the same key, a binding argument or a
bound on [all selectable alternatives](#success-versus-queries) is required.

### From the search to a receipt

* [`Blocks.work_140`](proofs/NativeSearchWork.lean) gives a conditional
  bound of `q / 2^140` on the wrong receipt event for the original adaptive
  strategy. It charges every request at the largest lookup or memory rate.
  The local event bound explicitly scales with `q`. Residual and transfer
  costs plus overlap must fit the same scaled allowance. No assumption
  about the prover stopping at the first success enters this theorem.
* [`Blocks.metered_140`](proofs/NativeSearchAudit.lean) instead targets a
  fixed 2⁻¹⁴⁰ for the whole experiment. A [proof-only meter](proofs/NativeSearchMeter.lean)
  spends one matching scheduled slot or one retry before disclosing a fresh
  answer. Exact repeats reuse the answer. On funded runs it reproduces the
  original log. Any wrong acceptance on an unfunded run needs its own bound.
  Even with only one unit of overlap and zero other residual costs, the
  maximum scheduled allowance leaves room for 179,497 extra memory trials
  **or** 5,662 extra worst-case lookup trials. These limits describe the
  accounting. They predict neither a forgery nor an actual launch size.

[CPU and CUDA schedules](proofs/NativeNonceSchedule.lean) enumerate logged
predicate evaluations. The CPU model covers serial and parallel chunked
search. The GPU model includes in-flight counter chunks and grid-stride
prefixes. [Request encoding](proofs/NativeNonceRequests.lean) preserves
every occurrence. [Projecting the log](proofs/NativeSearchProjection.lean)
can hide challenges on work failure while retaining every attempted key.
The pinned [execution prover](../../execution_prover/src/prover/baby_bear/proof_artifacts.rs#L113-L128)
derives the memory challenge on the host. The GPU search checks here cover
lookup work. Source checks establish the selected code sites and constants.
A complete runtime log, the compiled feature selection, concurrency semantics,
unrestricted hash access and the release-level reduction are still external.

Run this optional archive check from the repository root.

```sh
python3 -IB cs_formal_verification/syscoin/archive_work.py fixtures/native/erc20_320.le32
```

It checks the two terminal lookup nonces (15 and 0), the memory nonce
(327954) and all 42 external challenge words. This historical fixture
cannot establish earlier recursive search histories or qualify a release.

### Counting discarded CPU work

Run the [isolated CPU test](../../transcript/tests/pow_audit.rs) from
the repository root under both worker policies.

```sh
cargo test --locked -p transcript --features pow_audit --lib --test pow_audit
cargo test --locked -p transcript --features pow_audit,deterministic_pow --test pow_audit
```

The opt-in `transcript::pow::audit` module counts full-round BLAKE2s
calls. Read `last_search()` on the calling thread after each successful
search to get its winner and each worker's issued prefix length. Compare
`snapshot(bits)` before and after the run in an isolated process with
all workers idle at both readings. These process-wide counters include
failed candidates, losing workers, finalization and rejected checks.
Different protocols can share a work width. Instrumentation can change
worker timing.

Use `audit::capture(max_events, || ...)` to retain the input seeds, work
widths, worker prefixes, passing nonces and verification inputs in memory.
Start with no work in flight and join every caller inside the closure.
Each completed search and each verification takes one event. The same
limit separately bounds the number of search starts. Verification
is logged before the seed advances or the check can reject. Search reports
follow finalization, so event order can differ from candidate issue order.
Capture rejects nesting, truncated logs and mismatches with the counters.

For the full CPU trace, use `audit::capture_probes(max_events, max_probes, || ...)`
under the same isolation conditions. The [recorder](../../transcript/src/pow/audit/packets.rs)
records each candidate issue before hashing, its completion before winner
selection, and all eight verification words before the work assertion.
The checker matches each worker's ordered prefix and pass status, requires
all completions before finalization and compares the winning word with
the finalizer before the report. Repeated launches receive separate indices.
Each finalizer and report position can belong to only one start.
A missing observation or exhausted limit invalidates the capture. Storage
grows with the number of probes. Keep private inputs and traces local.

After the capture closes, the opt-in checker recomputes each recorded
probe word and flag using the seed and width at that launch index. It
also checks all eight digest words against the verification event at
the recorded index, even for a rejected check. This costs one extra
ten-round hash per probe and per verification. Replay does not call a
search, feed the work counters or release a new challenge. The smaller
`capture` API does not collect or rehash the individual probes.

The [example](../../transcript/examples/ff09_probes.rs) exports only the
candidate packets for a fresh public fixture search in issue order. Each
packet contains five little-endian u32 words giving the worker index, low
and high nonce halves, first digest word and a 0 or 1 pass flag. The
[Python checker](check_probes.py) reconstructs the seed from the archive
and recomputes every exported digest word with hashlib. The projection
omits completion times, selection and finalization. Worker timing may
change both the number of candidates and the winner.

```sh
cargo run --locked -p transcript --features pow_audit --example ff09_probes -- memory 1 > /tmp/ff09-probes.bin
python3 -IB cs_formal_verification/syscoin/check_probes.py memory 1 /tmp/ff09-probes.bin
```

For seed words 0 through 7, one worker and 19 work bits, the first passing
nonce is 587,200. The test issues 587,201 candidates, including 587,200
discarded attempts. Finalization and the host memory draw each recheck
the winner, bringing the count to 587,203. One verifier replay gives
**587,204 requests**. All three rechecks reuse the same key and fixed test.

The deterministic test also queues two logical workers on one pool thread.
Worker 1 publishes 618,975 first. Worker 0 then replaces it with 587,200.
The two prefixes of lengths 325,057 and 291,296 cover **616,353 candidates**
and both passes, followed by one finalization. The test exercises several
work widths on the same seed. Its combined log cannot serve as a history
with one fixed test per key.

The [worker model](proofs/NativeWorkSchedule.lean) reconstructs the issued
nonces from the prefix lengths. A [work-word probe](proofs/NativeWorkView.lean)
and a later full read at the same key count as separate visits.
[Only the first visit](proofs/NativeQueryCost.lean) incurs the trial charge.
[`Blocks.accounted_140`](proofs/NativeWorkCoverage.lean) matches complete,
stopped histories to worker prefixes and rechecks on every table. It uses
common limits for requests and total trial charges. `Blocks.average_140`
keeps the request limit and bounds the [sum of trial charges](proofs/NativeWorkAverage.lean)
over all uniform vector tables, including rejections. The test measures
one execution of each case. It supplies neither bound.

### Average work over finite tables

[The first-visit identity](proofs/NativeWorkBalance.lean) prices every
distinct key, whether the proof uses the result or discards it. Over all
uniform tables the sum of these bills equals the sum over distinct passing
keys with each price multiplied by `2^work`. The decision to visit a
key for the first time precedes its own answer. No independence of later
queries, conditioning on acceptance or empirical runtime average is needed.
[Passing](proofs/NativeWorkProbe.lean) agrees with the existing projected
work check at active keys.

[Fixed prices](proofs/NativeWorkFixed.lean) discharge the original
`Blocks.average_140` budget for jobs that stop issuing fresh keys after
their first pass. They use the full uncredited price per job. A single
19-bit memory job has mean cost at most `SharedCharge.raw`. For a
[finite enumeration](proofs/NativeWorkMean.lean) with at least 2^19
available keys and that much fuel, the mean is also at least half that
price. Replacing even one credited memory slot at the maximum scheduled
subtotal with this search exceeds the target. This is a statement about
the flat bill. It supplies no lower bound on error probability.

[Trace pricing](proofs/NativeWorkRows.lean) retains the factor of four,
the work width and the original field estimate. It uses the larger of the
read and write multiset sizes for a key whose fixed test matches the modeled
memory event. [The inventory](proofs/NativeWorkPlan.lean) must cover every
distinct active pass, including abandoned passes, in a separate place on
each table. A [local stopping rule](proofs/NativeWorkStopRule.lean) or a
[worker scan](proofs/NativeWorkScan.lean) can supply uniqueness. Parallel
workers can return separate passing keys for a single final job.

[`Blocks.example_140`](proofs/NativeWorkReceipt.lean) illustrates the
[320-transfer dimensions](../../docs/native_ext6.md) with 54 lookup places,
one application place at the global cap and four recursive places of at
most 4,697,620,513 rows per side each. The largest combined work and local
allowance is 456002930636990447616 units of 2⁻²⁰⁹. The remaining
134292879721715204096 units must cover overlap, outside events and
transport together. This calculation replaces the scheduled subtotal for
this inventory. There is no lookup work credit in the combined charge.

The archived receipt counts do not establish this inventory on all
histories. Its use requires a fixed test for each key, complete coverage
of work passes including parallel workers and restarts, and the row bounds
for the actual tested traces. The general receipt theorem still requires
the local event estimate, residual and transport bounds, profile and
injective request map. The concrete hash reduction remains external.

### CPU histories with concurrent successes

[Worker reports](proofs/NativeWorkParallel.lean) recover every passing
occurrence for the modeled serial and parallel scans. Workers stop at
their own first pass even if publication fails. The [ledger](proofs/NativeWorkLedger.lean)
requires the complete stopped log to match the jobs up to permutation,
including failed probes, discarded searches and repeated checks.
Rechecks reuse a previously issued key and the same test. A standalone
verification, including an unmatched finalization at `u64::MAX`, can use a
separately charged [singleton launch](proofs/NativeWorkCPU.lean).

[Trace positions](proofs/NativeWorkGeometry.lean) bound either side of the
memory product by `n * 2^27 + 33` for a job with `n` components. The 33
boundary positions cover 32 registers and the program counter. Each side
needs a witness mapping distinct positions to its actual row occurrences.
For a [recursive layer](proofs/NativeWorkLayers.lean) of an accepted chain,
matching the decoded inventory and checking the ordered window indices
gives the sharper `n * 2^26 + 2^30 + 33` bound using the chain component
count. The CPU budget uses the first bound and sums each job's own size.

[`Blocks.cpu_140`](proofs/NativeWorkBound.lean) charges [stream overlap](proofs/NativeWorkOverlap.lean)
using the [peak and mean counts of distinct keys](proofs/NativeWorkTraffic.lean).
It needs termination on every ideal table. Repeated visits require no
numerical request ceiling in the charge. The example `cpu_example` assumes
at most 54 serial lookup launches and 54 component occurrences in total
across at most five memory launches, including any restarts or abandoned
work. It reserves up to 192 passes per memory launch, the limit for the
standard worker constructors. The peak is bounded by `59 * 2^64` distinct
keys and the mean by 531,628,032 over all tables.

With zero lookup work credit and a separate local allowance of
`54 * localPrice`, overlap costs 102,780,285,380,198,401 units of 2⁻²⁰⁹.
This leaves **30,084,127,145,704,030,207 units (5.09645%)** for residual
events and implementation correspondence. Applying this result to a
production execution still requires the launch and trace witnesses on
all histories, including rejected ones, and proofs of the separate local,
residual and correspondence estimates. The CPU capture covers full-round
calls only and supplies no evidence about GPU execution.

### Checking the attempted inventory

For a fresh Standard CPU proof the [CLI](../../tools/cli/src/work_audit.rs)
can reserve one attempt before setting up the prover. Assign an existing
private directory on durable storage to the entire statement before any
work starts. For a settlement attempt, set `BATCH_ID` to the pending
batch number, exactly one greater than the stored batch number. Use the
approved guest binary and text and the input for that batch. The CLI's
default batch number of zero permits an inventory run but fails the
settlement preflight. For the 54-component, five-program example, run

```sh
cargo build --locked -p cli --features pow_audit
target/debug/cli prove --backend cpu --bin app.bin --text app.text \
    --input-file input.hex --batch-id "$BATCH_ID" --ff09-audit-dir "$SCOPE"
```

The first caller creates `$SCOPE/ff09-attempt` atomically and syncs the
parent directory before entering the prover. All callers must use the same
directory across hosts, batch IDs, witness choices and restarts. Storage
must support exclusive directory creation, directory sync and atomic
rename. Prevent deletion, replacement, rollback and other proving paths.
These are external requirements. Ordinary CLI runs, resumed proofs and
GPU runs can bypass the reservation.

Only use the pair `complete/proof.json` and `complete/work.json` under
that marker after a successful exit. Once reserved, a failed or interrupted
attempt spends the scope. A marker alone supplies no numerical inventory.
Never publish from `pending` or retry in a fresh directory for the same
scope. Truncation at the storage limit of 65,536 events blocks publication.
The proof format and cryptographic parameters stay unchanged.

The work report records each launch in start order with zero-based program,
slot and winning worker indices. Worker prefixes include failed work and
every passing worker has a flag. Keep this report private. It omits seeds
and raw nonces, but a prefix can reveal a matching nonce position. At each
of 33 widths, subtract one winner and one finalization per search from
passing candidates and verifier calls respectively to recover discarded
successes and rechecks. The verifier does not authenticate this local report.

[`Reservation.no_other_entry`](proofs/NativeWorkReservation.lean) proves
that every other contender was refused before CPU entry when a checked
output exists in a complete history with a shared permanent marker.
[`Counters.checked_counts`](proofs/NativeWorkCounters.lean) proves the
counter identities for faithful linked reports and nonwrapping counters.
Neither result reconstructs the archived GPU launch history.

#### Checking the CPU history

With `pow_audit`, the single-use CLI path includes `history_le` in the
private work report. It retains both 128-byte program arrays, all
256 bytes of artifact image slots, the untagged 16-byte state, the
verifier's tagged 16-byte meter and one frame per launch. Each array
contains bytes in little-endian order. The App frame has the 8-byte
batch ID and 32 computed program bytes. Recursive frames have 16 more
bytes for the inherited registers, read before the chain is updated.
The recorder keeps every Unified launch even when program bytes repeat.

From this directory, check the published report with

```sh
python3 -IB check.py ../lean --kernel --work-history "$SCOPE/ff09-attempt/complete/work.json"
```

[HistoryFrames](proofs/NativeWorkHistoryFrames.lean) checks the registered
program sequence, each inherited count against the preceding components,
and the terminal meter against all components. The compact image alone
cannot give the number of repeated launches. The two Unified machine
entries have distinct identities. Use [the program hashes](trusted_programs.py)
to resolve their roles independently of registry storage order.

The checker reads the history projection and memory component counts.
Its result is limited to these fields. The mapping to a reservation,
dispatches, caller log, terminal proof and deployment remains necessary.
The Rust history tests use registered end parameters and the actual
recursion chain and NC1 encoders with test component counts. Their
`ff09-history-shape-v1` output is accepted only in the separate
`example` mode of [inspect_history.lean](inspect_history.lean).

#### Library callers

For one fresh Standard CPU chain, enable `prover_pipeline/pow_audit`
and use [`ProgramProver::prove_words_checked`](../../prover_pipeline/src/lib.rs).
It opens a process-wide capture before the application starts, runs
through the last Unified round and verifies the artifact in the same
capture. Start in an isolated process with all previous callers joined.
Publish only the returned artifact. For the example above use

```rust
let quota = prover::transcript::pow::audit::Quota {
    lookups: 54,
    components: 54,
    programs: 5,
};
let (artifact, attempts) = session.prove_words_checked(batch_id, input_words, max_events, quota)?;
```

`max_events` separately limits events, starts, job entries and chain
markers. Exhaustion fails the capture. The quota is an upper bound.
The checker requires the actual totals to agree with the verified NC1
counters even when the quota has spare capacity.

The [stage markers](../../transcript/src/pow_chain.rs) distinguish the
application, the unrolled verifier, the bridge and each numbered Unified
round. The [CPU worker](../../cpu_execution_prover/src/jobs/baby_bear/proof.rs)
counts entry before preparing the witness. Each lookup must consume a
distinct (family, sequence index) in the current program and match its
proof nonce. A WHIR search needs a previous lookup for the same slot.
Workers may interleave. A second memory search, an abandoned job, a
missing result or a repeated slot invalidates the chain. Each recursive
guest's registers 26–29 must carry exactly the preceding totals.

Use `prove_words_with_inventory` to keep the counters and worker reports.
Both checked prover methods apply the [per-slot schedule](../../prover_pipeline/src/work_schedule.rs)
after checking the chain. Each slot must start with the correct lookup
width, followed by its own ordered WHIR widths. Different slots can
interleave. The standalone lookup runs at width zero. Zero-width folding
and out-of-domain checks are skipped. [`whir_terms.py`](whir_terms.py)
checks the six Rust schedules and the [Lean schedules](proofs/NativeWorkWidths.lean)
against all 16 generated verifier families. Under faithful capture,
`Widths.program` proves the ordered per-slot correspondence. For a
successful reserved run under the example quota, `Widths.ff09_scope`
bounds the entire history by **1,890 WHIR searches** (54 slots at up
to 35 searches each). This counts launches. Each search can test many
candidate nonces. The schedule checks do not establish the probability
of a GKR or WHIR error.

The lower-level [`capture_checked`](../../transcript/src/pow.rs) checks
aggregate quotas for a caller-supplied closure. Keep retries inside
that closure and join all callers. No capture covers earlier processes,
external retries or the prefix of a resumed artifact. A retry of
`prove_words_checked` starts a new accounting interval.

The [execution prover](../../execution_prover/src/prover/baby_bear/proof_artifacts.rs)
supplies the number of committed sequences when the memory search starts.
Each machine or delegation sequence contributes once regardless of its
cosets. Standalone initialization contributes its own sequences. The
[multi-chunk prover](../../prover/src/gkr/prover/mod.rs) tags lookups
and WHIR separately, even at equal work widths. WHIR starts appear in
the returned inventory and still need their own local event estimate.

The check pairs each start with its final verification and worker report.
It rejects incomplete starts, untagged searches, incompatible uses of one
seed and verifications without an issued candidate. For other rechecks
it requires an earlier completed report at the same seed and width.
[`issued_iff`](proofs/NativeWorkIndex.lean) proves the inverse worker and
chunk calculation against the forward nonce enumeration.

The [archive test](../../transcript/tests/pow_audit.rs) reconstructs the
three terminal seeds from `erc20_320.le32`. A fresh single-worker replay
has 327,955 memory candidates and 16 and 1 lookup candidates. The three
finalizations and one memory recheck give **327,976 calls** in this
projection. All 42 memory challenge words match. This replay measures
only the selected terminal draws. It cannot recover the historical
worker schedule or the earlier programs.

The [full terminal replay](../../prover_pipeline/tests/pow_chain.rs)
runs the native verifier on the same archive. It records 68 verification
calls, including 65 WHIR checks, and reconstructs the memory and two
lookup seeds independently. A new single-worker search for each of the
68 inputs takes **8,389,037 candidates** in total and reproduces all
winners. Each search has a separate bounded capture. The test also
recomputes every first digest word using the ten-word transcript input
and compares each full finalization digest outside the capture.
Verification alone fails the inventory check. The positive test
uses a synthetic four-program prefix totaling 52 components, then pairs
the archived terminal inputs with a second native verification. Only
the terminal inputs and the inherited totals come from the archive.
The terminal schedule passes with 33 Unified and 32 BLAKE2s WHIR checks.
The synthetic prefix deliberately fails the stricter schedule check.

```sh
RUST_MIN_STACK=268435456 cargo test --locked -p prover_pipeline --features pow_audit --test pow_chain
cargo test --locked -p cli --features pow_audit --bin cli work_audit
```

[`accepted_run`](proofs/NativeWorkSlots.lean) checks sequence keys across
the committed caps, cached and replayed jobs, completed slots and
decoded layer bins. It proves each prefix total and the final count,
preserving repeated layers. [`Matches.projection`](proofs/NativeWorkMatches.lean)
derives the lookup and memory launch permutation by consuming the
recorded winners. [`Matches.fixture`](proofs/NativeWorkMatches.lean)
then proves that the 54-component, five-program case leaves no capacity
for even one additional launch in this projection.

These results require complete capture boundaries, the actual decoded
slots and faithful reporting of the winner for each job. Matching the
nonce on a slot does not independently rederive its input seed or prove
the row multisets for that trace.

[`output_spec`](proofs/NativeWorkAdmission.lean) proves that checking the
grouped totals agrees with reserving each launch in order. The
[comparison caller](proofs/NativeWorkGate.lean) checks new reservations
before each oracle reply. Its inventory fits on every ideal table.
For a complete and correctly projected run that passes the output check,
`checked_replay` proves this caller produces the same visible history.
The Rust check runs on return. It neither interrupts the original search
nor accounts for work outside that capture. Ordinary builds do not
enforce these limits.

### Concrete hash and receipt decision

[`recorded_blake`](proofs/NativeWorkConcrete.lean) reconstructs the
visible fixed-BLAKE2s play from the ordered native lookup and memory
reads, including probes. [`gated_140`](proofs/NativeWorkGate.lean) bounds
wrong returned outcomes over a finite ensemble of external inputs and
schedules. Rejected runs stay in the denominator. The comparison needs
a bound on the excess probability of this decision with fixed BLAKE2s
over the shared uniform oracle. That Fiat–Shamir assumption remains
unquantified. It is separate from deterministic replay.

For the 192-worker example, the residual, adapter error, rounded hash
advantage and implementation mismatch must **together** fit the remaining
30,084,127,145,704,030,207 units. Applying the theorem still requires
faithful seed and trace projection, local job coverage on every stopped
history, a GKR and WHIR estimate, and verifier and execution correspondence.
Source checks and a successful capture alone do not prove those premises.

### From a trace to the receipt bound

The following results use the same quota, query schedule and cost units.
They distinguish the evidence for an actual return from the assumptions
needed on **every** stopped ideal table.

* [Memory factors](proofs/NativeWorkEmission.lean) index an occurrence
  by component, cycle and lane, window word, register or PC. The map
  preserves duplicate values. The two decoded multisets must still match
  the trace of each tested candidate, including abandoned searches.
* [Worker execution](proofs/NativeWorkExecutionBridge.lean) derives the
  call permutation, launch charges and stopping condition from local
  cursor transitions. Applying it to the comparison caller requires a
  simulation on every table. A returned capture proves no such simulation.
* [BLAKE2s records](proofs/NativeWorkHashRead.lean) recover authentic
  reads from linked digest blocks, ordered requests and the native lane
  encoding. [Decision transfer](proofs/NativeWorkDecisionTransfer.lean)
  separately bounds the fixed-hash excess by a public-return shortfall
  and the loss of matches when execution must be preserved. Both rates
  need justification over the full ensemble, including rejections.
* [GKR](proofs/NativeWorkGkrLocal.lean) counts the Unified main rounds
  under the stated freshness law. [WHIR](proofs/NativeWorkWhirLocal.lean)
  counts the first checked shift under its sampling and work laws.
  Uncovered rounds and other components remain chargeable. A matching
  verifier schedule does not establish those laws.
* [Returned claims](proofs/NativeWorkReturnBridge.lean) connect the
  guarded reader to the 16 output words and separately track four
  counters. The deployment, payload binding, application execution
  and exception charges remain explicit.
* [Composition](proofs/NativeWorkComposition.lean) combines occurrence
  counts, stopped histories and publication evidence. It requires
  coverage by the charged events and a single shared remainder for the
  other errors. The numerical production assumptions remain open.

[Local composition](proofs/NativeWorkLocalComposition.lean) partitions
the pending tables into the Unified main GKR case, the first checked
WHIR shift on the remainder, and all other cases. For a Unified slot the
first shift uses floor entry 5, counted from zero. Removing that occurrence
leaves the other floor entries available to the residual exactly once.

[The integrated receipt theorem](proofs/NativeWorkIntegrated.lean)
`Integrated.receipt_140` uses the 54-component, 192-worker example.
It derives the history field from the cursor simulation and the return
comparison from ordered hash records, a guarded readback, output binding,
execution correspondence and the publication check. Only returned
exceptions contribute to the implementation charge.

The theorem takes two hash comparison bounds in units of 2⁻²⁵⁶. Their
sum is rounded **once**. With the extra, boundary, transport and returned
exception costs in units of 2⁻²⁰⁹, the exact remaining condition is

```text
(extra + boundary + transport + exceptions) * 2^47 + public + execution
    ≤ 30084127145704030207 * 2^47
```

This proves a conditional implication. It supplies neither the numerical
hash comparison nor a production witness for the simulation, event laws,
residual coverage, deployment and return evidence.

[LocalPrices](proofs/NativeWorkLocalPrices.lean) charges polynomial
conditions fixed before the first read of a cell. A GKR coordinate
reset can use the same charge when that read belongs to its marked
stage. The WHIR calculation retains repeated query positions and
requires nonzero correction polynomials. Late terms, changes across
stages and uncovered events still need separate bounds. The finite
population estimates and the guest execution implication remain
obligations for a production application.

[GkrChallenges](proofs/NativeWorkGkrChallenges.lean) relates the four
Unified main layers to recorded command inputs across 96 rounds.
[WhirPaths](proofs/NativeWorkWhirPaths.lean) tracks opening positions,
retained siblings and cap words in the first shift.
[GkrPorts](proofs/NativeWorkGkrPorts.lean) constructs each frame from
earlier steps and the current message. The physical port supplies the
six challenge limbs. A matched journal window suffices for the local
main case with the selected terms, incorrect request and matching
regular opening. This does not establish freshness on other tables.
[WhirPositions](proofs/NativeWorkWhirPositions.lean) connects suffix
verification 4 to its first raw block and each of the 201 original
query positions. It identifies the two backing words, sorted opening,
three paths and cap words. The pre-query frame only needs the decoded
prefix. The evidence still has to identify the keys available before
the first reserved query. Reference oracles and proximity lists remain
separate obligations.

[GkrPrefix](proofs/NativeWorkGkrPrefix.lean) recovers the older calls
from the matched journal before a selected round. It counts classified
occurrences at the journal's own offset. Repeated keys occupy separate
positions. [WhirPrefix](proofs/NativeWorkWhirPrefix.lean) derives key
availability from indexed occurrences in a chronological prefix ending
before any reserved request. The first reserved key excludes the entire
suffix. Both results still require faithful journal data. Neither prices
uncovered events or establishes a production error rate.

[CommitmentBook](proofs/NativeWorkCommitmentBook.lean) checks the
ordered memory commitment records. These results require evidence that
the records came from the same execution. Event coverage, numerical
comparison rates and production correspondence remain open.

[Registration](proofs/NativeWorkRegistration.lean) checks the owner
snapshots against the full vector of start references. It rejects
duplicate owner registrations, out-of-range keys, unknown references
and a vector of the wrong length. Repeated references are allowed.
An explicit empty entry still occupies a position. With the commitment
book, `Registration.delivery` relates that start to the delivery's
original packet occurrence, tape and cosets.

The optional CPU method `prove_words_with_registrations` reserves an
owner before submitting the commitment batch. It checks sequence keys
before flattening and stores the raw timestamps and caps at assembly.
At use it compares the borrowed contents with that snapshot. The start
log records the owner's index before the role callback runs. A stale
owner, a missing memory reference or exhausted snapshot storage rejects
the registration evidence. The complete-chain check also compares
batch, handle, mode, profile and all 33 endpoints with dispatch data.
Only a successful, isolated capture is eligible for this check.

[Producer](proofs/NativeWorkProducer.lean) decodes the terminal Standard
Unified snapshot with a single main sequence and one BLAKE delegation.
It checks the canonical 390 words, including raw 38-bit timestamps.
Given the checked book, owner references and matching delivered cosets,
`Producer.reservation` identifies a unique start observation for that
index with the reconstructed memory seed, work width and worker bound.

To exercise the decoder, give the audited `execution_prover` library
test `compare_at_borrow_and_before_start` a fresh absolute file path in
`FF09_TEST_COMMITMENT_FILE`. With the checked modules on `LEAN_PATH`,
run `lean --run inspect_owner.lean <path>` from this directory.
The sample uses constructed caps and the Rust Unified transform and
search. It contains no production witness.

[Deliveries](proofs/NativeWorkDeliveries.lean) checks the private F09D
rows from `prove_words_with_deliveries`. Use an isolated CPU process,
a fresh single-use reservation and a handler that writes each private
packet with `Layout::write_record`. The two word limits cover the
dispatch inputs and owner snapshots, respectively. Discard the entire
stream on any failure. Keep the original packet order.

The pending dispatch supplies the program index, batch and binary handle.
Before the backend submission the producer consumes that pending binding
once, using the original reservation identity. The CPU manager moves the
owner with the two channel endpoints. The worker checks the actual
Unified or BLAKE2WithCompression request, compiled dimensions, chunks,
flat cap and returned cosets. The accumulator compares the inserted
cosets. A successful receipt requires both channel sends, even when
insertion precedes the return of the result send. The close check also
requires the same registration capture and every dispatch completion.

Each 144-word record contains the F09D magic, owner, issue, insertion
and callback ordinals, batch low and high, sequence, family, active rows,
rows, width, RAM queries, teardown sets, LDE factor and cap size, then
128 cap words in natural coset order. The owner limit comes from the
reservation table. The occurrence count comes from the column exporter.
Only these two families enter the issue and insertion order. Lean
reorders whole deliveries by occurrence, checks all three inventories
and reads each original packet subsequence. `launch` relates both
terminal deliveries to the registered search under the commitment book
and snapshot checks. The compiled standard Unified setup uses 2²⁴ rows.
The checked-in 2²³ compression layout cannot establish this dimension.

The focused Rust test `distinct_repeated_cpu_deliveries` takes an
optional fresh absolute path in `FF09_TEST_DELIVERY_FILE`. Use the
result and the earlier snapshot as the two arguments to
`lean --run inspect_deliveries.lean`. This small test checks repeated
owners with identical data. The full-size delegation test uses a
standalone trace and the production result accumulator. Its constructed
snapshot dependencies are 0 and 1. After receiving the trace, then
snapshot 1, the accumulator must still withhold the request. Snapshot 0
releases one request through the normal builder and dispatcher. The CPU
manager sends its result back through the original channel. The same
accumulator handles that message, closes its pending count and retains
exactly one BLAKE2s slot. All 128 stored cap words must match the delivery.

The test supplies a common delegation setup, an empty machine holder
and synthetic snapshot notifications. The uncached handler also consumes
the final register and clock state from the public fixture. The test
calls the production result assembler and seals a reservation with the
resulting 251-word F09C record. It invokes no search. The deployment,
program simulation, construction of the snapshot dependencies and
inclusion of a machine trace remain outside this test. The code lives in
`execution_prover/src/prover/baby_bear/pipeline/results/delivery_test.rs`.
Run from the repository root with a fresh existing directory specified
by the exported variable `FF09_TEST_DELIVERY_DIR`.

```sh
RUST_MIN_STACK=1073741824 cargo test --locked -p cpu_execution_prover --features delivery-test --test delivery -- --ignored --test-threads=1
```

The two public test inputs cover padding alone and ten active BLAKE2s
rounds generated by the RV32 replayer from a constructed register state.
Each subdirectory contains a 576-byte delivery and 943,729,192 bytes of
packets. From the directory containing the inspector, use the checked
Lean modules to check both streams separately.

```sh
lean --run inspect_deliveries.lean --empty "$FF09_TEST_DELIVERY_DIR/empty"
lean --run inspect_deliveries.lean --active "$FF09_TEST_DELIVERY_DIR/active"
```

Run the supplemental exit check on each `owner.le32` in the same
directories. It checks the original cap groups, final register and PC
values with timestamps, and all 251 single-word changes. These fixtures
start with zero registers other than the active tape's three arguments.
[DelegationExit](proofs/NativeWorkDelegationExit.lean) recovers x10, x11
and x12 from the last delegation writes. The replayer updates the
timestamp of x0 even though its value remains zero. For a nonempty
segment the last cycle starts one tick before the last invocation.
The x0 access uses that cycle timestamp with bit 1 set. The snapshot
cannot pass the terminal Unified owner decoder for any program index
or handle.

```sh
lean --run inspect_delegation_exit.lean --empty "$FF09_TEST_DELIVERY_DIR/empty"
lean --run inspect_delegation_exit.lean --active "$FF09_TEST_DELIVERY_DIR/active"
```

The inspector checks packet coverage, the cap join and the semantic
memory row predicates. For the active test it also checks the round
controls and the nine transitions between consecutive invocations.
[Consecutive](proofs/NativeWorkConsecutive.lean) links the segment to
the issued request. For each transition the 43 ordinary memory reads
match the preceding writes, including both time limbs, and their
generated cache factors agree for every challenge vector. The virtual
port belongs to the caller. This check applies to consecutive operations
on the same buffers. It does not require all delegation runs to have
that pattern or prove the BLAKE2s round function.

The caller still needs evidence of computation of the commitment from the
same columns, faithful trace capture across all program attempts and
other families, coverage of abandoned work and deployed correspondence.
The diagnostics leave the security budget unchanged. GPU runs remain
outside this check.

[ResidualCosts](proofs/NativeWorkResidualCosts.lean) bounds a pair of
ideal events with a fixed source family and a checked set of positions.
A physical record can witness the corresponding comparison. The remaining
histories still need their own bounds and a complete classification.

### Registered 5757 application commitment

The [CPU test](../../cpu_execution_prover/tests/registered_app.rs) runs
the Unrolled FullUnsigned Standard guest through `commit_memory` and
`external_challenges`. The prover builds its own simulation snapshots,
issues memory work and consumes the results. The test opens an isolated
dispatch for one application. It stops before `prove` and makes no
reservation or security claim for a receipt.

Use a private server directory, a fresh output path and the registered
5757 single-block inputs. Keep those files immutable for the whole run.
Set `FF09_APP_GUEST` to the directory containing `app.bin` and `app.text`,
`FF09_APP_WORDS` to the 3,886-word LE32 tape and `FF09_APP_OUTPUT` to a
new directory name. The Python check pins the three input hashes.
The Rust test alone checks the input length. The reference run peaked
near 41 GiB and wrote 938 MiB. Keep the witness and search records private.
Discard the output on any failure, including a missing completion marker.

```sh
umask 077
python3 -IB cs_formal_verification/syscoin/check_app_work.py "$FF09_APP_GUEST" "$FF09_APP_WORDS"
RUST_MIN_STACK=1073741824 cargo test --locked -p cpu_execution_prover --features delivery-test --test registered_app -- --ignored --test-threads=1
cd cs_formal_verification/syscoin
python3 -IB check_app_work.py "$FF09_APP_GUEST" "$FF09_APP_WORDS" "$FF09_APP_OUTPUT"
lean --run inspect_deliveries.lean --app "$FF09_APP_OUTPUT"
lean -s524288 --run inspect_app_workers.lean "$FF09_APP_OUTPUT"
```

[AppCommitment](proofs/NativeWorkAppCommitment.lean) checks every word
of the 1,589-word owner format for this shape. It compares all register
and PC endpoints, including the two timestamp limbs, with the independent
[guest measurement](proofs/NativeWorkRegisterTrace.lean). It reconstructs
the 1,712-word transcript in Unrolled order. The six machine families
come first after the register header. The standalone cap and its eight
top words precede the four delegation families. The join for family 1991
reorders the eight natural cosets into tree order. The other ten caps
each have two cosets. The launch seed, winner, two work checks and all
42 external coefficients must agree. The inspector also scans all
1,048,576 rows of the recorded family 1991 memory columns, including
4,090 active rows. For the remaining ten commitments it reads the
returned caps only.

[AppWorkers](proofs/NativeWorkAppWorkers.lean) projects the two workers'
observation stream onto the scheduling model. It checks start, polls,
absolute issue and completion tickets, publications, prefix lengths,
winner, finalization and host draw. The saved work words are inputs to
that replay. [Independent replay](check_app_work.py) recomputes each
candidate with Python's BLAKE2s and compares both final digests and the
reduced challenge words. One run gave 1,952,929 observations, 976,453
candidates and one pass. The losing work can depend on scheduling.
These counts give no universal bound on discarded work.

[AppReplay](proofs/NativeWorkAppReplay.lean) rehashes every issued nonce
in Lean with ten-round BLAKE2s and checks its recorded pass flag. The
worker inspector runs this check. It changes a losing word while keeping
the work decision the same, confirms that the schedule still passes and
requires the value replay to reject the change. The proof connects a
successful replay to the fixed caller's entire history, including its
final verification and host draw. In the recorded search the 976,453
probe requests and two final reads account for 976,455 visits. Repeated
reads remain separate visits even when their keys coincide.

For a fixed scheduler the two-worker model also simulates every ideal
table, including tables that follow a different path or stop early.
The eleven-family layout gives an upper bound of 738,197,537 factor
positions per side, including the eight standalone windows and 33
boundary entries. The source check compares the family tags, rows,
RAM counts, window counts and packed memory widths of all eleven
generated layouts with the model and verifier constants. For 1991,
225 input columns pack into 57 polynomials. The theorem takes a
table of circuit rows of that shape as an input. The recording does
not supply the full table.

To use the result for real threads, fix the external scheduling choices
and show that equal visible event histories always produce the same
turn over all reachable scheduling points, including termination.
`causal_iff` proves the exact condition for representing a turn choice
by a function of this history. `hidden_choice` excludes a first turn
depending on a hidden result. A saved list of worker indices defines one
schedule for the model. It cannot establish this condition for Rust
or the correspondence of thread transitions to model events.

The kernel proofs relate successful checks to the modeled records.
Running the inspectors supplies evidence for this fixture. Correspondence
of the capture to every execution, computation of each cap from its
columns, the other circuit rows, recursion, GPU execution and deployment
remain separate obligations. This diagnostic does not discharge the
whole-prover simulation, residual coverage, concrete hash comparison
or numerical exception assumptions. Keep this evidence separate from
the historical 320-transfer archive.

#### Recomputing the family 1991 commitment

The [offline CPU test](../../cpu_execution_prover/src/jobs/baby_bear/recommit.rs)
reads the original packet headers and 235,929,600 raw field words. It
restores the columns and reads the bytes back in packet order. It calls
the same Standard commitment routine with fresh twiddles before reading
the recorded cap. All 128 output words must agree with the callback,
the delivery and the owner in their respective orders.

Use the completed capture above. Set `FF09_RECOMPUTED_CAP` to a new
private file path. From the repository root run

```sh
umask 077
RUST_MIN_STACK=1073741824 cargo test --locked -p cpu_execution_prover --features delivery-test --lib jobs::baby_bear::recommit::recorded_delegation -- --exact --ignored --test-threads=1
cd cs_formal_verification/syscoin
lean --run inspect_deliveries.lean --recommit "$FF09_APP_OUTPUT" "$FF09_RECOMPUTED_CAP"
```

The replay runs no new nonce search. It checks a changed cell in the
last active row and a separate change in the first padding row. Both
changes must produce a different cap on this fixture. Only the original
512-byte cap goes to the output file.

[AppRecommit](proofs/NativeWorkAppRecommit.lean) proves that every payload
offset has exactly one column and row and relates it to four LE32 bytes
under the tape scan. It proves that using the matching cap in the
Unrolled transcript preserves the checked work and all external challenge
words. The result applies to this family and assumes faithful capture.
The offline replay uses the prover's commitment implementation. The
following test extends the comparison to the other ten families.

#### Comparing all eleven memory commitments with the full witness

The [CPU diagnostic](../../cpu_execution_prover/src/jobs/baby_bear/full_replay.rs)
reruns the registered application through `commit_memory`. After each
memory-only job splits its cap, a test-only hook calls the proof job's
witness builder on the same inputs. It commits the resulting memory
columns with fresh twiddles, then compares every cap word in the two
orders. It also checks the standalone top bits and compares all 1,589
words of the fresh owner against the earlier capture. It stops before
the work search. It generates no new proof.

Keep `FF09_APP_GUEST`, `FF09_APP_WORDS`, the completed `FF09_APP_OUTPUT`
and the offline `FF09_RECOMPUTED_CAP` above. Choose a new private file
for `FF09_ALL_CAPS`. Run on a dedicated high-memory CPU host.

```sh
umask 077
RUST_MIN_STACK=1073741824 cargo test --locked -p cpu_execution_prover --lib --features delivery-test jobs::baby_bear::full_replay::all_commitments -- --exact --ignored --test-threads=1
cd cs_formal_verification/syscoin
lean --run inspect_app_witness.lean "$FF09_APP_OUTPUT" "$FF09_RECOMPUTED_CAP" "$FF09_ALL_CAPS"
```

[AppWitness](proofs/NativeWorkAppWitness.lean) proves that the recorded
owner determines at most one accepted file. It recovers all eleven
tagged slots, including the eight cosets of family 1991, and proves
equality of the entire 1,712-word message before hashing. With a passing
worker replay, the resulting seed links to the original modeled draw
and the fixed scheduler theorem. The inspector checks the recorded draw
and tests changed words, truncation, extension and crossed family slots.
Run the separate worker inspector above to check the search observations.

The same diagnostic compares all 4,233,101,312 raw memory words before
the second commitment, including inactive rows. The `delivery-test`
feature enables the [comparison hook](../../circuit_defs/trace_and_split/src/cell_replay.rs).
The executing thread retains one memory-only input until that job's full
witness is ready. The hook checks the shape, kind and sequence. It tests
a one-word change at the very last position of each job in scratch space
and compares the unchanged columns in order. The cap file contains no raw cells. For family 1991 it also compares every word
against the previously saved 256 packets and checks the trailing cap.

Run the hook tests separately from the repository root.

```sh
cargo test --locked -p trace_and_split --features cell-replay,pow_audit --lib
```

[AppCells](proofs/NativeWorkAppCells.lean) counts the coordinates of the
eleven jobs and proves that finding no difference in any indexed column
is equivalent to equality of the modeled arrays. Given those checks,
the retained packet comparison and the original tape scan, the family
1991 decoder recovers the same rows from both buffers. The proof derives
the masked products on each side for any challenge words. It counts
179,960 ordinary factor positions per side from 4,090 active rows and
44 lanes. Equal values at distinct positions contribute separately.

The table used by `registered` fills component 7 (family 1991) from the
full witness. The other ten components and the boundaries remain inputs.
The proof accounts for each active lane once, including the final virtual
register. Keeping every other component at its full capacity gives at
most 692,240,153 factor positions on either side for this fixture. This
uses the checked 1991 mask and replaces the full 1,048,576 × 44 allowance
by 4,090 × 44. It does not change any production budget. The worker
theorem still uses the fixed modeled scheduler described above.

The Rust run provides evidence about one execution of the comparison
loops. Their correspondence to Lean and the computation of each
commitment remain external. The guard is local to the executing job.
It cannot authenticate request issuance or the full dispatch history.
Only family 1991 has this separate offline replay and factor transfer.
These checks do not establish that the witness is correct for all
circuits, arbitrary inputs, recursion, GPU execution or deployment.

#### Counting active positions in the registered CPU run

The same opt-in test can save all eleven memory inputs in a fresh private
directory. Set `FF09_COLUMN_OUTPUT` before the run above. Keep the files
with the private witness on the proof host. The diagnostic writes the
completion marker only after checking every file against the live input.
For a completed run, use the supplemental Lean import path and run from
`cs_formal_verification/syscoin`.

```sh
lean --run inspect_app_columns.lean "$FF09_APP_OUTPUT" "$FF09_ALL_CAPS" "$FF09_COLUMN_OUTPUT"
```

The [writer](../../cpu_execution_prover/src/jobs/baby_bear/app_columns.rs)
records each physical column in blocks of 4,096 words. A constant block
stores a single raw Montgomery residue. A nonconstant block uses the
marker 0xffffffff and all 4,096 residues. The inspector checks the batch,
slot, shape, cap, standalone assignments, column order, canonical
representation and exact end of each file. It checks all ten execute
columns against lengths captured from the original unpadded inputs.
The standalone job has no execute column. The tests exchange an active
and inactive position without changing the number of active rows.

| Family | Active rows | Ordinary positions per active row |
| --- | ---: | ---: |
| 1 | 110,064 | 4 |
| 2 | 49,146 | 4 |
| 3 | 60,795 | 4 |
| 4 | 346 | 4 |
| 16 | 448,431 | 4 |
| 17 | 8,349 | 4 |
| 1991 | 4,090 | 44 |
| 1996 | 2,040 | 17 |
| 1997 | 2,057 | 15 |
| 1998 | 2,040 | 13 |

[AppMasks](proofs/NativeWorkAppMasks.lean) proves that each active row
is present exactly once and no physical coordinate of a checked job
uses a missing block. It derives the same position count for both
multiset projections, keeping repeated values. The 2,980,539 ordinary
positions, 134,217,728 standalone words, 32 registers and PC give
**137,198,300 positions per side**. The eight distinct top words give
disjoint address ranges. The measured lengths apply only to the
registered 5757 run. The production budget is unchanged.

The theorem starts with the parsed jobs. File parsing and the Rust
comparison loops are outside the kernel. The number of positions holds
for any ordinary leaf decoder, so it cannot establish correctness of
the emitted values or equality of the read and write multisets. The
worker replay uses the same fixed list of turns on every oracle table.
An actual adaptive scheduler needs separate correspondence evidence.
This is a pre-proof CPU run. Keep the historical 320-transfer archive
separate from this release evidence.

#### Decoding the ordinary memory factors

[AppFactors](proofs/NativeWorkAppFactors.lean) supplies the ordinary
leaf decoder to the table above. It reads 138 more permutation cache
equations from the six generated machine verifiers and three Keccak
verifiers. The 88 BLAKE2s equations use the existing extraction.
The second extraction builds read and write coefficients directly
from physical memory layouts. The kernel checks equality of the
resulting 226 records in access order. The test includes the two
address flag polarities, paired bytes, low-limb offsets, variable
offsets, clocks, PC and virtual ports. A trailing unpaired leaf uses
a single read followed by its write.

For every active row and arbitrary challenge words, `emitted` identifies
the generated expression and proves its value equals the factor of the
corresponding table entry. `coefficient` proves that each referenced
physical column is present in the checked job. `original_blake` connects
the new decoder to the separately verified packet decoder. `registered`
uses the instantiated table with the same worker replay assumptions.

After the column inspector above passes, run the independent multiset
comparison on the same private host. Supply a fresh extraction directory.

```sh
mkdir "$FF09_EXTRACTS"
python3 -IB native_spans.py "$FF09_EXTRACTS"
python3 -IB check_app_balance.py "$FF09_EXTRACTS/app_layout.txt" "$FF09_ALL_CAPS" "$FF09_COLUMN_OUTPUT"
```

The [comparison](check_app_balance.py) counts full seven-field tuples
with signs and multiplicity. It cancels a constant zero standalone
block only when both sides have the same address and zero data.
The registered run had zero unmatched positions. This is an executable
check on private inputs. It does not prove multiset equality in Lean.
Source extraction, parsing, the link from executed producer code to
these leaves, committed evaluations and the proof openings remain
distinct obligations.
An equality at a physical row does not establish a polynomial opening.

#### From the memory factors to row products

[NativeWorkAppProducts](proofs/NativeWorkAppProducts.lean) checks the
two product paths in each of the eleven Unrolled families. The pinned
extractor reuses the main-slot decoder and exports the raw operands,
their gathers and the active output positions in `app_products.txt`.
It checks all 60 simple dispatch bodies across 51 main layers, the
standalone window expressions, the assignment of the first two
16-element slices to read and write, and their roles in the reduction.
This is a source check with a trusted Python front end.

* `placement` checks the two ports through the 209 dimension steps.
  `wiring` follows both outputs back to exact ordered cache operands
  and mask sources. It checks the order of the eight standalone windows
  separately on each side. Missing inputs and unsupported operations on
  either path fail the check.
* `evaluate` proves that successful traversal agrees with scalar gate
  evaluation. `ordinary_product` uses the physical selector on every
  row including padding. `window_product` instead evaluates the two
  address limbs and the timestamp and value fields in the dense windows.
* `correspondence` relates all these row products, the 32 register terms
  and the PC term to `NativeSampler.Memory.accumulated` on the same
  137,198,300-position trace for each side. It requires a successful
  capture and safe challenge words. It preserves multiplicities and
  does not require division or nonzero factors.

These equalities hold on Boolean rows. Multiplying evaluations at a
general field point does not give the multilinear extension of the
rowwise product. The source checks establish where the verifier reads
its sixteen values per side. The proof does not yet establish the values
returned by an executed prover, their authentication or the full GKR
and opening arguments.

#### Forward reduction and the sixteen explicit evaluations

The CPU jobs use the Ext6 alias of `NaiveGKRBackend`. The source check
follows that selection to `forward_pairwise_specialized` and checks
the generated initial buffer sizes, the four-coordinate point, the
common weight updates and the product order. See
[NativeWorkAppReduction](proofs/NativeWorkAppReduction.lean).

* `heights`, `interval` and `reduce_total` prove the ordered halving
  identity. After the 16 to 20 steps in a family's schedule, entry
  `j` covers exactly the consecutive interval of length `2^depth`
  starting at `j * 2^depth`. The sixteen intervals cover the row domain.
* `boundary` and `order` locate the six limbs of each value. Reads
  start at word 0 and writes at word 96 of the explicit evaluations.
  `least_first` relates the successive high-half expansions to the
  low-bit-first coefficient list. `initial_claim` and `reported` give
  the separate dot and product interpretations of that same list.
* `consume_trace` requires full frames, ordered checks and source
  columns that match the row semantics. `transport` holds for every
  safe choice of challenges, including table-dependent draws, with
  absent draws unchanged. It does not establish the caller or prove
  that the observed scheduling policy applies on every table.

To check the production scalar kernel in isolation, first run the
worker, column and multiset checks described above. Keep all paths
absolute on the private host. Use a new output path for the 8,448-byte
diagnostic. Run from the repository root with the checked Lean modules
on `LEAN_PATH`.

```sh
export FF09_LAYOUT="$FF09_EXTRACTS/app_layout.txt"
export FF09_PRODUCTS="$FF09_COLUMN_OUTPUT/products.le32"
cargo test --locked -p prover --lib app_reduction::ordered_intervals
cargo test --locked -p prover --lib gkr::prover::dimension_reduction::app_reduction::app_memory -- --exact --ignored --nocapture --test-threads=1
cd cs_formal_verification/lean
lean --run ../syscoin/inspect_app_reduction.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS"
```

The [test](../../prover/src/gkr/prover/dimension_reduction/app_reduction.rs)
reconstructs row factors from the eleven jobs, the exported layout and
the recorded worker challenge. It runs the production adjacent-pair
routine and checks every output against its two inputs. It also checks
each final entry against a sequential product of its original interval.
The recorded run checked 245,366,432 adjacent products and 352 intervals.
Both computations use the field library. The test checks values, not
the number of physical writes to each address.

The [Lean inspector](inspect_app_reduction.lean) checks the two totals
using only those reconstructed slices, the challenges and the registered
terminal terms. It tests the full-frame checker on synthetic inputs
separately, including swaps that preserve the products.
The executable checks do not discharge `RowsMatch` or the
`matching_intervals` premise in the kernel. There is no recorded
5757 receipt here. The proof producer, serialized claims, intermediate
sumcheck identities and authenticated openings still need correspondence.

#### From compiler addresses to verifier positions

[NativeWorkAppCompiled](proofs/NativeWorkAppCompiled.lean) checks the
prover subgraphs against the generated verifier paths. The extractor
starts at the two `PermutationProduct` outputs in each pinned circuit.
It visits 334 gate occurrences over the 22 paths. It retains physical
compiler addresses and marks holes as unsupported. For example, the
theta/rho family copies the last read and write factors to physical
offsets 18 and 20 in layer one. They occupy consecutive positions 17
and 18 among emitted destinations.

`same_path` checks the ordered leaves with the mask wire before any
multiplication. `gate_values` gives equality for every assignment of
values to these leaves. `row` specializes to the captured table.
`full_slices` still requires that the executed columns agree with the
compiler model and that the two complete frame slices pass the checks.

The private reduction test above now deserializes the eleven pinned
circuit layouts and checks the global output addresses, memory cache
order and dependency bounds. On each active ordinary lane it compares
the production `evaluate_memory_query` result with the independent
layout expression. On the dense windows it compares `evaluate_init`
and `evaluate_teardown` against the physical address and data limbs.
It passes the production factors into a reconstructed row product.
All 352 final Ext6 entries matched the previous reconstruction byte for
byte on this capture. To run just the compiled address test without
private inputs, use `cargo test --locked -p prover --lib app_reduction::compiled_slots`.

The production query functions receive individual rows in this test.
This checks their values. It leaves full-column producer execution,
memory placement, scheduling and linkage to a proof open.

#### Full-height CPU memory columns and the initial weighted sum

The [batched test](../../prover/src/gkr/prover/dimension_reduction/app_reduction/batched.rs)
takes the backward dependencies of the two memory outputs, retaining
original gates, operand order, cache addresses, masks and physical
destinations. It checks that every required gate appears once and
that retained descriptors occur in the original order. Standalone
initializations and teardowns use the production virtual address
columns. The test checks both limbs against the row number at every
position. The compiler path check above independently follows ordered
operand occurrences, including repeats.

Run the projection controls without private data and then use the same
environment as the scalar test above. Use a fresh output file for the
full-height replay. The recorded run used about 8.7 GiB peak RSS.

```sh
cargo test --locked -p prover --lib app_reduction::batched::
export FF09_PRODUCTS="$FF09_COLUMN_OUTPUT/batched.le32"
cargo test --locked -p prover --lib gkr::prover::dimension_reduction::app_reduction::app_columns -- --exact --ignored --nocapture --test-threads=1
cmp "$FF09_COLUMN_OUTPUT/products.le32" "$FF09_PRODUCTS"
cd cs_formal_verification/lean
lean --run ../syscoin/inspect_app_reduction.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS"
```

The replay calls the production CPU `evaluate_layer` at the original
trace heights. On the registered capture, all 245,366,784 values of
the two output columns across eleven families, including padding,
matched the scalar reference. The reducer consumed copies of these
physical outputs. The 352 resulting values were byte-identical to
the previous run. Removing a producer, duplicating a destination and
swapping unequal operand addresses were rejected by structural checks.

[NativeWorkAppWeighted](proofs/NativeWorkAppWeighted.lean) connects
the checked 16-entry dots to `NativeSampler.Layer.weighted` and the
same `Local.correct` used in the GKR discrepancy proof.

* `basis_claim` proves that each of the 16 Boolean points selects the
  expected value in a slice. The inspector checks every selection. These
  test points are separate from the actual Fiat–Shamir draws.
* `weighted_step` interpolates the children separately and multiplies
  them on Boolean vertices in the sum. `component` applies the identity
  at the top of the reduction for every four-coordinate field point.
* `pair` proves the memory contribution in read-then-write Horner order
  for every batching scalar. This accounts for all explicit claims of
  the standalone family, which has width two. Wider families also have
  lookup claims. `first_round` supplies the reference cubic and its
  evaluation after any first challenge, including a zero equality factor.

The test omits unrelated gates and does not show that their execution
preserves the observed storage. It exercises one capture. The Lean
results still require matching rows and checked slices. They do not
authenticate a proof, identify an actual challenge or establish that
a transmitted polynomial agrees with the reference.

#### Standalone proof from the registered columns

[The isolated CPU test](../../cpu_execution_prover/src/jobs/baby_bear/standalone_replay.rs)
restores the 32 physical memory columns of family 255 at height 2²⁴.
It uses the registered eight window indices and all seven external
Ext6 challenges. It runs the standard CPU prover with the native140
configuration and flattens the complete component for an ordinary
word reader. This is an uncompressed component, independent of the
historical 320-transfer archive.

Use the same private host and inputs as the full-height test above.
Set `FF09_ALL_CAPS` to the 3,085-word commitment file and
`FF09_STANDALONE` to a fresh absolute directory. The proof, column
data and audit logs are private. Two workers were used for this run.

```sh
umask 077
export RUST_MIN_STACK=1073741824
export RAYON_NUM_THREADS=2
export CARGO_PROFILE_TEST_OPT_LEVEL=2
cargo test --locked -p cpu_execution_prover --features delivery-test --lib jobs::baby_bear::standalone_replay::prove_component -- --exact --ignored --nocapture --test-threads=1
cargo test --locked -p cpu_execution_prover --features delivery-test --lib jobs::baby_bear::standalone_replay::verify_component -- --exact --ignored --nocapture --test-threads=1
cd cs_formal_verification/lean
lean --run ../syscoin/inspect_app_standalone.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE"
```

The ordinary and observing readers both accepted the 141,692-word
component. They consumed the entire proof, agreed on both memory
products and matched all recorded transcript actions and draws.
The observing reader logs each sumcheck request and supplies no
inferred coefficients. At generation, Rust checks all 36 searches
against the verifier by occurrence, including seed, winner and width.
The recorded run had 13,497,349 candidate checks and 36 passes. A
previous run produced identical proof bytes with 13,562,885 checks.
Parallel workers can do different amounts of discarded work. The saved
proof alone cannot certify those counts.

[The Lean inspector](inspect_app_standalone.lean) checks the registered
owner, memory draw and ordered 192-word product frame. It reconstructs
the ten-round initialization, the lookup work transition including the
zero-bit nonce, the four raw challenge blocks, the subsequent commitments
and the full digest views. It matches all 342 weighted requests, all 708
transcript actions and 50 reader records through the first 9,294 words.
This includes unused draw words, the claim and weight at each request,
all cubic endpoint checks and the 20 terminal product equations.
Controls cover altered limbs, missing or duplicated requests, truncated
inputs and a permutation preserving the read product. The prefix also
passes in isolation with no WHIR suffix.

[NativeWorkAppDenseGkr](proofs/NativeWorkAppDenseGkr.lean) proves the
prefix boundary for successful replay. `reference_request` links the
two actual slices to the initial weighted reference under the row,
emission and slice hypotheses. `one_down` carries a wrong scalar to a
round loss, split cancellation, batch cancellation or the next wrong
request. It keeps all four ordered children even if their products
agree. `separation` proves that different children can be distinguished
by a split and different split results by a batch. Neither lemma gives
a probability bound for an adaptive caller.

The three standard layers' terminal gate equations, virtual setup and
the WHIR suffix (including 23 unweighted requests) are checked by Rust
in this run. The Lean prefix checker does not decide them. It checks
the standard layers' weighted rounds and exact committed evaluations.
A full proof still needs the production correspondence of the captured
rows and requests, the other ten components, global permutation and
receipt checks, work histories, protocol soundness, and the concrete
hash and Fiat–Shamir assumptions. This result does not establish
a deployment security level.

#### Standalone GKR terminal equations and WHIR replay

[NativeWorkAppDenseWhir](proofs/NativeWorkAppDenseWhir.lean) extends
the preceding prefix checker. It checks the generated standard-layer
products, RAM factors, and virtual low and high address evaluations.
Only the 32 committed memory columns enter the WHIR batch. The two
virtual address values are checked at the GKR point.

The [full inspector](inspect_app_standalone_whir.lean) starts from the
same owner, CPU memory work and reference frame. It checks the batching
nonce, all 23 quadratic sumcheck requests and the six rounds of openings.
For each round it rebuilds the draw blocks, extracts query bits after
the work word and sorts by the coset tree index. Duplicate queries
retain their individual coefficients. The first three rounds share
Merkle paths. The last three consume individual paths. The checker
compares each path to the preceding cap. It uses all 576 prior query
and out-of-domain terms in the final constraint and checks every final
fold against the two monomial coefficients.

| Round | Fold steps | Queries | Proof cursor after round | Reader count |
| --- | ---: | ---: | ---: | ---: |
| Initial | 1 | 328 | 68,798 | 89 |
| Internal 1 | 5 | 150 | 112,268 | 115 |
| Internal 2 | 5 | 38 | 124,298 | 133 |
| Internal 3 | 5 | 30 | 133,656 | 150 |
| Internal 4 | 4 | 25 | 138,674 | 164 |
| Final | 3 | 23 | 141,692 | 173 |

On the registered captures the Lean program consumed the entire
component, 365 requests, 173 reads and 747 transcript actions. It
checked the 36 work verifications against the prover's ordered starts
and reports. It rejected edits to the last proof word, the last
action or draw and altered virtual limbs, requests and opening data.
Use the same private directories and Lean environment as above.

```sh
cd cs_formal_verification/lean
lean --run ../syscoin/inspect_app_standalone_whir.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE"
python3 -B ../syscoin/check_standalone_work.py "$FF09_STANDALONE"
```

The [independent Python check](check_standalone_work.py) streams
the entire worker log. It uses the deterministic CPU schedule with
two configured cores, including the serial path for widths up to 16.
It recomputes the first hash word of every candidate and the full
finalization digests using Python's BLAKE2s. Completion tickets are
absolute across launches. All three recorded runs passed, including
the 13,497,349-candidate run with 13,497,313 discarded candidates.
This is executable evidence about the work log. The WHIR inspector checks
the starts and events. The next inspector also checks the full worker log.

**Proof scope.** The kernel checks theorems about the checker.
`from_owner` binds accepted inputs to the external memory challenges.
`coverage` relates the standalone prefix, final cursors, generated
width sequence and each verifier occurrence to its two prover events.
`commit_words`, `work_step` and `quadratic_step` identify the inputs
and transitions. `order_preserved` retains query multiplicity and
`fold_equation` gives the terminal constraint for a successful final step.

Running the executable Lean program on private files is separate from
kernel reduction of those files. This evidence covers one standalone
family and one registered application input. The same proof was
reproduced across the runs. General Rust correspondence, the ten
other component proofs, the combined permutation and receipt decision,
adaptive work coverage, protocol soundness and concrete hash assumptions
remain open. These checks leave the modeled budget unchanged.

#### Standalone worker replay and virtual columns

[NativeWorkAppDenseWorkers](proofs/NativeWorkAppDenseWorkers.lean)
uses the chronological work history from the standalone replay to bind
each of the 36 searches to its seed, width, reports and verifier check.
The worker reader checks the deterministic two-core configuration,
including the serial path for widths through 16. It recomputes the
first digest word and the pass bit of every issued nonce. Completion
uses the original absolute ticket. The reader also checks polls,
previous best values, publication, the reported winner, the eight
final digest words and each lane's reported first success.

Use the private directories above on a proof host. The first command
reads the complete file. The second tests deliberately altered records
and buffer boundaries on a short prefix.

```sh
cd cs_formal_verification/lean
lean -j1 --run ../syscoin/inspect_app_standalone_workers.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE"
lean -j1 --run ../syscoin/check_standalone_cuts.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE"
```

The controls require two simultaneously outstanding tickets within
the first 2,048 observations of search five. That condition selects
a regression input. The full replay has no such requirement.

- `segments` and `exact_stream` join the pure decoder and worker
  transitions at arbitrary byte cuts. A completed stream has a
  one-to-one match of issue tickets and completions. Executable memory
  holds the current worker state, without storing the ticket history.
- `stream_candidate` identifies the exact verifier seed, hash word and
  decision even for discarded candidates. `report_exact` recovers each
  reported prefix length from the number of issues for that worker.
  `probe_ordinal` fixes the nonce using its position in that prefix.
  `same_search_distinct` proves nonce uniqueness within one search.
  It does not assume distinct seeds or nonces across searches.
- [NativeWorkAppDenseAddress](proofs/NativeWorkAppDenseAddress.lean)
  proves the two virtual values equal the multilinear interpolations
  of the row-address columns at arbitrary extension-field points.
  `ram_value` relates the checked factors to the same Boolean row
  formulas as the product columns. Initialization uses the address
  and window top. Teardown also uses four physical evaluations per
  window in order 2, 3, 0, 1.
- `from_replay` extracts the last standard layer and the handoff to
  WHIR. `terminal_columns` gives a precise alternative for this layer.
  Either one of the 32 physical evaluations differs from the reference
  table or the terminal claim equals the weighted combination of the
  eight reference gates. The proof retains the first alternative until
  the corresponding openings are established.

The file check assumes a stable input, chronological logging and faithful
I/O. It covers one successful component execution. It does not establish
Rust or GPU extraction for every schedule, simulation across arbitrary
oracle tables, the missing opening and sampling bounds, or acceptance
of a complete application receipt. No security allowance is changed.

#### Standalone GKR discrepancy propagation

[NativeWorkAppDenseProduct](proofs/NativeWorkAppDenseProduct.lean)
tracks an incorrect weighted claim through the 20 product layers.
It uses the real low-coordinate split and subsequent batching value.
It keeps all four ordered children even when their pairwise products
agree. The first recorded loss has a layer index and a local index.
There are 270 sumcheck rounds and 40 split or batching positions.
These 310 positions index event alternatives, not independent samples.
The subsequent standard layers start at word 7,290.

[NativeWorkAppDenseStandard](proofs/NativeWorkAppDenseStandard.lean)
derives the order of the two, four and eight standard gates from the
memory-window factors. The three layers account for the remaining 72
GKR rounds. The theorem `discrepancy` accepts a replay with an arbitrary
presented frame. If its field values differ from the reference products
of a specified CPU table, at least one of the following holds.

- A presented slice and its reference differ but agree at the initial evaluation point, or
  different evaluations agree after batching.
- The product descent reaches a sumcheck, split or batching loss.
- The standard layers reach a sumcheck or batching loss, or one of
  the 32 physical openings disagrees with the reference table.

The entry lemma uses a basis point to witness that two different
slices are different functions. The actual draw still comes from the
recorded transcript. The check does not require that the test fixture
contain a wrong frame. The reference table still needs a binding to the
committed witness. In particular, opening disagreement remains a
separate WHIR obligation. This inclusion counts no events and assumes
no independence or distribution conditional on successful verification.

#### Standalone authentication across all six rounds

[NativeWorkAppDensePaths](proofs/NativeWorkAppDensePaths.lean)
projects the actual calls of the standalone WHIR opening checker.
The theorem `all_six` recovers 328, 150, 38, 30, 25 and 23 occurrences
from the successful replay. Every input index occurs exactly once in
its round. Tree addresses can repeat. The history keeps the original
input, query, tree index, stack before and after the call, leaf words
and actual successor. It also identifies the source of the draw and
the cap passed from the previous round, starting at the owner's cap.

For any supplied tree whose sixteen cap nodes match, `agreement`
gives either the corresponding leaf words at every occurrence, or a
specific leaf or internal compression with different input words
and equal digests. The proof follows shared paths and duplicate leaves
backward through the successful calls. A deferred step introduces no
compression event. This theorem does not assert hash injectivity or
supply a probability for different inputs with equal digests.

The reference leaves remain in tree order. A proof that the committed
leaves encode the intended low-degree extensions and folded polynomials
is separate. Agreement on the queried leaves alone does not establish
the 32 claimed evaluations at the GKR point.

#### Carrying physical disagreements through standalone WHIR

[DenseBatch](proofs/NativeWorkAppDenseBatch.lean) uses the same state
as the final standard layer. The verifier has 34 evaluations at 24
coordinates. Only positions 0 through 31 enter the scalar, with
exponents 0 through 31 in that order. The polynomial of differences
is nonzero when a physical column disagrees. It depends on the incoming
claims, point and reference table. It uses no answer from the batching
gate. The gate at word 9,294 advances the read count from 50 to 52.
Work uses word 0 and the challenge uses words 1 through 6.

[DenseQuadratic](proofs/NativeWorkAppDenseQuadratic.lean) derives the
weighted reference quadratic at each fold. It carries the initial
scale and every shifted entry separately. The proposed quadratic uses
all 18 committed words. Its endpoint sum is the prior claim. Each
block either has a specific nonzero difference polynomial vanishing
at a recorded draw or preserves a discrepancy against the table
restricted along the actual coordinates. No equality factor is divided out.

[DenseShift](proofs/NativeWorkAppDenseShift.lean) uses the actual
chronological gate, OOD value and query indices for each nonterminal
round. The correction polynomial uses tree-order reference leaves.
The coefficient of a sorted opening keeps its original input index
plus two in the exponent. The constant coefficient is the discrepancy
before the update. The fresh hash consumes the complete eight-word
seed and uses words 0 through 5 of the answer. The proof preserves the
full answer and retains both visits if a key repeats.

[DenseTerminal](proofs/NativeWorkAppDenseTerminal.lean) composes the
earlier GKR alternatives with these checks in `discrepancy`. If the
disagreement reaches the last check, its 576 weighted terms force
a difference between the two-coefficient report and the restricted
table's affine polynomial. With matching cap and leaf data, at least
one final opening must differ from the reference evaluation or all 23
query indices must coincide. The latter implication uses injectivity
of the actual generator on the projected indices. The history keeps
all positions, including duplicate indices.

| Fixed event | Cardinality bound | Space counted |
| --- | ---: | --- |
| Physical batching root | 22,599 | Raw six-word tuples |
| Quadratic root | 1,458 | Raw six-word tuples |
| Shift root with q queries | 729 × (q + 1) | Raw six-word tuples |
| All 23 terminal indices equal | 16,384 | Ordered vectors of 14-bit indices |

These are finite counts. They assign no frequency to the actual
transcript. The trees are supplied references. A missing cap binding
or a different hash input producing the same digest remains an
explicit alternative. The result still needs the committed encoding
and proximity argument, a causal choice of references before first
exposure, and coverage of the complete caller, including repeated
keys and discarded attempts. The final opening discrepancy still
needs a sampling bound. No budget or cryptographic parameter changes.

The standalone WHIR replay command above also checks each of the 34
column positions at challenges zero and two, an unequal pair that
agrees at one challenge, six raw reduction aliases, the batching
cursor and the actual terminal indices. The registered component
has 23 distinct terminal evaluation points in this capture.
That observation does not constrain other executions.

#### Counting shared work and gated draw words

[Domain](proofs/NativeWorkAppDenseDomain.lean) moves the worker count to
the original finite table of bounded word lists. It proves that all
worker probes and verifications have inputs of exactly ten words, even
when execution stops, rejects or takes an invalid command. An arbitrary
oracle restricts to a table with the same worker run. No oversized input
can invoke the default table answer on this path.

[Links](proofs/NativeWorkAppDenseLinks.lean) relates each physical draw to
the original table stream and to the concrete verifier. The first block
reuses the work digest, then each additional input consists of the eight
words of the preceding digest. [Joint](proofs/NativeWorkAppDenseJoint.lean)
counts the tables that preserve both the worker run and the gated draws.
Length distinguishes the two kinds of inputs. Repeated eight-word inputs
are counted only once even if they belong to different draws.

[Grouped](proofs/NativeWorkAppDenseGrouped.lean) applies the result to a
completed standalone stream, including all words of the lookup and the
35 later gated draws. For these 85 blocks, 36 reuse the checked work
digest and 49 follow the chain. Let U count distinct probes, W distinct
winner keys and C distinct continuation inputs. The number of distinct
32-bit coordinates observed is

`D = U + 7 W + 8 C ≤ issued + 644`.

For fixed commands, launch inputs and the recorded gated draw plan,
the matching table count times `(2^32)^D` equals the cardinality of
the entire table space. The count preserves the private reads as well
as the outputs. It is not a bound on an adversary's success probability.

The [independent reader](check_standalone_work.py) checks the gated
blocks in sequence, five separate draws after query groups, and 23
continuations of GKR draws. The GKR starting states still need the
Lean absorption checks. Run the mutation tests on the same private
capture from the Lean directory.

```sh
python3 -B ../syscoin/check_standalone_draws.py "$FF09_STANDALONE"
```

The five separate draws and GKR links are outside D. This calculation
does not include all transcript or opening calls. Transferring the count
to a production caller still requires causal control of later inputs,
including on tables that would cause this recorded plan to diverge.
There is no change to the security budget or the caller modes.

#### Deriving the batching seed and correction draws

[Absorbs](proofs/NativeWorkAppDenseAbsorbs.lean) generates the GKR
transcript starting from the two-block lookup and the committed word
tape. The generator receives neither the verifier's read log nor its
expected chaining values. There are 366 seeded absorptions of 9,156
words. The 342 coefficient steps view the resulting digest directly.
The other 24 absorptions start 47 raw draw blocks, including 23
continuation hashes.

`launch` proves that the prefix ending just before proof word 9294
determines the batching seed for a given view, external challenges and
lookup nonce. On a successful front check the generated actions and
raw words are exactly the consumed prefixes of the original logs.
`local_run` holds for arbitrary hash functions with the same messages.
The [standalone inspector](inspect_app_standalone_whir.lean) checks
the prefix again without the remainder of the tape. It separately
changes the last absorbed word and the subsequent nonce words.

[Resume](proofs/NativeWorkAppDenseResume.lean) identifies five correction
draws immediately after the first five query groups. Each hashes the
last query digest and uses words zero through five as field data. The
check retains both unused words and the entire new seed. Each such step
adds one reader record and no work verification.

[Extended](proofs/NativeWorkAppDenseExtended.lean) counts matching tables
for the same worker and gated draw plan as above, now including those
five draws. With C′ counting distinct eight-word inputs among all 54
continuations, the exponent is `U + 7 W + 8 C′ ≤ issued + 684`.
The five correction draws may revisit previously used addresses.
The GKR absorptions, their continuation hashes and the opening checks
remain outside this exponent. The prefix proof describes deterministic
replay with a fixed tape. It does not prove that the producer constructs
the same early messages without later answers across all tables.

#### Public choices from boot through a serial retry loop

[DrawPosted](proofs/NativeWorkAppDenseDrawPosted.lean) discharges
the first six worker choices and 24 ordinary choices from the correct
first job and prefix shape. Only the subsequent posting obligation
remains for that trace. [MixedRetry](proofs/NativeWorkAppDenseMixedRetry.lean)
uses the public completion flag to retry on lane zero. It accounts for
each low word and the full winning digest in order, including repeated
inputs. The stopping nonce is absent from the controller.

[DrawRetry](proofs/NativeWorkAppDenseDrawRetry.lean) combines the two
parts in one run starting at boot. The next job can depend on the
public replies so far. Its work width must be positive and at most 16.
The equation assumes a serial job with a winner before the nonce limit.
It neither models every parallel schedule nor promises a winner.

[MixVolume](proofs/NativeWorkAppDenseMixVolume.lean) charges weighted
counts of distinct ordinary addresses reached before the cutoff,
including on unfinished runs. Overlap with already counted failures
is removed from the exhaustion charge. The schedule excess and
cached residual each enter once. The probability interpretation needs
equal positive total masses and the stated allowance on the full
experiment. It cannot be estimated from successful runs alone.

[DrawPrefix](proofs/NativeWorkAppDenseDrawPrefix.lean) gives a
sufficient prefix of the proof words for each ordinary request.
For the same public history, input 23 needs only the first 7,290
words. The subsequent batching seed uses 9,294 words, the same lookup
digest and the same ordered earlier replies. An adaptive provider may
supply the prefix at each step. Agreement with the actual producer
on that prefix is a separate requirement.

[QueryForecast](proofs/NativeWorkAppDenseQueryForecast.lean) locates
the first four published worker digests before the fifth launch on a
checked and posted prefix. Given the public view, product frame, first
9,446 words and an agreed six-word message from those digests, the query
seed and offer are independent of the later suffix. This identifies
the data needed before a launch. It does not provide the production
message function or justify the full posting premise. The generated caller preserves this offer for arbitrary later words
once the outside call reaches the query launch. The fifth search uses
21 work bits and the parallel path. The earlier three positive searches
use 11, 7 and 11 bits on the serial path.

[The executable regression](inspect_app_draw_boot.lean) reconstructs
the request order separately from the controller, using absolute tape
offsets. With the supplemental modules on `LEAN_PATH`, run
`lean -j1 -s524288 -DwarningAsError=true --run inspect_app_draw_boot.lean`.
It checks 31 prefix lengths on each of eight synthetic tables, including
repeated inputs and delayed disclosures. A deliberately premature read
changes the observations on four of the eight tables. The tape and
continuation here are independent test inputs.

#### Checking the first 31 draws after the query work

[DrawSlices](proofs/NativeWorkAppDenseDrawSlices.lean) locates the
continuations in the recorded program by summing the earlier block
counts. On a checked replay, [DrawQueries](proofs/NativeWorkAppDenseDrawQueries.lean)
identifies ordinary draws 24 through 54, including the correction.
It binds their eight-word inputs to the row data and the last reply
to the correction value. Starting with the published work digest,
[DrawChain](proofs/NativeWorkAppDenseDrawChain.lean) constructs the next
request from the earlier replies for any answer table. Repeated
addresses keep their occurrence order.

This identifies a segment once its starting digest is available.
It does not establish how a prover chose that work input before the
later replies, or supply the complete adaptive program.

#### Running the lookup and ordinary GKR draws from an empty caller

For any fixed proof tape, starting seed and answer table,
`NativeWorkAppDenseDrawBoot.thirty` derives the first 30 mixed steps
under one public controller. The zero-bit lookup uses six worker steps.
It exposes word zero of the probe and the full value of that same key
at finalization. The next 24 steps issue ordinary draws without moving
the worker clock. The controller then hands back the six public worker
notices to the supplied continuation.

* `DrawTree` compiles the regular draws into one request at a time.
  Given a fixed program, equal reply prefixes select the same next
  input. The seeded transitions use the existing deterministic chain.
* `DrawPolicy` chooses from the public digest and previously delivered
  replies. It proves the ordinary block for every table and identifies
  the remaining policy obligation after the block.
* `DrawBoot.header` identifies the exact ordered exposure log for
  the application lookup seed and zero nonce. The 26 exposures count
  both uses of the work key and preserve duplicate ordinary inputs.

Run `lean --run inspect_app_draw_policy.lean "$APP" "$COMPONENT"`
against the private CPU capture. The inspector computes the caller
from application inputs and the proof tape before comparing it to the
worker bytes, lookup read and draw frames. It also checks the handoff
and repeated addresses on a constant table.

This proves a caller for this fixed-tape prefix. The proof needs a
separate correspondence result for how an adaptive prover supplies
each tape segment. The later worker controller, interleaved attempts,
other hash sites and production scheduling remain outside this result.

#### Which reads are visible at the fifth join

`NativeWorkAppDenseDrawProof.combined` takes the successful component,
worker-value, clock and draw checks as premises. It requires both
streaming passes to decode the same bytes, with no requirement that
their chunk boundaries coincide.

* `DrawJoin` identifies event 8 in the worker checker with the join
  in the merged history. No recorded draw can occur between this
  marker, the digest and the report at event 9.
* `DrawLedger` identifies the four full ten-word work inputs in the
  recorded prefix and keeps repeated occurrences. It adds the count
  in any supplied earlier log. Partial probes remain separate.
* `DrawProof` derives the join position in mixed steps as the number
  of worker observations through that join plus 24. With a matching
  public policy and enough fuel, the stopped caller has precisely
  those 24 ordinary inputs and four full work inputs. Each partial
  read corresponds to an issued ticket. The equality is scoped to
  this recorded stream.

Run `lean --run inspect_app_mixed_tables.lean` to exercise a single
policy on eight synthetic tables. A public reply controls which worker
completes first. The test checks ticket order, the two clocks, the
minimum winner, stopping with unused fuel, and a repeated ordinary
read on retry. Changing the hidden high word preserves the public
history. A control that uses a hidden pass bit too soon disagrees with
the permitted choice on four tables.

These controls supply no production scheduling distribution. The
policy, fixed fuel, trace completeness and prior-call history still
need production evidence. The independent candidate rehash on the
registered capture is a separate Python check. It does not supply a
Lean proof of the worker-value premise on the file.

#### Binding draw rows to the component and worker log

For a completed standalone CPU capture, run both inspectors on the same
immutable files, alongside the existing worker-value check.

```sh
lean --run inspect_app_draw_clock.lean "$COMPONENT"
lean --run inspect_app_standalone_advances.lean "$APP" "$PRODUCTS" "$COMPONENT"
```

* `NativeWorkAppDenseDrawClock` streams the observations and checks the
  72 event IDs. It derives the 36 report positions by counting every
  worker observation. The lookup, GKR and WHIR schedules supply the
  number of advances at each position.
* `NativeWorkAppDenseDrawPlan` derives 77 eight-word inputs from the
  replayed component history. The plan includes the extra WHIR
  correction draws. It uses the work digest already delivered to
  the caller for the first block of each paid draw.
* `NativeWorkAppDenseDrawWire` checks every 17-word frame and computes
  the full reply for each input. It proves exact framing, including
  the offsets and eight returned words at each row.
* `NativeWorkAppDenseDrawWeave` constructs the unique interleaving.
  It derives monotonicity from the worker stream. Consecutive draws
  may share a position and a key.
* `NativeWorkAppDenseDrawReceipt.receipt` combines the successful
  component, worker clock and draw checks. It fixes the strict prefix
  at the fifth join marker (event 8) to the 24 lookup and GKR advances.
  The separate worker checks are required to interpret that marker.

On the registered 5757 component 255 capture the clock consumed
27,257,264 observations. The second inspector also matched the first
54 inputs and the next correction against an independent walk of the
read frames. These are executable checks of a recorded run. The kernel
theorem assumes successful pure decoding and replay. The clock checks
positions only. Neither inspector certifies that a production binary
emits all calls or that the same caller realizes the trace on every
oracle table. Other calls, including earlier attempts and seeded
compressions, still require their own coverage.

#### Prover draw advances in worker order

With `pow_audit`, [capture_advances](../../transcript/src/pow/audit/advances.rs)
wraps probe capture in the standalone CPU test. At each ten-round
`draw_randomness_inner` call the recorder reads the current number of
worker observations under the worker log lock, before hashing and after
hashing. A changed count, an unfinished advance, an exceeded limit or
a different caller thread invalidates the capture. The new file
`advances.le32` contains one 17-word row per advance. Each row gives
the preceding worker count, the eight input words and the eight output
words. Row order distinguishes repeated counts. Worker tickets and the
existing proof format are unchanged. The file contains private inputs
and must stay with the other private capture files.

Run the following in this directory after the registered standalone
CPU test. A recording made before this change has no advance evidence.

```sh
python3 -B check_standalone_advances.py "$FF09_STANDALONE"
```

The checker first verifies the worker stream and the separate verifier
read log. It then compares the recorded prover calls to verifier demand,
including the exact worker offsets, and recomputes each answer. It treats
the gate digest as the first draw block without charging a new call.
The registered run had 77 advances. The first 24 precede the fifth search.
After that search, 30 links extend the gate digest to 31 blocks. The
next advance at zero-based index 54 supplies the first correction.

[DenseDrawOrder](proofs/NativeWorkAppDenseDrawOrder.lean) proves that
recorded worker offsets and input words determine a unique interleaving
of these calls with the worker observations, including repetitions. It
recovers the prefix through a worker record using a strict inequality.
`joined` applies that result to a checked fifth join under the public
policy and fuel premises. The interpreter derives the billed answers
from the input keys. The saved answers are checked separately.

The extraction covers draw advances in this instrumented caller. Seeded
absorptions, other ordinary hash sites, earlier or discarded invocations,
and scheduler inputs still need their own coverage. Matching one run
does not establish agreement on all tables, correspondence to a deployed
binary, a probability distribution or a bound on the exceptional cases.

#### Worker scheduling and ordinary reads through the first query

[MixLaunch](proofs/NativeWorkAppDenseMixLaunch.lean) reconstructs the
first five launch seeds and widths. The first uses the initial view
and external words. The others use 9,294, 9,314, 9,444 and 9,452 proof
words respectively. Each prefix ends before its own nonce. Given a
verified component and admitted worker inputs, `first_five` proves
agreement in order. Earlier nonces and the concrete transcript are
inputs to this reconstruction.

[Mix](proofs/NativeWorkAppDenseMix.lean) runs one fixed policy on the
history of public notices. Ordinary calls return a full digest. A
worker issue announces the lane and nonce. The packet in the audit
file contains a word and flag filled in at completion. Neither is
available to the policy at issue. The completion notice carries the
ticket and flag and masks the raw word. Ordinary calls do not advance
the worker clock. Any invalid command retains earlier charges.

[MixTrace.bridge](proofs/NativeWorkAppDenseMixTrace.lean) compares
each actual command to the policy before executing it. The input log
supplies no ordinary replies. The worker projection must independently
pass the worker state machine. [MixCut](proofs/NativeWorkAppDenseMixCut.lean)
locates the mixed prefix ending at the fifth join, before the digest.
The interpreter stops there with any remaining fuel. It can reach that
point at different times on different tables. No stop position is
selected after counting. [MixCross](proofs/NativeWorkAppDenseMixCross.lean)
proves that an earlier full exposure of this root is either an ordinary
full request or one of the first four worker digests.

[MixReceipt](proofs/NativeWorkAppDenseMixReceipt.lean) derives agreement
on the submitted nonce and root from the joined state. This uses a
public offer matching the jobs, view, external data and first 9,452
words. For a nonzero discrepancy cleared at this correction, the
alternatives remain a cap mismatch, an authentication conflict, or a
compatible cancellation.

[MixChoice.count](proofs/NativeWorkAppDenseMixChoice.lean) applies the
first-correction count below to the original table population. The
distinct eight-word addresses are taken from the ordinary projection
with all earlier attempts included. [MixBound](proofs/NativeWorkAppDenseMixBound.lean)
bounds this count on each table by the shared fuel limit n.
The noncached contribution fits a units of 2⁻²⁰⁹ when
`22599 × 2^32 + 31 × n ≤ a × 2^15`. Cached cancellations remain
explicit. No allowance has been added.

**Observed scheduling difference.** The three registered recordings
share the same first five launch inputs. For two pairs, the first
different worker decision follows 7,965 identical worker records. The
other pair agrees for 7,987 records. The alternatives are a poll on
lane zero and completion of the immediately preceding probe.
[MixFork.incompatible](proofs/NativeWorkAppDenseMixFork.lean) excludes
these two decisions for a deterministic policy on the same mixed prefix
and table. The recordings contain the worker sequence separately from
the ordinary calls. They do not determine the interleaving or the
external scheduling choices.

[MixSchedule](proofs/NativeWorkAppDenseMixSchedule.lean) combines
independent schedule weights without multiplying the rate by the number
of schedules. If the joint schedule and table weights differ from the
independent reference with the same total mass, `charged` additionally
charges the sum of positive weight differences. This comparison requires
production weights or a defensible bound. The recordings supply neither.

Run the [schedule comparison](check_standalone_schedule.py) with two or
more private capture directories. It first checks each complete worker
stream. The Lean component inspector checks each launch against its
truncated prefix and runs 18 small mixed schedules with two outstanding
tickets, two ordinary calls, and two different stopping times.

**Remaining evidence.** The actual policy, its external inputs, a
complete ordered capture including ordinary reads and earlier attempts,
its agreement with the executable on other tables, and a production
fuel bound remain open. So do the cached and alternative events, the
fixed-hash comparison, later rounds and deployment correspondence.

#### What the workers know before the first query digest

[WorkerFront.extract](proofs/NativeWorkAppDenseWorkerFront.lean) stops an
admitted stream after event 8, before digest 8 and event 9. All five
searches have joined. Every issue ticket has a completion, including
discarded work. The worker projection has one low-word read per ticket
and four earlier full reads in order. The controller uses the first
five launch specifications and commands up to this cut.
[WorkerOffer.matches_offer](proofs/NativeWorkAppDenseWorkerOffer.lean)
takes the first 9,452 proof words and obtains both nonce limbs from the
joined report. The result agrees with the verified first 9,454 words.
[WorkerReveal](proofs/NativeWorkAppDenseWorkerReveal.lean) checks that
changing any of the seven other words preserves the submitted result
if there was no earlier full read of this key. The next digest
instruction reads the replacement.

[WorkerCharge.total](proofs/NativeWorkAppDenseWorkerCharge.lean)
counts compatible cancellations at the first correction. For one
checked caller on the original population of N ordinary tables, write
S for each table's set of distinct earlier eight-word inputs, and M
for the sum of their cardinalities. Let L count compatible tables.
The bound is

`L × 2^224 ≤ 22599 × N × 2^32 + 31 × M + R × 2^224`.

R counts compatible cases where **all 31 predecessor digests were
already fully read** and the correction address belongs to S. Earlier
low-word probes do not constitute a full read. If the endpoint belongs
to S and some predecessor was missing, [WorkerReturn](proofs/NativeWorkAppDenseWorkerReturn.lean)
selects the first transition from a missing digest to S. A repeated
chain input would give that same transition earlier. At least seven
words are unexposed at this transition. [WorkerBucket](proofs/NativeWorkAppDenseWorkerBucket.lean)
sums over histories before the reply, including tables with no return.
The bound uses neither a uniformity assertion about the fixed hash nor
conditioning on a successful final verification. The units lemma
requires the resulting cost to fit an existing allowance.

[WorkerApply](proofs/NativeWorkAppDenseWorkerApply.lean) appends a worker
controller to a checked earlier caller. The worker portion adds no
eight-word inputs. Given an admitted worker run and verified component,
`recovered` identifies the cut. If the earlier caller supplies the
corresponding plan and a nonzero discrepancy becomes zero at this
correction, the result is a cap mismatch, an authentication conflict
or a counted compatible table. On that concrete projection, a cached root requires a prior full
read by the earlier caller or by one of the four previous jobs.

**Scope.** The quantifier fixes the caller before counting tables.
Reconstructing commands from one recording does not show that this
caller models the deployed scheduler on every table. The complete
chronology of other reads, any interleaving, plan generation, the cached
term, the two alternative events, and the fixed-hash comparison still
require evidence. The executable inspector checks the digest instruction
and independently enumerates 4,096 small tables. Its counts are controls
for the case split. They do not assign production probabilities.

#### Adaptive callers and the first correction

[Visit](proofs/NativeWorkAppDenseVisit.lean) models a deterministic caller
with fixed external coins on one ordinary table. After every observed
answer the caller can stop, probe word zero of a ten-word work input
or make a full in-domain read. Its next action depends only on the
ordered prior observations. Stopping fixes the history. Neither
accepted receipts nor later worker controls enter the partition.

[VisitFirst](proofs/NativeWorkAppDenseVisitFirst.lean) identifies the
unique first full read of an eight-word input. All earlier partial work
reads are retained. [VisitLabels](proofs/NativeWorkAppDenseVisitLabels.lean)
combines every offer for that address made from the earlier history.
The charge is the cardinality of the union of their projected
exceptional sets. It is at most 729 times the number of offers.
Duplicate predictions cost nothing extra. A later offer cannot
change the forecast at the first read.

[VisitPrice](proofs/NativeWorkAppDenseVisitPrice.lean) partitions
the original tables by the observations preceding each read.
[VisitTotal.stopped](proofs/NativeWorkAppDenseVisitTotal.lean)
bounds the number of tables with a hit times 2^192 by the sum of
these charges over the actual visits on each table. This permits
different stopping times and counts discarded hits. The proof
does not condition on the eventual submission.

[VisitChain](proofs/NativeWorkAppDenseVisitChain.lean) follows a
submission chosen after the earlier history. The verifier reads a
ten-word input and then 31 eight-word inputs on the same table,
including the correction. If the final address was absent from the
earlier history, charge its first occurrence within the chain.
[VisitFresh.later_bound](proofs/NativeWorkAppDenseVisitFresh.lean)
therefore gives an upper bound of 31 × 729 / 2^192 for this case,
including internal repeats. The union bound may charge positions
that do not become the final address.

For addresses previously read by the caller,
[VisitSelect](proofs/NativeWorkAppDenseVisitSelect.lean) requires
the forecast at the first read to contain the final exceptional set.
[VisitReport.charge](proofs/NativeWorkAppDenseVisitReport.lean)
retains compatible cancellations that fail that check as a separate
term. The exact upper bound in units of 2^(-209), summed across
all original tables, is

```
2^17 × (sum of prior charges + 22599 × number of tables)
+ 2^209 × number of uncovered compatible cancellations.
```

[VisitFixed.single](proofs/NativeWorkAppDenseVisitFixed.lean) needs
no forecast coverage premise for one fixed reference, view, external
input and 9,452-word prefix. The caller may choose the two nonce
words and the entire suffix from the observed history. Each table
pays at most 729 times its number of distinct earlier eight-word
addresses, plus 22,599. A family announced in advance can use the
union of its exceptional sets. This is a result for the projected
first correction. Applying it to a prefix chosen after observing a
reply requires the earlier forecast coverage or the separate term.

[VisitReceipt](proofs/NativeWorkAppDenseVisitReceipt.lean) ties the
count to a verified session matching the chosen first 9,454 words and
the 32 ordinary query responses. It retains cap mismatch and
authentication conflict separately. The restriction of the concrete
function to the table domain reproduces a checked caller and those
query responses. The projector still uses the pinned hash to compute
the submitted prefix values and query root. Compatibility on other
tables does not establish a verifier simulation on those tables.
This count does not give a probability for the particular concrete
function. Production chronology, exposure coverage, choice of
forecasts, their total cost and the uncovered count remain open.
No part of this calculation reallocates the release budget.

The [standalone inspector](inspect_app_standalone_whir.lean) replays
the 54 recorded eight-word inputs, appends the correction and a
repeated read, and checks stopping. This is the verifier projection
only. A separate exhaustive 16-table control exercises duplicate
offers, selection after the answers, omitted offers and repeated
addresses. Ten tables have an earlier hit, including two discarded
first hits. Six halt without selecting either hit.

#### First query linked to the worker capture

[DenseFrameReport.complete](proofs/NativeWorkAppDenseFrameReport.lean)
takes a successful standalone replay, the worker inputs for its final
state, a segmented observation stream, end of input and worker completion.
It links the submitted query to one passing issue at its absolute
ticket and retains the set of discarded tickets for all 36 searches.

[DenseFrameSlot.fifth](proofs/NativeWorkAppDenseFrameSlot.lean)
locates the query at work index 4, after the header, batch, fold and
outside checks. The seed follows from the first 9,452 proof words.
The nonce is in the next two words. The launch, verification event 8
and search report 9 are matched by position, even for repeated keys.
The recorded two-lane report may include another passing candidate.

The verifier has consumed 56 read records before this gate. Record 56
checks the winning digest. Record 57 repeats it as draw block zero.
The 30 continuation digests occupy records 58 through 87. The
correction reply at record 88 uses the entire preceding digest as
input. Its first six words determine the sample and all eight words
carry into the next seed. Record numbers are zero-based.

[DenseFrameJoined.combined](proofs/NativeWorkAppDenseFrameJoined.lean)
gives an equivalence for any ordinary hash table. Matching the
worker controller, 31 query blocks and full correction reply is
equivalent to satisfying the combined list of partial and full
observations. The two lists impose simultaneous conditions. Their
concatenation does not assert the order of production calls.

[DenseFrameRate.price](proofs/NativeWorkAppDenseFrameRate.lean)
and [DenseFrameWitness](proofs/NativeWorkAppDenseFrameWitness.lean)
count the tables matching the fixed worker execution and 31 blocks
before requiring the correction reply. The table population is
nonempty and includes the ordinary hash restricted to that domain.
For the fixed 729-element upper bound from the submitted prefix, at
most a fraction 729 / 2^192 of that population hits the exceptional
set unless the correction key already occurs among these 30 links.
All worker keys here have ten words and the correction key has eight.

The [inspector](inspect_app_standalone_whir.lean) checks these exact
positions and the full reply. The separate worker replay verifies
all issued candidates. The repeat test here concerns only the listed
observations. Other verifier paths, memory commitments, alternative
attempts and discarded sessions can add observations. The full set
of worker controls includes later searches. Holding it fixed cannot
establish causal selection of that set, the submitted prefix or the
request. No production probability or fixed-hash comparison follows.
The parameters and security budget are unchanged.

#### Submitted proof prefixes through the first correction

[DensePrefixReport.registered](proofs/NativeWorkAppDensePrefixReport.lean)
starts with acceptance by the registered standalone reader for job 6.
It obtains a single session, the owner, the checked external draw and
the 42-word length. The proof, reference, calls, reads and actions
can be supplied independently. No equality with a generated proof or
a producer's logs is required.

For fixed view, external words and comparison jobs, the following
polynomials depend only on the indicated number of submitted words.
Each sample column ends after that gate's two nonce words.

| Comparison | Words fixing polynomial | Words fixing sample | Maximum raw six-word roots for a nonzero polynomial |
| --- | ---: | ---: | ---: |
| Physical batch | 9,294 | 9,296 | 22,599 |
| Quadratic fold | 9,314 | 9,316 | 1,458 |
| First affine correction | 9,452 | 9,454 | 729 |

[DensePrefixForms](proofs/NativeWorkAppDensePrefixForms.lean)
identifies all three polynomials. The
[sample proof](proofs/NativeWorkAppDensePrefixSamples.lean) uses
the work reply after skipping its first word for batch and fold.
For the correction it uses the first six words of the ordinary
reply following all 31 query blocks. Successful consumption supplies
the length bound. The total projections do not validate a short tape.

[DensePrefixCommon.common](proofs/NativeWorkAppDensePrefixCommon.lean)
chooses one exceptional set before quantifying over all successful
suffixes of a 9,452-word prefix. Outside a base cap mismatch or
authentication conflict, the received polynomial equals the projected
line, including repeated openings. Its value at the actual draw equals
the next discrepancy. If a nonzero discrepancy disappears, the draw
belongs to that common set.

For a mismatched reference, [DensePrefixEvents](proofs/NativeWorkAppDensePrefixEvents.lean)
preserves the earlier GKR cases, both authentication alternatives and
the later WHIR event on this same session. The three initial challenge
events can be read from 9,454 words without the openings or auxiliary
logs. The [inspector](inspect_app_standalone_whir.lean) compares the
projections to a separately stepped reader. It checks the query seed
against the recorded request, truncation of the six-word value, edits
on both sides of the cut and the entire 31-block query output.

These are deterministic dependencies. They do not establish when an
adaptive submitter chose the prefix or the comparison data. Using the
counts in a probability bound still requires coverage of all eligible
attempts, including earlier exposures, and the concrete hash comparison.
The other components, residual events, execution and deployment
correspondence, and numerical exceptions remain open. The separate
generated-packet result below retains its own assumptions. No security
parameter or budget changed.

#### First correction from a matching proof prefix

[DenseSameEnd.received](proofs/NativeWorkAppDenseSameEnd.lean)
removes the auxiliary log equality premise from the first correction
transfer below. Take an issued packet of the registered concrete
standalone job with valid top words. For **any** remaining proof,
reference, calls, reads and actions on which the six-round reader
succeeds with the generated prefix, the theorem recovers the GKR
layer, header nonce, comparison polynomial, correction draw, opening
payload and exact unread proof after the first correction. A nonzero
discrepancy that disappears there implies the existing modeled event.

The reader still validates its own auxiliary inputs. `DenseSameRead`
and `DenseSameFold` compare successful reads through the first fold.
`DenseSameFields` identifies the outside value, raw query, new draw
and authenticated byte slice. `DenseSameEntry` and `DenseSameAligned`
carry these facts from the generated GKR result. `DenseSameResult`
identifies the received polynomial with the one selected before the
last ordinary answer. No equality of auxiliary logs, worker results
or intermediate verifier states is supplied by the caller.

The [inspector](inspect_app_standalone_whir.lean) replays the fixture's
first round with four different replacement suffixes. It compares the
complete resulting fold, including all 329 terms, counters, work
history and remaining words. The three recordings share one input.
The cut at word 68,798 belongs to that input. The theorem does not
fix this offset.

Matching the generated proof prefix is essential to this result.
It does not establish that a received proof came from this producer,
cover other submitted proofs or price the earlier-winner event.
Execution and deployment correspondence, full protocol event
coverage, concrete comparison rates and quantitative exceptions
remain separate. Parameters and the modeled budget are unchanged.

#### Deriving the generated GKR layer

[DenseGenReturn.complete](proofs/NativeWorkAppDenseGenReturn.lean)
proves that the concrete modeled producer writes a zero header nonce
and that the 9,294 words it emits reconstruct the entire layer it
returns. This holds whenever the registered job returns a ready layer,
the top words pass validation and the header has length 138. No
successful verifier execution is needed to derive this equality.

The proof follows both coefficient producers, the ordinary draws
at all twenty product splits and the three standard layers with
4, 8 and 34 outputs. `DenseGenPoints` reconstructs each draw from
its 24 words. `DenseGenStage` identifies the payload and result.
`DenseGenSegment` preserves arbitrary following layers and proof words.
`DenseGenPass` excludes the stopped cases when the final output is ready.
`DenseGenConnect` joins both schedules to the initial frame.

[DenseGenResult.body_ok](proofs/NativeWorkAppDenseGenResult.lean)
therefore discharges `matchesBody` below for the modeled concrete
job. [DenseGenIssued.transfer](proofs/NativeWorkAppDenseGenIssued.lean)
recovers the worker results and payload from a returned packet.
For each successful replay with the generated proof prefix, the
received GKR layer, header nonce and residual proof agree. This
part uses no equality assumption on the auxiliary tapes. The first
correction transfer still requires `streams`, including the request,
read and action comparisons.

The [inspector](inspect_app_standalone_whir.lean) also replays just
the four exact GKR prefixes and requires empty remainders. It removes
the last word from each prefix separately and requires all four
truncated inputs to fail. Three recordings of one input exercise
these checks. No general production trace or Rust equivalence follows.

This is a concrete-oracle functional result for one job. Arbitrary
submissions, other jobs, protocol error coverage, numerical exception
rates, fixed-hash comparison and deployment correspondence remain open.
No cryptographic parameters or modeled budgets change.

#### First correction inside a received replay

[DensePrefixProject.reconstruct](proofs/NativeWorkAppDensePrefixProject.lean)
proves that every successful standalone GKR front returns the layer
computed by [DensePrefixOnly.recover](proofs/NativeWorkAppDensePrefixOnly.lean)
from the view, external challenges and first 9,294 proof words. This
projection uses no request, read or action log. It recovers the seed,
point, claims and base. The projection can also run on invalid input.
Only the checked reader tests acceptance.

[DenseKeptTransfer.replay](proofs/NativeWorkAppDenseKeptTransfer.lean)
connects a six-round replay to the first correction of the generated
serial job. For valid top words, successful workers and the returned
payload, it uses two explicit checks in
[DenseKeptStreams](proofs/NativeWorkAppDenseKeptStreams.lean).

* `matchesBody` checks the zero header nonce and compares the
  reconstructed seed, point and first 32 claims to the generated layer.
* `streams` checks that the proof contains the transmitted words
  followed by the remaining proof. It compares the requests after word
  4,788 and checks the read and action tapes against the GKR logs and
  the generated continuation with the specified residual streams.

The checks mention no intermediate received verifier state.
`DenseKeptWire` derives the proof split at the batch nonce.
`DenseKeptPort` and `DenseKeptFold` transfer the projected layer through
the batch gate and first fold. `DenseKeptTail`, `DenseKeptShipment`
and `DenseKeptUpdate` preserve all four residual streams at the base
update. `DenseKeptAlignment` and `DenseKeptReceived` identify the
received polynomial, draw and opening bytes. Under these conditions
a nonzero incoming discrepancy that becomes zero on the received
first correction implies the existing `DenseOrdinaryEvent.event`
at the concrete oracle. No empty suffix is required.

The [inspector](inspect_app_standalone_whir.lean) checks all four
remainders at offsets 9,294, 4,788, 559 and 16,944. It replays with
different trailing markers and compares every layer field. With the
optional generated directory after the branch file, it checks the
generated GKR body, header, batch seed, 24 coordinates, 34 transmitted
claims and a last-word edit. These are fixture checks on three
recordings of one input. They do not prove either check above for
all executions.

A proof of generated GKR correspondence, coverage of arbitrary
submissions and other rounds, the earlier-winner rate and the
fixed-hash comparison remain open. Pointwise transfer gives no
probability estimate for a fixed digest function and supplies no
production bit count. No parameter or modeled budget changes.

#### Repeated keys at the first correction

[DenseRateEnd.first_update](proofs/NativeWorkAppDenseRateEnd.lean)
proves a count for the same modeled serial job and ordinary tables.
Let T be the number of tables, Z the count of nonzero-to-zero first
correction events in `DenseOrdinaryEvent`, and B the count of the
earlier-winner event below. With eight top words, 42 challenge words
and domain room 192 the inequality is

```text
Z * 2^174 <= B * 2^174 + T
```

B remains unpriced. On such a table the actual 21-bit query contest
winner uses a ten-word input whose full reply was already recorded
before the contest. The eight-word reply was itself used as an
ordinary request in that earlier journal. Both conditions refer to
the same winning input. The earlier list of candidate inputs has
length at most four for each execution. Its length gives no rate
for this event.

The bound follows from three counts.

* `DenseCountReply`, `DenseHop`, `DenseHopMass` and `DenseChainPrice`
  condition on the exact earlier entry. For an unobserved input
  each specified full reply has at most a 1 / 2^256 share of its
  table class. The first return to a previously observed input
  includes self-loops. The list lengths from 25 to 54 sum to 1,185.
  `DenseBeforeChain` and `DensePathCut` identify the thirty reads and
  their ordered log with the actual modeled continuation, including
  halts. `DenseReturnRate` charges the initial reuse separately.
* `DenseTicket`, `DensePreRace` and `DenseStarter` cover all low and
  high nonce pairs at a fixed pre-contest entry. For an unseen winning
  input this contributes at most 24 * 2^64 / 2^256 across tables.
  No uniformity or independence of winner selection is assumed.
  `DenseOldWins`, `DenseOldTrees`, `DenseOldBudget` and `DenseResidual`
  show that a ten-word input passing 21 bits cannot be a discarded
  failure of any earlier serial search. A prior exposure of an actual
  winner must therefore include a full answer.
* The remaining polynomial term is bounded by 729 * 329 / 2^192.
  Adding the two new-key terms above and rounding up yields 2^-174.
  The entire B term remains in addition to this amount.

The [inspector](inspect_app_standalone_whir.lean) checks the four
serial work frames and the query winner in each recording, including
the nonce, digest and gate. A separate toy journal exercises 32,768
binary completions of 15 missing words, two discarded occurrences,
partial and full replies, an early halt and an inconsistent record.
Its two output lists are small test values. This exercise does not
simulate the full prover or establish provenance of a live trace.

This calculation is restricted to one transition under a uniform
ordinary table. It leaves the fixed hash comparison, other caller and
protocol events, production and deployment correspondence, and the
remaining quantitative exceptions open. It supplies no production
security level. The modeled budget and all parameters are unchanged.

#### Reconstructing the generated first correction

For the standalone 5757 serial job at index 6, the comparison now
comes from the actual earlier entry of the modeled caller.
[DensePacketLink.base](proofs/NativeWorkAppDensePacketLink.lean)
takes valid eight-word tops and a returned packet. It recovers the
earlier state, the worker returns, the exact input and output of the
first WHIR update, its authenticated opening cut, 329 entries and the
empty remaining proof tape. It derives equality of the polynomial
selected before the draw and the verifier's received polynomial.

* `DenseFill` reconstructs only exposed cells. Unseen words are set
  to zero. On a consistent log it preserves every exposure, including
  a partial probe followed by a full response. `DenseEarlier` recovers
  the GKR return from this table and the retained tree image.
* `DenseSignal`, `DenseSavedCall`, `DenseBacktrack` and `DenseIssuedRun`
  prove both directions of packet issuance for every ordinary table.
  The GKR layer and the batch, fold, outside and query searches are
  derived from the execution. Their successes follow from issuance.
* `DenseReadback`, `DenseReadGate`, `DenseIssuedStep` and
  `DenseLinkedStep` identify the concrete gate inputs, raw query,
  final request seed, correction and consumed bytes. The generated
  transition needs no independent verifier success premise.
* `DenseEarlyPoly` reconstructs a single selector from an earlier
  entry. It is invariant under changes to unobserved cells.
  `DenseAllSlots` bounds its degree by 329 even if addresses repeat.
  A nonzero incoming discrepancy makes the polynomial nonzero.

[DenseEventLink.actual](proofs/NativeWorkAppDenseEventLink.lean)
identifies the event in `DenseOrdinaryEvent` on the concrete table
with the generated verifier step having nonzero discrepancy before
the update and zero discrepancy afterwards. This is a pointwise
equivalence. A count over all ordinary tables does not give a
probability for the fixed concrete hash.

For 42 challenge words, `DenseEightLog`, `DenseEightTrees`,
`DenseEightBudget` and `DenseEightKeys` bound the earlier eight-word
requests by 54, including repetitions. At most 24 come from the
GKR prefix and 30 from expanding the query. Both trees, the header
and the work searches contribute zero to this particular count.
Every partial probe has ten input words. For the final eight-word
request all six active reply words are new or all six are repeated.

[DenseReplaySet.total](proofs/NativeWorkAppDenseReplaySet.lean)
proves the following for the modeled ordinary-table experiment,
given eight top words, 42 challenge words and domain room 192.

```text
Z * (2^32)^6 <= 729 * 329 * A + R * (2^32)^6
```

Z counts the discrepancy transitions above using the wire polynomial
on each table. A counts ready entries by table with nonzero selector
and six new words. R counts ready entries by table with nonzero
selector and the last key among the earlier eight-word visits.
The full cost of R remains. An adaptive choice of key makes the list
length alone insufficient to supply a repeat rate.

The [WHIR inspector](inspect_app_standalone_whir.lean) recovers 54
visits from the recorded draw blocks, checks their replies and the
absence of the final key, and exercises partial, repeated, edited
and truncated inputs. This test reconstructs visits from verifier
reads. Production timing and completeness require separate evidence.

This result concerns a generated base update with an empty suffix.
It does not discharge `DenseJobCut.aligned` for arbitrary received
sessions. The all-table statement varies the journaled oracle.
Operations implemented directly with `Blake.hashes` remain fixed.
Other jobs and updates, arbitrary prover behavior, production and
deployment correspondence, residual GKR and WHIR events, fixed-hash
and Fiat–Shamir comparisons and quantitative exceptions remain open.
The security parameters and modeled budget are unchanged.

#### Before the first fresh correction draw

`DenseBeforeFresh.factor` splits the modeled base caller immediately
before the fresh read. The equality holds for each ordinary table,
including the entire ordered journal. It keeps the initial tree,
outside call, query search, discarded probes and the 31-block query
expansion on the earlier side. Only 30 reads are required to expand
the 31 blocks because the first block is already available.

* `DenseCheckpoint` preserves unsuccessful runs and their partial
  journals. `DenseAnswerCut` shows that on a successful query the next
  read adds one full answer. Completions agreeing on the earlier
  exposures produce identical opening bytes, including when the last
  answer changes. Rebuilding the tree on demand can add later visits.
* `DensePrior`, `DenseLabels`, `DenseSavedWidth`, `DensePending` and
  `DensePriorPaths` project the logged full answers reachable from the
  received cap. They need no complete comparison tree. For a supplied
  log consistent with the concrete hash, each accepted history from
  an empty saved stack agrees with that projection or identifies a
  hash used on a checked path whose full entry is absent or conflicts
  with another full entry. A partial word alone is insufficient.
  `DensePriorShift` transports the received polynomial through this
  comparison. Choosing a justified earlier log is a separate condition.
* `DenseSixCells` counts the remaining choices at a fixed earlier
  journal. Each nonempty class for six specified reply words has
  size equal to the earlier class divided by (2^32)^b, where b counts
  the previously unseen cells among those six. A repeated read of
  all six words has b = 0. `DenseFreshMass` uses the delta in the
  returned packet. `DenseAcrossTables` sums the conditional counts
  over earlier entries, including entries reached on other tables.
* `DenseStrata` separates halts, zero polynomials, excessive degree,
  eligible calls and calls with fewer new words. `DenseJobCut.total`
  specializes to the serial 32-column job at index 6, with eight top
  words and 42 challenge words. The comparison inputs must be functions
  of the earlier stage. The opening bytes and ordered query data are
  obtained from that stage by construction.

For the nonzero selectors of degree at most d, let A count tables
reaching a ready checkpoint with six new words. Let R count those
with fewer new words and let Z count the tables returning a packet
that hits a root. The theorem proves

```text
Z * (2^32)^6 <= 729 * d * A + R * (2^32)^6
```

The full cost of R remains. The count uses finite ordinary tables
and a fixed selector across all completions. It gives no concrete
hash rate. `DenseJobCut.actual` identifies a received update with
this computation given `aligned`. This condition includes the
pre-update comparison state, query words, last seed and exact opening
prefix. It has not been derived for every production receipt.

`DenseSlotControls` checks distinct and repeated-address examples
where a single evaluation can conceal different coefficients. The
[inspector](inspect_app_standalone_whir.lean) compares the six digest
words with the five actual correction draws and changes each of the
eight reply positions. Supply `base-paths.le32` as an optional fourth
argument to check all 328 full branch projections, including partial
and missing entries. These small logs are reconstructed from branches.
They provide no evidence of when a prover issued those hash calls.

The remaining work includes execution and release correspondence,
earlier exposure coverage for arbitrary accepted packets, other
rounds and jobs, GKR and WHIR residuals, and concrete comparisons
and exception rates. The security budget is unchanged.

#### Received standalone WHIR corrections and final indices

`NativeWorkAppDenseWireReport.registered` starts from success of
`DenseWhir.registered` on an arbitrary supplied packet for the
standalone initialization and teardown job. It checks the owner,
external draw and full cursor conditions, including the 36 work
records and 72 linked events. It recovers a single session before
selecting any comparison job. For a disagreement on the weighted
frame of job 6, the conclusion retains the earlier GKR alternatives,
a batch root or the subsequent WHIR alternatives for this execution.
No premise requires an honestly generated packet.

* `DenseReceived` decomposes a successful replay through the first
  update and reconstructs that replay. `DenseBaseError` and
  `DenseFirstRound` keep the actual first two paid draws, 328 opening
  occurrences and the 23-variable state. `DensePrefixError` carries a
  frame discrepancy into the same session.
* `DenseAffineBase` and `DenseBaseLoss` compare against the serial
  transform of a physical job. With agreeing leaves, the error
  polynomial has degree at most one. A nonzero such polynomial has
  at most 729 hitting residue tuples. A different initial commitment
  is a separate case. If the commitment matches, disagreement needs
  a concrete path conflict. `DenseWireBase` proves equality of the
  two correction polynomials on agreement. Degree above one identifies
  a nonzero coefficient and a specific different leaf.
* `DensePathWidth` and `DenseTapeCut` recover the consumed words and
  every leaf from the round, ordered addresses and opening prefix.
  This includes deferred siblings, stack reuse and duplicate leaves.
  No later suffix, hash values or fresh field are needed to locate
  the leaves. The base case agrees with the producer's height plan.
* `DenseQueryError` and `DenseWireShift` compute the polynomial from
  the received data, including when the reference commitment differs.
  Its constant term is the error before the correction and its linear
  coefficient is the outside error. The coefficient at draw number
  plus two is that occurrence's folded error. The degree is at most
  one exactly when every such error vanishes. Evaluation at the
  recorded fresh field gives the next error.
* `DenseWireFlow` follows the nonzero discrepancy through the remaining
  schedule without a reference tree assumption. Each update either
  hits a root for its received polynomial or retains an error.
  `DenseLastCheck` proves that an incorrect final affine message has
  at most one agreeing index. For each of the 23 actual draws, the
  opened value agrees exactly when the index belongs to that set.

The [standalone inspector](inspect_app_standalone_whir.lean) compares
the projection with authentication for all 594 leaves, checks each
cursor and the untouched suffix, and tests repeated-address offsets
on both sides of the multiproof threshold. The repeated-address test
uses marked data to check offsets only.

**Remaining boundary.** The correction identity holds on the finished
wire. The wire can depend on the fresh response. Counting roots of a
fixed polynomial gives no probability bound for a polynomial selected
after that response. Pricing requires a causal, authenticated view or
another justified comparison across tables. The earlier GKR events,
WHIR proximity and terminal agreement events still require soundness
accounting. The Lean checker consumes supplied logs. Equivalence to
deployed verification, complete execution coverage and the concrete
hash and Fiat–Shamir comparison remain open. No numerical credit or
production security level follows from this section.

#### CPU coefficient conversion and the forward transform

`NativeWorkAppDenseColumnRun.caller` equates the complete modeled
base call using the computed columns with the call using direct
interpolation. This is function equality before selecting an ordinary
hash table. It covers unsuccessful results and preserves the modeled
ordered request log, including repeats. Both sides use the same caller
and storage policy. A separate storage policy can revisit hashes.

* `DenseStride`, `DenseInterleave` and `DenseFused` prove that descending
  subtraction sweeps put the coefficient for each monomial at its
  little-endian exponent. The two-stride radix-4 sweep computes the
  same values, including the subtraction from the updated third lane.
* `DenseBitPlane`, `DenseButterfly` and `DenseWeave` derive the
  natural-order result after bit reversal, the sum and weighted
  difference butterflies and repeated doubling of the lane distance.
  One bit-reversed twiddle table serves every stage. `DensePairMap`
  proves disjointness, bounds and coverage for the lane addresses,
  and identifies the four values in the fused sweep.
* `DenseScaling` and `DenseOffsets` handle the two 4,096-entry
  power tables, the offset-one copy and the concrete BabyBear roots.
  `DenseSerialFFT` proves equality on every addressed row, every
  raw gather and serialized leaf, and the modeled commitment call.
  `DenseColumnRun.generated` carries this substitution through the
  base update and five subsequent generated quadratic messages under
  the same GKR and work-return premises as `DenseCosetChain.generated`.
* `DenseDirectPair.actual` relates direct high-variable elimination to
  both transformed values at each legal draw. The last low-variable
  interpolation uses opposite signs. The check requires neither
  coefficient conversion nor a twiddle table.

The source path starts at `commit_trace_part` and
`WorkStealingBackend::lde_multiple_polys_from_hypercubes`. The planner
uses the serial radix-4 conversion per column when 32 × 8 exceeds
the worker core count. Otherwise it uses a parallel conversion.
Four-byte base elements take the flat grid of serial coset transforms.
The source pins include the planner, conversion, scaling, transform,
twiddle and field sources. These pins establish file identity.

The test-only `transform_order` check compares the scalar and radix-4
conversions with a sparse known coefficient vector. It checks every
output against direct interpolation for both cosets at heights 5, 6,
10 and 11. On the registered standalone job `through_base_openings`
also checks both offsets of the first and last draw in each coset
against original rows in all 32 physical columns, 256 field values
on this input. It retains the full two-storage-path comparison.

These are mathematical transform proofs and executable regression
checks. Equivalence to every Rust buffer mutation, worker schedule,
field operation and compiled execution remains open. The two versions
of the same modeled caller agree pointwise. This does not establish
production-wide all-table simulation or coverage of arbitrary accepted
packets. The later protocol, comparison, deployment and exception
obligations below remain in force.

#### From reference coset evaluations to the next five folds

`NativeWorkAppDenseCosetChain.generated` starts with the registered job, the
earlier GKR return and successful batch, first fold, outside and base
query searches. It constructs the initial commitment from the same job.
There is no input column oracle, base opening payload, claimed equality
for the updated fold or successful verifier run among its hypotheses.

* `DenseReference` evaluates each of the 32 physical columns over the
  base field. At row `x` of coset `c` the first coordinate is
  `g^(2*(2*x+c))` where `g = Whir.generator`, the square of the
  configured root. Subsequent coordinates are successive squares.
  The output is one canonical Montgomery word per entry.
* `DenseAbscissa`, `DenseParity`, `DenseEncoded` and `DenseBaseEval`
  give the two points for index `i` as `z = g^(2*i)` and `-z`.
  The two rows in coset `i%2` are `i/2` and `i/2+2^23`. The dot
  products and the verifier's inverse and half constants recover the
  bound table at the 23 coordinates starting at `z²`. Every opening
  error vanishes individually, including repeats and zero challenges.
* `DenseBalance`, `DenseCarry` and `DenseHolds` account for the outside
  value and prove the updated claim equals the evaluation with the
  329 accumulated terms. The six transmitted words are read back
  through the verifier's field decoder.
* `DenseContinuation` and `DenseSequence` generate the quadratic
  messages in order and run a concrete 19-bit work search for each.
  `DenseUniform` and `DenseSplice` show that appending the future
  verifier streams preserves the computed base result. Given five
  successful steps of this generator, `DenseFive` and `DenseCosetChain`
  prove the verifier reads the base update and five folds in sequence.
  It consumes 100 additional proof words, advances the prior count to
  99 and retains 329 terms with 18 variables. The final claim is for
  the table folded at those five derived challenges.

The existing `--base-storage` inspection also checks constant, linear,
quadratic, cubic and complementary linear inputs at every draw and five
boundary indices. It checks swapped offsets, zero and unit challenges.
It replays the next five **recorded** messages with matching transcript
actions, reads and requests through word 68,898 and rejects twenty
single-word edits. This extends the earlier 68,798 **generated** words
on the same standalone job. The three recordings share one input.

The reference calculation does not establish correspondence with every
Rust FFT or worker execution. The five new recorded messages have not
been regenerated from the full production tables here. Later openings,
coverage for arbitrary verifier acceptances, all-table execution,
concrete hash and Fiat–Shamir comparisons, deployment correspondence and
exception rates remain separate obligations. These results give no new
production security level or work credit.

#### Total base openings and the two CPU storage paths

[Frontier](proofs/NativeWorkAppDenseFrontier.lean) tracks each pending
left sibling on the path of the current query. [Climb](proofs/NativeWorkAppDenseClimb.lean)
proves that advancing a level, consuming a saved node or deferring
to the next query preserves that condition. [Total](proofs/NativeWorkAppDenseTotal.lean)
proves successful assembly for **every** sorted list of in-range
reference branches with canonical 64-word leaves. Consecutive equal
addresses retain their leaves and share a single authentication path.

[HeightPlan](proofs/NativeWorkAppDenseHeightPlan.lean) computes the
sibling count from the addresses alone. [BaseReady](proofs/NativeWorkAppDenseBaseReady.lean)
proves the stack clears and the caller emits the prescribed length
on every ordinary table when the query packet is present. Missing
packets retain the prefix. A packet with S transmitted siblings has
20,992 + 8S payload words. S is at most 6,560.

[Gather](proofs/NativeWorkAppDenseGather.lean) starts with two cosets
of 32 columns, each with 2²⁴ field evaluations. It proves the row and
column selection, the transpose from offset order to wire order and
its inverse. [BaseComplete](proofs/NativeWorkAppDenseBaseComplete.lean)
combines those results with the registered caller. It derives the cap,
assembly, next cursor and successful first update from the canonical
evaluations, the earlier GKR result and the work returns. This
discharges the assembly and supplied-cap premises of BaseTransfer
at this interface. It does not prove correspondence of the inputs
with the physical witness or FFT.

The registered standalone replay chooses Standard with packing zero.
The CPU storage selector keeps both cosets in memory. The independent
reference uses coset recomputation. [Revisit](proofs/NativeWorkAppDenseRevisit.lean)
records a logical rebuild of eight height-20 trees per touched coset.
Each contributes 16,777,208 additional hash visits. On the same
ordinary table these visits add no new exposed words.
[Region](proofs/NativeWorkAppDenseRegion.lean) proves that the
visited roots cover every requested sibling, including draws that
only touch one coset. The counts describe the reference traversal.
They do not measure invocation order or the number of physical hash
instructions in each backend.

Run the base openings test below with a new output directory on the
dedicated CPU host. It now materializes the unpacked commitment
using the work-stealing backend before rebuilding with the coset
implementation. The two paths must agree on the cap, indices, leaf
values and complete sibling paths before sorting. Then run the
extended reader in the Lean directory.

```sh
lean -j1 --run ../syscoin/inspect_app_standalone_generated.lean --base-storage \
  "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE" "$FF09_CAUSAL_DIR"
```

On the registered input both implementations matched at all 328
addresses. The reader checked the 20,992 words in draw order and each
per-leaf sibling count. A separate control with a single address
repeated 328 times retained 328 leaves and transmitted 20 siblings.
This is evidence for one input and one component. Full prover and
deployed verifier correspondence, cryptographic reductions and the
numerical security claim remain conditional.

#### Generating and reading the base openings

[Depot](proofs/NativeWorkAppDenseDepot.lean) evaluates the base forest
of sixteen height-20 trees on one ordinary table. Given 64-word leaves,
the 33,554,416 visits determine the cap and every in-range node.
This is a logical traversal. The lookup function specifies a stored
node by its value in that traversal. The proof of journal coverage
projects a matching subcomputation for each such address.
[Retrieval](proofs/NativeWorkAppDenseRetrieval.lean) indexes all twenty
siblings using the physical leaf address. [Supply](proofs/NativeWorkAppDenseSupply.lean)
checks complete paths against the cap, including untransmitted nodes.

[BaseCall](proofs/NativeWorkAppDenseBaseCall.lean) installs the cap as
the initial commitment before drawing any queries. The adaptive
caller retains the tree and query journals on every exit.
[Pruning](proofs/NativeWorkAppDensePruning.lean) emits the selected
words using only stored data and heights. It introduces no hash read.
The finite-table conservation result covers this composition, including
stops. It assigns no credit for repeated addresses or hash visits.

[Ascent](proofs/NativeWorkAppDenseAscent.lean) and
[Leaf](proofs/NativeWorkAppDenseLeaf.lean) show how guarded assembly
handles deferred paths, cached siblings and duplicate leaves.
[Shipment](proofs/NativeWorkAppDenseShipment.lean) proves that
successful assembly supplies exactly the input consumed by the
opening reader. [Manifest](proofs/NativeWorkAppDenseManifest.lean)
identifies each consumed leaf with the corresponding producer data.
[BaseArrival](proofs/NativeWorkAppDenseBaseArrival.lean) gives the correction
equation. [Landing](proofs/NativeWorkAppDenseLanding.lean) constructs
the first update with both work records and arbitrary trailing data.

[BaseTransfer](proofs/NativeWorkAppDenseBaseTransfer.lean) ties that
update to the registered caller at the concrete hash. It requires the
earlier GKR and worker results, the initial commitment of the supplied
leaves and successful guarded assembly. The next verifier cursor is
9,454 plus the emitted payload length. There are 329 correction terms,
one outside evaluation and 328 ordered occurrences.

Use a fresh output directory, the same registered 5757 inputs and a
dedicated CPU host. The test expands all 32 physical columns.

```sh
cargo test --locked -p prover --lib gkr::prover::dimension_reduction::app_reduction::causal::through_base_openings -- --exact --ignored --nocapture --test-threads=1
test -f "$FF09_CAUSAL_DIR/complete"
cmp -n 275192 "$FF09_CAUSAL_DIR/base.le32" "$FF09_STANDALONE/proof.le32"
cd cs_formal_verification/lean
lean -j1 --run ../syscoin/inspect_app_standalone_generated.lean --base-openings \
  "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE" "$FF09_CAUSAL_DIR"
```

The CPU test rebuilt the initial cap and opened both cosets. It
interleaved two offsets per column and selected siblings using sets
of occupied nodes. All three recordings of the same input matched
through 68,798 words. The payload contained 328 leaves of 64 words and
4,794 siblings of eight words. The Lean inspector matched both work
records, the 329 terms by count, and the next recorded claim. It also
checked a consistent duplicate, rejected inconsistent duplicates and
detected an altered omitted sibling even when the emitted proof stayed
unchanged.

This checks one standalone component. Physical column and FFT
correspondence for arbitrary jobs, totality of guarded assembly on
every honest tree, complete execution and scheduler coverage, later
rounds, the fixed-hash comparison and deployed verifier equivalence
still require separate evidence. The security budget is unchanged.

#### Generating the base query draw

[Contest](proofs/NativeWorkAppDenseContest.lean) starts the fifth
search with the seed derived from the outside evaluation. The global
ticket offset and later scheduling policy are inputs. For every policy
and ordinary table, a returned report has a passing digest from an
actual full read of its winning key. The driver retains reads on
invalid commands, exhaustion and early stops. A join or a digest
without the report gives no query output. No minimum or successful
probe is assumed for a sentinel value.

[Race](proofs/NativeWorkAppDenseRace.lean) replays erased choices at
their original ticket numbers, recomputing each response before it
checks the recorded observation. Its online parser and the complete
signal list give the same result.
[Measures](proofs/NativeWorkAppDenseMeasures.lean) derives the number
of reads from the scan, including incomplete work. Each issued probe
adds one observation and each verification adds one full read.
[QueryCall](proofs/NativeWorkAppDenseQueryCall.lean) composes the
physical prefix, reference tree and query on the same ordinary table.
The mass calculation uses distinct coordinates across the whole run.
The seeded calls still use the specified chaining implementation.

[Squeeze](proofs/NativeWorkAppDenseSqueeze.lean) uses the winner as
block zero, makes 30 further ordinary reads, then draws the correction
challenge from a fresh hash of all eight words of the last block.
[Packing](proofs/NativeWorkAppDensePacking.lean) proves bit-by-bit
agreement of the two-word verifier window with the little-endian
stream. The 328 indices of 24 bits use words 1 through 246. Word 247
is padding for these indices but still enters the fresh hash.
[Shuffle](proofs/NativeWorkAppDenseShuffle.lean) proves the base
coset and leaf permutation and stable ordering of repeated indices.

[Unpack](proofs/NativeWorkAppDenseUnpack.lean) constructs the two
nonce words and both read records with arbitrary trailing data.
[BaseReturn](proofs/NativeWorkAppDenseBaseReturn.lean) ties the
registered job to this reader under the earlier success conditions.
[Selected](proofs/NativeWorkAppDenseSelected.lean) exposes the
remaining opening loop and relates accepted openings to the shift
polynomial. It preserves the original exponent for every occurrence,
including equal indices, without dividing by the challenge.

Use a new, empty output location for each run. The test requires
the registered 5757 inputs and a dedicated CPU host as above.

```sh
cargo test --locked -p prover --lib gkr::prover::dimension_reduction::app_reduction::causal::through_first_queries -- --exact --ignored --nocapture --test-threads=1
test -f "$FF09_CAUSAL_DIR/complete"
cmp -n 37816 "$FF09_CAUSAL_DIR/query.le32" "$FF09_STANDALONE/proof.le32"
cd cs_formal_verification/lean
lean -j1 --run ../syscoin/inspect_app_standalone_generated.lean --first-queries \
  "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE" "$FF09_CAUSAL_DIR"
lean -j1 --run ../syscoin/inspect_app_query_workers.lean \
  "$FF09_STANDALONE" "$FF09_CAUSAL_DIR"
```

Rust generated 9,454 words without reading the proof. Three recordings
of the same input agreed. The native bit iterator and byte decoder
agreed on all 328 indices. They happened to be distinct. A separate
test covers duplicate indices. The Lean reader checked 372 read words,
19 action words and the cursor advance from 56 to 89. It rejected
31 mutations and four truncations and preserved three suffixes.

For the first recording the worker inspector replayed the interval
[7,828, 4,060,621) from the generated seed. Lane zero issued 1,048,576
probes and lane one issued 977,802. Only lane one passed, at nonce
1,960,841. The 2,026,378 probes include 65,536 more than a serial
count through that nonce. Including the full verification and the
31 continuation and fresh reads gives 2,026,410 observations for this
stage. These are occurrence counts. They give no numerical security
credit. The inspector stops at the report and checks it against the
start and event files. Authenticity and completeness of captures,
general scheduling correspondence, GPU execution and the generation
and binding of all openings remain separate obligations.

#### First intermediate commitment and outside evaluation

[Mobius](proofs/NativeWorkAppDenseMobius.lean) relates the two fold
formulas. The coefficient at index `i` combines coefficients `2i`
and `2i+1`. Evaluations use the same two indices, interpolating
between the two values. The transform commutes with the fold for
every challenge. Evaluating the resulting coefficients by Horner's
rule agrees with interpolation at successive squares of the point.

[Stripes](proofs/NativeWorkAppDenseStripes.lean) defines the 32
coefficient slots in a reference leaf. The low five bits select the
slot, and the other 18 bits select powers of the query point. The
20-bit query index and Merkle leaf position are related by inverse
permutations, including reversal of the two coset bits.
[Canopy](proofs/NativeWorkAppDenseCanopy.lean) flattens 16 digests
and proves the resulting 128 words satisfy the opening reader's
`Bound` predicate for those reference leaves.

[Branches](proofs/NativeWorkAppDenseBranches.lean) uses the same
ordinary table for the leaves and parents. This adds 1,048,576 leaf
and 1,048,560 parent observations in a logical traversal. It counts
visits, including repeated keys. [Outside](proofs/NativeWorkAppDenseOutside.lean)
composes the tree with the prefix caller and 11-bit outside work search.
The 192-word leaf input must fit the common domain. A search that
exhausts the range keeps the cap. [Boundary](proofs/NativeWorkAppDenseBoundary.lean)
factors the actual update reader at the next query draw.
[Handoff](proofs/NativeWorkAppDenseHandoff.lean) connects the concrete
successful branch to the generated words, reference tree, outside
evaluation and journal size, under the preceding GKR and worker premises.

With the same registered inputs and a fresh absolute `FF09_CAUSAL_DIR`,
run from the repository root on the CPU host.

```sh
cargo test --locked -p prover --lib gkr::prover::dimension_reduction::app_reduction::causal::through_first_outside -- --exact --ignored --nocapture --test-threads=1
test -f "$FF09_CAUSAL_DIR/complete"
cmp -n 37808 "$FF09_CAUSAL_DIR/outside.le32" "$FF09_STANDALONE/proof.le32"
cd cs_formal_verification/lean
lean -j1 --run ../syscoin/inspect_app_standalone_generated.lean --first-outside \
  "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE" "$FF09_CAUSAL_DIR"
```

The Rust test checked all 8,388,608 folded evaluations using the
inverse transform. It built the first intermediate commitment with the
test entry point to the CPU kernel, full-round tree, expansion factor
four, 32 values per leaf and 16 digests. The outside value agreed
between coefficient evaluation and interpolation of the original rows.
On the registered input the nonce was 736. All three recordings of
that input matched through word 9,452. The Lean inspector checked the
generated cap, nonce and value against the original records, read the
worker answer, rejected eight word changes and three truncations and
preserved the three appended suffixes.

The executable check reads the Rust cap. It does not evaluate the
full Lean reference tree. Equivalence of the optimized transforms,
leaf conversion and commitment to that tree remains open, as does
correspondence with the executed hash observations. The count of
tree visits is separate from transcript replay. Neither is a
numerical security credit. The 21-bit query search, openings and
subsequent messages remain beyond this producer.

#### Generating and reading the first WHIR fold

[Mixing](proofs/NativeWorkAppDenseMixing.lean) distributes the weighted
claim over the 32 physical columns, for any batch challenge.
[Parabola](proofs/NativeWorkAppDenseParabola.lean) constructs the
three constant-first coefficients from the two suffix interpolations.
The same formula treats every additional point independently and
retains duplicates. [Midpoint](proofs/NativeWorkAppDenseMidpoint.lean)
proves the native Montgomery encoding of one half and recovers the
quadratic from samples at zero, one and one half.

[Harvest](proofs/NativeWorkAppDenseHarvest.lean) obtains the digest
and winner from the serial worker's public signals. It counts the
failed probes, winning probe and final digest read. Exhaustion has
no winning digest. [Proposal](proofs/NativeWorkAppDenseProposal.lean)
executes the GKR producer, batch and first fold search on one ordinary
table with fixed seeded chaining. Its all-table conservation result
includes early stops. After a batch win, the 18-word message is fixed
before the 7-bit work search starts. An exhausted fold search leaves
9,314 words and retains its observations.

[Opening](proofs/NativeWorkAppDenseOpening.lean) starts from the
generated GKR layer at word 9,294. [Insertion](proofs/NativeWorkAppDenseInsertion.lean)
constructs the claim, commitment and work records with arbitrary
suffixes. [Connection](proofs/NativeWorkAppDenseConnection.lean)
proves that on the concrete hash path, for valid top words and lead
length, a completed GKR run and both successful searches, the batch
and fold readers accept the generated continuation. The resulting
claim equals the interpolation on the folded table with its updated
scale. The first fold leaves 23 coordinates, proof position 9,316
and read count 54. The continuation theorem constructs its own
records. The executable comparison below uses the recorded ones.

Use the same registered inputs as the batch reconstruction and a
fresh absolute `FF09_CAUSAL_DIR` on a CPU host. The test generates
the prefix before comparing with the saved component.

```sh
cargo test --locked -p prover --lib gkr::prover::dimension_reduction::app_reduction::causal::through_first_fold -- --exact --ignored --nocapture --test-threads=1
test -f "$FF09_CAUSAL_DIR/complete"
cmp -n 37264 "$FF09_CAUSAL_DIR/folded.le32" "$FF09_STANDALONE/proof.le32"
cd cs_formal_verification/lean
lean -j1 --run ../syscoin/inspect_app_standalone_generated.lean --first-fold \
  "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE" "$FF09_CAUSAL_DIR"
```

For the registered family 255 run the CPU kernel agreed at all three
samples and the regenerated fold nonce was 159. Lean used the Rust
suffix evaluations, recovered the packet, ran the serial search and
checked the emitted claim and folded evaluation. Six word changes and
four truncated streams failed under the original records. Three
recordings of this same input agreed through word 9,316.

The physical job and external challenges remain inputs. These checks
do not establish general Rust or GPU equivalence, generation of the
next commitment or subsequent WHIR messages, or a bound on accepting
a false statement. The all-table model fixes the seeded function.
The remaining hash comparisons, deployment correspondence and
quantitative exception accounting are separate obligations.

#### Generating the standard layers and launching batching

[Vectors](proofs/NativeWorkAppDenseVectors.lean) aggregates the two
endpoints and the product of the slopes in constant-first Horner
order. Each child is interpolated separately before multiplication.
[StandardSteps](proofs/NativeWorkAppDenseStandardSteps.lean) emits
the cubic before deriving its challenge and preserves the preceding
messages on either divisor stop. [Packets](proofs/NativeWorkAppDensePackets.lean)
recovers every raw limb. [Hierarchy](proofs/NativeWorkAppDenseHierarchy.lean)
connects the physical window expressions to the gate list and verifies
the middle gather order `[1,3,5,7,0,2,4,6]`.

[Seal](proofs/NativeWorkAppDenseSeal.lean) checks the terminal equality
and the next weighted claims. [Passage](proofs/NativeWorkAppDensePassage.lean)
advances through the three additional layers with the fixed chaining
function. [Launch](proofs/NativeWorkAppDenseLaunch.lean) composes this
producer with the previous header and product caller. On a stop it
retains the prior ordinary observations and does not launch another job.
Otherwise it starts the 11-bit serial search from the generated seed
on the original table. The count includes repeated keys, stopped paths
and search exhaustion. The physical dot product uses the first 32
claims for any batch challenge. The two virtual address values remain
in the checked terminal packet.

| Input gates | Cubic words, half-open | Terminal words, half-open |
| --- | --- | --- |
| 2 | [7290, 7866) | [7866, 7890) |
| 4 | [7890, 8466) | [8466, 8514) |
| 8 | [8514, 9090) | [9090, 9294) |

Use the same inputs and CPU host as for the product reconstruction.
Choose another fresh absolute `FF09_CAUSAL_DIR`. The following test
also generates the product checkpoint and prefix. It does not open the
saved component. Run from the repository root.

```sh
cargo test --locked -p prover --lib gkr::prover::dimension_reduction::app_reduction::causal::through_batch -- --exact --ignored --nocapture --test-threads=1
test -f "$FF09_CAUSAL_DIR/complete"
cmp -n 37184 "$FF09_CAUSAL_DIR/batched.le32" "$FF09_STANDALONE/proof.le32"
```

From `cs_formal_verification/lean` with the checked modules on `LEAN_PATH`,
check the generated body against the verifier and recorded observations.

```sh
lean -j1 --run ../syscoin/inspect_app_standalone_generated.lean \
  "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE" "$FF09_CAUSAL_DIR"
```

On the registered input the independent Rust producer reproduced
9,296 words including the nonce 3007. The Lean inspector uses the Rust
body and the original requests, reads and actions. The batch consumes
20 work record words and 11 draw record words. A truncated 30-word
record fails. Changing any of nine selected words also fails with the
recorded actions held fixed. These checks exercise deterministic
correspondence for this input. They do not identify every dispatched
Rust operation with the Lean producer, derive the original job from
execution or generate the remaining WHIR messages. Security accounting
for arbitrary accepted receipts remains conditional.

#### Constructing the twenty standalone product layers

[Window](proofs/NativeWorkAppDenseWindow.lean) computes both family 255
columns from the physical job, eight top address words and seven supplied
Ext6 challenges. The row theorem connects these values to the compiled
gate evaluations under the capture check. It needs no separate equality
premise for those two columns. It still takes the job and challenges as
inputs. It does not derive the job from VM execution.

[Origin](proofs/NativeWorkAppDenseOrigin.lean) builds the two sixteen-value
slices and both claims. [Children](proofs/NativeWorkAppDenseChildren.lean)
preserves the read-even, read-odd, write-even, write-odd order as each
low coordinate is fixed. [Moments](proofs/NativeWorkAppDenseMoments.lean)
computes the weighted endpoints and leading term over the remaining
Boolean coordinates. [Cubic](proofs/NativeWorkAppDenseCubic.lean) proves
the resulting four coefficients give the required polynomial at every
field point. Recovering the second endpoint from a normalized claim
requires a nonzero previous weight and a nonzero current coordinate.

[Steps](proofs/NativeWorkAppDenseSteps.lean) checks the raw round and
terminal equalities for the generated messages. Each proposal precedes
its custom-IV challenge. [Stages](proofs/NativeWorkAppDenseStages.lean)
carries the result across the splits. On an attempted division by zero
the model returns the preceding messages with an explicit reason. Rust
uses `expect` at the inversions in `lsb_backward.rs` and
`gkr/sumcheck/mod.rs`. The modeled stop represents the boundary before
that message. It does not attest to the actual panic or recovery path.

[Causal](proofs/NativeWorkAppDenseCausal.lean) starts at the header and
uses one ordinary hash table, recomputing the fixed seeded function on
the changing inputs. All paths, including early stops, retain their
ordinary observations. A full path has 27 observations, 270 cubic and
20 terminal messages, and reaches word 7,290 with a 24-coordinate
claim for the first standard layer. The log counts observations even
when two keys coincide. The exact table count uses distinct exposed
word positions. This construction covers the honest product producer.
The discrepancy events for arbitrary verifier inputs remain separate.

On the isolated CPU host set `FF09_CAUSAL_DIR` to a fresh absolute
path. Use the registered application, columns, full caps and standalone
capture from the earlier steps. Run the two Rust tests from the repository
root with the same pinned toolchain and test profile.

```sh
t=gkr::prover::dimension_reduction::app_reduction::causal
cargo test --locked -p prover --lib "$t::controls" -- --exact --test-threads=1
cargo test --locked -p prover --lib "$t::produce" -- --exact --ignored --nocapture --test-threads=1
test -f "$FF09_CAUSAL_DIR/complete"
cmp -n 29160 "$FF09_CAUSAL_DIR/prefix.le32" "$FF09_STANDALONE/proof.le32"
```

Run the inspector from `cs_formal_verification/lean` with the checked
modules on `LEAN_PATH`.

```sh
lean -j1 --run ../syscoin/inspect_app_standalone_causal.lean \
  "$FF09_APP_OUTPUT" "$FF09_ALL_CAPS" "$FF09_COLUMN_OUTPUT/255.le32" \
  "$FF09_CAUSAL_DIR/checkpoint.le32" "$FF09_STANDALONE"
```

The test-only Rust producer checks the two full columns and all
33,554,400 adjacent products. It uses the production normalization and
transcript routines and compares each coefficient packet with the
direct three-value construction. It reads no proof. The Lean inspector
recomputes both checkpoint values at blocks 0, 3, 4, 75, 3967 and 4095,
then regenerates eight layers from all 4,096 checkpoint values per side.
It reads the proof only to compare the first 1,962 words. A separate
one-layer control changes the ordinary table and checks an early stop.
The three compared captures share the same registered input.

The full 20-layer Lean statement is general. The executable Lean test
uses a checkpoint to limit replay cost. A full refinement of the Rust
dispatch, physical row extraction, the subsequent three standard
layers and WHIR production remain open. No new rate for exceptions,
fixed hashing or Fiat–Shamir follows from these checks.

#### Lookup through the first batching challenge

[Journal](proofs/NativeWorkAppDenseJournal.lean) composes calls on one
ordinary hash table. A return value can determine the next call.
The record retains the ordered partial and full reads even on a stop.
Agreement on the distinct observed words is necessary and sufficient
to reproduce the complete result and record. For a footprint of size
`w` on a domain of `M` word positions, each realized path has exactly
`(2^32)^(M-w)` completions. Summing these counts gives every original
table exactly once. The grouping theorem allows an arbitrary predicate
on the realized paths, including rejection or exhaustion.

[Cascade](proofs/NativeWorkAppDenseCascade.lean) implements seeded
absorptions with the eight input words as the BLAKE2s chaining value.
Only the payload enters the message. The seeded function is held fixed
and recomputed as inputs change. The ordinary hash table determines
the continuations. At the concrete hash the instrumented version equals
the original transcript. The 366 absorptions require 23 ordinary
continuation reads. Viewing a coefficient digest costs no ordinary read.

[Lookup](proofs/NativeWorkAppDenseLookup.lean) starts at a supplied
seed or the ordinary hash of the 178-word header. Its zero-bit serial
lookup always picks nonce zero. The fixed-body experiment checks the
two lookup nonce words and the availability of 9,156 payload words
before starting the continuation. These are coupling checks. A mismatch
leaves the original lookup probe and final digest in the record. It
does not imply that a verifier checking a supplied nonce rejects it.

The 11-bit serial job receives the derived seed. It has no input for
the claimed batching nonce or any later proof word. For a winner at
zero-based nonce `n`, there are `n+29` ordinary observations including
the header. Exhaustion costs `L+27`, with `L = 2^64-2` candidate issues
and no final digest for that job. Repeated keys keep their positions
and share the observed words. Each job here uses its own local ticket
origin. The absolute wire positions are a separate check below.

[Header](proofs/NativeWorkAppDenseHeader.lean) proves that the first
header adds exactly eight distinct words when `extra ≥ 168` on the
original table. Swapping the header answer with an external digest
preserves all fixed-seed continuation results. For any terminal test,
the count with the table-derived header, multiplied by the number of
digests, equals the sum of the fixed-seed counts over every digest.
The version with a supplied seed works for all `extra`. The averaging
identity requires room for the header in the original domain.

[Ordered](proofs/NativeWorkAppDenseOrdered.lean) and
[Arrival](proofs/NativeWorkAppDenseArrival.lean) derive serial minimality,
counts and hits from a complete accepted worker stream. The verifier's
work predicate alone checks only the submitted nonce. In
[BatchReturn](proofs/NativeWorkAppDenseBatchReturn.lean), `coupled`
relates both autonomous results to the checked tape and recovers the
batching seed, ordered read and action prefixes, and the 32 weights
derived from the winning digest. The count is for matching this fixed-body
experiment. It gives no new soundness allowance.

The [paired inspector](inspect_app_standalone_pair.lean) takes the same
three inputs as the standalone driver. It reads 9,294 proof words,
computes the batch job, then opens the complete tape and comparison
logs. It does not read the component worker records. The registered
component returned nonce 3,007 after 3,008 batch probes, with 3,036
ordinary observations. The comparison checked 517 GKR reader words
and 16,944 action words. Synthetic controls exercise early termination,
repeated continuation inputs, and a reused work key with a second job
that either accepts nonce zero or proceeds to nonce one.

**Scope.** The view, external memory challenges and proof body are
fixed inputs. This does not derive the producer's later messages from
the witness under changed earlier answers. The remaining launches,
full production execution and verifier correspondence, concrete
comparison rates and numerical residual bounds remain open. The
preceding fixed-plan count and this experiment overlap and cannot
be added as independent charges.

#### Parallel work on every table

The model covers one deterministic two-worker launch at 17 to 32 work
bits. Its inputs are the seed, width, launch position, job index and
a public scheduling policy. A policy can use earlier notices and the
visible worker state. It has no interface to pending hash answers. Fix
the policy, including any external scheduling randomness, before varying
the table. The realized order can still change after a completion.

- [Locks](proofs/NativeWorkAppDenseLocks.lean) maintains the correspondence
  between busy lanes and unique live tickets. [Enabled](proofs/NativeWorkAppDenseEnabled.lean)
  proves that the public lane phases identify exactly the admissible worker
  commands. Either of two pending tickets may complete first.
- [Notices](proofs/NativeWorkAppDenseNotices.lean) reconstructs this state
  from public notices. An issue installs a blank word and flag. Completion
  discloses the actual result for that ticket.
- [Rank](proofs/NativeWorkAppDenseRank.lean) charges each poll, issue,
  completion and publication. Every permitted step strictly decreases the
  sum over the lanes. [Caller](proofs/NativeWorkAppDenseCaller.lean)
  proves finite termination on every shared table. Finalization always
  reads all eight digest words, including on a rejected result.
- [Minimum](proofs/NativeWorkAppDenseMinimum.lean) proves that a
  nonsentinel result is a passing candidate and every smaller nonce
  was issued and failed. All public policies agree on the final digest
  input and outcome. They can differ on which losing candidates they
  issue. The two lanes cover complete blocks of 65,536, so the search
  domain ends at `2^64 - 131072` exclusive. This leaves 131,070 nonces
  below the serial limit outside the parallel domain.
- [Pump](proofs/NativeWorkAppDensePump.lean) implements a loop that
  retains the current pool for policies using only its public view and
  tick. Its result agrees with the full driver for every table.
  [Bill](proofs/NativeWorkAppDenseBill.lean) proves that the issued
  keys within one launch are distinct and their number is the sum of
  lane counts. The final digest adds seven word cells for a winning
  probe and eight for the unissued sentinel. The count of matching
  assignments uses the original finite table.
- [Correspond](proofs/NativeWorkAppDenseCorrespond.lean) links this
  result to every parallel job in an accepted worker stream. Replacing
  its scheduling choices by any public policy preserves the checked
  winner and digest for the same concrete launch. Recompute the lane
  counts for the chosen policy.

The symbolic bound of 36,893,769,622,395,551,749 fuel units includes the
stop check. This is a natural-number bound. Absolute event positions can
exceed the audit codec's 64-bit ticket field. Exhaustion leaves the
sentinel `u64::MAX`. The model follows the verification read and threshold
check in [the transcript](../../transcript/src/blake2s.rs), keeping both
possible outcomes. An accepted sentinel supplies no issued winning probe.
Neither an exhaustion rate nor an exception allowance follows from these
results.

After preparing the registered inputs, the following command runs the
28 parallel launches with a fixed alternating policy. It obtains seeds
and widths from verification of the standalone proof and compares the
derived winners and digests. It never reads the component's worker start,
event or observation files. Optional trailing job indices select a subset.

```sh
cd cs_formal_verification/lean
lean --run ../syscoin/inspect_app_standalone_parallel.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE"
```

The driver checks below also vary 256 scheduling patterns and exercise
both outcomes at the exhaustion boundary. They start the latter tests
at the last eligible candidates. The full-range proof is by induction.

**Production boundary.** This covers the controlled interleaving model
for a supplied launch. The actual Rust scheduler, timing and atomic
observations still need correspondence evidence. An observed execution
does not identify a fixed policy valid across tables. Adaptive production
of the launch inputs, cross-job key reuse, other prover paths, concrete
hash comparison and the numerical residual bounds remain separate.

#### Serial correspondence with the observation file

[SerialWire](proofs/NativeWorkAppDenseSerialWire.lean) proves when a
completed serial run can round trip through the existing observation
codec. For launch position `a`, search index `s` and endpoint `n`,
the necessary and sufficient conditions are

- `n < 2^64 - 2` so there is a first hit,
- `2*s + 1 < 2^32` for both event indices, and
- `a + 2*n + 1 < 2^64` for the last absolute issue ticket.

A matching segment occupies exactly `64 + 40*(n+1)` bytes. With the
first launch at position zero and index zero, every such endpoint below
`2^63` fits. A later endpoint cannot be encoded. In particular a full
serial exhaustion is a mathematical run outside the codec's range.
The encoder rejects oversized tickets. This result concerns field
widths only. Memory availability and runtime execution remain separate.

In addition to the independent-position checks below,
[`check_standalone_driver.lean`](check_standalone_driver.lean)
uses the parallel lane reports to locate serial byte ranges. It checks
all eight serial segments at their actual observation positions against
the autonomous caller, including the 8,766 serial records across all
segments. It also exercises the largest valid ticket and two oversized
tickets. The locator skips parallel ranges. Use the full streaming
inspector below to verify every event in the recorded order.

On the registered two-core CPU capture with 13,497,349 probes the full
streaming inspector regenerated 26,995,118 observations and matched
all 36 reports and digest reads. This executable test uses the recorded
schedule stripped of the answers. The model above covers public scheduling
policies across tables. Production extraction remains open.

#### What the serial caller determines on every table

For the single-worker branch of
[`search_pow_serial_from_prepared`](../../transcript/src/pow.rs),
[Serial](proofs/NativeWorkAppDenseSerial.lean) chooses commands from
the launch seed, work threshold, starting tick and public notices.
For a threshold of at most 16 bits, the worker issues consecutive
nonces starting at zero. Each completion releases the answer for its
own ticket. A hit leads to the full digest read and the report.

[SerialRun](proofs/NativeWorkAppDenseSerialRun.lean) proves the complete
run equation for every table, starting tick and search id. With
`L = 2^64 - 2`, at most `2*L + 4` commands are needed. One more unit
of interpreter fuel observes the stop. A first hit at index `n`
produces `n + 1` probes and one full read. If all `L` probes miss,
the search stops without joining or reporting. This models the charged
prefix through the last comparison before the Rust exhaustion panic.

[SerialScan](proofs/NativeWorkAppDenseSerialScan.lean) identifies the
ordered probes with the existing range scan and proves its recorded
prefix and optional hit. [SerialMass](proofs/NativeWorkAppDenseSerialMass.lean)
counts exactly `n + 8` distinct word cells in the successful case
and `L` on exhaustion. The count is for matching the complete
single-search trace, including private answers. Keys coincide exactly
when the eight seed words and physical nonce agree. Do not sum the
single-search counts across jobs without accounting for reuse.

The first command below also runs this controller from each serial
launch in the standalone capture. It compares the reports and digests
for all eight serial jobs and the complete event stream up to the
first parallel job. Later serial jobs use independent test positions.
The last-candidate tests start at the final eligible index. The
all-table theorem covers the entire prefix. The launch seeds still
come from verification of the supplied transcript. A full adaptive
caller, production extraction and parallel scheduling correspondence
remain open. No probability allowance or parameter changes here.

#### What the standalone worker commands determine

[Dispatch](proofs/NativeWorkAppDenseDispatch.lean) recomputes the next
candidate from the lane and its issue count. [Driver](proofs/NativeWorkAppDenseDriver.lean)
consults the same table across searches. A probe reads only word zero.
The worker sees the answer at completion. A final verification reads all
eight words before applying the work check. The bounded interpreter retains
charges on interruption, rejection and invalid commands. Fuel exhaustion
records the current state even if the last step entered rejection.

[Control](proofs/NativeWorkAppDenseControl.lean) removes recorded answers,
winners and counts from the commands. Given a completed checked stream,
the resulting commands and original launch inputs reproduce every
observation under the concrete hash. The same commands can be evaluated
on another table. They may then stop or become invalid.

[Exposure](proofs/NativeWorkAppDenseExposure.lean) counts assignments to
any finite set of raw input and word-index pairs that preserve the entire
bounded result, including its private reads. Each unobserved coordinate
has 2³² choices. [Charges](proofs/NativeWorkAppDenseCharges.lean) proves
that every full key in a completed stream also has a probe. Thus the
distinct word count equals the distinct probe key count plus seven times
the distinct full key count. Repeated keys share words even when two
searches have different work widths. This count gives no security credit.

[Gates](proofs/NativeWorkAppDenseGates.lean) tracks the batching gate,
23 folds, five outside points and six query groups in order. The separate
lookup uses proof words 136 and 137. The batching nonce uses words 9294
and 9295. [Occurrence](proofs/NativeWorkAppDenseOccurrence.lean) links
each position to the ordered job, winning issue and matching full digest.
The first eight words of each gated draw are that digest. The batching
weights use the field element from this same digest. A fresh draw between
gates does not create another worker job.

Use the same private inputs and Lean environment as above. The first
command checks short prefixes and alternate answers. The second streams
the full log and hashes every issued candidate again.

```sh
cd cs_formal_verification/lean
lean --run ../syscoin/check_standalone_driver.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE"
lean --run ../syscoin/inspect_app_standalone_driver.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE"
```

**Remaining assumptions.** The recovered launches and command order come
from one execution. Later seeds and scheduling decisions may depend on
earlier answers. Their reproduction on the observed path does not prove
that the Rust caller generates the right inputs or commands on every
table. The finite count describes a work-only interface. It supplies no
distribution for BLAKE2s, unrelated hash calls, adaptive verifier
challenges or deployed outputs. All production correspondence and
residual probability obligations remain in force.

#### Issue and winner accounting

[NativeWorkAppDenseWinners](proofs/NativeWorkAppDenseWinners.lean)
relates the reported winners to individual issuance positions.
The theorem `all_winners` recovers the 36 final digests in order.
Each has one passing issue at the same search index with the same
nonce limbs. Its first word agrees with the later full digest.
The theorem `discarded` proves the reader's subtraction is exact.
The excluded set contains one position per reported winner. Every
other issue counts, including an additional passing worker if present.
The proof counts positions even when jobs share hash inputs. It makes no independence or average-cost assumption.

### Checking the fixed-input receipt bound

[Certificates.receipt_140](proofs/NativeWorkCertified.lean) specializes the
integrated theorem to a guest input fixed before oracle play. It uses the
[13 integration checks](proofs/NativeWorkIntegrationChecks.lean), including
the exact shared budget test. All external samples remain in the denominator.

* [Chronology.scan](proofs/NativeWorkChronology.lean) checks the next key,
  read depth, pre-reply charges and final stop. Its correctness theorem
  combines the ordered reads with the reservation log. An unassigned
  trailing batch cannot be dropped. Faithful extraction of the entries
  from Rust and their hash and request bindings are still required.
* A [stopped cursor trace](proofs/NativeWorkStoppedTraces.lean) works for
  every completion agreeing on the keys read. For a table with J keys
  and A possible answers per key, a trace reading k distinct keys has
  A^(J−k) completions. [Bridge.full_iff](proofs/NativeWorkTraceCover.lean)
  checks completeness by summing these weights over distinct traces.
  A production caller still needs a complete cover or another proof of
  simulation. Replaying a single archive cannot establish it.
* [FirstVisit.fresh](proofs/NativeWorkFirstVisit.lean) derives the GKR
  exchange for frames chosen before a first reply. A probe already counts
  as a visit. [WHIR packing](proofs/NativeWorkWhirPacking.lean) reindexes
  the 159 words after the work word into 201 fields of 25 bits and 63
  spare bits. A [reversible replacement](proofs/NativeWorkExchange.lean)
  gives [conditional sampling bounds](proofs/NativeWorkWhirSampling.lean)
  for the work word, each prefix and the last six words on a
  [specific ideal table layout](proofs/NativeWorkWhirTable.lean).
  The layout requires 160 distinct word keys. A separate lane supplies
  the final draw. These coordinates must agree with the actual challenges
  in every covered case. Proximity and list bounds remain inputs.
* [TraceEvents.ideal](proofs/NativeWorkTraceEvents.lean) counts extra,
  boundary and transport events by trace weight. For local events that
  can depend on unread values, the bound must cover the residual across
  **all** completions. The checked first shift and Unified main rounds
  alone do not cover all GKR and WHIR events.
* [GuestInput.input_iff](proofs/NativeWorkGuestInput.lean) identifies the
  bounded guest relation with the serialized tape for a batch statement.
  Fixing that input, image and budget per class gives zero execution loss.
  The public comparison uses those same classes. [PublicTest.test_iff](proofs/NativeWorkPublicTest.lean)
  characterizes its full one-sided cost and permits a sequence of comparisons
  with one final rounding. No numerical BLAKE2s or Fiat–Shamir rate follows
  from this identity. The maximizing test need not be efficient.

For at most 2^144 equally weighted samples, `Certificates.small_ensemble`
requires **zero exceptional returns** to fit the shared budget. This condition
applies to the modeled ensemble. A zero count in a test run does not bound a
production rate. Deployment, actual output and execution correspondence,
and numerical rates for the same ensemble remain necessary.

#### Counting wrong returns on an exact finite space

[FiniteReturns.wrong_count](proofs/NativeWorkFiniteReturns.lean) keeps the
same deployment, audited ideal experiment, comparison and return evidence.
Let N be the size of the original nonempty uniform external coin space,
E the number of exceptional returns and S the sum of the other charges
in units of 2⁻²⁰⁹, with the public comparison rounded up. The 192-worker,
54-component, five-program subtotal A is 560211683213001621505 such units.

After transferring to the fixed hash, the number F of wrong modeled
decisions is an integer with F × 2²⁰⁹ ≤ (A + S) × N. Every wrong return
is either in this set or an exceptional return. Thus at most
`floor((A + S) × N / 2^209) + E` external outcomes give wrong returns.
The floor applies to the final count on the original external space.
It never applies to ideal event probabilities or intermediate charges.

| Uniform space | Exceptional returns | Other charges S | Bound on wrong returns | Maximum at 140 bits |
| --- | ---: | ---: | ---: | ---: |
| 2¹⁴⁴ | 1 | 0 | 16 | 16 |
| 2¹⁴⁵ | 2 | 0 | 32 | 32 |
| 2¹⁴⁷ | 8 | 0 | 129 | 128 |

All three examples have the same rate 2⁻¹⁴⁴. The original additive
ledger fails in all three cases. Its unrounded charge corresponds to
between 139.98 and 139.99 bits. The integer count suffices for 140 bits
in the first two examples. `first_forbidden` checks the strict threshold,
and `of_fits` proves that the original sufficient condition still works.
No example establishes a production distribution, an exception rate
or zero other costs. A fixture count cannot stand in for N.

The same [file](proofs/NativeWorkFiniteReturns.lean) gives a separate
139.98-bit diagnostic. Given the wrong-return bound, an exceptional
fraction at most 2⁻¹⁴⁴ and S at most 1,430,861,433,126,151,617 units
of 2⁻²⁰⁹, `fractional_returns` proves W⁵⁰ × 2⁶⁹⁹⁹ ≤ N⁵⁰. This is
`W/N ≤ 2^(-139.98)` for a nonempty uniform population. `fractional_room`
shows that one additional unit would exceed the unrounded allowance
at the stated exception rate. The example with S = 0 gives about
139.98345 bits before whole-count rounding. These calculations retain
the premises of `wrong_count`. They supply neither the comparison
costs nor a production exception bound. The target remains 140 bits.

#### Counting branches with missing evidence

[ReturnClasses](proofs/NativeWorkReturnClasses.lean) specializes the
whole-count calculation to a uniform external bit tape. A binary tree
can stop after any prefix. A certified return needs the same scenario,
plan, log and result on every completion, plus the existing capture
evidence. A certified rejection needs no return on any completion.
An unresolved branch with n bits left costs all 2ⁿ completions.
The theorem counts the unresolved population exactly and bounds the
exceptional returns by that count. All tapes remain in the denominator.

This is a conditional method of proving an exception bound. One replay
cannot show that every completion of a prefix has the same outcome.
There is no supplied tree for production. The ideal-table audit and
comparison still apply to the full experiment.

### Constructing the release certificate

[JointBound.receipt_140](proofs/NativeWorkJointBound.lean) bounds wrong
returns relative to the pinned reader and bounded guest execution at the
input fixed by each public tag. It counts rejections in the denominator.
**The production 140-bit claim is still conditional.** The following
results reduce the evidence a caller must supply.

* [Rows.memory_bound](proofs/NativeWorkEmissionRows.lean) derives both
  multiset projections from indexed RAM and window rows. Equal values
  retain their multiplicities. The traversal is a serialization of the
  layout. A production extractor must bind each tested key to its actual
  layout, action and rows, including discarded starts.
* [ReadCheck.audit](proofs/NativeWorkReadCheck.lean) checks record order,
  fuel, requests and concrete BLAKE2s reads. A terminal fixture checks
  six memory digests and detects an altered spare lane or pass flag.
  An accurate failed work test is a valid record. A passed check cannot
  establish that every real attempt was logged.
* [Invariant.extend](proofs/NativeWorkLocalTree.lean) builds a
  [worker tree](proofs/NativeWorkAdaptiveCover.lean) by induction on fuel.
  A fresh key takes every possible reply. A reread uses the stored reply.
  Both consume a step. A stop must be genuine even when fuel runs out.
  The tree gives all-table simulation and exact weights, including early
  rejection. The production caller needs a local invariant or equivalent
  branch evidence. The receipt constructor uses an empty trailing batch.
  Other trailing starts need a separate quota check.
* [JointBound.prepare](proofs/NativeWorkJointBound.lean) combines the tree
  with [GKR stage occurrences](proofs/NativeWorkGkrVisit.lean) and
  [WHIR block emissions](proofs/NativeWorkWhirTranscript.lean).
  [RoundCases.classified](proofs/NativeWorkRoundCases.lean) derives slot
  membership from recorded reads and transports lists built from observed
  keys. A repeated GKR key cannot justify a fresh draw. Unsupported cases
  need [residual coverage](proofs/NativeWorkResidualRows.lean).
  [TreeReceipt.audited](proofs/NativeWorkTreeReceipt.lean) counts the
  union of residual labels once per stopped trace. Actual occurrence
  bindings, list and discrepancy proofs, residual coverage and prices
  for the other events remain obligations.
* [ReleaseReadback](proofs/NativeWorkReleaseReadback.lean) recovers the
  identity and statement from the native bytes and ties the stream to
  NC4. Equality of the input bytes excludes a different carrier without
  assuming hash injectivity. [ReleaseCertificate](proofs/NativeWorkReleaseCertificate.lean)
  also requires reservation evidence and capture of the real return.
  Deployment identity and correspondence with external execution still
  require independent evidence.

[SwitchCoupling](proofs/NativeWorkSwitchCoupling.lean) transports both
marginals, allowing unequal partition sizes and a marked mismatch set.
For a supplied comparison let T be its total marked weight and D its
positive common denominator including the external samples and tables.
The comparison charge is ceil(T × 2^209 / D), rounded once. Given N > 0
equally weighted samples, E exceptional returns and base charges B, set
A = B + ceil(E × 2^209 / N) and R = 30084127145704030207.
[JointBound.fits_iff](proofs/NativeWorkJointBound.lean) proves the exact
test A ≤ R and T ≤ floor((R − A) × D / 2^209). The latter limit is sharp
for the accounting inequality. No numerical fixed-hash comparison follows
from this test. A comparison for the real BLAKE2s and Fiat–Shamir
execution and bounds on the actual exceptions are still required.

[Independent checks](proofs/NativeWorkCertificateChecks.lean) cover a
two-key example with one fresh key, a possible reread and early rejection.
They detect an omitted representative and a duplicated trace even when
total mass alone matches. The local tree and independent enumeration give
identical counts for every transcript event in this example. Its adapter
is inactive, so this test makes no claim about successful production runs.

### What the execution checks establish

* [LayoutRead](proofs/NativeWorkLayoutRead.lean) checks a flat stream
  against a separate traversal of the memory columns. The production
  extractor must still supply authentic layouts, columns and attachment
  to each tested request.
* [ProbePacket](proofs/NativeWorkProbePacket.lean) checks little-endian
  packets, per-worker order, BLAKE2s results, stopping at the first
  local success and the supplied prefix lengths. The packet projection
  omits the winner selection and subsequent reads.
* [WorkerProgress](proofs/NativeWorkWorkerProgress.lean) proves the
  adaptive invariant for a single search with serialized block polling
  and immediate publication. A delayed concurrent run needs its own
  correspondence argument.
* [StageBinding](proofs/NativeWorkStageBinding.lean) checks GKR words
  and their chaining digests at indexed positions. The placement,
  original claim and reference evaluations must come from the computation.
* [WhirLists](proofs/NativeWorkWhirLists.lean) relates a consistent
  member of a pre-query list to the first shift discrepancy. Opening
  authentication, proximity and uncovered cases still require evidence.
* [ResidualBudget](proofs/NativeWorkResidualBudget.lean) derives a bound
  on the union of residual events from local prices for fresh answers,
  cached answers and stops. No numerical release prices follow without
  the local inequalities.
* [OptimalSwitch](proofs/NativeWorkOptimalSwitch.lean) computes the
  least directed excess from fixed and ideal ticket histograms, retaining
  rejections in both populations. Production distributions and a successful
  check with the actual exception count remain necessary.
* [ReleaseStream](proofs/NativeWorkReleaseStream.lean) checks full LE32
  expansion, output words, tagged counts and typed carrier. Registered
  identity and batch comparison are separate from common replay.
* [ReleaseChecks](proofs/NativeWorkReleaseChecks.lean) exercises the
  joint bound with two synthetic external rows, a discarded probe and
  rejection. Neither caller can publish.

#### Replaying one CPU launch

Pass a new output directory as the third argument to the public fixture
example. Standard mode accepts the first successful publication. Add
`deterministic_pow` to check the minimum policy. The audit mutex orders
each individual poll and publication with its observation. It is released
during hashing. This instrumentation changes timing and cannot establish
the order of a different execution.

```sh
cargo run --locked -p transcript --features pow_audit --example ff09_probes -- memory 16 /tmp/ff09-log > /tmp/ff09-packets.bin
python3 -IB cs_formal_verification/syscoin/check_events.py memory /tmp/ff09-packets.bin /tmp/ff09-log
cd cs_formal_verification/lean
python3 -IB ../syscoin/check.py . --kernel --archive-events memory /tmp/ff09-packets.bin /tmp/ff09-log
```

The [event reader](inspect_events.lean) takes the launch preimage from
the public terminal fixture. Use `unified` or `blake` for the other two
draws. The event directory contains these observations.

| File | Little-endian contents |
| --- | --- |
| `events.bin` | Four u64 words per observation, one launch, in recorder order |
| `verification.bin` | Eight seed words, low and high nonce, work width and eight output words, all u32 |
| `draw.bin` | All 16 lookup or 48 memory u32 words starting at the finalizer digest |
| `reduced.bin` | The 12 lookup or 42 memory reduced field words, excluding work and padding |
| `last.bin` | The eight u32 words of the state after the draw |

The first event word is a tag. The three following words are listed in
order. The driver checks the reserved zero words. Packet and observation
indices start at zero.

| Tag | Observation | Remaining words |
| --- | --- | --- |
| 0 | Start | Width, configured cores, minimum-policy flag |
| 1 | Poll | Worker, block base, observed value |
| 2 | Issue | Worker, nonce, packet index |
| 3 | Completion | Issue observation index, zero, zero |
| 4 | Publication | Worker, nonce, previous value |
| 5 | Verification | Winner, zero, zero |
| 6 | Digest | Zero, zero, zero |
| 7 | Report | Winner, zero, zero |

[WorkerEvents](proofs/NativeWorkWorkerEvents.lean) models delays after a
poll, between issue and completion, and before publication. It hides a
pending word from the scheduler. The general invariant covers all ideal
tables for a caller with a history-dependent scheduling rule.
[RecordedRun](proofs/NativeWorkRecordedRun.lean) projects a recorded
sequence to worker turns and checks it against that state machine.
[RecordedPackets](proofs/NativeWorkRecordedPackets.lean) attaches every
issued word to its checked native read, including losing work, and proves
the prefix fits the caller fuel. [FinalizeRead](proofs/NativeWorkFinalizeRead.lean)
matches the finalizer to the reported winning probe. It reconstructs each
block of the subsequent stream. [FinalExecution](proofs/NativeWorkFinalExecution.lean)
attaches the check and advancing read to the same key.

[CompleteLaunch.recorded](proofs/NativeWorkCompleteLaunch.lean) gives the
complete fixed caller history for one successful recorded launch under
the launch binding, including its key, seed, slot, geometry and configured
worker count. This requires authentic input data. A successful replay
does not prove that the real scheduler on every possible table follows
the recorded turns. The origin of the observations, independence of
unread replies, production columns, individual launch boundaries and the
complete sequence of launches still require production evidence.

[TableMass](proofs/NativeWorkTableMass.lean) bounds ideal output counts
from partial tables. It counts distinct observed graphs once and preserves
rejection in the denominator. A production comparison still needs the
actual fixed population, enough observed ideal mass and the residual
budget for that same experiment.

#### Checking the verifier's recorded reads

For public inputs only, run these commands from the repository root.
The example requires a new output filename. The checker accepts this
archive shape only. The read log carries complete transcript states.

```sh
cargo run --locked -p prover_pipeline --features pow_audit --example ff09_reader -- \
  fixtures/native/erc20_320.le32 reader.bin
python3 -IB cs_formal_verification/syscoin/check.py cs_formal_verification/lean --kernel --archive-reader reader.bin
```

The audit feature [records](../../transcript/src/pow/audit/reader.rs)
one joined verifier thread per capture. The example separately runs the
NC4 and direct readers and compares their outputs and complete read sequences.
It rejects empty or truncated observations and overlapping reader threads.
Each row starts with a little-endian u32 tag. All remaining fields are u32s.

| Tag | Meaning | Fields after tag |
| --- | --- | --- |
| 0 | Work verification before assertion | Seed (8), nonce (2), width, digest (8) |
| 1 | Raw draw | Block index, total block count, copied block (8) |
| 2 | Iterator read | Word offset within the current block, retained block (8) |

[VerifierReads](proofs/NativeWorkVerifierReads.lean) checks the supplied
bytes against the ordered work widths for the two terminal slots, recomputes
every work digest and pass bit and expands all recorded draws. The final
43 iterator observations include the work word and 42 field words. The
last block retains five unused words. For the archived fixture the
[driver](inspect_reader.lean) also derives both lookup seeds and the memory
seed from the proof, compares their nonces and checks the memory coefficients
against the header. The observed 350 records take 17,676 bytes.

In this standalone comparison the 65 intervening work seeds and the
starting states of independent draws are inputs. The additional combined
check below reconstructs the first Unified main stage and first WHIR shift
from the retained stream. The recorder
observes work assertions, block copies and iterator reads. Other transcript
operations and the later use of coefficients need separate correspondence.
The historical receipt has a different program identity from the registered
guest.

#### Checking work against the same return

When both `--archive-events` and `--archive-reader` are given, each
[worker replay](inspect_events.lean) must select the same nonce as the
archive and match its own verifier occurrence. A different valid winner
can be checked separately by omitting the reader.
[ArchiveReader](proofs/NativeWorkArchiveReader.lean) checks the complete
wire image and locates the two lookup records and the memory suffix.
[ReaderReplay](proofs/NativeWorkReaderReplay.lean) relates their digest,
post-state and padded and reduced words to a completed launch. The
chronological result requires the worker binding and counts the verifier
reread as two physical occurrences without adding another launch.

For the two-slot log, pass the full LE32 verifier input, NC4 wire,
16 output words, tagged counts, typed carrier and reader observations
together. From the repository root run

```sh
python3 -IB cs_formal_verification/syscoin/check.py cs_formal_verification/lean --kernel \
  --archive-sidecar-transcript fixtures/native/erc20_320.le32 archive.nc4 \
  registers.bin counts.bin carrier.bin reader.bin
```

Use `--sidecar-transcript` for the registered profile. It additionally
checks the program identity. [TranscriptRead](proofs/NativeWorkTranscriptRead.lean)
ties the [GKR replay](proofs/NativeWorkGkrReads.lean) to the
[WHIR draw](proofs/NativeWorkWhirDraws.lean) using the same return and
reader bytes. GKR reconstructs 24 ordered coordinates. The first shift
checks fold, outside-domain and query work, 160 query words, the delta
block and the order of 201 opening positions. These checks have a
specific two-slot shape. Authentication of the committed data, the full
stopped caller log, later stages, the selected batch and deployment
correspondence remain separate obligations.

#### Replaying the intermediate transcript steps

For a public two-slot input, give the same example a second new filename.
The two executions must agree on both logs and on the output.

```sh
cargo run --locked -p prover_pipeline --features pow_audit --example ff09_reader -- \
  fixtures/native/erc20_320.le32 reader.bin steps.bin
python3 -IB cs_formal_verification/syscoin/check.py cs_formal_verification/lean --kernel \
  --archive-sidecar-steps fixtures/native/erc20_320.le32 archive.nc4 \
  registers.bin counts.bin carrier.bin reader.bin steps.bin
```

The registered variant `--sidecar-steps` requires the release identity.
[TranscriptSteps](proofs/NativeWorkTranscriptSteps.lean) interleaves the
two logs by the number of preceding reader observations. Each extra record
contains a tag, that count, a payload length in words, the eight-word
prior seed and the payload, all little-endian u32s. A commit (0) supplies
the initialized message before padding. A digest view (1) has no payload.
An explicit advance (2) supplies the eight resulting words.

For this archive the two logs cover 823 commits, 710 digest views, 11
explicit advances and 350 reader observations. The 214,792-byte step log
is specific to this shape. [The certificate](proofs/NativeWorkTranscriptCertificate.lean)
uses the same return and reader bytes throughout, derives the initial
states for both lookups and memory from the input and replays subsequent
states against the supplied messages. Establishing which bytes the
protocol committed at each site and how it consumed each output still
requires correspondence to the actual verifier.

[ChallengeReads](proofs/NativeWorkChallengeReads.lean) uses the ordered
reader subsequence proved by `SuffixWire.step_reads`. Given a checked
recording and matching CPU capture, `recorded` associates each work
occurrence with every eight-word block in its first draw and associates
the last occurrence with all 43 memory iterator reads. It recomputes the
stream from that occurrence's seed and both nonce words. A later draw
starts at its own recorded seed. `recorded_reset` keeps its exact offset,
including every preceding block. This proof still requires evidence of
the origin of the inputs to each transcript transition and the identity
of the execution. It assigns no probability to any hash output.

To replay just the two historical logs and compare all 239 raw blocks
and 43 memory reads in the 350 reader actions, run the following in the
Lean environment containing the compiled audit modules.

```sh
lean --run cs_formal_verification/syscoin/inspect_steps.lean \
  fixtures/native/erc20_320.le32 reader.bin steps.bin
```

[ObservedSequence](proofs/NativeWorkObservedSequence.lean) relates a flat
log of consecutive searches with interleaved workers to local launch
replays, preserving absolute completion tickets. It requires the launch
sources, configuration and host draws. [VerifierSuffix](proofs/NativeWorkVerifierSuffix.lean)
relates the final two markers, 68 events and 136 unfiltered observations
to the independent reader. Both logs must come from one isolated run.
[FixedInputs](proofs/NativeWorkFixedInputs.lean) preserves the public
selection on every table for a caller that carries immutable initial
inputs. Applying this result requires matching the executable transitions,
including the initial witness reference and batch selection. It gives no
distributional guarantee for a fixed hash function.

[TerminalChecks](proofs/NativeWorkTerminalChecks.lean) also requires
the [first GKR window](proofs/NativeWorkGkrDigestSteps.lean) to start
at its calculated offset after 561 steps. It compares the preceding
records, 24 ordered commitment and digest pairs and the next two
commitments. The [WHIR continuation](proofs/NativeWorkWhirContinuation.lean)
checks 29 further Unified jobs and 31 delegated jobs against that same
reader and both encodings. The later openings have 243 and 239 positions,
respectively. These are chronological counts, including repeated positions.
The verifier still needs to authenticate the reference columns, both
GKR origins and the commitments that support the openings.

[BudgetProjection](proofs/NativeWorkBudgetProjection.lean) charges failed
comparisons in the measured experiment. It preserves reported outcomes
independently of whether their supporting replays succeed. It requires a
complete population, the request routing and log correspondence, a
registered return on successful comparison, and bounds for exceptions.

#### Private same-run capture

With `pow_audit`, [ProgramProver::prove_words_with_probes](../../prover_pipeline/src/lib.rs)
keeps the worker observations, inventory, pipeline history and terminal
reader in one process. Use an isolated process under a fresh single-use
reservation. The API itself does not create that reservation. The event,
probe and reader limits govern storage. Incomplete recordings return an
error. The captured data can contain private inputs. This API keeps it
in memory and leaves the CLI report format unchanged.

Use `ProgramProver::prove_words_with_transcript` with
`work_history::Limits` to include commitments and digest and advance
steps from the same verification. Supply the maximum extra words
separately from the read limit. The limits do not change work quotas.
A nonempty log still needs a completeness check for the intended profile.

The [suffix check](../../transcript/src/pow/audit/packets.rs) matches
every terminal verification between Finish and Verified against its
event ID, seed, nonce, width and eight-word digest. It preserves order
and repeats. Raw draws and iterator states need the separate reader
comparison. For a higher-memory test of the combined recorder run

```sh
FF09_TEST_FULL_TRACE=1 cargo test --locked -p prover_pipeline --features pow_audit --test pow_chain -- --nocapture
```

This test uses a synthetic four-stage prefix, the archive's terminal
work and its native verifier. It checks the terminal width schedule
and explicitly rejects the synthetic prefix as a production schedule.

For this public test only, setting `FF09_TEST_PUBLIC_EXPORT` to a new
directory also exports the ordered reader, transcript steps, launch starts and terminal
suffix as LE32. The 13-word start rows contain the absolute start number,
seed, width, configured workers, verification event ID and report event ID.
The suffix starts with the event count and two tag and cursor pairs
(Finish = 0, Verified = 1). Then come 68 rows of eight seed words, two nonce
words and one width. The final 68 pairs include both event IDs and all
eight digest words. They come directly from the last 136 observations.
These files omit earlier worker probes and private production inputs.

Use all four files from this test with the corresponding archive return.

```sh
python3 -IB cs_formal_verification/syscoin/check.py cs_formal_verification/lean --kernel \
  --archive-sidecar-recording fixtures/native/erc20_320.le32 archive.nc4 \
  registers.bin counts.bin carrier.bin reader.bin steps.bin starts.bin suffix.bin
```

[CursorEvidence](proofs/NativeWorkCursorEvidence.lean) requires a prefix
consisting solely of completed searches. Each search contributes one
verification and one report. [StartWire](proofs/NativeWorkStartWire.lean)
decodes all 13 words per launch. The event references must be a
permutation of the prefix positions. [SuffixWire](proofs/NativeWorkSuffixWire.lean)
compares the 68 terminal verifications and their 136 observations with
the reader. Together these checks fix the cursor even if the suffix
event IDs all move with it. For example, the test supplies 124 starts,
248 prefix positions and 316 positions in total. The standalone
`inspect_suffix.lean` only checks the suffix against the reader.
The release option `--sidecar-recording` also requires the registered
identity. Both options are specific to this two-slot shape. Other
prefixes, including extra verifier visits, require separate accounting.

[StepBindings](proofs/NativeWorkStepBindings.lean) checks local archive
message windows around the two terminal lookups and final memory draw.
These archive constants do not authenticate an arbitrary release message.
[FixedExecution](proofs/NativeWorkFixedExecution.lean) preserves the initial
selection over all tables for a modeled CPU interpreter. Correspondence
requires the same actual program, input, settlement context, scheduling,
reservation and publication behavior on every relevant prefix.

[VisibleRecording](proofs/NativeWorkVisibleRecording.lean) checks the
first 24 GKR calls and first WHIR query window on this recording.
[GkrVisible](proofs/NativeWorkGkrVisible.lean) selects the ports by
chronology before reading their responses. [WhirVisible](proofs/NativeWorkWhirVisible.lean)
identifies the work request at event offset four and derives the
subsequent digest addresses. Linking both windows to a budget still
requires a single caller journal with the actual request routing and
observations. Passing this file check does not supply such a journal.

#### Full worker records

For a small public example of repeated launches and a rejected check,
set `FF09_TEST_PACKET_EXPORT` to a fresh directory path and run
`cargo test --locked -p transcript --features pow_audit --test pow_audit`.
The larger public `pow_chain` test above also writes full records if
`FF09_TEST_WORKER_EXPORT=1` is set in addition to both test variables.
Allow more than 400 MiB for the worker files in that example.

[ProbeCapture::write_records](../../transcript/src/pow/audit/packets.rs)
writes the event and observation streams in order. Use separate fresh
buffered writers and discard both outputs on any error. In the following
table each field is a little-endian u32 unless indicated. Hashes and
seeds are eight words. Counters marked u64 use low word first.

| Stream | Tag | Fields |
| --- | --- | --- |
| Event | 0 | Seed, nonce (u64), width |
| Event | 1 | Seed, width, winner (u64), worker count, worker rows |
| Observation | 0 | Start ID |
| Observation | 1 | Start ID, worker, base (u64), observed winner (u64) |
| Observation | 2 | Start ID, worker, nonce (u64), previous winner (u64) |
| Observation | 3 | Start ID, worker, nonce (u64), raw word, pass flag |
| Observation | 4 | Absolute issue observation number (u64) |
| Observation | 5 | Event ID |
| Observation | 6 | Event ID, digest |

A worker row contains the prefix length (u64), presence flag and
passing nonce (u64, zero for absence). Flags are 0 or 1. Event and
observation ordinals start at zero. A completion references an
observation ordinal, including all intervening record kinds. Preserve
the original start table and all record boundaries. These streams do
not supply the missing source inputs, prover states or caller choices.

[WorkerRecords](proofs/NativeWorkWorkerRecords.lean) connects the
[events](proofs/NativeWorkEventWire.lean) and
[observations](proofs/NativeWorkObservationWire.lean) to a single
capture. For a full worker recording, the terminal profile checks the
start and event positions against [the suffix](proofs/NativeWorkSuffixProjection.lean).
It additionally requires validation of the earlier worker operations
against caller hints. A successful comparison of the last 68 calls
alone does not check those operations. Run `inspect_workers.lean SMALL LARGE`
in the checked Lean environment to compare the two public exports.
The large observation stream is read in bounded chunks. This regression
counts one outstanding issue at a time, as in the single-worker test.
It checks record formats and ticket order. It does not recompute every
probe or validate an execution against a deployed caller.

[ValueReplay](proofs/NativeWorkValueReplay.lean) joins the three byte
streams and checks every recorded value by position. Arbitrary chunk
boundaries preserve the result. Its `checked` function keeps all
`WorkerRecords.combined` checks. The resulting digest sequence exactly
matches all verification events, including their order and multiplicity.
The kernel checks the complete small export and three nonce vectors
across the 32-bit boundary. A native read still requires a source binding.

The count lemma applies only when replay can suppress publication of a
completed result and leaves every other outcome unchanged on the original
sample space. It grants no retry, change of denominator or new oracle
access. The Lean model does not establish that a particular deployment
implements this policy, that capture is complete, or that the compiled
Rust code refines the model.

[WorkerSample](proofs/NativeWorkWorkerSample.lean) checks the smaller
public test directly, including the unsuccessful verification between
two searches. The width is nine and the seed is literal. The normal
FF09 validator correctly rejects this test as a protocol launch.

[CombinedWork](proofs/NativeWorkCombined.lean) checks the ten-round
work predicate on all 124 reported winners. It proves the order of
the 316 events, including the final 68 checks with memory last. It
also derives the probe counts from the reported prefixes. The first
56 searches use synthetic inputs. The remaining 68 use the historical
proof's terminal inputs.

For the large single-worker export, independently recompute the raw
work word and pass flag of every probe with Python's BLAKE2s.

```sh
python3 -IB cs_formal_verification/syscoin/check_worker_records.py LARGE
```

The [replay](check_worker_records.py) checks 2,775,318 synthetic and
8,389,037 terminal probes, including 11,164,231 discarded attempts
across both groups. It checks the absolute completion tickets, 175
polls, 33 publications, all 192 digests and the work calls in the
reader and suffix files. It consumes the entire observation stream.
The Lean kernel checks the reported successes. Recomputing discarded
work in this large export is an executable check. Neither establishes
complete capture, the historical prefix or a production exception rate.

#### Private CPU requests

With `pow_audit`, callers of
[`prove_words_with_dispatches`](../../prover_pipeline/src/lib.rs)
can retain the complete input at each CPU dispatch alongside the
history, transcript steps, configuration and assembled proof.
The cumulative word limit includes the binary, text, input, flattened
setup caps and 99 exit words for every call. Each transition checks the
next input against the previous proof's caps and exit. The terminal proof
must match the artifact, including its cycle count. The initial exit must
match `program_cycles`. Treat these records as private witness material.
They are returned in memory and are never written by the CLI.

In builds with the `pow_audit` feature, the backend keeps one extra
copy of each unpadded registration's binary and text, shared across its
variants. This storage is separate from the per-capture word limit.
During private capture each request must match the selected registration
and the actual `FlatResponsesSource` immediately before proving. The
comparison includes the batch, kind, machine, standard profile and all
input words. An absent, repeated or mismatched comparison invalidates
the evidence. This check does not change proof acceptance.

[DispatchPrefix](proofs/NativeWorkDispatchPrefix.lean) checks the initial
request and the consumer buffers against the loaded App and decoded CLI
tape. It separates the state at a backend invocation from a stop during
active work. Neither result requires proof completion. The private Rust
API returns completed histories only. Capturing abandoned work, proving
correspondence with compiled execution and authenticating the deployment
remain separate tasks.

[DispatchRecord](proofs/NativeWorkDispatchRecord.lean) checks the
[dispatch header](../../prover_pipeline/src/work_dispatch.rs) and
payloads in order against the modeled interpreter. The eight words
are batch ID low and high, machine tag, machine count, delegation count
and the three lengths in words. Tags 0, 1 and 2 identify the initial
program, reduced recursion and unified recursion. Keep each payload
in LE32 order. Only a successful capture can supply the snapshots.
The proof of the first request uses the interpreter's initial state
and entire history. It assumes faithful execution, including the
actual child encoder, source observations and settlement selection.

[DispatchExit](proofs/NativeWorkDispatchExit.lean) compares the setup
and register prefix at each adjacent pair of recorded calls. The first
32 triples are register values and two timestamp limbs. The final triple
holds the PC and clock before masking. [RegisterTrace](proofs/NativeWorkRegisterTrace.lean)
checks the independent one-block VM dump against the guest's exit steps.
The [Rust example](../../prover_pipeline/examples/ff09_registers.rs)
takes `app.bin app.text words.le32 677131 output.le32` with the
`pow_audit` feature. Use a new output path. Comparing independently
computed registers does not establish what a prover recorded.

[GuestPublication](proofs/NativeWorkGuestPublication.lean) checks the
chosen input, cycle counts, visible pair of published files and modeled
return together. It requires the actual observations, including the
native export and settlement selection.

#### Checking the statement of a one-block guest sample

```sh
python3 -IB cs_formal_verification/syscoin/check.py cs_formal_verification/lean --kernel \
  --guest "$GUEST" --guest-sample "$SAMPLE"
```

Use the registered `app.bin` and `app.text` in the guest directory.
Supply the original tape as `words.le32`, the 128-byte public input
preimage as `preimage.bin`, the 304-byte output encoding as `packed.bin`,
the 32-byte host statement as `public-input.bin` and the first eight
result words in LE32 as `registers.bin`. Keep private tapes local.
[GuestSample](proofs/NativeWorkGuestSample.lean) re-encodes the input
and output, recomputes the statement and compares both timestamps with
the guest metadata. It reduces the remaining execution obligation to
the machine after 86,708 steps. Agreement at these boundaries alone
does not establish the intervening execution or identify a deployed batch.

For full executable replay, also pass `--guest-cycle-limit N` with
a positive limit. [GuestRun](proofs/NativeWorkGuestRun.lean) refines
cached instructions and indexed RAM to the RV model.
[GuestCycles](proofs/NativeWorkGuestCycles.lean) stops at the first
instruction that leaves the PC unchanged, requires the canonical halt
and all 16 result words, and checks that the tape is exhausted. This
counts the final instruction as the unprofiled Rust transpiler does.
On the public single-block API test with no transfers the program
reached the halt PC after 677,130 steps. The 677,131-cycle check passed
and a limit of 677,130 failed. The general refinement proofs are checked
by the kernel. The concrete run is an executable Lean evaluation.
Application to a deployment requires the actual image, tape, batch
and their authenticated relationship to the accepted proof.

[ReceiptCoverage](proofs/NativeWorkReceiptCoverage.lean) combines
checked guest executions with two sets of possible return errors. One
set covers missing replays. The other covers differences from successful
replays. Intersect both sets with the original population and the actual
returns, then take their union. An index in both sets is charged once.
Two indices returning the same bytes remain distinct.

Let `N` be the size of the original nonempty population, including
abandoned attempts. Let `E` bound the size of this union. For each of
the three outside tag counts take a uniform upper bound, divide by
32,768 and round up separately. Write `B` for the sum of these three
integers. The sufficient test for the shared allowance is

```text
B * N + E * 2^209 ≤ 30084127145704030207 * N
```

With the actual maxima and actual mismatching return indices this
test is exact. For one such index in 2^144 it fails even at zero
outside cost. At 2^145 the largest outside cost for one is
11,637,383,071,994,478,591. These are arithmetic boundaries.
They supply neither the distribution nor a count for any release.

The combined receipt theorem needs the guest certificates, joined
execution evidence and a residual bound for every index. It also needs
the two return coverage proofs and numerical estimates above.

[HashComparison](proofs/NativeWorkHashComparison.lean) treats the
separate general comparison in `Concrete.blake_units`. Its cut is a count
of chronological digest requests. A repeat reuses the same table entry.
The proof sums changes to the same final decision in both directions
and rounds only after combining them. The resulting bound assumes
`StepBounds` for each transition and a bound on the sum of the charges.
It gives no concrete rate for BLAKE2s by itself.

#### What the one-block quantum comparison proves

The nonce input has ten 32-bit words and the digest link has eight.
With the configured initial state both are single final blocks, at byte
counts 40 and 32. Equal zero-padded message words do not identify the
two compression addresses. Repetition of the same address reuses its
answer across roles. These statements use the [executable Lean
hash](proofs/NativeUnifiedHash.lean), including its counter convention.

**Uniform compression function, two coherent interfaces.**
[WorkQuantum](proofs/NativeWorkQuantum.lean) proves that the map from
the entire zero-through-ten-word table to compression addresses is
injective. It checks the single compression against `Statement.hash`
and gives an inverse on the image. A random primitive table splits
bijectively into an independent work table and the remaining addresses.
The simulator answers a direct compression query on the image using
the work table and all other addresses using the remainder. The two
ports share a reversible XOR query, with a port selector and arbitrary
reference registers. `equal_means` gives equality of the average of
every statistic of this operator. `receipt` also recovers the original
classical work count up to the unused coordinates.

[Bounded](proofs/NativeWorkQuantumBounded.lean) tracks matrix entries
through each query and an arbitrary table-independent linear map.
The row and column together use at most two outside addresses per call.
An entry after q calls is a sum of terms, each depending on at most 2q
outside coordinates. Matching those marginals suffices without observing
a query. [Poly.simulation](proofs/NativeWorkQuantumPoly.lean) constructs
such a family by interpolation over the field of size 2⁸⁰¹. It proves
equality of all averaged final entries over any characteristic-zero
field, including complex amplitudes. The independent outside seed has
1602q bits. This is an existence and randomness result. The address
labelling and output projection use finite equivalences. No gate cost
or efficient implementation of those equivalences is certified.

**Prior work.** The 2q-wise independence technique comes from
[Zhandry, *How to Construct Quantum Random Functions*, FOCS 2012](https://eprint.iacr.org/2012/182).
[Don, Fehr and Majenz](https://arxiv.org/abs/2003.05207v3), pp. 8–9
and footnote 9, use this substitution and discuss controlled queries.
The Lean proofs above derive the FF09 address map, the two-interface
identity and the finite seed bound directly. They use no assumption
about indifferentiability of a general iterated hash.

**Restricted two-counter law, work interface only.**
[ReceiptPort](proofs/NativeWorkReceiptPort.lean) explicitly defines
a second distribution on digest and auxiliary tables. For the two
work input lengths it excludes equal full cipher outputs at paired
addresses under the same message key and the inadmissible row outputs
at the all-zero key. It bounds the excluded fraction by 2 / 2²⁵⁶.
[Restricted.experiment](proofs/NativeWorkQuantumRestricted.lean)
therefore bounds the change in any [0,1]-valued statistic of the
coherent work query by 2⁻²⁵⁵. The auxiliary table stays hidden.
The experiment gives no direct cipher or inverse access.

**Projection from the ideal permutation family.**
[BlockStar](proofs/NativeWorkQuantumBlockStar.lean) uses the
[Block* definition of Luykx, Mennink and Neves](https://doi.org/10.13154/tosc.v2016.i1.158-176),
§3.1, equations (3)–(6). Sample one uniform family of permutations
and keep it fixed throughout the experiment. Each 16-word message key
selects a permutation. For a repeated-word key, that permutation
preserves the set of states with four constant rows and its complement.

The proof specializes this model to FF09. The padded key for an
eight-word input also occurs at nonce zero in the ten-word domain.
The two counters select different inputs to the same permutation.
For each key, admissible swaps of outputs give equally many completions
for every allowed tape. `work_mean` identifies the **joint** distribution
of both sets of work answers with the restricted law. This step adds
zero error. `ideal_mean` eliminates the unused coordinates of the
ideal table. `work_only` bounds the absolute difference of the two
mean scores by 2⁻²⁵⁵ for every [0,1]-valued statistic of the coherent
work gate. It compares the sampled family to a uniform function on the
disjoint union of the eight- and ten-word domains.

The gate returns digests for these two input lengths only. The
underlying permutations remain hidden. Direct permutation access and
the fixed ten-round implementation require separate arguments. The
paper supplies the model. The equal-completion proof and the comparison
of the two work gates are derived here.

The conditional receipt theorem retains `FixedInput`, semantic,
coverage, correspondence and budget premises.

**The general hashing mode has a different price.**
[ModePrice](proofs/NativeWorkModePrice.lean) checks the arithmetic of
[Luykx, Mennink and Neves](https://doi.org/10.13154/tosc.v2016.i1.158-176),
pp. 167–168. Lemma 2 assumes ideal compression. Corollary 1 assumes a
weakly ideal cipher. For BLAKE2s the latter has a q / 2¹²⁸ term, already
larger than the entire absolute 2⁻¹⁴⁰ target at one evaluation. With
Remark 1's optional flag estimate q / 2¹⁵⁸ and both quadratic terms,
the remaining allowance in the 192-worker example fits at most 13,360
induced primitive evaluations if nothing else uses that room. These
are limits on sufficient classical estimates. The paper is an external
result, and no estimate is charged to the production ledger here.

**Scope of the quantum result.** The ideal primitive assumption is
explicit. This proof does not transfer the classical worker transcript
to a quantum prover. Seeded and multi-block transcript calls, arbitrary
internal cipher access, binding, the full Fiat–Shamir reduction, recursive
execution and fixed BLAKE2s remain separate obligations. The generic
[multi-round quantum Fiat–Shamir theorem](https://arxiv.org/abs/2003.05207)
uses a specific public-coin transform with distinct inputs (Definition 11,
Remark 12 and Corollary 13). Its hypotheses and numerical loss have not
been established for this verifier. No post-quantum rating follows.

#### Opening and challenge accounting

[OpeningMass](proofs/NativeWorkOpeningMass.lean) counts the first failed
opening on the actual path with a separate slot for each occurrence.
A faithful read gives exactly the missing-opening event. A conditional
rate is weighted by its reached population before aggregating.
[ReceiptOpeningMass](proofs/NativeReceiptOpeningMass.lean) independently
partitions the ten opening checks and the final application decision.
It retains the original tape distribution, including unsuccessful
certificate attempts. Both reductions require evidence and rates.

[QChallenge](proofs/NativeWorkAppDenseQChallenge.lean) assigns unique
labels to the modeled false returns under its projection premises. It
also counts the full digest replies for a fixed first WHIR correction
catalogue and identifies the omitted event. This statement about
classical outputs needs no intermediate quantum measurement. Catalogue
coverage and the probability of selecting a listed event remain open.

#### Generated messages and returned outputs

[GkrPosted](proofs/NativeWorkAppDenseGkrPosted.lean) computes the
registered GKR messages from the job, external inputs and prior replies.
With successful consumption of that generated wire, `consumed_cut`
relates each of the 24 ordinary requests to its public history before
the reply. The job and the upstream origin of its inputs still matter.

[ParallelFifth](proofs/NativeWorkAppDenseParallelFifth.lean) tracks
the fifth, 21-bit search in the mixed caller. For the modeled two-worker
schedule, `physical_successes` accounts for successful probes through
publication, including losing publications. The execution bound is
independent of the winning nonce. Faithful production observations and
the remaining executions beyond the join still need justification.

[QuerySender](proofs/NativeWorkAppDenseQuerySender.lean) derives the
six-word opening action from earlier returns. The journal splits at the
start of the fourth search and retains its misses. For the same generated job, the
first correction set is empty under the verifier, worker, scheduling and
fuel premises. A separately submitted wire still requires evidence of
message origin and an account of any chaining disagreement, cap mismatch
or authentication conflict. This leaves later rounds open.

[OuterDelivery](proofs/NativeWorkOuterDelivery.lean) separates structural
evidence failures from different public outputs for a located historical
input. Different wires may return the same pair. [AcceptedClasses](proofs/NativeWorkAcceptedClasses.lean)
uses the selected guest image, text, tape, budget and batch to classify
the original reported outcomes. A missing cached certificate can be
replaced by a bounded guest run on the corresponding inputs. Both results
require faithful external records and counts for the residual events.

[ConcreteGate](proofs/NativeWorkQuantumConcreteGate.lean) factors the
Lean ten-round compression loop at its full sixteen-word state. It
checks the counter, final flag, zero padding with the original byte
count, both halves and the feed-forward order. On every eight- and
ten-word work input the resulting operator agrees with the pinned
Lean hash. This equality concerns deterministic evaluation.

[DenseWorkGate](proofs/NativeWorkAppDenseWorkGate.lean) connects this
evaluator to the issued lane of every validated probe, including
discarded attempts, and to the full digest of the winning probe.
Replacing the two work domains in the concrete table preserves every
checked journal, including ordinary reads at the same addresses.

For the ideal experiment, `worker_and_links` fixes the recorded jobs,
controls, ten-word root and path length before sampling one Block*
family. The worker reads ten-word keys. Every subsequent link reads
eight words. The joint probability of any selected set of journal
outcomes differs from its uniform-table path weight divided by the
table count by at most 2⁻²⁵⁵. Answers elsewhere may depend arbitrarily
on the sampled family. For callers that can read other inputs,
`weighted` uses **independent uniform** answers at those other keys.
Neither theorem supplies a fixed-hash comparison price, a distribution
on the controls, or a bound on the full Fiat–Shamir transcript.

[ReleaseIndependent](proofs/NativeWorkReleaseIndependent.lean) checks
the original command position, input, budget and batch, preserving
the slots of rejected commands. Under the selected assignment it
relates the reported pair to the bounded guest result. The review
count agrees with the accepted-class audit. The stronger test can
charge all reports lacking full coverage at the same unit price.
The population, provenance of the supplied records and other spending
still need independent evidence.

With the supplemental modules on `LEAN_PATH`, run these from this
directory. The first check parses all 18,509 standalone action
words. The registered sample has 400 seeded calls, 342 recorded
GKR digest pairs and five fresh replies. It compares the two Lean
evaluators on every seeded call, checks the explicit replies and
recomputes the transition from the fifth winning block to the sixth
launch. The link history here is reconstructed from that block.
The worker log check samples the first 8 KiB. Use the full worker
driver for the complete stream. The second check uses the registered sample
twice unless an independently captured tape is supplied as the
optional fourth argument. Its command labels are test inputs.

```sh
lean -j1 --run inspect_gate.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE"
lean -j1 --run inspect_release_independent.lean "$FF09_APP_GUEST/app.bin" "$FF09_APP_GUEST/app.text" "$FF09_FIELDS"
```

[MemoryAttachment](proofs/NativeWorkMemoryAttachment.lean) relates
the checked Unified and BLAKE2s terminal pair to the generated factors,
including position and multiplicity. The journal checks include failed
memory probes. The attachment requires an accepted command, a matching
reserved job book and validated labels. `outside` retains the unlabelled
memory occurrences. Physical provenance and coverage of that list
remain external.

[OpeningTrace](proofs/NativeWorkOpeningTrace.lean) reconstructs the
child bank from adjacent dispatches, handles the bridge transition
with zero prior Unified rounds and projects the component partition
and setup reads from a successful full reader. The outer binding,
authenticity of the actual inner inputs, reduced reader checks and
application execution are separate obligations.

[OuterSource](proofs/NativeWorkOuterSource.lean) derives the parent
lookup for an attached fresh block. It relates the eight little-endian
statement words, canonical adapter input and selected typed preimage
by byte equality. The result requires the matching committed index,
parent view, activation and original publication records. Missing
CPU evidence remains on the original population.

[FirstPopulation](proofs/NativeWorkAppDenseFirstPopulation.lean)
charges the first classical correction event on the original uniform
table population. Its `price` theorem charges the six-word sampler
once and includes 465 possible earlier positions across 31 successive
chain reads. It retains the prefix volume and fully cached residual.
For recorded reports the remaining categories include a chaining
disagreement, a cap mismatch and an authentication conflict.
Neither an empirical rate nor a bound for later rounds follows.

[ConcreteBlocks](proofs/NativeWorkConcreteBlocks.lean) lists each
compression input, incoming state and outgoing state for ordinary
and seeded calls. It proves the lanes, zero padding, final flag and
low counter word used by the modeled ten rounds, including empty
inputs and exact multiples of 16 words. The resulting folds agree
with the transcript functions. This functional identity supplies no
statistical rate for a fixed hash.

[BatchPosting](proofs/NativeWorkAppDenseBatchPosting.lean) routes
the second through fourth jobs from earlier public returns. Its
ordinary-table path records the cap tree in chronological order.
The inline cap is specific to the concrete function. A successful
run still needs matching earlier inputs, worker scheduling and
the registered job positions. Failed paths remain in the population.

[FifthDelivery](proofs/NativeWorkAppDenseFifthDelivery.lean)
resumes the worker after its 21-bit report and retains the mixed
journal. [NextCommit](proofs/NativeWorkAppDenseNextCommit.lean)
computes the 18-word message at the first 19-bit fold of the next
round using the 329-entry state. The payload projection by itself
does not authenticate a submitted opening.

[SixthBinding](proofs/NativeWorkAppDenseSixthBinding.lean) reads
the most recent 31 regular requests in their original order. Those
keys contain the winning block and the following 30 blocks, exactly
248 words. The last reply gives the fresh seed. Given a completed
base call, retained public outputs and a matching work key,
`precommit` generates the message from this history without a later
reader or suffix. Under successful replay and the matching worker
plan, `sixth` identifies the next launch, its full digest and
its position in the trace. The launch leaves the journal intact.
The physical prefix, earlier outputs and alignment of the submitted
work key still require evidence for the same production run.

[ReleaseDebits](proofs/NativeWorkReleaseDebits.lean) counts losing
worker passes and terminal launches without any probes. A matching
stopped execution retains its full CPU reservation. The independent
decision can discharge indexed events when the index is inactive.
The residual sets for extra, boundary and transfer events still need
coverage and numerical bounds on the original population. The
registered memory packet and the historical two-lookup fixture
have separate checks. Neither supplies deployment provenance.

[FirstCached](proofs/NativeWorkFirstCached.lean) counts first
visits to eight-word keys on the generated classical path. With
at most 24 earlier reads, 31 cached links cannot all have strictly
increasing first-visit positions. Counting the first return to an
earlier or identical address gives 300 possible targets. The next
30 steps add 1,185. This discharges the fully cached term for this
caller, including repeated addresses and failed searches. For
longer adaptive callers, `mixedPrice` retains the ordered case.

[FirstJoint](proofs/NativeWorkFirstJoint.lean) charges the union of
these compatible first corrections on a single sampled Block* family
with an independent uniform table outside the two work domains.
For a list of n eligible inputs fixed before sampling, the charge is
at most (n × (729 × 2⁶⁴ + 1,485) + 2) / 2²⁵⁶. The submitter can choose
after seeing the sampled pair. For n ≤ 4,095, the repeat terms and
the one work comparison together fit one unit of 2⁻²⁰⁹. The main
sampler still costs 95,551,488 such units per input. The component
quota alone does not bound how many different inputs can be chosen.
`with_remainder` leaves unlisted inputs, chaining disagreements, cap
mismatches, authentication conflicts and unmatched submissions on
that same population. This calculation supplies no budget credit,
fixed BLAKE2s rate or quantum Fiat–Shamir theorem.

[MemoryLabels](proofs/NativeWorkMemoryLabels.lean) matches the
chronological probe records to starts before restricting them to
the two registered owners. Discarded probes and repeated keys keep
their positions. The exact count leaves verification-only reads,
full reads without an issue ticket and failed exports outstanding.
It depends on complete, synchronized reservation and wire records.

[ReducedRead](proofs/NativeWorkReducedRead.lean) checks the four
machine streams, the separate initialization and teardown stream
and the BLAKE2s stream at the bridge. Each machine consumes 128
setup words, 128 memory words, 128 witness words, two nonce words
and 768 evaluation words before its generated continuation.
`machine_offsets` identifies the 1,154-word prefix, and the source
check pins the four dispatch modules and their dimensions.
`audited` derives the counted reader and dispatch positions from
the checked tape, captured rows and earlier frames. The inherited
positive child count rules out a successful local count of 4,095.
The generated continuations, dispatch origin, loaded image and
ground execution premises remain explicit.

[SubmissionBinding](proofs/NativeWorkSubmissionBinding.lean)
finds a unique command position before filtering rejected commands.
It compares the independently returned flag and register bytes with
the NC4 release reference, including rejection and register order.
`inspect_release_independent.lean` exercises duplicate scopes, the
registered guest and inconsistent positive returns. It uses a
sample tape twice by default. A real deployment requires independent
source and submission records, including the actual returned bytes.

[JobClock](proofs/NativeWorkAppDenseJobClock.lean) recovers the two
event offsets for each job from the lane reports. Each probe costs
one issue and one completion. A parallel lane also polls at the
start of each attempted group of 65,536. Its last operation can be
a publication or a poll that stops the lane. Exhaustion without a
hit has no extra operation. The four remaining observations are
the start, verification, digest and report.

For a completed worker stream, `checked` derives the event order
and the 77 timed draw rows from the same jobs. Different worker
interleavings with the same lengths and hits give the same offsets.
The calculation retains the ordering of repeated keys. It cannot
recover the order of issues inside a job or authenticate a log.

The gate inspector above checks all 77 rows against this clock.
Starting from the checked GKR output, it uses 1,096 recorded payload
words and 35 reported nonces to regenerate the WHIR seed sequence
and compare the remaining actions, reads and 53 advances. The lane
reports predict 27,257,264 observations. Each one-tick change to a
WHIR advance and each one-word nonce increment was rejected. The
inspector reads only a prefix of the worker stream. Checking the
entire stream still requires the full worker driver.

[SourceReadback](proofs/NativeWorkSourceReadback.lean) replays the
ordered registration decisions, including refusals. It locates the unique
slot for a ticket and decodes the request number from the eight bytes in
the launch. Independent submission failures remain in the review.
Authenticity of the records and their relationship to the deployment
are separate obligations.

[MemoryDecode](proofs/NativeWorkMemoryDecode.lean) partitions the memory
remainder after successful label recovery and read auditing. It counts
probes without a registered owner, verification positions and full reads
with or without a matching earlier issue. Repeated equal inputs do not
by themselves identify a physical occurrence. All four counts remain
in the ledger.

[ReducedContinuation](proofs/NativeWorkReducedContinuation.lean) supplies
the GKR and WHIR continuation for the four reduced machine readers.
In add, jump, shift and memory order the fixed lengths are 95,852,
101,858, 104,066 and 91,266 words. Each requested sibling adds eight
words. Truncation and rejected paths are retained. Matching the generated
Rust readers and the independent log argument still requires evidence.

[RetainedPrior](proofs/NativeWorkAppDenseRetainedPrior.lean) rebuilds
the earlier postings from the public history and the opening from
the depot and draw keys. This gives the 18 coefficients of the sixth
work message before its nonce. Physical authorization and independent
opening authentication remain separate.

[FirstChronology](proofs/NativeWorkFirstChronology.lean) bounds the
routed public caller at the fifth join by 24 eight-word reads, counting
occurrences. This rules out the ordered 31-visit case at that cut. The
passing delivery reaches 54 before correction and 55 with correction.
The join bound does not extend to later calls. Pricing still requires
coverage of the declared sources and the other receipt cases.

[PhysicalPrefix](proofs/NativeWorkAppDensePhysicalPrefix.lean)
recovers the first four job streams from the checked driver states.
For the fifth job it compares contested commands to an arbiter using
the absolute tick and enabled choices. The comparison covers the join
and a rejected digest, without requiring a successful continuation.
The registered result connects an authorized trace to the ordered
journal. A match cannot establish when the arbiter was chosen.

[ConcreteActions](proofs/NativeWorkConcreteActions.lean) decodes the
action log for an application replay. There are 400 seeded frames,
342 direct digest views and five fresh replies. They account for 18,509
action words and 851 compression rows. The read sequence has 2,227
words. The separate worker attempts are outside this compression count.
Replay retains unconsumed words. Completion proves exhaustion. The
fifth and sixth jobs are linked by 31 draws, the fresh correction
and the 18-word commitment. Capture provenance remains external.

The gate inspector runs the Lean frame decoder against the saved
action words, compares the sequence of tags and widths to the
schedule and checks that re-encoding gives the original words. For
all 851 rows it reconstructs the chaining value, input, mixed state
and output from the compression address. The saved capture passed.
Dropping the last word, appending a word and setting the first tag
to three each failed the framing check. These tests use the same
action stream for both projections. They supply no independent
record of the internal compression states.

[ReleaseCoverageCount](proofs/NativeWorkReleaseCoverageCount.lean)
counts distinct stopped logs on the original table population. It
distinguishes unread keys from probe-only keys and full replies.
Short outputs, failed retries and repeated keys remain charged. Its
release result still needs the independent report and a passing debit
test. The concrete controls do not supply a production population.

[FoldSeries](proofs/NativeWorkAppDenseFoldSeries.lean) relates a
successful generated continuation to the five later WHIR rounds. It
accounts for 31 worker calls and carries the read counter from 89 to
173. The last round leaves 576 entries and one coordinate. Starting
from an independently registered submission instead gives the round
comparisons and outstanding discrepancy cases. Those cases still
need quantitative coverage.

[The reduced reader check](check_reduced_continuation.py) reconstructs
the four machine schedules and compares the ordered tables and the
operations that consume them. The standard check requires all three
Lean schedule files. Run the additional regression tests from this
directory with `python3 -IB test_reduced_continuation.py`. They edit
source text in memory and leave the working tree unchanged.

The comparison covers the generated Rust forms in the four native140
directories. It does not prove the behavior of imported primitives,
the compiled guest or a deployed verifier. Changes to the source
grammar can require updates even when behavior is unchanged.

[SourceHistory](proofs/NativeWorkSourceHistory.lean) folds fresh
commits from genesis. It checks the parent, selected heights, ordered
attachments and retained database rows before using the readback.
It derives the history, extension and attachment fields of
`SubmissionBinding.Authentic` under the stated interpretation of
the selected chain and raw reads. The record-only policy establishes
consistency. It cannot authenticate a chain or prove a database
snapshot complete. Missing and failed records stay in the audit.

[FirstCoverage](proofs/NativeWorkFirstCoverage.lean) resolves dispatch
routes against the original command positions and an independently
declared menu. It keeps missed attempts and separates them from the
remaining chaining, cap, authentication and unmatched cases. Before
four reports, changing the worker selector leaves the offer unchanged.
For a registered retained template with matching inputs, an unresolved
selector difference requires at least four reports and a failed launch.
The rounded charge needs at most 4,095 resolved entries. The component
quota alone does not supply this bound, the predeclared menu or the
rates for the remaining cases.

[ActionReadback](proofs/NativeWorkActionReadback.lean) connects the
registered application replay, the 747 action frames, worker byte
stream and all 77 timed advances. It uses absolute worker positions
and keeps losing probes. The driver folds the same streaming step
over chunks and checks the final carry and worker state at EOF.

```sh
lean -j1 -s524288 --run inspect_action_readback.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE"
```

The files must be stable throughout the read. The compression rows
are reconstructed. The separate `checkBoundary` interface requires a
capture of compression calls that the standalone fixture does not
include. The driver does not claim to verify this additional channel.

[MemoryOccurrence](proofs/NativeWorkMemoryOccurrence.lean) ties a
completed search to its worker start, winning issue, completion and
journal position. With `r` reported rounds, successful checking of
the consecutive search profile gives `r + 3` host draws, then one
terminal verifier draw. Only the last draw can lack an earlier
matching issue. Both verification and full reads count `r + 4` times.
Unowned probes remain charged separately. The distinct-name bound
does not replace these occurrence counts. Other schedules, missing
records and stopped executions retain their existing obligations.

[PhysicalStream](proofs/NativeWorkAppDensePhysicalStream.lean) locates
the fifth search by the lengths of the preceding worker runs. At each
race in that search, it compares the recorded command to a supplied
arbiter on the current tick and enabled menu. A disagreement leaves
worker validation and losing probes intact. Run the inspector with an
explicit comparison policy, for example

```sh
lean -j1 -s524288 --run inspect_physical_stream.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE" first
```

The exit codes are 0 for agreement, 1 for disagreement, 2 for an
incomplete capture and 3 for an input or transition error. A match
cannot establish that the scheduler was chosen independently. The
generated caller also requires evidence for the owner and issued packet.

[FoldResidual](proofs/NativeWorkAppDenseFoldResidual.lean) distinguishes
297 comparisons across the later WHIR folds. Repeated queries keep
their occurrence indices. A first disagreement has a unique position.
Unpriced submissions and uncovered application events remain in the
original population. The classification supplies no probability rate.

[ReducedLog](proofs/NativeWorkReducedLog.lean) derives the standalone
lookup from ordered host captures. It binds producer and bridge dispatch
positions to proof bytes and worker records. The recorder alone lacks
the host envelopes, absolute offsets and independent return observations
needed to establish this match.

[SourceLiveIndex](proofs/NativeWorkSourceLiveIndex.lean) checks ordered
raw index records, positive counters, separate historical markers and
retained journal rows against the history model. Authentic snapshot
reads, physical iterator completeness and deployment correspondence
are still required.

[ReleaseCensus](proofs/NativeWorkReleaseCensus.lean) checks lower and
upper debits with separate rounding for each column. A complete panel
covers the stopped transcripts for one coin by counting compatible
tables. If every representative reads at least one key, completeness
requires at least `2^1792` representatives. A smaller panel can rule out
affordability without proving coverage. The direct control case requires
the specified engine binding. No deployment population or production
certificate is supplied here.

[RegisteredPrior](proofs/NativeWorkAppDenseRegisteredPrior.lean)
checks the transition from the fifth search to the sixth launch. Under
the stated owner layout conditions, a generated wire longer than 9,452
words identifies an issued packet. The comparison ties 18 coefficients
to the registered action, tape suffix and worker input. It keeps the
following checks separate.

- The recorded owner and prefix must match the generated source.
- The arbiter must authorize the observed interleaving.
- The generated coefficients must agree with the received message.
- Transferring the contest bill requires equal ordered addresses.

Standalone replay does not establish these conditions. Rejected paths
and the ledger of the physical caller retain their original semantics.

[MerkleReadback](proofs/NativeWorkMerkleReadback.lean) reconstructs
the authentication paths of the standalone component, including repeated
queries and cached siblings. The 594 openings account for 4,147 leaf
compressions and 8,110 explicit sibling digests. Each stack pop adds
one parent compression. The replay fixture had 469 pops and 12,726
Merkle compressions in total. The 851 action compressions are separate.

```sh
lean -j1 -s524288 --run inspect_merkle_readback.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE"
```

This standalone inspector checks the reconstructed paths and exercises
the boundary comparison with synthetic length changes. Worker execution
and independently observed compression boundaries require separate
evidence.

[ReducedRecorded](proofs/NativeWorkReducedRecorded.lean) checks the
standalone sequence at slot six against the recorded producer inputs.
The fixture consumed 141,692 words. Its occurrence in a particular
parent additionally requires the parent tape, the trusted bank and
the other components.

```sh
lean -j1 -s524288 --run inspect_reduced_recorded.lean "$FF09_APP_OUTPUT" "$FF09_ALL_CAPS" "$FF09_PRODUCTS" "$FF09_STANDALONE"
```

[FirstAgreement](proofs/NativeWorkFirstAgreement.lean) relates the
first receipt comparison to the earlier worker returns, header and
opening path. The numerical sample charge still needs an independently
declared plan of at most 4,095 entries. Missed sources and residual
events keep their separate terms.

[MemoryStops](proofs/NativeWorkMemoryStops.lean) counts completed and
outstanding checks on interrupted worker paths. It distinguishes a
winner check from an unmatched verification. The automatic numerical
case covers a nonempty audited interruption of the initial two-component
memory search. Other paths, unowned starts, reservations and outstanding
name charges still require evidence.

[SourceReads](proofs/NativeWorkSourceReads.lean) separates the per-height
ancient-store check from the membership path that tries an ancient read
first and falls back on an empty result. The startup deletion scan only
observes keys. A complete snapshot needs independent values, coherent
point reads and iterator semantics. The adapter checks supplied
observations. Deployment and binary correspondence are still external.

[Dispatcher](proofs/NativeWorkAppDenseDispatcher.lean) derives
the fifth worker selection from a fixed calendar of readiness,
mutex availability and tie priority. Its ranks have no conversion to
cycles or work credit. The `first` comparison corresponds to simultaneous
readiness with priority for the spawned lane. Two legal operations can
be enabled at once, so checking legality alone does not determine
the next command. A recorded execution cannot establish prior choice
of a calendar or its use on other tables.

[FoldCapture](proofs/NativeWorkAppDenseFoldCapture.lean) locates the
application lookup and WHIR positions in the chronological journal and
recovers the comparison from a registered invocation and a typed archive.
For one stopped history the recovered application contributes at most
297 comparison positions and at most one first discrepancy. Unresolved
histories retain their charge. The archive contents, host execution,
independent producer alignment and numerical event prices still require
evidence.

[ReleaseSymbolic](proofs/NativeWorkReleaseSymbolic.lean) checks the
symbolic release census and the retry policy on the pinned control
engine. Success, success after retry and rejection consume respectively
three, four and two visible answers. Rejection retains both issued starts.
For the control engine the proof derives the obstruction for an active
registered selection at width at least 32. This test cannot certify
production engine or registration provenance.

[PriorReadback](proofs/NativeWorkAppDensePriorReadback.lean) recovers
the scheduled fifth search journal and checks the generated prefix
and the next 18 coefficients separately. The optional evaluation file
contains 330 ordered pairs of six-limb values, 3,960 little-endian words
in `evaluationFile` order. It must come from the independent producer.
Agreement between the action and submitted tape alone cannot establish
the producer result.

```sh
lean -j1 -s524288 --run inspect_prior_readback.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE" first "$FF09_GENERATED" "$FF09_EVALUATIONS"
```

The policy must be selected independently of the observed worker
stream. Replacing `first` with `--files-only` skips the worker check
and never returns success. Exit code 4 marks an unavailable channel.
The initial run without the evaluation file returned 4. The independent
regeneration and separate physical checks are described below.

[CompressionOrder](proofs/NativeWorkCompressionOrder.lean) reconstructs
the interleaving of commitments, work checks, draws and Merkle openings
on a successful registered verifier run. The saved component consumed
1,035 turns, 747 frames, 2,227 read words, 36 jobs and 77 timed advances.
With 594 openings and 469 stack pops this totals 13,697 compression rows
including the incoming seed. The 5 fresh advances are counted once.

```sh
lean -j1 -s524288 --run inspect_compression_order.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE"
```

This driver checks reconstructed rows and synthetic comparison boundaries.
The separate action reader completed 27,257,264 worker observations,
including 13,628,385 discarded candidates and 36 passing candidates.
Neither result establishes physical compression provenance, speculative
execution or the Rust order on rejected prefixes.

[CompressionStops](proofs/NativeWorkCompressionStops.lean) distinguishes
an observed rejection from an unsupported or missing observation. The
driver checks the recorded file sizes before replay. On the modeled
first WHIR endpoint rejection the proof cursor reaches word 9,314 and
the request cursor reaches word 4,802. The rejected step consumes 18
coefficient words and 14 request words without adding a compression.
When authentication finishes and final agreement fails, all 23 openings
have already consumed 2,944 proof words and produced 299 compression rows.
A failed authentication retains the rows completed before it stopped.
The reader reports an audited stop or an unresolved replay as an error.
Missing inputs do not establish that zero work occurred. The standalone
capture still needs independent evidence of calls on rejected paths.

[ReducedBank](proofs/NativeWorkReducedBank.lean) binds the four pinned
setup caps to the 512-word bank prefix. It distinguishes the parent
reader from the isolated application recording. The application exits at
PC 1,165,380 and its saved proof begins with 0. The reduced parent needs
PC 3,858,172 and first cap word 2,446,911,309. The original unrolled
producer registration, bridge input and physical delivery remain required.
The fresh path does not establish resumed execution.

[FirstAdmission](proofs/NativeWorkFirstAdmission.lean) bounds the
preselected source count by 2,916 for an admitted queue with one optional
opening per request. A matched ticket has at most one entry. Unreadable
openings still incur the missed-source obligation. Arbitrary alternative
lists, independent registration and complete production capture are not
established by admission.

[MemoryReservation](proofs/NativeWorkMemoryReservation.lean) accounts for
interrupted searches, unfinished launch batches and rejected attempts.
The active eleven-component case reserves 108,343,098,657,308,934,144
CPU debit units under the checked layout. The remaining allowance depends
on the earlier reservations. Durable records, worker order and binding to
the actual engine and memory book remain external.

[EvalPairs](proofs/NativeWorkAppDenseEvalPairs.lean) derives the
660 extension values for the sixth message from the masked columns and
earlier fold. The Rust test in that module used eight producer inputs
and no submitted sixth coefficients. It checked 16,777,216 mixed rows
and 8,388,608 folded entries, then emitted 15,840 bytes. The SHA-256 was
`b7020b016d70bc9076d35083a339f14f377b1dbd79c3ad9f16f440c6222d0153`.
The files-only inspector matched the 68,798-word prefix and all 18
coefficients. Its exit code 5 means that both file comparisons matched
with the worker stream unchecked. The separate schedule result below
still applies. The formal bridge requires the genuine masked job, the
earlier script and the association of the cap and branch records.

[CausalSchedule](proofs/NativeWorkAppDenseCausalSchedule.lean) separates
three comparisons. Command agreement suffices to reproduce delivery,
ordered probe agreement identifies the journal, and equal per-lane counts
can identify the exposed cells. These are separate hypotheses.
On the saved stream the preselected `first` policy failed at tick 7,829.
It chose poll 0 and the observed poll was 1. The reader finished with
3,960,463 races and zero pending probes. Its schedule verdict was
`MISMATCH` with exit code 1. The fifth search issued 1,048,576 and
977,802 probes on its two lanes. Agreement with the preselected caller's
counts remains unestablished. The physical bill and the comparison
failure both remain in scope.

[SourceDecision](proofs/NativeWorkSourceDecision.lean) distinguishes the
transaction's parent snapshot from the selected provider block, handles
negative callbacks and derives the registered receipt decision from the
decoded index and recorded inputs. The compiled adapter, independent
sender evidence, chain selection and coherent storage observations
still require deployment evidence.

[AppDenseLaneBounds](proofs/NativeWorkAppDenseLaneBounds.lean) compares
the two worker schedules on the same table. Job five starts at tick
7,828 with 21 work bits. The saved fields record 1,048,576 misses in
lane 0 and 977,802 probes in lane 1, which found nonce 1,960,841.
The registered lane-0 priority would require strictly more probes from
lane 0 under these observations. Equal winners do not give equal bills.
This is a second incompatibility in addition to the poll at tick 7,829.
The exposure comparison handles increasing events and preserves the
original population. It does not equate ordered histories or pay for
additional reads in the complete caller.

[ReducedCapture](proofs/NativeWorkReducedCapture.lean) reads a length-
delimited parent record and checks component boundaries, launch indices
and the bridge input against the producer. It records missing, malformed
and inconsistent attempts separately. The test-only [capture patch](parent_capture_test.patch)
records the Unrolled result before assembly of the bridge input. To
check the transport in a disposable copy of the pinned checkout, run
these commands at its root.

```sh
git apply --check cs_formal_verification/syscoin/parent_capture_test.patch
git apply cs_formal_verification/syscoin/parent_capture_test.patch
cargo test --locked --offline -p prover_pipeline --features pow_audit --lib ff09_parent::framing_ -- --test-threads=1
```

The two in-memory tests cover framing, ordering, truncation and
alignment. They do not start a prover. The separate ignored capture
uses a fixture batch label and requires private inputs, audit storage
and a fresh reserved scope. No historical parent is reconstructed.
Independent evaluation tables, verifier logs and actual job provenance
are still needed for production correspondence.

[FirstExternal](proofs/NativeWorkFirstExternal.lean) separates the
commitment message and worker choice from the final check and draw.
The [application inspector](inspect_first_external.lean) decodes the
5757 owner and worker observations, joins the finished worker state,
checks every recorded probe and computes the challenges before reading
the saved answer. Run it on the server with the same Lean path as the
other application inspectors.

```sh
lean -j1 -M 6500 -s524288 --run inspect_first_external.lean "$FF09_APP_OUTPUT"
```

The captured run had 1,952,929 observations, 1,952,923 worker inputs
and joined nonce 910916. All 42 words matched. The distinct historical
320-transfer fixture uses a 400-word message and nonce 327954. Its
42 words matched a separate reconstruction using Python's BLAKE2s.
The inspector uses recorded worker transitions. These checks neither
register a scheduler in advance nor establish a rate over all tables.

[AppDenseFoldStops](proofs/NativeWorkAppDenseFoldStops.lean) locates the
first failing fold and excludes a successful receipt on the same bound
inputs. Unknown or malformed evidence remains unresolved. The population
and pending charges are unchanged. [SourceWire](proofs/NativeWorkSourceWire.lean)
connects the envelope codec and typed commitment order to the modeled
header, history and callback checks. Its executable examples include
ordinary and typed entries and guarded parent selection. This projection
does not supply the deployed sender, chain history or EVM execution.

[CompressionCapture](proofs/NativeWorkCompressionCapture.lean) compares
a new standalone verifier run against the independently reconstructed
sequence of compression inputs, intermediate states and outputs. The
[test patch](ff09-compression-capture.patch) is for a disposable checkout.
Use the reproduction commands in the module and the
[inspector](inspect_compression_capture.lean) with the same Lean path
as the other application checks. The patch is not applied to the build.

The hermetic control and saved-component test passed. The plain and
Reader passes each consumed 141,692 proof words and recorded 13,697
ordered calls with one incoming seed. Both matched Lean, including 594
openings. A changed plain proof cursor and a changed final Reader output
each returned mismatch (exit 1). A truncated recording returned unresolved
(exit 4). The two passes test one logical verifier sequence. This was a
new instrumented host execution. It supplies neither historical production
provenance nor a probability comparison between BLAKE2s and an oracle.

[ReleaseFailureSource](proofs/NativeWorkReleaseFailureSource.lean)
keeps a failed worker exit separate from an existing file and distinguishes
header screening from verification. In the cross-project test the nine-byte
mock passes the header check but supplies only 32 retained words against
a minimum of 343. No release receipt follows. A reported result for an
unreportable attempt counts as a fault. With at most 2^144 choices this
excludes the target. At 2^145 such a case requires exactly one fault and
at most 11,637,383,071,994,478,591 units of remaining spending. These are
conditions on the original population. Neither the test nor the theorem
measures production exception frequency.

[MemoryAttribution](proofs/NativeWorkMemoryAttribution.lean) checks the
owner, first delivery, challenge words, starts, reports and observed issues
against the separately regenerated cap inventory. From this directory
with the checked modules on `LEAN_PATH` run

```sh
lean -s524288 -j1 -M 6500 --run inspect_attribution.lean "$FF09_APP_OUTPUT" "$FF09_ALL_CAPS"
```

The isolated two-worker application search at 19 bits recorded 976,453
issues (524,288 and 452,165). This checks the supplied records. Binding
the real caller, stage, reservation and original messages to those records
still requires independent evidence. The later fifth search is separate.

[AppDensePriorSource](proofs/NativeWorkAppDensePriorSource.lean) derives
the slot-6 prefix, ordered evaluation pairs and coefficient output under
the checked execution and readback premises. The new ignored Rust test
starts with the physical column body, eight address words and 42 external
words. Both saved copies of the initial commitment are excluded. It
regenerates that commitment before starting the transcript. Use fresh
absolute input and output paths on a dedicated CPU host. From the repo root
with the standalone captures available run

```sh
mkdir -m 700 "$FF09_INITIAL_INPUT"
dd if="$FF09_COLUMN_OUTPUT/255.le32" bs=4 skip=149 of="$FF09_INITIAL_INPUT/body.le32"
dd if="$FF09_APP_OUTPUT/owner.le32" bs=4 skip=111 count=8 of="$FF09_INITIAL_INPUT/top.le32"
cp "$FF09_APP_OUTPUT/challenges.le32" "$FF09_INITIAL_INPUT/external.le32"
export FF09_INITIAL_INPUT FF09_CAUSAL_DIR
export CARGO_PROFILE_TEST_OPT_LEVEL=2 CARGO_PROFILE_TEST_DEBUG=0
export RUST_MIN_STACK=67108864 RAYON_NUM_THREADS=2
suite=gkr::prover::dimension_reduction::app_reduction::causal
cargo test --locked --offline -p prover --lib "${suite}::" -- --test-threads=1
cargo test --locked --offline -p prover --lib "${suite}::from_column_body" -- --exact --ignored --nocapture --test-threads=1
cd cs_formal_verification/syscoin
lean -j1 -s524288 --run inspect_prior_readback.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE" --files-only "$FF09_CAUSAL_DIR" "$FF09_CAUSAL_DIR/eval-pairs.le32"
```

The regenerated initial cap matched both records. The run reproduced
30 saved files and 68,798 submitted words. The 330 ordered evaluation
pairs (SHA-256 `b7020b016d70bc9076d35083a339f14f377b1dbd79c3ad9f16f440c6222d0153`)
gave the 18 recorded sixth coefficients. The readback kept exit 5 for
file comparisons only. Reproducing the 21-bit nonce 1,960,841 does not
reproduce the worker interleaving. The preselected first policy still
disagrees at tick 7,829 (expected worker 0, observed worker 1).

#### Core status and exact guest replay

[NativeWorkCoreStatus](proofs/NativeWorkCoreStatus.lean) models the returning
[worker](https://github.com/syscoin/syscoin/blob/e154b0dbc70b667fcd52fef3f56534f96e001f61/src/native/src/lib.rs#L6-L83)
and [receipt check](https://github.com/syscoin/syscoin/blob/e154b0dbc70b667fcd52fef3f56534f96e001f61/src/native/proof.h#L16-L25).
It uses the direct Ext6 profile with a counted NC4 proof. This section
concerns supplied sidecars. It does not model missing historical data.

* `unavailable_iff` isolates worker creation failure after preflight.
  `buffer` preserves the initial buffer on both non-success paths.
  `release_iff` connects the three-way status to the fixed Lean reader
  for every input and carrier. A successful Rust return still needs
  the caller's receipt comparison.
* `accepted_trace` uses that one accepted wire to recover the 64 bytes,
  an exhausted NC4 expansion, both component walks and the memory message
  in both encodings. It relates the child's statement and image to the
  terminal answer. The new calls add one to six components to the inherited
  count. The total is at most 4,095 and the program count at most ten.
* `checkReplay` is a separate offline cross-check. It takes a proof,
  guest image, text, cycle bound, raw input tape and batch. It compares
  the entire key and statement returned by the modeled worker and runs
  the independent [guest interpreter](proofs/NativeWorkGuestRun.lean).
  `replay_iff` ties this test to a checked receipt for that key and
  statement and an execution on that same tape. It needs no hash
  injectivity premise. `replay_accepts` gives the direction from a
  successful cross-check to native acceptance.

Core does not run the offline guest check. A general soundness argument
must still derive the inner witnesses from recursive verification or
bound the cases where that derivation fails. The [settlement model](proofs/NativeSettlement.lean)
keeps child selection, opening evidence, image binding and the guest
execution obligation explicit. The status projection does not discharge
those obligations, a concrete transcript reduction, or the correspondence
between the compiled code and the model. It changes no security budget.

#### From a Core return to the 138-bit target

[CoreDescent](proofs/NativeWorkCoreDescent.lean) uses the same production
profile model and a registered guest program. Its conclusion addresses a
specific question. If a receipt verifies for this batch, is there **some**
input tape on which the guest returns this statement within the budget?
It does not recover the prover's original tape or establish the history of
a submitted transaction.

* `descend` follows one child occurrence at a time. A successful terminal
  call leaves at most nine inner programs. The incoming image is the one
  supplied by the parent. An inner stop names the depth, occurrence and
  missing opening or unequal images with the same digest at that edge.
  The argument needs no comparison between unrelated images.
* `reduction` starts from the modeled three-state Core check. Given
  the program inventory, layout and exit code, it yields an independent
  replay witness or an explicit `Outstanding` case. These cover a mismatch
  between the two payloads under the receipt digest, a disagreement with
  the registered terminal image, a missing attached occurrence, an inner
  stop, and a checked application without the intervening guest execution.
  The supplied projection and origin relation must describe the actual
  occurrences for the classification to have operational meaning.
* `receipt_138` counts accepted statements without such an execution in
  a nonempty finite population. For each of the 4,095 component slots and
  ten program slots it requires a bound on the entire assigned event.
  The events can overlap. Rejections remain in the population. The proof
  also requires a bound on every outstanding case outside those events.

The [no-lookup-credit subtotal](LOOKUP_BUDGET.md#sensitivity-to-work-assumptions)
uses 2,136,295,024,442,506,193,850 units of 2⁻²⁰⁹. The target permits
2⁷¹ units. `allocation` leaves 224,888,216,992,316,412,998 units for the
combined remainder, about 9.5244% of the target. This preserves the
19-bit memory work assumption and existing WHIR terms. It does not
establish that the remaining events fit.

For a production claim the event bounds must cover the complete choice
and retry process for the specified experiment. Counting submitted
components supplies no such evidence. The proof requires a justified
connection from the implementation to the model, including the actual
GKR and WHIR checks, digest and transcript assumptions, inner openings
and guest semantics. Any additional transfer cost must also fit the
overall allowance. This is a conditional classical statement.

#### Applying the measured ledger to native returns

[CoreMeasured](proofs/NativeWorkCoreMeasured.lean) starts with the existing
[bounded caller](proofs/NativeWorkBudgetProjection.lean) and an independently
supplied Core trial for each point. It keeps the whole population,
including rejections and local worker failures.

1. `replay_bytes` recovers the selected key and statement and the 64 worker
   bytes from a successful recorded replay. `matched_iff` relates that
   replay to a returning worker for the exact batch and NC4 wire.
2. `sameBatch_iff` compares the full input preimage and output encoding.
   This test does not rely on an equality of digests to identify batches.
3. `flag_iff` identifies accepted trials with neither matching history nor
   an independent replay on the selected guest tape. A failed guest replay
   leaves that trial in the count. It cannot by itself prove an invalid
   statement. `count` adds these trials to the existing ledger loss.
4. `native_138` uses the **scheduled** 140-bit estimate from
   `BudgetProjection.admitted_140`. If the additional flagged fraction is
   at most 3 × 2⁻¹⁴⁰, the combined fraction is at most 2⁻¹³⁸.
   Both terms use the same denominator. No independence assumption enters.

This route requires the existing joined-caller and local evidence, the
public budget bound and a bound on the flagged population. The measured
model explicitly prices at most 54 Unified positions and retains other
costs in its residual. A finite set of successful test runs cannot supply
the required distribution. This allowance is exclusive to this route.
It cannot be added to the 9.5244% remainder in the full-cap calculation.

#### Historical Core boundary control

[inspect_core_pin.rs](inspect_core_pin.rs) is a test suffix for the
`verify` and `sysnat_verify` functions from Syscoin Core
`6d0deb02a6d31c14c78779d4f00be7480ecb1747`. Run the following in Bash
from each clean Airbender checkout with a separate empty absolute
`CARGO_TARGET_DIR`, the Core checkout in `CORE`, and the absolute path of
the suffix in `SUFFIX`. Use the repository toolchain and offline cache.

```bash
set -euo pipefail
export CARGO_TARGET_DIR
core=6d0deb02a6d31c14c78779d4f00be7480ecb1747
cargo build --release --locked --offline -p full_statement_verifier --no-default-features --features unified_verifier_only
out="$CARGO_TARGET_DIR/release"
git -C "$CORE" show "$core:src/native/src/lib.rs" | sed -n '3,50p' > "$out/diagnostic.rs"
cat "$SUFFIX" >> "$out/diagnostic.rs"
dirs=()
while IFS= read -r dir; do dirs+=("-L" "dependency=$dir"); done < <(find "$out/build" -type d -name out | LC_ALL=C sort)
rustc "${dirs[@]}" --edition 2021 -C opt-level=3 -C lto=fat -Clinker-plugin-lto=no --extern full_statement_verifier="$out/libfull_statement_verifier.rlib" -L dependency="$out/deps" "$out/diagnostic.rs" -o "$out/diagnostic"
"$out/diagnostic" "$out/control.nc4"
sha256sum "$out/control.nc4"
```

Core's Airbender dependency `e39610a689442d72f86576f8684bf3753fe11019`
and PR revision `31b0a5e9bc7bbee30471c99920ee6b36a929ab5b` each gave
the same 1,272,278 bytes (SHA-256
`889d31ae4e124deed1d80bb09963ee67e75d17a6f1255ad5f8aa172c06a9175b`)
and identical 64-byte receipts on the historical 320-transfer fixture.
Both wrappers rejected empty, nine-byte mock and truncated inputs without
changing the output buffer. The mock triggered the worker assertion
`num_unified_circuits > 0`. The wrapper handled the failed join.
This tests selected Core source with unwinding enabled. The historical
recursion identity begins with `ff09ebc1`. The release identity begins
with `5a752aa7`. The test supplies no release acceptance, full node build
or deployment correspondence.

[ReducedSource](proofs/NativeWorkReducedSource.lean) reconstructs the 192
evaluation words for an Unrolled Reduced initialization and teardown job
from the independent column stream. It checks the registered binary,
sequence, prior cap and external challenges before comparing the product
words with the parent slice. The verifier logs remain separate inputs.
The source format has 32 columns, 2^24 rows and 4096-row tiles. Each
indexed stripe encodes one constant or exactly 4096 raw residues. A
missing, misordered or incomplete file cannot count as success.

In a disposable checkout, apply the [parent](parent_capture_test.patch)
and [source](reduced_source_test.patch) test patches in that order. Run
these commands from the repository root.

```sh
git apply --check cs_formal_verification/syscoin/parent_capture_test.patch
git apply cs_formal_verification/syscoin/parent_capture_test.patch
git apply --check cs_formal_verification/syscoin/reduced_source_test.patch
git apply cs_formal_verification/syscoin/reduced_source_test.patch
export RUST_MIN_STACK=67108864 CARGO_PROFILE_TEST_OPT_LEVEL=2 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked --offline -p cpu_execution_prover --features ff09-it-test --lib ff09_it::tests:: -- --test-threads=1
cargo test --locked --offline -p prover_pipeline --features ff09-it-test --lib ff09_parent::framing_ -- --test-threads=1
```

The two source tests and both parent regressions passed. No fresh
parent dispatch or offline reference run took place. A real capture
requires the original 5757 input, an unused reserved scope and enough
space for all audit records. The added source streams alone can take
17,188,264,000 bytes for eight jobs. The recorder can affect worker
timing. Keep unfinished attempts and their reservations. This does not
prove the recorded columns generated the registered commitment.

[AppDenseCallerCharge](proofs/NativeWorkAppDenseCallerCharge.lean)
compares distinct exposed cells from the caller through the sixth launch
with the worker and timed draw files. A repeated probe exposes only its
observed word until the full read. Ordering and origin still need their
own evidence. For n ≤ 2916 entries and N original tables, an additional
K tables outside the charged union fit this allowance when
K × 2^256 ≤ (2^47 − 1485n − 2) × N. The count of such tables is an open
premise. Neither a successful replay nor the count of distinct cells
supplies that bound.

[check_release_profile.py](check_release_profile.py) checks the pinned
Era deployment script and configuration against the qualification JSON,
release guest binary and text, and the Lean recursion identity, adapter
runtime digest and verification key. Use an Era source checkout at
`03ddca0860f8f40ffb3d527ec829ecce1b23354f` and the guest directory
containing `app.bin` and `app.text`.

```sh
python3 -IB cs_formal_verification/syscoin/check_release_profile.py "$ERA_ROOT" "$FF09_APP_GUEST"
```

The server checked the 15 fields with the fe795895 guest. An altered
qualification file and a truncated guest text each failed. The release
profile names Airbender e39610a6. These are offline source and file
checks. Live deployment, the selected code and receipt still require
separate observations.

[FirstAdaptive](proofs/NativeWorkFirstAdaptive.lean) treats one registered
application memory search followed by the public caller. For this route
in the ideal table model, the union of tests over continuations agreeing
on the exposed prefix has at most 729 elements. A stopped caller has no
eligible continuation. The bound charges earlier exposures and keeps
missed and remaining events explicit. The owner route needs the actual
input width and an independently selected policy. The 7,829 poll
disagreement remains. This gives no whole-protocol comparison rate for
the fixed hash.

### Historical Core receipt and release identity

[CoreResult](proofs/NativeWorkCoreResult.lean) models the native return,
the check on the tagged digest and the metadata kept by the caller.
[CoreReceiptControl](proofs/NativeWorkCoreReceiptControl.lean) computes
both Keccak digests for one 320-transfer statement. Given the historical
64-byte return and a joined successful call, the tagged historical digest
matches and the digest computed by substituting the release recursion
identity fails. The proof evaluates these two inputs directly and requires
no hash injectivity assumption.

On a Linux x86-64 test host with the Core build prerequisites, a populated
offline Cargo cache, the pinned Core checkout and the original historical
NC4 bytes, run

```bash
bash cs_formal_verification/syscoin/check_core_receipt.sh "$CORE" "$HISTORICAL_NC4" "$NEW_OUTPUT_DIR"
```

The output directory must be new. The check builds the pinned Core native
library from 6d0deb02 using its own lockfile. It compiles the extracted
version codec and CBlobCheck with the Core header and Keccak sources. The
historical proof returns the expected bytes. A changed digest, a different
identity, a malformed tag or length, and missing, truncated and mock data
fail their respective checks. The nine-byte mock triggers a caught worker
assertion on both paths. The historical input uses ff09ebc1. Substituting
5a752aa7 supplies a negative control only. A fresh release execution,
transaction provenance, queue execution and chain selection remain open.

[AdapterSource](proofs/NativeWorkAdapterSource.lean) follows the direct
sender, batch decoder, executor and verifier calls through the receipt
lookup at 0x67. It specializes the modeled registration to the pinned
chain 5757 settings. The outer reader covers the normal sender envelope.
A reader miss need not be a Solidity revert. The proofs require authentic
state observations, compiled code correspondence and deployment evidence.

[ReducedCommitment](proofs/NativeWorkReducedCommitment.lean) computes
the Unrolled Reduced tree from physical columns, checks the prior memory
cap and parent slices, and retains incomplete attempts. The registration
and the actual capture still need to come from the same execution.
[GkrReceived](proofs/NativeWorkGkrReceived.lean) separates the submitted
slot-six reduction frame from the subsequent cubic commitment. Its price
for aligned visits retains the prior-visit term. Unbound visits remain
outside that estimate. The dense ordinary table and seeded vector results
use different experiments and do not establish a fixed-hash comparison.

[ReducedLimits](proofs/NativeWorkReducedLimits.lean) accounts for
probe issues and completions, markers, digest rechecks, verification
reads and transcript words separately. The storage limit controls
capture. It does not stop the underlying work. A legal extreme in the
two-worker ideal model already exceeds 26 GiB of observation memory and
80 GiB of wire storage for the first memory search. This is a worst-case
result with no frequency estimate. It does not predict typical usage.

For one diagnostic envelope with 2^26 observation slots, the maximum
probe limit in this calculation is 33,324,802. Its observation wire and
parent binary ceilings sum to 1,692,056,304 bytes. This excludes JSON,
witness columns, the running prover, other captures and allocator costs.
The executable path, source widths and memory behavior require their
own checks. The parent export alone does not supply the terminal reader
and step buffers. An exhausted recording still counts as an attempt.

[AppDenseAfterSix](proofs/NativeWorkAppDenseAfterSix.lean) relates
the next two WHIR messages under the registered capture, base and
scheduling premises. Given the sixth message agreement it derives the
3,960-word row file length and compares the next message on the proof
and action tapes. The conclusion retains either a discrepancy or a
matching next step. It does not resolve the worker mismatch, charge
all discrepancies or show that every submission has such a capture.

### Work beyond the recorded prefix

[AppDenseSpill](proofs/NativeWorkAppDenseSpill.lean) discharges the
additional table count in the first-work calculation for a specific
relative exposure threshold. In the ideal ordinary table, take the union
over both lanes and all 256-bit seed vectors of missing an entire initial
window in the 21-bit search. The window has 703,922,176 probes. The
exceptional set has at most floor(N / 2^210) tables out of the original N.
The bound uses the actual low-word predicate. It does not select the seed
by conditioning on a successful run.

For n later DenseMix steps, the threshold is the number of
declared entries times (1,407,845,120 + 8n). At n = 0 and 2,916 entries
this is 4,105,276,369,920 additional cells. The preflight theorem
retains both unclassified terms outside the charged set. The projection
does not bound arbitrary later reads or replace the recorded order.
The absolute exposure objection in Debit.obstruction still applies.
This threshold is analytical. It does not authorize a recording cutoff
or modify the search. In particular, the first 19-bit search and the
failed comparison at tick 7,829 retain their separate obligations.

[FirstSelection](proofs/NativeWorkFirstSelection.lean) reads the first
registered owner and schedule and distinguishes stopped, missed,
selected and remaining outcomes on each table. Under the certified
input premises, a missed dispatch requires a disagreement at a logged
probe. The disjoint sum keeps the missed and remaining probabilities.
A discrepancy in a supplied record alone does not pay either term.

[CompressionCaller](proofs/NativeWorkCompressionCaller.lean) runs the
standalone slot-six verifier from its input through the first cubic
message of layer 22. It derives the next request from the preceding
answers. The ordinary caller makes six requests. In the separate
compression experiment the prefix uses 31 calls for the committed
case and 29 for a stop. The theorem includes a cut before the first
coefficient. These are two different ideal experiments. Concrete
agreement on the checked prefix gives no distribution transfer or
numerical fixed-hash loss for the complete verifier.

### Final verifier observation files

For a private diagnostic, apply the [terminal test patch](terminal_capture_test.patch)
after the parent and reduced source patches in the same disposable
checkout. It records the words passed to the unified host verifier,
its accepted 16-word result and the four tagged meter words. It uses
the reader and step buffers retained by that invocation. The meter
must match the history. Missing or duplicate boundaries prevent the
parent test from completing the capture. The four new files accompany
the existing parent format without changing its framing. Keep the
attempt directory private, including pending files on error.

The public transport control runs without a fresh registered dispatch.
Set FF09_TERMINAL_ARCHIVE_DIR to a path that does not yet exist.
From the repository root after the first two patches, run

```sh
git apply --check cs_formal_verification/syscoin/terminal_capture_test.patch
git apply cs_formal_verification/syscoin/terminal_capture_test.patch
export RUST_MIN_STACK=67108864 CARGO_PROFILE_TEST_OPT_LEVEL=2 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked --offline -p prover_pipeline --features ff09-it-test --lib ff09_parent:: -- --test-threads=1
```

The archive regression compared direct and NC4 verification. The
reader file had 350 entries in 17,676 bytes and the steps file had
53,698 words. The return file had 80 bytes. Reducing either recording
limit by one rejected the capture. With the checked Lean imports on
LEAN_PATH, replay the saved historical files with

```sh
d="$FF09_TERMINAL_ARCHIVE_DIR"
lean --run cs_formal_verification/syscoin/inspect_steps.lean \
  "$d/terminal-words.le32" "$d/terminal-reader.le32" "$d/terminal-steps.le32"
```

This control exercises the transport with the historical identity.
It cannot establish a release invocation, an authenticated reservation
or a complete population of earlier attempts.

### Core connection after initial download

[CoreOmission](proofs/NativeWorkCoreOmission.lean) models ordered
extraction, missing and duplicate claims, rejection and disk retry.
[CoreConnect](proofs/NativeWorkCoreConnect.lean) specializes the
ConnectBlock decision after initial download across arbitrary ordered
transaction lists. At that call site disk loading alone cannot suppress
the presence check. A successful local decision for a native occurrence
requires the receipt check when the median time is at least the
selected reference minus 7,200 seconds, including equality, or when
both prior checked status and prefix authentication are absent.

An omitted native claim then requires a strictly older block and either
prior checked status or authenticated ancestry. In the latter case
without prior checked status, the model preserves the pending flag on
a successful connection. The indexed transaction, history, chain
selection, initial download latch and queue behavior still require
independent correspondence. The local decision alone does not prove
final settlement or actual block persistence.

### Worker choices, the first GKR point and the first batch

[PollEnvelope](proofs/NativeWorkPollEnvelope.lean) covers the audited
two-worker version of the fifth CPU search. On any modeled finite path
the already issued prefix admits at most two possible next requests.
Together these requests need at most eight new word positions, or two
when no winning value can yet be verified. Completion consumes an existing
ticket. The remaining-attempt bound uses the larger of the two fixed
priority totals under the stated endpoint premises. It does not choose
a priority order to match the recording.

For the measured profile, worker zero polls at 1,966,080 before worker
one publishes 1,960,841. This order is a consequence of the recorded
fields and transition rules. The earlier single-schedule comparison
still fails at tick 7,829. Neither the support bound nor that failure
authenticates the physical scheduler or supplies missing observations.

[GkrPoint](proofs/NativeWorkGkrPoint.lean) relates the 330-word reader
to the first four-coordinate point in the standalone slot-six verifier.
It counts repeated, overlapping and previously exposed requests on the
original ordinary-table population. Later decisions can restrict the
event counted in the numerator. They cannot select a new population.

The two estimates keep either degenerate first coordinates or excess
multiplicities of the fixed seeded operation in the charge. There is no
uniformity assumption for that operation. The new bounds require a
checked earlier sender and a numerical estimate of the remaining terms
before they can justify a production budget. Later GKR and WHIR events
and the concrete hash comparison remain separate.

[AdapterCommit](proofs/NativeWorkAdapterCommit.lean) models initialization,
a single batch-one commit and the direct 5757 proof call. The commit
writes the stored digest and advances the committed counter. The verified
counter remains zero until the modeled parent query succeeds. The file
also checks missing and incorrect receipts, refusal and rollback.
The projection depends on the external observations, callback and
history checks. It does not establish compiled execution or finality.

### Comparing Core's data checks with Lean

Run the [presence check](check_core_presence.sh) in the same Linux
environment as the receipt control, with the Lean toolchain and
LEAN_PATH set for the built supplemental modules.

```bash
bash cs_formal_verification/syscoin/check_core_presence.sh "$CORE" "$HISTORICAL_NC4" "$NEW_OUTPUT_DIR"
```

This repeats the receipt control and compiles CheckMissingPoDA and
ProcessNEVMDataHelper from the pinned Core source. The [C++ test](check_core_presence.cpp)
uses Core's check queue on its calling thread. The index flags, download
latch and authenticated-prefix result are test inputs. The test does
not load a chain database or exercise background worker races.

The [Lean reader](inspect_core_presence.lean) checks the same 192
missing-data cases and 32 native payload cases. These include a missing
pointer, empty data, the historical proof and one malformed byte, with
and without a reference time. The script compares both complete outputs.
With a reference, missing data fails at 7,200 seconds. At 7,201 seconds
it passes this presence check. The separate status and authentication
checks still apply. No fresh release proof is supplied by this test.

### First memory search and terminal evidence

[MemoryTail](proofs/NativeWorkMemoryTail.lean) checks the initial
19-bit memory search for two workers. The earlier diagnostic allowance
of 33,324,802 probes cannot justify treating every missing recording as
a paid rare outcome. For a fixed valid owner the omitted complete
dispatches have probability at least 2^(-128) minus 2^(-255) on the
original ideal population, under the size premise 1712 ≤ m + 10.
That exceeds the maximum assigned first-selection allowance. This is
a statement about a particular recording limit. It gives no lower
bound on accepting a false proof or on a parent reaching the launch.

A separate analytic threshold of 87,425,025 probes covers all legal
interleavings of this launch outside a set of relative size at most
2^(-223) per owner. The model includes pending and discarded probes.
The final full read is separate. The tail across at most 4,096
predeclared owners is at most 2^(-211). It fits with the fifth-search
tail in the same rounding allowance. The registered and menu estimates
are alternative applications. They preserve the two remaining first
selection events and the need to justify physical response agreement.

At this larger threshold one completed launch can require up to
174,851,392 observations and 3,497,038,528 encoded bytes. This does
not fit the earlier 2^26 observation slots. The analytical threshold
does not change a runtime limit or establish a whole-process memory
bound for overlapping launches, prover storage and pending files.

[TerminalReturn](proofs/NativeWorkTerminalReturn.lean) checks the
four terminal companions, reconstructs the 20 returned words and
relates the common transcript to the parent, recorded occurrences,
reservation history and authorization under its input checks.
One fewer reader entry or step word is insufficient. Missing,
discarded and unfinished attempts stay in the population.

Run the [terminal control](inspect_terminal.lean) in the configured
Lean workspace. The first directory is the archive export from the
terminal test patch. The second contains the independently saved
wire.nc4, registers.bin, counts.bin and computed-carrier.bin.

```sh
lean -M 6300 -j1 -DwarningAsError=true --run ../syscoin/inspect_terminal.lean "$TERMINAL" "$PROOF"
```

On the historical 320-transfer proof the reader accepts 1,894 actions
and refuses the archive as a release. The diagnostic also checks a
short and long return, repeated bundle, changed meter and changed
receipt. The fixed certificate geometry covers 351,541 stream words.
A genuine release execution, acquisition provenance and actual registry
observations remain outstanding.

### Residual events for the first dispatch and seventh WHIR message

[FirstResidual](proofs/NativeWorkFirstResidual.lean) compares the ordered
probe prefix of a two-worker block with the registered route on the same
table. It derives the sole registered input from the dispatch, opening
and CPU checks. In the projected history, the two earlier cases outside
the paid set separate according to whether the external words agree.
A received file by itself cannot select the answers on an ideal table.

The preflight bound retains the probability of the remaining recorded
discrepancy. Its additional numerator over 2^256 is
729 times 2^64 plus 1,770 plus 2^46 plus 2. This includes the fifth
search window and one transfer. The independent-file bound also retains
unlinked cases. Combining this result with the preceding memory result
requires a single union on the same population, with the common events
counted once.

[WhirSeventh](proofs/NativeWorkWhirSeventh.lean) relates the disputed
seventh message to four possible earlier folds or the surviving
discrepancy. For a fresh address in the modeled caller, the counted
slice has relative size at most 1,458 divided by 2^192. The ledger
bounds the covered part by 764,411,905 divided by 2^209. Its remaining
event includes a missing start, a surviving discrepancy, disagreement
between the supplied recording and the modeled caller, and repeated
addresses. No small probability for those cases is inferred from replay.

Both estimates use the original population. They do not establish a
production sender, concrete hash comparison or final union bound.

### GKR transcript and Core history

[CompressionRounds](proofs/NativeWorkCompressionRounds.lean) follows the
slot-six caller from the 178-word initial input through the 20 product
and three standard GKR layers. Requests are chosen from the preceding
answers. A completed schedule has 342 weighted coefficient requests,
26 ordinary digest requests and 791 rows in the separate compression
experiment. The proof cursor is 9,294. Counts include repeated inputs.
An early exit charges the executed prefix. The model retains the final
commit before the layer-zero virtual column check.

This segment ends before the 11-bit WHIR batch work check. The two
experiments have distinct baselines and the cost is for this caller
alone. Noncanonical encodings outside the modeled reader, physical
capture provenance and concrete hash transfer remain separate.

[CorePersist](proofs/NativeWorkCorePersist.lean) follows one block's
index entry through the supplied calls, edits, saves and reloads.
From a clean initial store and a successful replay, prior checked status
for a stored occurrence requires an earlier checked occurrence with
the same transaction and tag at the same position. Witness bytes are
allowed to differ between visits. For a post-download connection the
missing-data branch retains the strict age test and distinguishes a
prior check from coverage by the authenticated prefix.

Under the certificate checks, both selected views have an entry for
the requested receipt within the journal window. The conclusion still
permits an unchecked indexed carrier on the covered branch. It does not
require a newly executed verifier for every lookup. Complete authentic
history, the branch and finality observations, physical persistence and
correspondence to the deployed node remain assumptions.

### Worker scheduling and the first registered dispatch

[PollBudget](proofs/NativeWorkPollBudget.lean) computes the union of
possible exposures under both worker priorities, including an interrupted
worker with an outstanding ticket and the verifier suffix. The registered
fifth search needs at most 703,922,431 additional cells beyond the offer
outside the existing window exception. For the recorded fifth job the
bound is 65,791 under its registration and capture premises. Coverage
by the union permits different orders and bills. The priority-zero
comparison still fails at tick 7,829. The stronger concrete ceiling
requires a passing lane-zero ordinal in [1048576, 703922176).

[FirstJointResidual](proofs/NativeWorkFirstJointResidual.lean) adds the
polling event to the registered, independent and missing-registration
branches. It charges the same exceptional tables only once for the first
offer, fifth search and registered 19-bit memory search. With
1712 ≤ m + 10 and n ≤ 4096 predeclared owners, the joint term is at most
`(729 * 2^64 + 1770 + 2^46 + 2^33 * n + 2) / 2^256`. The registered case
has one owner. The alternative roster and the registered case use
separate applications of the estimate.

This leaves a residual for the actual received session, its evaluated
fold and the returned state. Agreement of the recorded worker prefix
with the same table, a conflicting probe, physical custody of the
records and an independently submitted receipt retain their own checks
or costs. The earlier failure cannot be removed by picking a scheduler
after seeing the file.

### Comparing the linked Core receipt controls

Use a Linux x86-64 worker with the offline dependencies for
[the Core control](check_core_receipt.sh), the pinned Core checkout,
and Git checkouts containing the two Airbender revisions. Supply the
historical NC4 file and a new private output directory.

```sh
bash check_core_images.sh "$CORE" "$BASE" "$PR" "$PR_COMMIT" "$HISTORICAL_NC4" "$NEW_DIR"
```

[The build script](check_core_images.sh) first runs the unmodified
Core control. It then makes two disposable copies of Core's native
crate. Both copies resolve Airbender through the same local path in
place of the Git dependency. The nine lockfile source entries change
accordingly. Both builds use independent targets, the same C++ objects
and matching Cargo feature trees. Each runs the receipt and refusal
tests. The local pair compares e39610a6 with the supplied PR commit.

[The ELF check](check_core_images.py) compares every file-backed byte in
the four load segments of that pair. On 0c189d1 the two executable
segments matched byte for byte (1,075,901 bytes each). The remaining
differences were the GNU build ID, four Rust assertion line numbers
and the section-header offset. The first comparison rejected the eight-byte
shift in this offset. The check now derives it separately in each image
from the end of the symbol and section name tables, alignment and file
length. It verifies the four file locations against relocation records,
column numbers, source paths and identical assertion lines. Changes to
the header offset, code, constants, data, relocation or note header
fail the controls.

This is a comparison of two locally linked test programs. It does not
equate either file with the unmodified Core build, establish that the
changed locations are unobservable, or identify an installed binary.
The accepted proof is historical. Release acceptance and execution
correspondence remain open.

### The first GKR packet and the joint charge

[GkrEntry](proofs/NativeWorkGkrEntry.lean) constructs the sender for
the first 330 tape words from the registered route, its memory delivery,
the depot, the header and a prefix of the controller. The stream function
sees the reached state. The comparison with a subsequently selected file
uses the external words and the tape prefix, including both nonce words.
Earlier work and interruptions remain in the experiment. The two cuts
distinguish an earlier exposure from a consumed lookup.

[EntryBudget](proofs/NativeWorkEntryBudget.lean) combines the first
dispatch, memory and worker alarms, the independent history and the
GKR entry event on the same population. It counts only additional
GKR tables outside the first set. The single transfer reserves two
numerator units at denominator 2^256. For one registered owner the
exact comparison allows 70,360,154,241,300 further units at that
denominator plus any unused portion of the first table estimate.
This is a test for the stated accounting bound. It is not a measured
probability of a false receipt.

For the generated packet the additional GKR table set is empty.
The joint bound thus needs no extra table estimate for this sender.
A bad independently selected entry can still have no generated packet
or fail the word comparison. The proof keeps those cases together with
the prior receipt and independent-history residuals. For a general
stream the additional estimate, earlier visits, seeded multiplicities
and continuing product discrepancies remain open. Neither result
establishes physical provenance or a transfer to a fixed hash.

### Linking the two settlement histories

[SettlementLink](proofs/NativeWorkSettlementLink.lean) follows the
direct first-batch transition through the checked parent lookup and a
successor selected as the provider head. It derives the retained parent
journal entry in the successor view. With the recorded epoch, ordered
occurrences and archive checks it identifies a shared physical occurrence
in both views. Matching tags can repeat. Transaction position, native
ordinal and transaction ID still matter. A previous check can have a
different witness. An authenticated prefix can cover an unchecked
indexed carrier. Failed calls, rollbacks and missing evidence remain
separate outcomes.

There is a concrete limit on the current export. The diagnostic
[terminal reader](proofs/NativeWorkTerminalReturn.lean) requires
`0x1020304050607080` in its batch field. The linked direct first batch
requires 1. The theorem `diagnostic_frames` proves that these successful
reads cannot use the same frame list. Even a new successful run of the
diagnostic capture would leave that obligation open. A first-batch
comparison needs the real identifier at acquisition and independent
evidence for that same run. Relabeling the saved file would not establish
its origin.

The selected successor case still assumes authentic ordered observations,
the provider, index history and finality records. Other provider heights,
compiled execution and final inclusion require separate justification.

### CPU demand and verifier handoff

[ParentDemand](proofs/NativeWorkParentDemand.lean) derives counts by
work width from the recorded schedule. For the checked five-program
case with two rounds and 54 components, there are five memory searches,
54 lookups and at most 1,943 total launches. At most 1,487 launches
have widths above 16. The accounting separates completions, pending
tickets, discarded probes and unreported work. The schedule conclusion
requires the terminal and row checks. A reservation alone cannot bound
abandoned jobs.

For 2^26 slots and the stated event ceiling the refined calculation
allows 33,485,667 probes for complete captures or 33,484,695 for
interrupted prefixes. Even the former falls below the single-owner
33,554,432-probe event in the diagnostic obstruction. These ceilings
bound only the recorder. The joint high-work estimate for supported
widths through 21 reuses the window event under its coverage premises.
The full process memory requirements, physical ticket sequence and
unmatched histories remain open.

[CompressionGate](proofs/NativeWorkCompressionGate.lean) continues the
slot-six caller through the supplied batch nonce, first quadratic fold,
intermediate cap, outside evaluation, query chain and correction. The
full segment adds 35 ordinary requests and 46 rows in the separate
compression experiment. The successful cursor consumes 9,454 proof
words, 4,802 request words, 1,024 read words and 17,148 action words.
Stops charge the executed prefix. Prover search work is separate. The
next step is the first of 328 authentication occurrences. This does
not establish input provenance or a fixed-hash comparison rate.


### First-batch capture controls

In a disposable checkout apply [first_batch_capture_test.patch](first_batch_capture_test.patch)
after the parent, reduced source and terminal capture patches in that
order. The new ignored test `ff09_parent::first_parent` reserves the
attempt before reading `request-id.le64` under `FF09_PARENT_SCOPE`.
The file must contain the independently supplied eight-byte encoding
of batch 1. The test records the request words before dispatch and
checks the ID against the parent, reduced source and terminal records.
The old diagnostic ID remains confined to its own capture path.

The test-only build with `ff09-it-test` passed two CPU and seven
parent tests. Two ignored tests per suite were excluded. Isolated
preflight checks rejected missing, empty and diagnostic IDs. The
correct ID reached the missing-guest check. All four scopes refused
a second attempt. The diagnostic archive replay was byte identical.
These checks do not establish fresh proving success, ownership of the
scope or authenticity of the externally assigned request. The
diagnostic Lean reader remains specific to that archive.

### Ancestry and earlier WHIR requests

[CoreAncestry](proofs/NativeWorkCoreAncestry.lean) connects skip pointers,
predecessors, active-tip changes and accepted-branch lookups to the index
rows selected by the settlement model. The startup path starts with an
empty store. Its ancestry check distinguishes a verified witness at
this occurrence from an earlier verification and from an authenticated
omission. Restart and persisted state preserve these distinctions.
An applied pair alone does not imply finalized settlement. The physical
index, store history, authenticated observations, live and catch-up
admission and independent finality readback remain external.

[WhirVisits](proofs/NativeWorkWhirVisits.lean) derives the four registered
folds with their ten-word addresses and 31-word read frames. Earlier
full visits supply their cached reply to the wrong-claim equation.
When the possible exceptional tuples fixed before the first answer
fit the union of at most 1,458 entries, the first-visit allowance
also covers the internal reuse. Otherwise the joint accounting keeps
the remaining histories disjoint from the paid tables. The selected
posting still has to agree with the causal one. External and earlier
full visits, unaccounted tuples and unsupported histories still require
coverage and numerical bounds.

### Variable terminal widths and native WHIR arithmetic

[TerminalCoverage](proofs/NativeWorkTerminalCoverage.lean) recovers
the terminal cursor from the two multiproofs. If the path counts are
`i` and `j`, the stream has `158573 + 8 * (i + j)` words and the
delegation count is at `81369 + 8 * i`. The historical width of
351,541 words cannot be inferred from singleton convergence. The full
check keeps the independent reader and action logs, compares the
submitted receipt to the registered output, and requires agreement
between the final product and the last reserved layer. The dispatch
frame alone lacks the product counts. This is a remaining evidence
requirement. No historical record is accepted as a release by this
change.

[WhirArithmetic](proofs/NativeWorkWhirArithmetic.lean) proves the
eight-position radix-16 calculation for every unsigned 32-bit exponent.
It relates the later WHIR reader's two paired Horner evaluations to
four sequential scalar updates in the decoded BabyBear extension.
The theorem uses the challenge length derived from the reader walk.

The [host tests](../../verifier_common/tests/native_whir.rs) compare
the actual query tables and batched folds with the field power and
scalar operations. Run `cargo test --locked -p verifier_common --test native_whir`
from the repository root. The correspondence between compiled code
and Lean, the provenance of challenges and the remaining soundness
terms still require independent justification.

### One request across the first-batch readers

[FirstBatch](proofs/NativeWorkFirstBatch.lean) requires the original
batch-one parent and ordered frame IDs. Its disk loader reads the
reserved little-endian request ID and compares the saved request words
with a separately supplied application tape. It keeps the independently
submitted wire, proposed result, authorization and settlement observations
separate. The terminal certificate here still uses the original
`TerminalReturn.inspect` geometry. The wider terminal reader above
does not remove that restriction automatically.

[FirstBatchSource](proofs/NativeWorkFirstBatchSource.lean) checks the
first-request headers and original reduced sources, re-evaluates the
192-word output and reconstructs the bridge from regenerated commitments.
A diagnostic or mixed ID fails. The ordered source list must cover both
the registered launches and their replay positions.

[FirstBatchLink](proofs/NativeWorkFirstBatchLink.lean) combines the two
successful checks on the same parent bytes. It derives agreement with the
independently loaded 15,544-byte tape and excludes a different request.
For the opening-book specialization it links the bridge input to the
preceding two dispatched products. No file is relabeled. Actual
acquisition, routing of the original request and deployed execution
remain evidence requirements. The example archive cannot fill them.

### Registered openings and received product messages

[FirstReceipt](proofs/NativeWorkFirstReceipt.lean) derives session
agreement from a verified record and reconstructs the proposal from
the 9,294-word prefix and the 240 event bytes. It follows the submitted
message through frame 708 and compression rows 754 and 755, including
the prefix emitted before fold-search exhaustion. With matching external
words and the first 9,316 proof words, agreement reduces to the returned
opening contribution. Distinct proposals, unmatched requests, independent
receipts and incorrect references remain disjoint charges. A certified
memory occurrence and the physical source comparisons are required.

[GkrProduct](proofs/NativeWorkGkrProduct.lean) follows the initial
replies through the first four cubics and the terminal product packet
at words 426 through 449. It retains absences, mismatched packets,
changed cubics, stops and child discrepancies. The additional term
outside the existing entry budget remains visible. A matching initial
frame alone cannot establish the next product claim. The proof keeps
the concrete reply comparison, later layers and seeded multiplicity
as obligations.

[CompressionAuth](proofs/NativeWorkCompressionAuth.lean) continues
the two slot-six callers across 328 authentication occurrences. For
`P` computed parents, successful paths use `328 + P` digest requests
or `1312 + P` compression requests for authentication. The comparison
keeps duplicates, stack operations, missing siblings and rejected caps.
The next internal sumcheck request and its seeded commitment require
further work. This accounting does not assign a concrete hash rate or
establish physical provenance.

[InputHex](proofs/NativeWorkInputHex.lean) checks the default input
format after the CLI reads and trims the file. Each eight-byte group
represents a hexadecimal word. The guest receives its four bytes in
little-endian order. Upper-case letters and a leading plus within a
group can denote the same word, so compare the decoded bytes. An
unreadable or malformed file fails preflight. The observed absence of
an input argument is separate. The equivalence with the JSON path starts
after base64 decoding. It does not authenticate either input.

```sh
lean -j1 -s524288 --run inspect_input_hex.lean "$TRIMMED_HEX" "$INPUT_LE32"
```

The sample round trip encoded 3,886 LE32 words as 31,088 hex bytes.
The pinned Rust function and Lean agreed on the decoded bytes and all
1,024 replacements of one byte in `12345678` with an ASCII value. The
optional third file contains one record for every position in order
and, within each position, for values 0 through 127. Use five zero
bytes for a rejected chunk or a one byte followed by the four LE32
bytes for success. The generated sample tests conversion only. It is
not an independent pre-dispatch observation.

[ReleaseBinding](proofs/NativeWorkReleaseBinding.lean) checks the audited
route, pending batch number, input decoding, configuration and guest pins
together. The inventory CLI defaults to zero if the batch ID is omitted.
Zero cannot be the successor of the stored batch number. Supplying the
pending ID still requires a matching state, input and approved guest.
The three registered verifier binaries match their pins. The example
guest binary and text differ from the release pair. The saved ERC-20
archive also uses a different recursion identity. Neither supplies the
missing release execution. A four-byte control example cannot describe
a complete NC4 export.

[AppDenseFoldPopulation](proofs/NativeWorkAppDenseFoldPopulation.lean)
routes a fold observation through the registered command and the first
two caller frames. It counts complete tables by visible history with
their original multiplicities. A single archived packet can account for
at most one distinct returned observation, possibly shared by multiple
histories. Missing archive data leaves the entire event pending. The
partition preserves failed and unlinked histories. It does not price
the remaining events or establish the origin of the records.

[GuestCoverage](proofs/NativeWorkGuestCoverage.lean) supplies the
guest premise of `LocalPrices.receipt_140` for each selected class covered
by a successful cycle check. The image, text, raw tape, original scan limit
and two batch encodings must match. The proof transports execution to the
selected budget even when the first visit to the halt PC precedes the
stationary instruction. Several external indices can use the same certificate.
The original denominator and the residual and shared cost premises remain
unchanged.

[The independent batch check](inspect_guest_coverage.lean) combines the
registered 5757 single-block replay with the typed `SampleCrosscheck.batch`.
With the supplemental modules on `LEAN_PATH`, run it from this directory.

```sh
lean -j1 -s524288 -DwarningAsError=true --run inspect_guest_coverage.lean \
  "$GUEST/app.bin" "$GUEST/app.text" "$SAMPLE"
```

It checks 677,131 cycles and rejects separate changes to the image, text,
tape, scan limit and batch. This is one executable sample. Authentication
of the selection, coverage of all relevant classes, agreement with actual
returns and the numerical conditions are still required.

[SampleCrosscheck](proofs/NativeWorkSampleCrosscheck.lean) compares
the serialized fields, CLI log and registered image independently.
The timestamped register trace and its correspondence with the guest
execution still require evidence.

#### CPU memory columns

For separate standard Unified and Blake2WithCompression commitments,
[the optional memory recorder](../../circuit_defs/trace_and_split/src/memory_export.rs)
takes a synchronous handler and a closure that runs the CPU jobs. With
`pow_audit`, use `cpu_execution_prover::memory_export::capture` in
an isolated process and join every worker before the scope ends. It ties
each selected dispatch to one column observation and one returned cap.
A handler may run concurrently for distinct jobs. Group its calls by
occurrence and retain batch, sequence, family and layout. Each slice
covers 4,096 rows across all columns, in column order, with raw Montgomery
words in LE32. The final slice of the physical trace includes any padding.

[InvocationJoin](proofs/NativeWorkInvocationJoin.lean) reconstructs a
catalog for one standard Unified job paired with a BLAKE2s delegation.
Applying it requires the corresponding cell tapes, frames and launch.
[ChunkEvidence](proofs/NativeWorkChunkEvidence.lean) accepts framed
records from `Layout::write_record`. Preserve each callback as a
separate frame. The ten LE32 header words encode batch (two words),
sequence, family (128 or 1991), occurrence, active rows, rows, columns,
part and start row. Part 0 carries one chunk. Part 1 carries 16 returned
digests and has start zero. The decoder checks the order, extent and
common metadata and retains the supplied cells and cap. This requires
authenticated dispatch and callback records from a successful run.
The test directory from `FF09_TEST_CELLS` contains two-chunk examples
only. It must already exist and be empty before the memory recorder
unit test. Replay those with `inspect_cells_test.lean DIRECTORY` in
the Lean environment containing the checked modules.

Keep these inputs private. No recorder writes them to disk automatically.
Discard the entire record on any proving or capture failure. Compare
against the intended job inventory, compiled widths, trace heights,
returned caps and proof order independently. An omitted dispatch cannot
be recovered by counting callbacks. Other families and GPU paths require
separate evidence.

#### What remains for production

| Evidence checked | Additional evidence needed |
| --- | --- |
| [Concrete Unified lookup](proofs/NativeWorkRecordedChecks.lean) against one public cap slice, including all 16 candidates | Complete production history, physical event order and caller simulation for every admissible table |
| [Memory cells](proofs/NativeWorkMemoryCells.lean) from supplied base columns | Provenance and coverage of every component and trace row, including discarded work |
| [GKR origin](proofs/NativeWorkGkrOrigin.lean) for the first main stage of a Unified machine | Actual challenge correspondence throughout the protocol and coverage of residual events |
| [First shift openings](proofs/NativeWorkWhirOpenings.lean) relative to reference trees | Realization of the committed oracles, later rounds, list coverage and a bound on disagreement |
| [History reader](proofs/NativeWorkHistoryRead.lean) for a supplied fresh CPU history and reservation | Faithful extraction, deployment and guest correspondence and a qualifying receipt |
| [Residual costs](proofs/NativeWorkResidualPrices.lean) for supplied event families and counts | Instantiated event coverage, fixed-hash and Fiat–Shamir comparison costs and numerical exception bounds |

The local selector calculation in `schedule_guard` is conditional on the
specified counts and the observed query prefix. It leaves the verifier
schedule unchanged. The public calculation in `small_population` shows
that for a coin population of size at most 2^144 the remaining allowance
covers zero exceptional returns. This is a constraint on an instantiation.
A successful fixture supplies no frequency estimate.

#### Comparing native returns

From the repository root, the [exporter](../../prover_pipeline/examples/ff09_readback.rs)
runs direct unified and NC4 verification and requires equality of all
16 output and four counter words. Use a new directory for each run.

```sh
cargo run --locked -p prover_pipeline --example ff09_readback -- fixtures/native/erc20_320.le32 /tmp/ff09-readback
```

For the archive, append these optional arguments to the supplemental
checker from the Lean workspace. The packet example above produces the
single-worker memory input. The LE32 fixture and packet checker bind the
same public archive. Supply the ordered per-worker counts as a comma-separated
argument for a parallel search.

```sh
python3 -IB ../syscoin/check.py . --kernel \
  --archive-probes memory 327955 /tmp/ff09-probes.bin \
  --archive-sidecar-stream ../../fixtures/native/erc20_320.le32 \
  /tmp/ff09-readback/wire.nc4 /tmp/ff09-readback/registers.bin \
  /tmp/ff09-readback/counts.bin /tmp/ff09-readback/computed-carrier.bin
```

[The full comparison](inspect_stream.lean) checks 351,541 archive words
and 1,272,278 NC4 bytes. The historical identity differs from the registered
identity. For a release use `--sidecar-stream` with the actual full input,
deployed NC4 bytes, output, counts and independently obtained typed carrier.
It requires the registered identity. A locally computed carrier cannot
establish settlement provenance. The comparison alone cannot establish
the target batch, active parent state, earlier execution history or
correspondence of a deployed executable to the model.

## Shared hash queries and the FF09 budget

[`Blocks.shared_140`](proofs/NativeStreamAudit.lean) bounds the fraction
of modeled single-batch index hits without execution over **all** samples
of a uniform word-list oracle and independent padding. One table serves
both lookup and memory. A request identifies the eight seed words and the
two nonce words. Use one key per distinct input and fix its test in advance.
The strategy may select requests adaptively, revisit them and stop early.

1. [`NativeDigestReplies`](proofs/NativeDigestReplies.lean) partitions a
   uniform block into a reply and unused words by a bijection. The inactive
   side of the reply is padding. A lookup reads two actual digests and a
   memory request reads six.
2. [`NativeSharedStream`](proofs/NativeSharedStream.lean) exchanges the
   visited slots with the corresponding hash table entries. When distinct
   slots address distinct inputs, the terminal history recovers the exchange.
   [`NativeStreamBound`](proofs/NativeStreamBound.lean) transfers any
   terminal event with one additional term for address overlap.
3. [`NativeStreamOverlap`](proofs/NativeStreamOverlap.lean) bounds this
   term by `q × 5 × (5q + 4) / 2^256` for at most `q` requests, counting
   discarded candidates. It charges five possible child addresses even
   on a lookup. Repeated visits to a key reuse its original slots.
   Rounding up once gives **one unit of 2⁻²⁰⁹** at 4,105 requests.
   This example supplies no production query cap. The overlap charge,
   retries, residual faults and correspondence loss share the same margin.

[`NativeLookupStream`](proofs/NativeLookupStream.lean) and
[`NativeLookupHash`](proofs/NativeLookupHash.lean) recover the unified
callback's five-bit work check, two Ext6 points and signed count test.
[`NativeMemoryStream`](proofs/NativeMemoryStream.lean) connects the 19-bit
check and all seven Ext6 values to the header and row products.
[`NativeStreamBlake`](proofs/NativeStreamBlake.lean) instantiates the shared
table at the modeled ten-round hash. Given the matching seed, nonce and
tag, every recorded visit recovers the same active reply, including rereads.
[`native_spans.py`](native_spans.py) checks source ordering and parameters
across 16 lookup families and two statement readers. These are syntax checks.

The shared-table theorem restricts oracle access to these request streams. Applying it
to a prover requires accounting for other hash calls, any observations beyond
the modeled projection, test selection, seed derivation and the actual request budget.
The three event bounds below remain inputs. Fixed ten-round BLAKE2s has
no proved reduction here to the uniform table. The result is classical.

## Finite oracle bound for the direct adapter

Start with [`Ledger.NativeAdaptiveOracle.Audit.audit_140`](proofs/NativeTableAudit.lean).
Fix a release, a bounded adaptive strategy and a test for each key. Pick a
uniform table of vector replies. Under the premises below, at most a 2⁻¹⁴⁰
fraction of **all tables** give a modeled single-batch `0x67` hit without
the required execution. Rejections stay in the denominator.

* [`NativeAdaptiveOracle`](proofs/NativeAdaptiveOracle.lean) constructs the
  pairing between tables and fresh draws. A permutation with independent
  padding preserves both distributions, even for early stops. A first
  query pays for its test before seeing the reply, including failed work.
  Rereads use the original answer. The same guarantee covers the same
  test on a reread. A test chosen after seeing the reply needs its own
  justification.
* [`NativeLookupTrials`](proofs/NativeLookupTrials.lean) charges denominator
  poles and incorrect grouped weights within the lookup allowance. On a
  clean passing call, `remaining_counts` recovers integer counts given
  the component layout and a total below the modulus per padded tuple.
* [`NativeMemoryTrials`](proofs/NativeMemoryTrials.lean) derives the memory
  exception from the bounded row multisets. Outside it, passing the 19-bit
  work check and product equality gives multiset equality. With a common
  port projection and the trace invariants, `remaining_delegation` gives
  caller and worker matching. Distinct caller cycles give uniqueness.
* [`NativeReceiptMachine`](proofs/NativeReceiptMachine.lean) separates the
  parent index hit from the bounded NC4 check on the supplied bytes.
  [`Adapter.exact_loss`](proofs/NativeAdapterBound.lean) counts
  the correspondence gap on the same tables. It covers hits lacking a
  checked carrier and hits with a model-valid claim lacking execution.

The audit requires one covered allowance on every clean prefix, including
discarded fresh work. It takes three event bounds on tables. `localBound`
covers remaining opening and application faults after the recorded checks.
`outside` covers boundary faults and other residual events. `transport`
covers the correspondence gap. Extra work and the latter two bounds share
the remaining budget below. Applying this result to FF09 still requires
the concrete hash and sampling reduction, coverage of the actual calls and
tests, release and reader fidelity, carrier provenance, execution semantics
and numerical proofs of the event bounds. The table construction is classical.

## Conditional bound for a modeled NC4 receipt

[`NativeReceiptBudget.receipt_140`](proofs/NativeReceiptBudget.lean) connects
the typed index and NC4 byte model to a finite, classical fresh-trial experiment.
The release and application predicate are fixed before the experiment. A tape
can choose its own claim and wire. Each clean false acceptance must involve a
boundary fault, a missing local opening, or an invalid checked application.
The proof uses the existing counted recursion unwind. It does not assume an
already sound chain of child proofs.

Read the following obligations together before interpreting the bound.

* Establish fidelity of the Rust reader, the actual cached setup, the index
  value and carrier provenance, the pinned keys, projected invocations,
  executable application semantics and public inputs. The theorem starts at
  `accepted` in the model. The production binary and consensus are outside it.
* Justify the uniform fresh-tape reduction for the concrete transcript,
  hash domains, nonce search, sampling and adaptive choices. Repeated queries
  need consistent responses. The [trial ledger](proofs/NativeAttempts.lean)
  charges discarded fresh trials, including failed work candidates. It needs
  one covered allowance on every clean branch. Final counts alone cannot
  bound external attempts or fund a different allowance for each branch.
* Establish the lookup layout, pole and shared memory hypotheses on each
  attempted draw. Bound all remaining local faults, including recursive
  openings and execution failures, within `localBound`. The theorem does
  not derive GKR or WHIR soundness for the implementation.
* Bound all residual errors, including the particular carrier and identity
  binding events, projection errors and other uncovered reductions, in
  `outside`. Charge extra trials and this residual against the same
  `room`. A real-to-ideal distance outside this experiment must be added
  separately or covered by an explicit coupling. There is no post-quantum
  or unconditional end-to-end bit claim.

[`NativeReceiptBudget.ff09_140`](proofs/NativeCoupling.lean) takes that
last step conditionally. Its real experiment concerns the final selected
receipt under the expected release. A raw FFI call alone does not implement
that selection. A successful implementation outcome contains the identity
and public statement and has an independent execution predicate. A successful
result with the wrong identity or without the required execution counts as
a failure. Rejections stay in the denominator and require no matching
acceptance in the model. A supplied finite pairing
must realize the real and ideal distributions for every predicate. Every
failure of acceptance correspondence, identity, public words or semantic
implication is charged to `couplingLoss`. The theorem proves that the
failure fraction is at most 2⁻¹⁴⁰ if all its premises hold.

The FF09 cap spends 446280248749810232250 out of 590295810358705651712
units of 2⁻²⁰⁹. Extra trials, residual errors and the cost of moving from
the model to the implementation share the remaining 144015561608895419462
units. `loss_example` checks that a single further term of 2⁻¹⁴² would
exceed that allowance. This is a budget test, not a measured error.
The production pairing and application-specific bounds remain open.
The real release must also justify the choice of finite
population, resource limit, transcript and any repeated submissions.

[`DelegationCoverage`](proofs/DelegationCoverage.lean) is a separate
logical ledger. Under exact memory matching and the modeled timestamp
range query it proves positive active clocks and caller-to-worker matching
with multiplicities. Distinct caller cycles give uniqueness. The example
uses two active families and disabled padding. `NativeMemoryTrials` supplies
the modeled matching step above. The port projection and worker computation
remain premises.

[`NC4Init`](proofs/NC4Init.lean) shows that fully built setup tables in
the fixed order yield the same adaptive reads, including misses. Rust
scheduling, publication and the node equations are separate obligations.
The source hashes detect changes to inputs. They cannot establish semantic
equivalence by themselves.

## Two entry points for review

* [`Submission.decoded`](proofs/NativeSubmissionCheck.lean) starts with
  successful execution of the modeled singleton settlement call on a
  coherent parent view. It recovers the publication, decoded words,
  terminal calls and equations. The transaction supplies the previous
  record and pending batch.
* [`HistoryRun.audit`](proofs/HistorySetup.lean) counts modeled submissions
  with no bounded execution of the given guest. It separates failures
  covered by the query experiment from the full remaining mass. The
  caller supplies a program with a checked layout, a step budget and
  a bounded procedure. There is no bound here on the remaining mass
  for the deployed hash functions.

## Receipt verification

Start with [the public input and application result](proofs/GuestValid.lean)
and [the verifier entry point](proofs/NativeRelease.lean). The former
specifies a run independently of the proof reader. The latter fixes the
terminal plan, hash functions and cache for NC4, native140, FF09.

| Question | Checked in Lean | Boundary |
| --- | --- | --- |
| Which inputs agree? | `Release.all_outputs` and `Release.all_inputs` compare the machine-width reader with the reference on every byte string, including rejection. The word counter is at least 32 bits. | Both sides are Lean programs. The Rust implementation, FFI, pointer and panic semantics still need refinement. |
| What was checked? | [`components_of_wire`](proofs/NativeComponents.lean) derives the actual modeled terminal invocations, their replay in both encodings and all seven memory columns. [`machine_counts`](proofs/NativeCounter.lean) derives the inherited and local components and the final program count from that input. | The final sidecar admits at most six local components. Its inherited total can be much larger. Replaying a verifier does not derive its circuit witness. |
| What did the caller read? | [`Release.from_hit`](proofs/NativePublication.lean) finds the historical publication behind an adapter hit. Its returned words match the requested identity and statement, or give two different inputs with the same Keccak digest. | Requires the modeled history, its corresponding retained database and an authenticated Core/NEVM pairing. |
| Which program and setup? | [`Anchors.accepted`](proofs/NativeAnchorTerminal.lean) identifies the Unified exit PC and setup cap, or records a precise digest disagreement. [Array equality](proofs/NativeAnchorArray.lean) holds for the entire table. | The compiled images and the two complete heap comparisons use executable checks outside the kernel. |
| What remains inside? | [`Release.admission`](proofs/NativePublication.lean) derives the outer occurrence. [`Events.bound`](proofs/PublicationEvents.lean) keeps uncovered cases as an explicit residual in a finite experiment. | The child evidence, corresponding base execution, binding of queries and reduction to the real transcript still require proofs. |

`Release.plan` uses no inner proof oracle. The placeholder relation on
unopened children cannot authorize a successful read. The kernel checks
`audit_irrelevant` for every such relation. A supplied projection becomes
relevant only when following the chosen occurrence beyond the terminal
invocation.

## What to check

| Area | Checked result | Remaining premises |
| --- | --- | --- |
| [Decoder](proofs/AppDecoder.lean) and [public rows](proofs/AppRows.lean) | The four-round SHA instruction has a distinct encoding. The decoder projection preserves the existing entries and gives the selected public rows. | The exported rows and the executing guest must match the model. |
| [SHA step](proofs/SHA4Execution.lean), [memory history](proofs/SHA4History.lean) and [guest inventory](proofs/SHA4Guest.lean) | On a valid call the active worker equations and frame conditions characterize the entire successor. The 24 word updates have an RV memory history. | Valid addresses, group selector, prior stamps, global ordering and correspondence with the emitted rows. |
| [SHA ports](proofs/SHA4Ports.lean), [pointer guards](proofs/SHA4Guards.lean) and [row projection](proofs/SHA4Columns.lean) | The decoded selector and pointer constraints give the group and valid buffer ranges. A matching slice of the memory history fixes the input and output words and the unchanged part of the state. | Active row, canonical register and buffer limbs, lookup membership, RAM upper bounds, worker relation, and a contiguous realization of the 27 accesses in the global history. |
| [SHA worker](proofs/SHA4Worker.lean), [caller](proofs/SHA4Caller.lean) and [streaming](proofs/SHA4Prefix.lean) | The selected round equations, carry and byte constraints, grouped compression and cached prefix agree under their input relations. | Correct table membership, memory routing, padding and transcript callers. |
| [Challenge sampling](proofs/Sampler.lean) and [field](proofs/BabyBear6.lean) | Six reduced words have at most 729 preimages for a field point. The field model and its encoding are explicit. | Uniform fresh source words and agreement with the implementation. |
| [Main layers](proofs/NativeCircuit.lean), [implicit zero slots](proofs/ImplicitZero.lean) and [packing](proofs/Packed4Stage.lean) | Bounds on the reduction and layer games, including adaptive messages, slot order, zero claims and the four-way packing term. | Gate and coefficient interpretation, initial discrepancy and the commitment continuation. |
| [Lookup families](proofs/LookupFamily.lean), [power check](proofs/LookupWork.lean) and [memory charge](proofs/SharedCharge.lean) | A nonzero signed field weight gives a nonzero cleared polynomial. The [count with poles](proofs/LookupPoles.lean) includes every denominator of the signed list. | Complete lists, the aggregate field discrepancy for regular agreement, the memory argument and the Fiat–Shamir reduction. |
| [Adaptive trials](proofs/FreshTrials.lean) | An adaptive schedule of ideal lookup and memory trials pays for each fresh draw through its first exceptional event. | Bind the real transcript and query count to those trials. The component limit counts included proofs only. |
| [Consistent queries](proofs/QueryOracle.lean) | Over all finite uniform answer tables, even adaptive or discarded calls are covered by charging each distinct input once. | The test must be fixed by its input. Match the protocol to that oracle and bound all distinct queries, including final verification. |
| [Tests chosen from history](proofs/QueryHistory.lean) and [reuse](proofs/QueryReuse.lean) | The first test on each key can use all prior replies. A repeated test that hits only on a known answer incurs a separate loss. | Establish consistency of later tests or bound that loss. |
| [Chained lookup](proofs/LookupExperiment.lean) | One finite random function supplies the first two digests. First queries pay for the layout, work check and prior child queries. | Transcript and tuple binding, the query budget, memory draws and residual faults. |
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

The check requires an exact match for the [declaration inventory](roots.json).
It compiles into a fresh directory, treats warnings as errors and checks each
printed axiom report. It also imports all modules together to detect
conflicting declarations across independent branches. With `--kernel`, [the replay driver](replay_kernel.lean)
checks the resolved object path and invokes LeanChecker’s
`replayFromImports` on every fresh module. Only `propext`, `Classical.choice`
and `Quot.sound` are allowed. An axiom report says nothing about mathematical
assumptions in a theorem’s arguments.

[The public registry](v33-programs.json) stores the same data as the
release worker’s `trusted.json`. The checker restores the original JSON
format and checks SHA-256
`19ffd4b1e5f1fcd9b54ab7c097eee76169b30c68103b19c579e6f2f7dd6aa57d`.
[The renderer](trusted_programs.py) selects each program by its identity.
The bridge and repeating verifier both use the unified machine.
Every proposed compression step is recomputed in the kernel, including
block lengths and the last-block flag. The four generated
`CapSteps*.endpoint` roots are checked in addition to the source inventory.
[The eight slots](proofs/NativeRegistered.lean) produce the registered
identity `0x5a752aa7920add421d7ed8c1608cda26ecc8aafcc465c86bce268e54175f99c0`.

Use this command for a release comparison with local files. The directory
must contain `app.bin` and `app.text`. The input is the decoded prover tape,
the registers are 64 bytes in little-endian x10–x25 order and the carrier
includes its type byte. Both `--input` and `--sidecar` may be repeated.

```sh
python3 -IB ../syscoin/check.py . --kernel \
  --guest "$GUEST" --trusted "$REGISTRY" --input "$TAPE" \
  --sidecar "$NC4" "$REGISTERS" "$CARRIER"
```

`--trusted` requires a byte-for-byte registry match. With `--guest`,
[the program driver](inspect_program.lean) recomputes the four program
identities and exit PCs using the application and three pinned verifier
ELFs. On both recursive images it checks the instruction words and
failure target against the text section and the loaded ROM. Changing a
byte in the first instruction or in the trap must break this check.
[The anchor driver](inspect_anchors.lean) checks every anchor byte
and rebuilds both upper heaps. These are interpreter results.
The kernel checks the consequences of the closed comparison
`checkedCaps = true`.

[The NC4 driver](inspect_nc4.lean) checks the return words and typed
identifier directly from the sidecar. `--sidecar` also requires the
registered program identity. For historical fixtures, `--archive-sidecar`
reports whether the identity agrees. A successful archive comparison
may have a different identity. None of these invocations establishes that
a supplied tape produced a given proof or that settlement occurred.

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

#### Registered v33 guest output

[ValidExecution](proofs/GuestValid.lean) describes a run from PC zero on
a supplied image and word tape. Success requires the exact exit loop, the
complete statement in x10–x17 and zeroes in x18–x25. The tape may have
unused words. [The replay theorem](proofs/GuestBridge.lean) proves that
some tape passes a deterministic check at the step limit exactly when a
run finishes within that limit and the recorded statement, CPU words
and typed receipt all match. The exit loop preserves the output.

[The ABI](proofs/GuestABI.lean) fixes 5757, settlement chain 57 and DA
scheme 5. [The field layout](proofs/GuestSource.lean) gives identical
304-byte output preimages for matching primitive inputs. With the pinned
recursion identity, [equal receipt IDs](proofs/GuestKeccak.lean) imply
equal represented batches or a collision in one of the listed Keccak
inputs. The batch fields include commitments, not their openings.

With `--guest`, [the output driver](inspect_guest_output.lean) checks the
source fragments, first three instructions and [exit sequence](proofs/GuestExit.lean).
Two synthetic RAM fixtures exercise the 31 steps before the exit loop.
[The loader](proofs/GuestBoot.lean) reaches the end of the program copy
at step 75,698. [The input cut](proofs/GuestInputCut.lean) then consumes
ten header words by step 76,076. With `--input`, the interpreter checks
the saved suffix and the resulting 5757 configuration.
For the single-block response layout, [the metadata proof](proofs/GuestMetadataCut.lean)
reaches PC `0x2f154` after 76,538 steps. It checks 37 metadata words in RAM
and leaves the exact unread suffix. [The timestamp](proofs/GuestMetadataStatement.lean)
comes from that state. The other batch fields still need independent
derivation. [HistoryProjection](proofs/NativeWorkHistoryProjection.lean)
continues to step 86,708. For each supplied tape the boot driver checks
2,048 copied words in RAM and the exact suffix starting at byte 8,388.
The ROM check includes the final copy and exit instructions. The
`checked` theorem needs the actual intervening execution and output
comparison with the step limit. A prefix check leaves this premise open.

[`JobTape.exact_job`](proofs/GuestJobBound.lean) states what would suffice
to connect the same serialized input and the same final state to the
receipt. `body` requires a run after that header, with the remaining
step budget, reaching the exit with aligned pointers, the right output
buffer and zero padding. A matching header alone does not identify a
job. Proving that the accepted proof establishes this intermediate
execution, and that the guest implements the intended state transition,
remains open.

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
[Core](https://github.com/syscoin/syscoin/blob/6d0deb02a6d31c14c78779d4f00be7480ecb1747/src/native/src/lib.rs#L6-L22)
and the comparison in the
[Era adapter](https://github.com/syscoin/era-contracts/blob/03ddca0860f8f40ffb3d527ec829ecce1b23354f/l1-contracts/contracts/state-transition/verifiers/ZKsyncOSGkrVerifier.sol#L28-L34).
The 64 input bytes contain eight little-endian words of recursion identity
followed by eight of application output. Core checks the counter registers
separately. The carrier prefixes the 32-byte digest with `0x02`.

[`Release.from_hit`](proofs/NativePublication.lean) starts with a modeled
successful call on the parent view. The witness is an earlier canonical
publication, within the 50,001-block window, with a matching typed
carrier. Its checked wire determines the replay. The history model
requires a corresponding retained database and authenticated paired
blocks. It does not require the original sidecar to remain locally
available after pruning.

[The finalized Server read](proofs/NativeFinalizedRead.lean) models the
164-byte call and distinguishes absence from a failed check. For a
direct singleton batch the [sender](proofs/NativeFinalizedPayload.lean)
encodes a 900-byte call with a 705-byte payload. The [Era projection](proofs/NativeFinalizedBatch.lean)
rebuilds the 304-byte output preimage. [Execution](proofs/NativeFinalizedLink.lean)
uses the later transaction's parent. A positive read carries forward
under the [retention conditions](proofs/NativeFinalizedRetention.lean),
including a coherent extension and the age limit. The [runtime digest](proofs/NativeFinalizedImage.lean)
covers the 856-byte adapter with the three key slots filled. Contract
compilation, deployment, EVM execution and the on-disk index are outside
these proofs.

[Memory replay](proofs/NativeReplayHit.lean) starts with a modeled hit
and derives the partition from its recorded invocation. For either
encoding the [raw callback blocks](proofs/NativeTowerInputs.lean) give
the full message and both products using the host word operations. The
[extension arithmetic](proofs/NativeTowerField.lean) uses six coefficients
in the same order as the reference field. The host model follows the
non-RV32 arithmetic. It does not certify a Rust compiler or a GPU binary.

[The terminal plan](proofs/NativeFinalPlan.lean) checks the unused image
slots before updating the selected slot. Under the positive-round guard
the accepted trace projects to the earlier normalized terminal path.
[The word-level counter](proofs/NC1Decode.lean) agrees with the natural
number model on success and rejection for every input register tuple.
The private count is bounded by the successful updates from zero.

[The compiled counter check](proofs/CountFinish.lean) covers 63 instructions
at `0xbfe4` in Unified and 62 at `0x5654` in Bridge, including the failure
branch targets. For any starting state at the selected PC with the
[specified code](proofs/CountImage.lean), `Program.all_inputs` accounts
for failed loads and traps as well as the successful x10 word. With aligned
pointers and a total already bounded by 4,095, `Program.placement` agrees
with the natural-number finish operation.
The [next five instructions](proofs/CountStore.lean) in each program
load four words and store the packed word. The model rejects a target
in ROM. In RAM the readback is the value calculated by the counter.
[`compiled_child_store`](proofs/CountChildStore.lean) identifies it with
the child word in the accepted terminal trace.

[`Submission.from_execution`](proofs/NativeSubmissionTrace.lean) takes
a successful modeled direct call, paired history and the corresponding
database. It obtains a single publication and decomposes its terminal
invocation once. The callbacks used to replay the memory check are
exactly the calls added to the inherited counter. The child store result
is conditional on reaching its instruction window with the specified
code, register values and memory layout. Earlier accumulation, entry
reachability and return to x26–x29 still need execution proofs.

For an accepted final sidecar with `u` unified and `b` Blake calls, the
[expanded lower bound](proofs/NativeBlakeComplete.lean) is
`343 + 83258u + 77132b` words. The 524,288-word limit implies
`u + b ≤ 6`. The cumulative count adds those calls once to the inherited
count and is at most 4,095. The final program count is three plus the
unified repeat count and lies between four and ten. Neither bound
limits the number of trials made while producing a proof.

[Deterministic replay](proofs/NativeSameTrace.lean) fixes the accumulator
states as well as the call lists. Every proposed extraction of this
publication must use the [same terminal slice and counts](proofs/NativeReadback.lean).
At each [Unified position](proofs/NativeSubmissionGates.lean) the release
plan selects the generated equations directly. At each
[Blake position](proofs/NativeSubmissionBlake.lean) the same call supplies
the 24 stages, final cache checks, opening reads and accumulator update.
Both encodings give the same result and events and leave the specified
suffix. This establishes which equations the reader checks. It still
takes a separate argument to derive an execution witness from them.

[The measured terminal counts](proofs/NativeSubmissionWeights.lean) give
the specific two-component shape exactly when `u = 1` and `b = 1`.
An increment of two can also mean two Unified calls. On a completed
projection, both cases imply the tighter cost inequality. A single
Unified call still has the [general bound](proofs/NativeWeightsExact.lean).
[Arithmetic controls](proofs/NativeWeightControls.lean) cover all 21
positive-Unified count combinations with at most six calls. They do
not assert that each combination has a realizable wire.

[Following the selected occurrence](proofs/NativeReadRoot.lean) now
starts at the child named by this replay. A selection needs to identify
an occurrence even when several invocations have identical outputs.
The model preserves missing selections, missing openings and conflicting
image preimages as distinct outcomes. When every required opening is
present and the images agree, accounting reaches a checked base
statement. The base statement still needs a corresponding guest run.
A bound on image positions along one path is not a bound on queries
made during proving.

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

[The joint experiment](proofs/PublicationEvents.lean) starts with an
accepted modeled hit and absence of `ValidExecution` at the supplied
budget. It counts finite oracle tables, including the work discarded
before the final choice. `Events.bound` adds the full number of uncovered
tables. These include missing child openings, incomplete guest runs and
actual hash inputs without a corresponding priced transcript entry.
The history-dependent strategy, resource bounds and correspondence to
the real hash functions remain external.

[The memory draw](proofs/NativeStatementSampler.lean) ties the seven
extension-field values to their six raw lanes, including columns that
cross digest boundaries. [Exact multiplicities](proofs/NativePolynomialMass.lean)
give three lifts for residues below 268,435,454 and two for the rest.
[Fixed polynomials](proofs/NativePolynomialTight.lean) attain the
`729 × degree` bound at degrees two and three. The count is over raw
six-word tuples. It does not imply that any fixed digest function
reaches all of them with equal probability.

The 4,095 cap counts accepted components. Bounding the terms above still
needs a reduction from the actual transcript to the ideal oracle,
including shared queries and discarded work, and a bound for failures
outside that reduction. These lemmas do not turn the FF09 subtotal into a
security level for the whole system.

[`Submission.curve`](proofs/NativeSubmission.lean) starts at the
direct singleton call on the parent view. Eligibility requires a
nonzero diamond and consecutive batch numbers without wrap. The job
comes from the prior record and pending fields. Record admission,
deployment and dispatch remain external. Failure here means a positive
modeled execution with a coherent publication history and no
`ValidExecution` for that batch within the supplied step budget.

[`HistoryRun.curve`](proofs/HistorySubmission.lean) restricts the
submission and the retained tests to the output of one bounded procedure.
Two tables that agree on the visited answers produce the same transcript
and output. [Repeated queries](proofs/QueryTerminal.lean) reuse their
earlier answers and consume budget. Early termination leaves the remaining
entries unobserved. Over an alphabet of size `N` and `D` addresses,
a [terminal history](proofs/QueryMass.lean) with `d` distinct addresses
represents exactly `N^(D-d)` tables. The [weighted sum](proofs/QueryAverage.lean)
of the conditional costs over these histories is at most the uniform
worst-case bound below.

#### Success versus queries

[`Events.query_curve`](proofs/PublicationEvents.lean) gives a second,
query-scaled bound in the same classical experiment. Draw one
finite table uniformly. Use a common budget `Q` across all possible histories.
Count every call, including verification and any extraction calls made by
the strategy.
Repeated calls need no new draw. Branches that are later discarded still
count. For each first visit to a root, [form the union](proofs/FirstOffers.lean)
of all tests selectable by a continuation of the history **before**
that answer. Let `L` and `M` be the maximum lookup and memory set sizes
over all reachable histories on all tables. This includes choices
made after seeing the answer. [Enumerating reachable continuations](proofs/QueryMenus.lean)
gives the same maxima. A [procedure with bounded alternatives](proofs/QuerySlots.lean)
may choose any subset later when it fixes the possible tests at the
first query. The number of tests retained at the end alone gives no
such bound.

```text
A = 25433366102802432 × 2^47
B = 729 × (2^40 + 2^30 + 33) × 2^46
E = Q × (L × A + M × B + 10) + 6 × choose(Q, 2)
Pr[modeled hit and no specified run] ≤ E / 2^256 + Pr[residual]
```

[The proof](proofs/JointCurve.lean) takes the largest of the 16 lookup
charges. It charges up to five earlier child visits and one same-primitive
duplicate per earlier address. The constant ten covers pairs among the
five follow-up coordinates of a memory draw. These are union bounds.
There is no multiplication of 4,095 components by ten programs.

The kernel checks the examples below. Each entry `b` means that
`2^(-b-1) < E / 2^256 ≤ 2^(-b)`. These two widths illustrate sensitivity.
A concrete transcript still needs a justified width, even when only one
test per root survives into the final proof.

| Calls | L = M = 1 | L = M = 64 |
| ---: | ---: | ---: |
| 1 | 154 | 148 |
| 2^32 | 122 | 116 |
| 2^64 | 90 | 84 |
| 2^80 | 74 | 68 |
| 2^96 | 58 | 52 |
| 2^112 | 30 | 30 |
| 2^120 | 14 | 14 |
| 2^124 | 6 | 6 |
| 2^126 | 2 | 2 |
| 2^127 | 0 | 0 |

[`HistoryRun.accounting`](proofs/HistoryReadback.lean) splits failed
tables into two disjoint sets. A table in the priced event counts only
there. [`HistoryRun.inspect`](proofs/HistorySetup.lean) follows the rest
through the same checks used for settlement. A binding discrepancy
keeps its input and the evidence for a missing or inconsistent response.
A completed projection keeps its own component price even when the
guest execution is still missing.

The stronger setup check needs space for the full 144-word Unified
end-parameter input. [`SetupCalls.capacity`](proofs/NativeSetupCalls.lean)
shows why the finite oracle needs `extra ≥ 134` for that case. The
smaller image-only model fits 64 words with `extra = 54`. This parameter
controls the modeled input length, independently of the number of
queries or proof components. The pinned reference preimage is not
assumed to have been queried.

At `2^128` calls the envelope exceeds one even with both widths zero.
The upper bound then gives no information about success. The table
does not estimate the cost of producing a false proof. The original
`Events.bound` permits overlap. The disjoint version can still leave
all the failures unpriced. The query calculation and the 140.403488-bit
profile ledger cover overlapping events in different models. Adding
the two totals would double count work.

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

[History-dependent tests](proofs/QueryHistory.lean) can also choose a
different exceptional set from the entire history before the first
reply at each input. [Repeated tests](proofs/QueryReuse.lean) have zero
additional loss if their events stay inside the first event.
[Two examples](proofs/QueryExamples.lean) show why both distinctions
matter. [The adaptive experiment](proofs/AdaptiveExperiment.lean) splits
off faults caused by retesting known replies and charges retained and
discarded inputs separately.

The [lookup experiment](proofs/LookupExperiment.lean) samples a single
uniform function from bounded lists of words to 256-bit digests. The
ten-word nonce input selects the first digest. That digest as eight words
selects the second. The [pair projection](proofs/LookupBridge.lean) yields
the modeled work word and twelve challenge words. The layout and signed
tuple list must be fixed before the first reply to the ten-word input.
The [pole bound](proofs/LookupPoles.lean) charges all poles from that list.
For width `w ≥ 2`, each factor costs at most `w − 1` in the numerator
degree and one more unit for a pole. Regular agreement is charged when a
grouped field weight differs.

With `R` distinct ten-word queries and `C` distinct other queries, the
[price](proofs/OracleBudget.lean) includes at most `R × C / 2^256` for
child inputs queried before their root. As `R + C ≤ q`, putting
`P = 25433366102802432 × 2^47` gives a bound on first-hit probability of
`(q × P + floor(max(q − P, 0)^2 / 4)) / 2^256`. When `q ≤ P` this is
`q × 25433366102802432 / 2^209`. A discarded root is charged even
if the caller never reads its child. Retests outside the first event
and all other unpriced faults remain explicit in the failure bound.

The 4,095 accepted-component cap supplies no query bound. These classical
models need a reduction from the actual Fiat–Shamir transcript, including
binding the history-selected lists and accounting for every use of the
oracle. The two-digest price here is specific to lookups. The restricted
shared-table theorem above also covers the six-digest memory request.
No model discounts an event conditioned on already passing its work check.

The [tuple argument](proofs/LookupTuple.lean) binds width and degree to
fixed field tuples, padded to the declared width. A discrepancy must remain
after padding, grouping and reduction modulo the field characteristic.
The verified field relation alone does not establish this for arbitrary
integer multiplicities.

### What the WHIR certificate checks

The [certificate](proofs/WhirCertificate.lean) checks all 188 FF09
terms in the six layouts. For each modeled error `e` and [saved floor](inputs.json)
`b`, `Ledger.Whir.layout_floors` proves
`2^(-b-1) < e ≤ 2^(-b)`. The proof uses integer and real arithmetic
without relying on the calculator's floating-point output.
`component_floors` links the terms to the table used for each circuit
family. `component_charge` bounds their sum in the ledger's units of
`2^-209`.

The equations assume the selected schedule, degree, field size model
and amount of work. Showing that these equations bound the actual
protocol events still requires a WHIR argument. The earlier profile's
floors are historical inputs. To compare FF09 with the pinned calculator,
use the [replay instructions](LOOKUP_BUDGET.md#scope-and-reproduction).
Review the source manifest, term inputs and generated tables together.
The verifier selects its parameters independently of the submitted proof.
