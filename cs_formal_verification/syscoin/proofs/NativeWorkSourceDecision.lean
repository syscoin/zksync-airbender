import GuestABI
import GuestKeccak
import GuestCarrier
import GuestBridge
import GuestRoute
import GuestJobTape
import GuestJobBound
import NativeReceipt
import NativeRoute
import NativeRouteHistory
import NativeRouteIndex
import NativeRouteAcceptance
import NativeFinalizedABI
import NativeFinalizedAdapter
import NativeFinalizedRead
import NativeFinalizedImage
import NativeFinalizedSelectors
import NativeFinalizedPayload
import NativeFinalizedBatch
import NativeFinalizedLink
import NativeRelease
import NativePublication
import NativeSubmission
import NativeWorkFixedInputs
import NativeWorkFixedExecution
import NativeWorkBudgetProjection
import NativeWorkGuestCoverage
import NativeWorkGuestSample
import NativeWorkHistoryProjection
import NativeWorkReleaseIndependent
import NativeWorkReleaseDebits
import NativeWorkReleaseStream
import NativeWorkGuestPublication
import NativeWorkHistoryRead
import NativeWorkOuterSource
import NativeWorkOuterDelivery
import NativeWorkSubmissionBinding
import NativeWorkSourceReadback
import NativeWorkSourceHistory
import NativeWorkSourceLiveIndex
import NativeWorkSourceReads

/-!
FF09 v33, Lean 4.35.0. PR #34 dd258feeff2c22b6568e49af75efe6e424856f1c.
NativeWorkSourceReads is byte-identical to inbox88/SourceReads-checked.lean.

The transaction reads its parent. The provider preflight uses the
selected block. Keeping those views separate matters even if the chain
did not reorganize. The decoded index below ends at the parent.

The two inputs to the identity comparison are the original attachment
at its Core ordinal and the argument decoded from the Era call. The
inner selector is followed by 32 bytes. Only the storage lookup adds
the native type byte. The observed callback sequence is never synthesized.
Only the caller already modeled by NativeFinalized* is in scope.

Sysgeth e0c5eb3adcc0f66334bf8226d4622fb4053586be
  core/rawdb/accessors_chain.go 841-934, 946-977, 1002-1019
  core/rawdb/accessors_execution.go 112-178
  core/rawdb/schema.go 122-124, 374-383
  core/blockchain.go 1663-1709
  go.mod 71 pins syscoinwire 13f91732a860. The extracted Go source
  uses wire.NativeProofReceipt. The numeric tag here is the one in
  NativeReceipt.lean 23 and the pinned syscoin README 5152-5158.
The existing reader enforces state version 1 and the one-byte height
marker value 1. These are separate from the 0x02 receipt type, the
proof payload version, and the existing NC4 and NC1 readers.

The standalone route_eq and tip_decision do not use a registered
success. The registered theorems are conditional on a successful
check of the supplied records. review_exact and audit_eq do not need
even that. None of them authenticates the observations.

A physical use needs the real chain selection and transaction header,
its active rules and admitted batch records, the Core attachments and
journal in order, a coherent storage generation and faithful callbacks,
provider responses, the actual binaries and their semantics, and the
original command, marker, tape, logs and independent sender observations.
The Go dependency constant must agree with the Lean tag. The snapshot
does not contain the EVM implementation. Using one fixture twice is no
evidence for an independent sender. No cryptographic inference is used.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.SourceDecision

open NativeChain (Digest)
open NativeChain.Boundary (Hash typed)
open V33.Guest (Buf Batch be keccak key regs outputStatement outputBytes queryBytes receiptId)
open V33.NativeRoute (View Context Index prior selected zero uint abiWords
  invoke verify query query_bytes)
open V33.NativeRoute.Finalized (Address Provider Deployment Submission Scalar Scalars
  direct decode result contract arguments boolWord parseBool guestBatch intoStored
  eligible eraCall wide proveCall execution checkAt server configHash Configured)
open V33.NativeRoute.History (Policy)
open Ledger.NativeReceiptBudget.Machine (Input)
open SourceLiveIndex (Capture liveKey marker)
open SourceReads (Calls Observations)
open SourceHistory (Book Record recordedPolicy)
open FixedExecution (Bound Engine selection)
open GuestPublication (Command)
open BudgetProjection (Evidence Result)
open ReleaseIndependent (Readback)
open SubmissionBinding (atHistory verdict answer)
open WorkStops.CPU

attribute [local irreducible] V33.NativeRoute.Release.output
  V33.Guest.keccak V33.Pinned.digest ReleaseStream.check ReleaseStream.readWire
  GuestPublication.replay GuestPublication.publication ReleaseReadback.model
  V33.NativeRoute.Finalized.decode V33.NativeRoute.Finalized.contract

/-! ## Exact receipt and callback decisions -/

variable {c : Capture} {obs : Observations} {db : Index} {xs : Calls}
  {v : View} {tx : Context} {active ans : Bool} {q : Hash} {msg tag : Buf}

/-- Decoding by exact re-encoding leaves no padded or truncated ID. -/
def tagId (bs : Buf) : Option Hash :=
  let id := SourceHistory.unpack bs.tail
  if bs = typed id then some id else none

theorem tagId_iff : tagId tag = some q ↔ tag = typed q := by
  unfold tagId
  dsimp only
  constructor
  · intro ok
    split at ok
    · rename_i eq
      exact eq.trans (congrArg typed (Option.some.inj ok))
    · contradiction
  · intro eq
    subst tag
    have same : SourceHistory.unpack (typed q).tail = q := SourceHistory.unpack_encode q
    rw [same, ite_eq_left rfl]

theorem ordinary_rejected (h : tag.length = 32) : tagId tag = none := by
  cases parse : tagId tag with
  | none => rfl
  | some id =>
    have size := congrArg List.length (tagId_iff.mp parse)
    simp [typed, h] at size

def packet (book : Book) (a : Record) : Option (Buf × Buf) :=
  (book.raw a.current.block.source).bind (fun ps => ps[a.ordinal]?)

def atOrdinal (book : Book) (a : Record) : Option Hash := do
  let p ← packet book a
  if p.1 = a.wire then tagId p.2 else none

theorem ordinal_iff {book : Book} {a : Record} :
    atOrdinal book a = some q ↔ packet book a = some (a.wire, typed q) := by
  unfold atOrdinal
  constructor
  · intro ok
    obtain ⟨p, located, test⟩ := Option.bind_eq_some_iff.mp ok
    split at test
    · rename_i wire
      exact located.trans (congrArg some (Prod.ext wire (tagId_iff.mp test)))
    · contradiction
  · intro found
    exact Option.bind_eq_some_iff.mpr
      ⟨(a.wire, typed q), found, by rw [ite_eq_left rfl]; exact tagId_iff.mpr rfl⟩

/-- Arguments to the modeled precompile. This consumes a real callback
list. It does not use the index as a substitute for a missing read. -/
def lookupCall (c : Capture) (v : View) (active : Bool) (address : Address)
    (input : Buf) (xs : Calls) : Option Bool :=
  if active = false ∨ address ≠ 0x67 ∨ input.length ≠ 36 ∨
      input.take 4 ≠ V33.NativeRoute.selector then none
  else SourceReads.query c v (2 :: input.drop 4) xs

theorem lookup_query (c : Capture) (v : View) (active : Bool) (q : Hash) (xs : Calls) :
    lookupCall c v active 0x67 (query q) xs =
      if active then SourceReads.query c v (typed q) xs else none := by
  obtain ⟨len, sel, _, receipt⟩ := query_bytes q
  unfold lookupCall
  rw [receipt]
  cases active <;> simp [len, sel]

theorem lookup_result {address : Address} {input : Buf}
    (raw : SourceReads.collect obs = some c) (parsed : SourceLiveIndex.decode c = some db)
    (seen : lookupCall c v active address input xs = some ans) :
    invoke db v active address input =
      some (if ans then input.drop 4 else List.ofFn zero) := by
  unfold lookupCall at seen
  split at seen
  · contradiction
  · rename_i valid
    have read := SourceReads.query_result parsed (SourceReads.collect_iff.mp raw).2.2 seen
    rw [invoke, ite_eq_right valid]
    exact congrArg (fun response : Option Bool => response.bind
      (fun hit => some (if hit then input.drop 4 else List.ofFn zero))) read

/-- Like the pinned adapter, an incorrect array shape or a zero
identifier is a local false. A missing callback supplies no answer. -/
def dispatch (c : Capture) (v : View) (active : Bool)
    (inputs proof : Scalars) (xs : Calls) : Option Bool :=
  match inputs, proof with
  | [s], [] =>
    let id := keccak (abiWords key s)
    if List.ofFn id = List.ofFn zero then some false
    else lookupCall c v active 0x67 (query id) xs
  | _, _ => some false

def adapter (c : Capture) (v : View) (active : Bool) (msg : Buf)
    (xs : Calls) : Option Bool :=
  (V33.NativeRoute.Finalized.decode msg).bind fun p => dispatch c v active p.1 p.2 xs

private theorem singleton_sound {s : Scalar}
    (raw : SourceReads.collect obs = some c) (parsed : SourceLiveIndex.decode c = some db)
    (seen : dispatch c v active [s] [] xs = some ans) :
    arguments keccak db v active key [s] [] = some ans := by
    let id := keccak (abiWords key s)
    change (if List.ofFn id = List.ofFn zero then some false
      else lookupCall c v active 0x67 (query id) xs) = some ans at seen
    change V33.NativeRoute.Finalized.echo db v active id = some ans
    split at seen
    · rename_i equal
      rw [NativeChain.Boundary.ofFn_eq equal, V33.NativeRoute.Finalized.zero_result]
      exact seen
    · rename_i diff
      have nz : id ≠ zero := fun eq => diff (congrArg List.ofFn eq)
      rw [lookup_query] at seen
      rw [V33.NativeRoute.Finalized.nonzero_result _ _ _ nz]
      cases active with
      | false => simp at seen
      | true =>
        exact SourceReads.query_result (view := v) (e := typed id) (xs := xs)
          parsed (SourceReads.collect_iff.mp raw).2.2 seen

theorem dispatch_sound {inputs proof : Scalars}
    (raw : SourceReads.collect obs = some c) (parsed : SourceLiveIndex.decode c = some db)
    (seen : dispatch c v active inputs proof xs = some ans) :
    arguments keccak db v active key inputs proof = some ans := by
  cases inputs with
  | nil => cases proof <;> exact seen
  | cons s tail =>
    cases tail with
    | cons z rest => cases proof <;> exact seen
    | nil =>
      cases proof with
      | cons y ys => exact seen
      | nil =>
        exact singleton_sound raw parsed seen

theorem adapter_sound
    (raw : SourceReads.collect obs = some c) (parsed : SourceLiveIndex.decode c = some db)
    (seen : adapter c v active msg xs = some ans) :
    result keccak db v active key msg = some ans ∧
    contract keccak db v active key msg = some (boolWord ans) ∧
    ∃ inputs proof, V33.NativeRoute.Finalized.decode msg = some (inputs, proof) ∧
      (verify keccak db v active key inputs proof ↔ ans = true) := by
  unfold adapter at seen
  obtain ⟨⟨inputs, proof⟩, dec, step⟩ := Option.bind_eq_some_iff.mp seen
  have arg := dispatch_sound (inputs := inputs) (proof := proof) raw parsed step
  refine ⟨(V33.NativeRoute.Finalized.canonical _ _ _ _ _ dec).trans arg, ?_,
    inputs, proof, dec, ?_⟩
  · rw [contract, dec]
    simp only [Option.bind_eq_bind, Option.bind_some, arg, Option.map_some]
  · rw [← V33.NativeRoute.Finalized.response_iff, arg, Option.some.injEq]

theorem adapter_direct (c : Capture) (v : View) (active : Bool) (batch : Batch)
    (calls : Calls) (nonzero : receiptId batch ≠ zero) :
    adapter c v active (direct (outputStatement batch)) calls =
      if active then SourceReads.query c v (typed (receiptId batch)) calls else none := by
  have diff : List.ofFn (receiptId batch) ≠ List.ofFn zero :=
    fun eq => nonzero (NativeChain.Boundary.ofFn_eq eq)
  rw [adapter, (V33.NativeRoute.Finalized.direct_shape _).2.2, Option.bind_some]
  change dispatch c v active [uint (outputStatement batch)] [] calls = _
  let s := outputStatement batch
  let id := keccak (abiWords key (uint s))
  change (if List.ofFn id = List.ofFn zero then some false
    else lookupCall c v active 0x67 (query id) calls) = _
  have eq : id = receiptId batch := by
    change keccak (abiWords key (uint s)) = keccak (List.ofFn key ++ List.ofFn s)
    rw [abiWords, V33.NativeRoute.uint_bytes]
  rw [eq, ite_eq_right diff, lookup_query]

/-- Use the canonical Era projection before decoding the verifier
arrays. Neither an independently supplied hash nor a successful return
selects the receipt. The original ABI reply is checked separately. -/
def transaction (c : Capture) (tx : Context) (call : HistoryRead.Runtime)
    (xs : Calls) : Option Bool := do
  let n := wide call.pending.number
  let inner ← eraCall call.addresses.diamond n n call.calldata
  if inner = call.adapterInput then adapter c (prior tx) tx.active inner xs else none

variable {call : HistoryRead.Runtime} {batch : Batch} {g : GuestInput.Data}

theorem transaction_eq (ok : HistoryRead.batchOK g call batch = true)
    (msgEq : call.adapterInput = direct (outputStatement batch)) :
    transaction c tx call xs = adapter c (prior tx) tx.active call.adapterInput xs := by
  obtain ⟨_, _, _, _, _, _, _, encoded, _, _, same⟩ := HistoryRead.batch ok
  have inner : eraCall call.addresses.diamond (wide call.pending.number)
      (wide call.pending.number) call.calldata = some call.adapterInput := by
    rw [encoded, V33.NativeRoute.Finalized.era_calldata, msgEq, same]
  unfold transaction
  dsimp only
  simp only [inner, Option.bind_eq_bind, Option.bind_some]
  simp

theorem transaction_sound
    (raw : SourceReads.collect obs = some c) (parsed : SourceLiveIndex.decode c = some db)
    (ok : HistoryRead.batchOK g call batch = true)
    (seen : transaction c tx call xs = some ans) :
    execution db tx call.addresses.diamond call.old call.pending = some ans ∧
    contract keccak db (prior tx) tx.active key call.adapterInput = some (boolWord ans) ∧
    (verify keccak db (prior tx) tx.active key [uint (outputStatement batch)] [] ↔
      ans = true) := by
  obtain ⟨_, _, _, _, _, _, good, encoded, _, _, shape⟩ := HistoryRead.batch ok
  unfold transaction at seen
  dsimp only at seen
  obtain ⟨inner, decoded, step⟩ := Option.bind_eq_some_iff.mp seen
  rw [encoded, V33.NativeRoute.Finalized.era_calldata, ← shape] at decoded
  have eq := Option.some.inj decoded
  split at step
  · rename_i observed
    have msgEq := observed.symm.trans eq.symm
    rw [observed] at step
    obtain ⟨ret, bytes, _⟩ := adapter_sound raw parsed step
    rw [msgEq] at ret
    refine ⟨?_, bytes, ?_⟩
    · rw [V33.NativeRoute.Finalized.dispatch _ _ _ _ _ good, ← shape]
      exact ret
    · rw [← V33.NativeRoute.Finalized.success, ret, Option.some.injEq]
  · contradiction

/-! ## Join to the checked occurrence, before any independent submission -/

variable {U B K A D : Type} {bits : Nat} {env : Policy}
  {book : Book} {a : Record} {log : SourceReadback.Log} {qs : List (Command U)}
  {b : Bound U} {m : Engine B K A} {ev : Evidence D}
  {row : SubmissionBinding.Row U D} {r : Readback}

/-- Both comparisons are with observations, including the independent
64-byte Core output. The transaction recomputes its own argument. -/
def read (book : Book) (a : Record) (c : Capture) (tx : Context)
    (o : HistoryRead.Observation D) (xs : Calls) : Option Bool := do
  let id ← atOrdinal book a
  if o.files.carrier = typed id ∧ typed (keccak o.call.core) = typed id then
    transaction c tx o.call xs
  else none

variable [DecidableEq U]

/-- Extract the actual NC4 occurrence and singleton ABI from the existing
source check. No assumed direct call, digest equality, provider result or
chosen trace is supplied. -/
theorem binding (ok : SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row)) :
    let x := atHistory b m ev
    let o := row.observed
    OuterSource.BoundBytes a.wire o.files o.call.adapterInput x.batch row.report ∧
    o.call.core = queryBytes x.batch ∧
    HistoryRead.batchOK b.guest o.call x.batch = true ∧
    atOrdinal book a = some (receiptId x.batch) ∧
    x.ctx.active = true ∧ x.ctx.number = a.current.block.height + 1 ∧
    x.ctx.parent = a.current.block.nevm := by
  intro x o
  obtain ⟨gate, certified⟩ := SourceHistory.check_iff.mp (SourceLiveIndex.readback ok).1
  obtain ⟨_, pick, _, active, level, parent⟩ := SourceHistory.gate_parts gate
  have p := SourceReadback.certify_iff.mp certified
  have same : x.batch = (selection b).batch :=
    OuterSource.batch_at (selection b) (OuterSource.program b m) ev.journal
  have seen := (OuterSource.entry_parts p.source.entry).1
  rw [← same] at seen
  obtain ⟨rel, upstream, copy⟩ := OuterSource.inspect_iff.mp seen
  have bound := OuterSource.bind_bytes rel upstream
  have packetEq := of_decide_eq_true (show decide (packet book a =
    some (a.wire, typed (receiptId x.batch))) = true from pick)
  refine ⟨bound, (OuterSource.copy_bytes bound copy).1.trans bound.value, ?_,
    ordinal_iff.mpr packetEq, active, level, parent⟩
  rw [same]
  exact p.source.batch

/-- Equality even when the callbacks are missing, malformed, from a
different parent, or negative. The transaction uses decoded adapter
bytes while parentQuery uses the preselected batch directly. -/
theorem read_eq (ok : SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row))
    (calls : Calls) :
    read book a c (atHistory b m ev).ctx row.observed calls =
      SourceReads.parentQuery c b m ev calls := by
  obtain ⟨bound, core, batchOK, ordinal, enabled, _⟩ := binding ok
  have same : typed (keccak row.observed.call.core) =
      typed (receiptId (atHistory b m ev).batch) := congrArg (fun bs => typed (keccak bs)) core
  unfold SourceReads.parentQuery
  unfold read
  simp only [ordinal, Option.bind_eq_bind, Option.bind_some]
  have both : row.observed.files.carrier = typed (receiptId (atHistory b m ev).batch) ∧
      typed (keccak row.observed.call.core) = typed (receiptId (atHistory b m ev).batch) :=
    ⟨bound.tag, same⟩
  rw [ite_eq_left both, transaction_eq batchOK bound.call, bound.call,
    adapter_direct _ _ _ _ _ bound.nonzero, ite_eq_left enabled]

/-- Neither the callback answer nor the external verdict is an input. -/
def check (bits : Nat) (env : Policy) (book : Book) (a : Record)
    (obs : Observations) (xs : Calls) (log : SourceReadback.Log)
    (qs : List (Command U)) (b : Bound U) (m : Engine B K A) (ev : Evidence D) :
    Option (Capture × Index × SubmissionBinding.Row U D) := do
  let c ← SourceReads.collect obs
  let result ← SourceLiveIndex.check bits env book a c log qs b m ev
  if (read book a c (atHistory b m ev).ctx result.2.observed xs).isSome then
    some (c, result)
  else none

theorem check_eq :
    check bits env book a obs xs log qs b m ev =
      SourceReads.check bits env book a obs xs log qs b m ev := by
  unfold check SourceReads.check
  cases SourceReads.collect obs with
  | none => rfl
  | some y =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases step : SourceLiveIndex.check bits env book a y log qs b m ev with
    | none => rfl
    | some pair =>
      obtain ⟨d, z⟩ := pair
      simp only [Option.bind_some, read_eq step]

theorem check_iff :
    check bits env book a obs xs log qs b m ev = some (c, db, row) ↔
      SourceReads.collect obs = some c ∧
      SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row) ∧
      (read book a c (atHistory b m ev).ctx row.observed xs).isSome = true := by
  rw [check_eq, SourceReads.check_iff]
  exact and_congr_right fun _ => and_congr_right fun step => by rw [read_eq step]

/-- The positivity is forced by the gate and the chronologically decoded
live count. There was only an isSome test at the callback boundary. -/
theorem completed (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let x := atHistory b m ev
    read book a c x.ctx row.observed xs = some true ∧
    transaction c x.ctx row.observed.call xs = some true := by
  intro x
  have live := (check_iff.mp ok).2.1
  have original := ok
  rw [check_eq] at original
  have old := (SourceReads.witnessed original).2.2
  have seen := (read_eq live xs).trans old
  refine ⟨seen, ?_⟩
  unfold read at seen
  obtain ⟨_, _, test⟩ := Option.bind_eq_some_iff.mp seen
  split at test
  · exact test
  · contradiction

theorem at_parent (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let x := atHistory b m ev
    let t := row.observed.call
    let id := receiptId x.batch
    prior x.ctx = ⟨a.current.block.height, a.current.block.nevm⟩ ∧
    a.current.block.height = db.head ∧
    execution db x.ctx t.addresses.diamond t.old t.pending = some true ∧
    contract keccak db (prior x.ctx) x.ctx.active key t.adapterInput = some (boolWord true) ∧
    verify keccak db (prior x.ctx) x.ctx.active key [uint (outputStatement x.batch)] [] ∧
    V33.Guest.adapter keccak (V33.NativeRoute.projected db (prior x.ctx))
      key [outputStatement x.batch] [] ∧
    lookupCall c (prior x.ctx) x.ctx.active 0x67 (query id) xs = some true ∧
    invoke db (prior x.ctx) x.ctx.active 0x67 (query id) = some (List.ofFn id) := by
  intro x t id
  obtain ⟨raw, live, _⟩ := check_iff.mp ok
  have original := ok
  rw [check_eq] at original
  obtain ⟨_, _, batchOK, _, enabled, number, parent⟩ := binding live
  have parsed := (SourceLiveIndex.check_iff.mp live).1
  obtain ⟨executed, returned, accept⟩ :=
    transaction_sound raw parsed batchOK (completed ok).2
  have view : prior x.ctx = ⟨a.current.block.height, a.current.block.nevm⟩ := by
    change prior (atHistory b m ev).ctx = _
    rw [prior, number, parent, Nat.add_sub_cancel]
  have top : (prior x.ctx).height = c.head := SourceReads.parent_height original
  have height : a.current.block.height = db.head := by
    rw [view] at top
    exact top.trans (congrArg Index.head (SourceLiveIndex.decode_iff.mp parsed).2)
  have inner : lookupCall c (prior x.ctx) x.ctx.active 0x67 (query id) xs = some true := by
    rw [lookup_query, ite_eq_left enabled]
    exact (SourceReads.witnessed original).2.2
  refine ⟨view, height, executed, returned, accept.mpr rfl,
    (V33.NativeRoute.projected_hit (accept.mpr rfl)).1, inner, ?_⟩
  have bytes := lookup_result raw parsed inner
  change invoke db (prior x.ctx) x.ctx.active 0x67 (query id) =
    some ((query id).drop 4) at bytes
  exact bytes.trans (congrArg some (query_bytes id).2.2.1)

/-- A one-block context error is observable. Even a configured provider
cannot turn this parent snapshot into a successful check at the next
height. No assertion is made about a later snapshot. -/
theorem wrong_view (ok : check bits env book a obs xs log qs b m ev = some (c, db, row))
    (provider : Provider) (addresses : Deployment) :
    let x := atHistory b m ev
    V33.NativeRoute.readAt db (selected x.ctx) (typed (receiptId x.batch)) = none ∧
    checkAt provider addresses db x.ctx (outputStatement x.batch) = none := by
  intro x
  have live := (check_iff.mp ok).2.1
  obtain ⟨bound, _, _, _, _, level, _⟩ := binding live
  have above : db.head < (selected x.ctx).height := by
    change db.head < (atHistory b m ev).ctx.number
    rw [level, (at_parent ok).2.1]
    exact Nat.lt_succ_self _
  have unavailable : ¬ V33.NativeRoute.Available db (selected x.ctx) :=
    fun yes => (Nat.not_le_of_lt above) yes.2.2.1
  have missing : V33.NativeRoute.readAt db (selected x.ctx) (typed (receiptId x.batch)) = none := by
    rw [V33.NativeRoute.readAt, ite_eq_left unavailable]
  exact ⟨missing, (V33.NativeRoute.Finalized.outcomes provider addresses db x.ctx x.batch).2.2.mpr
    (Or.inr ⟨bound.nonzero, Or.inr missing⟩)⟩

/-! ## Publication at the specified height, wire and trace -/

theorem recorded_live
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row)) :
    SourceLiveIndex.check bits (recordedPolicy env book) book a c log qs b m ev =
      some (db, row) := by
  obtain ⟨parsed, link, hist⟩ := SourceLiveIndex.check_iff.mp live
  obtain ⟨gate, cert⟩ := SourceHistory.check_iff.mp hist
  refine SourceLiveIndex.check_iff.mpr ⟨parsed, ?_, SourceHistory.check_iff.mpr
    ⟨(SourceHistory.gate_recorded bits env book a _).trans gate, cert⟩⟩
  unfold SourceLiveIndex.joined
  rw [SourceHistory.gate_recorded]
  exact link

/-- In particular the witness is not an existentially chosen earlier
publication with the same hash. It is this very NC4 parse and answer. -/
theorem published (width : 32 ≤ bits)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let x := atHistory b m ev
    let h := a.current.block.height
    V33.NativeRoute.Release.Published bits (recordedPolicy env book) db x.ctx x.batch
      h a.wire row.report.tr ∧
    db.canonical h = a.current.block.nevm ∧
    packet book a = some (a.wire, typed (receiptId x.batch)) ∧
    ¬ NativeChain.Boundary.Different keccak row.report.tr.answer (regs key)
        (regs (outputStatement x.batch)) := by
  intro x h
  have live := (check_iff.mp ok).2.1
  obtain ⟨bound, _, _, ordinal, _⟩ := binding live
  have loc := (SourceLiveIndex.origin (SourceHistory.recorded_interprets env book)
    width (recorded_live live)).1
  obtain ⟨u, atPos, wire⟩ := loc.position
  change u.wire = a.wire at wire
  have paired : (recordedPolicy env book).paired h (db.canonical h) u.wire
      (typed (receiptId x.batch)) := (OuterDelivery.attachment atPos).2.1
  rw [wire] at paired
  have parsed := (ReleaseStream.verified bound.reader).source
  rw [bound.tag] at parsed
  have available : V33.NativeRoute.Available db (prior x.ctx) := by
    have hit : V33.NativeRoute.readAt db (prior x.ctx) (typed (receiptId x.batch)) = some true :=
      (SourceLiveIndex.readback live).2.2.2.2.2.2.1
    by_cases ready : V33.NativeRoute.Available db (prior x.ctx)
    · exact ready
    · rw [V33.NativeRoute.readAt, ite_eq_left ready] at hit
      contradiction
  exact ⟨⟨loc.active, available, bound.nonzero, atPos.positive, atPos.earlier,
    atPos.recent, atPos.journal, paired, (V33.NativeRoute.Release.accepts_iff width
      env.bad _ _).mpr ⟨_, parsed⟩, parsed,
    V33.NativeRoute.Release.payload_of_checked width env.bad parsed,
    Or.inr ⟨bound.high, bound.low, bound.value⟩⟩, atPos.canonical.symm,
    ordinal_iff.mp ordinal, OuterSource.no_clash bound⟩

/-- The exact additional fact for Published in the outside policy.
A chain-wide interpretation is sufficient but is not needed here. -/
theorem published_iff (width : 32 ≤ bits)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let x := atHistory b m ev
    let h := a.current.block.height
    V33.NativeRoute.Release.Published bits env db x.ctx x.batch h a.wire row.report.tr ↔
      env.paired h a.current.block.nevm a.wire (typed (receiptId x.batch)) := by
  intro x h
  obtain ⟨pub, canon, _⟩ := published width ok
  constructor
  · intro other
    rw [← canon]
    exact other.associated
  · intro pair
    rw [← canon] at pair
    exact ⟨pub.enabled, pub.available, pub.nonzero, pub.positive, pub.parent, pub.recent,
      pub.recorded, pair, pub.accepted, pub.parsed, pub.returned, pub.binding⟩

theorem policy_publication (facts : SourceHistory.Interprets book env) (width : 32 ≤ bits)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let x := atHistory b m ev
    V33.NativeRoute.Release.Published bits env db x.ctx x.batch a.current.block.height
      a.wire row.report.tr := by
  have hist := (SourceLiveIndex.readback (check_iff.mp ok).2.1).1
  obtain ⟨past, pick, _⟩ := SourceHistory.gate_parts (SourceHistory.check_iff.mp hist).1
  exact (published_iff width ok).mpr (SourceHistory.published facts past pick).2.2.1

/-- At the tip the transaction actually uses the count. The marker
below follows from the separate index scan and journal check. -/
theorem stored_receipt {store : Buf → Option Buf} {freezer : Nat → Option Buf}
    (iter : SourceReads.Storage obs store) (points : SourceReads.PointStorage obs store freezer)
    (width : 32 ≤ bits)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let h := a.current.block.height
    let tag := typed (receiptId (atHistory b m ev).batch)
    0 < db.live tag ∧ store (liveKey tag) = some (be 8 (db.live tag)) ∧
    store (marker tag h).1 = some [1] ∧
    (if h < c.frozen then freezer h else store (SourceLiveIndex.canonicalKey h)) =
      some (be 32 a.current.block.nevm.toNat) ∧
    store (SourceLiveIndex.journalKey h) = some (SourceLiveIndex.rlpList (db.journal h)) ∧
    SourceReads.PrefixRead h a.current.block.nevm xs
      (SourceReads.stateCalls c.metadata.2 ++ [.get (liveKey tag) (be 8 (db.live tag)) .ok]) := by
  intro h tag
  obtain ⟨raw, live, _⟩ := check_iff.mp ok
  obtain ⟨pub, canon, _⟩ := published width ok
  obtain ⟨good, eq⟩ := SourceLiveIndex.decode_iff.mp (SourceLiveIndex.check_iff.mp live).1
  have hi : h = c.head := (at_parent ok).2.1.trans (congrArg Index.head eq).symm
  have bounds := SourceLiveIndex.boundaries good
  have fit : h < 2^64 := by rw [hi]; exact bounds.2.1
  have low : c.floor ≤ h := by rw [hi]; exact bounds.2.2.2.1
  have journal : c.journal h = db.journal h := congrArg (fun d : Index => d.journal h) eq
  have block : c.block h = a.current.block.nevm :=
    (congrArg (fun d : Index => d.canonical h) eq).trans canon
  have present : tag ∈ c.journal h := by rw [journal]; exact pub.recorded
  obtain ⟨frame, rows⟩ := SourceReads.physical_frame points raw low hi.le
  rw [block] at frame
  have original := ok
  rw [check_eq] at original
  have order := (SourceReads.parent_order original).2
  rw [(at_parent ok).1] at order
  have count := SourceReads.selected_bytes iter original
  have typedKey := SourceLiveIndex.legal_typed (receiptId (atHistory b m ev).batch)
  refine ⟨count.1, count.2.1, (SourceReads.physical_marker iter raw typedKey fit).mpr
    ⟨rfl, pub.positive, low, hi.le, present⟩, frame, ?_, order⟩
  rcases rows with found | empty
  · rw [journal] at found
    exact found
  · exact (Nat.ne_of_gt pub.positive empty.1).elim

/-! ## The proof instance on the selected chain -/

open V33.NativeRoute.Finalized (runtime word payloadFrom body tuple preflight)

private theorem true_reply {bs : Buf} (ok : parseBool bs = some true) :
    bs = boolWord true := by
  unfold parseBool at ok
  split at ok
  · rename_i yes
    exact eq_of_beq yes
  · split at ok <;> contradiction

/-- A provider and receipt decision without the source-history gate.
Preflight checks the chain, target, digest and verification key. The
runtime byte comparison is deliberately retained as an additional test.
No previous verifier result, modeled index or report is an input. -/
def route (provider : Provider) (c : Capture) (tx : Context) (batch : Batch)
    (call : HistoryRead.Runtime) (calls : Calls) : Option Bool :=
  (transaction c tx call calls).map fun hit =>
    decide (hit = true ∧ 0 < tx.number ∧
      preflight provider call.addresses (selected tx) = true ∧
      provider.code (selected tx) call.addresses.adapter = some (runtime key) ∧
      call.adapterReply = boolWord true ∧ call.core = queryBytes batch)

/-- Extensional replacement for the original route test wherever the
callback decision is present. This holds for every runtime, context,
provider and input, even before registration, and includes false.
If the evidence is missing the option stays empty. -/
theorem route_eq (provider : Provider) (x : Input K) (call : HistoryRead.Runtime)
    (raw : SourceReads.collect obs = some c) (parsed : SourceLiveIndex.decode c = some db)
    (calls : Calls) :
    route provider c x.ctx x.batch call calls =
      (transaction c x.ctx call calls).map fun _ =>
        HistoryRead.routeOK provider (SourceLiveIndex.atIndex x db) call := by
  unfold route
  cases seen : transaction c x.ctx call calls with
  | none => rfl
  | some hit =>
    unfold transaction at seen
    dsimp only at seen
    obtain ⟨inner, decoded, test⟩ := Option.bind_eq_some_iff.mp seen
    split at test
    · rename_i same
      rw [same] at decoded test
      have reply := (adapter_sound raw parsed test).2.1
      simp only [Option.map_some, Option.some.injEq]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, OuterDelivery.site_iff]
      constructor
      · rintro ⟨yes, pos, configured, code, bytes, core⟩
        obtain ⟨chain, target, _, vk⟩ :=
          (V33.NativeRoute.Finalized.preflight_iff _ _ _).mp configured
        rw [← V33.NativeRoute.Finalized.key_bytes] at vk
        rw [yes, ← bytes] at reply
        refine ⟨⟨pos, chain, target, code, vk, decoded, reply, ?_⟩, core⟩
        rw [bytes]
        exact (V33.NativeRoute.Finalized.bool_roundtrip true).2
      · rintro ⟨site, core⟩
        have bytes := true_reply site.parsed
        have eq : boolWord hit = call.adapterReply := Option.some.inj (reply.symm.trans site.reply)
        have yes : hit = true := Option.some.inj
          ((V33.NativeRoute.Finalized.bool_roundtrip hit).2.symm.trans
            ((congrArg parseBool eq).trans site.parsed))
        exact ⟨yes, site.positive, V33.NativeRoute.Finalized.installed provider call.addresses
          (selected x.ctx) site.chain site.target site.code site.vk, site.code, bytes, core⟩
    · contradiction

/-- The live-count shortcut in cpuSide is sound at the tip only
with the other checks. In particular a matching ABI false reply can
pass providerOK. It cannot pass route. Neither a provider test nor
a successful callback nor an acceptance is assumed in this identity. -/
theorem tip_decision (provider : Provider) (x : Input K) (call : HistoryRead.Runtime)
    (raw : SourceReads.collect obs = some c) (parsed : SourceLiveIndex.decode c = some db)
    (batchOK : HistoryRead.batchOK g call x.batch = true)
    (tip : (prior x.ctx).height = db.head) (calls : Calls) :
    route provider c x.ctx x.batch call calls =
      (transaction c x.ctx call calls).map fun hit =>
        decide (hit = true ∧ 0 < x.ctx.number ∧ call.core = queryBytes x.batch) &&
          OuterSource.providerOK provider (SourceLiveIndex.atIndex x db) call := by
  unfold route
  cases seen : transaction c x.ctx call calls with
  | none => simp only [Option.map_none]
  | some hit =>
    have acceptance := (transaction_sound raw parsed batchOK seen).2.2
    have live (yes : hit = true) (bytes : call.core = queryBytes x.batch) :
        0 < db.live (typed (keccak call.core)) := by
      have result : V33.NativeRoute.readAt db (prior x.ctx) (typed (keccak call.core)) = some true := by
        rw [bytes]
        exact ((V33.NativeRoute.verify_iff ..).mp (acceptance.mpr yes)).2.2
      unfold V33.NativeRoute.readAt at result
      rw [ite_eq_left tip] at result
      split at result
      · contradiction
      · exact of_decide_eq_true (Option.some.inj result)
    simp only [Option.map_some, Option.some.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    unfold OuterSource.providerOK
    dsimp only [SourceLiveIndex.atIndex]
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨yes, pos, ready, code, reply, core⟩
      obtain ⟨chain, target, _, vk⟩ := (V33.NativeRoute.Finalized.preflight_iff _ _ _).mp ready
      rw [← V33.NativeRoute.Finalized.key_bytes] at vk
      refine ⟨⟨yes, pos, core⟩, chain, target, code, vk, ?_⟩
      change call.adapterReply = boolWord (decide (0 < db.live (typed (keccak call.core))))
      rw [decide_eq_true (live yes core)]
      exact reply
    · rintro ⟨⟨yes, pos, core⟩, chain, target, code, vk, reply⟩
      change call.adapterReply = boolWord (decide (0 < db.live (typed (keccak call.core)))) at reply
      rw [decide_eq_true (live yes core)] at reply
      exact ⟨yes, pos, V33.NativeRoute.Finalized.installed provider call.addresses
        (selected x.ctx) chain target code vk, code, reply, core⟩

/-- Replacement on the registered path, universally in a replacement
provider. The left side reads the CPU index and the right side reads
the decoded index. No equality of those index functions is needed. -/
theorem provider_eq (ok : check bits env book a obs xs log qs b m ev = some (c, db, row))
    (provider : Provider) :
    let x := atHistory b m ev
    let t := row.observed.call
    OuterSource.providerOK provider x t =
      HistoryRead.routeOK provider (SourceLiveIndex.atIndex x db) t := by
  intro x t
  obtain ⟨raw, live, _⟩ := check_iff.mp ok
  have parsed := (SourceLiveIndex.check_iff.mp live).1
  obtain ⟨_, core, batchOK, _, _, number, _⟩ := binding live
  have top : (prior x.ctx).height = db.head :=
    (congrArg View.height (at_parent ok).1).trans (at_parent ok).2.1
  have seen : transaction c x.ctx t xs = some true := (completed ok).2
  have pos : 0 < x.ctx.number := by
    change 0 < (atHistory b m ev).ctx.number
    rw [number]
    exact Nat.succ_pos _
  have bytes : t.core = queryBytes x.batch := core
  have readyGuard : true = true ∧ 0 < x.ctx.number ∧ t.core = queryBytes x.batch :=
    ⟨rfl, pos, bytes⟩
  have eq := (tip_decision provider x t raw parsed batchOK top xs).symm.trans
    (route_eq provider x t raw parsed xs)
  rw [seen] at eq
  rw [Option.map_some, Option.map_some, Option.some.injEq, decide_eq_true readyGuard, Bool.true_and] at eq
  have count : x.db.live (typed (keccak t.core)) = db.live (typed (keccak t.core)) := by
    rw [bytes]
    exact (SourceLiveIndex.readback live).2.2.2.2.1
  refine Eq.trans ?_ eq
  unfold OuterSource.providerOK
  dsimp only [SourceLiveIndex.atIndex]
  rw [count]
  rfl

/-- All four provider observations are at the selected transaction
block. The reply is now rederived on the decoded parent index. The
selected block hash itself is supplied by the recorded context. -/
theorem transport (width : 32 ≤ bits)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let x := atHistory b m ev
    let t := row.observed.call
    let n := wide t.pending.number
    let s := outputStatement x.batch
    Configured ev.provider t.addresses (selected x.ctx) ∧
    ev.provider.view (selected x.ctx) t.addresses.diamond [0x34,0x08,0xe4,0x70] =
      some (word 5757) ∧
    ev.provider.code (selected x.ctx) t.addresses.adapter = some (runtime key) ∧
    t.calldata.length = 900 ∧
    payloadFrom t.addresses.diamond n n t.calldata =
      some (1 :: body (tuple t.old (intoStored t.pending))) ∧
    server t.old t.pending configHash = s ∧
    eraCall t.addresses.diamond n n t.calldata = some t.adapterInput ∧
    t.adapterInput.length = 164 ∧ V33.NativeRoute.Finalized.decode t.adapterInput = some ([uint s], []) ∧
    t.adapterReply = boolWord true ∧
    contract keccak db (prior x.ctx) x.ctx.active key t.adapterInput = some t.adapterReply ∧
    HistoryRead.routeOK ev.provider (SourceLiveIndex.atIndex x db) t = true := by
  intro x t n s
  have live := (check_iff.mp ok).2.1
  obtain ⟨auth, cert⟩ := SourceHistory.consistency (SourceLiveIndex.readback live).1
  have front := (SourceReadback.front (env := recordedPolicy env book) width auth cert).2.1
  have site : OuterDelivery.Site ev.provider x t := front.site
  obtain ⟨bound, core, batchOK, _⟩ := binding live
  obtain ⟨_, _, _, _, _, _, _, encoded, _, _, same⟩ := HistoryRead.batch batchOK
  have transportEq : t.adapterInput = direct s := bound.call
  have reply : t.adapterReply = boolWord true := true_reply site.parsed
  have resultEq : contract keccak db (prior x.ctx) x.ctx.active key t.adapterInput =
      some t.adapterReply := by
    rw [reply]
    exact (at_parent ok).2.2.2.1
  have data : t.calldata = proveCall t.addresses.diamond t.old (intoStored t.pending) := encoded
  have statement : x.batch = guestBatch t.old t.pending := same
  refine ⟨(OuterDelivery.transaction front.batch front.site).1, site.chain, site.code,
    ?_, ?_, ?_, site.invoke, ?_, ?_, reply, resultEq, ?_⟩
  · rw [data, V33.NativeRoute.Finalized.total]
  · rw [data]
    exact V33.NativeRoute.Finalized.envelope t.addresses.diamond t.old (intoStored t.pending)
  · exact (V33.NativeRoute.Finalized.server_statement t.old t.pending).trans
      (congrArg outputStatement statement.symm)
  · rw [transportEq]
    exact (V33.NativeRoute.Finalized.direct_shape s).2.1
  · rw [transportEq]
    exact (V33.NativeRoute.Finalized.direct_shape s).2.2
  · exact OuterDelivery.site_iff.mpr ⟨⟨site.positive, site.chain, site.target, site.code,
      site.vk, site.invoke, resultEq, site.parsed⟩, core⟩

theorem route_registered (width : 32 ≤ bits)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let x := atHistory b m ev
    route ev.provider c x.ctx x.batch row.observed.call xs = some true := by
  intro x
  obtain ⟨raw, live, _⟩ := check_iff.mp ok
  have parsed := (SourceLiveIndex.check_iff.mp live).1
  have accepted : HistoryRead.routeOK ev.provider (SourceLiveIndex.atIndex x db)
      row.observed.call = true := (transport width ok).2.2.2.2.2.2.2.2.2.2.2
  have yes : transaction c x.ctx row.observed.call xs = some true := (completed ok).2
  rw [route_eq ev.provider x row.observed.call raw parsed xs, yes, Option.map_some, accepted]

/-- The observed proof identifier, LE64 frame, adjacent batch,
registration ordinal and input tape all refer to the same invocation. -/
theorem instance_id (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let t := row.observed.call
    row.observed.frames.reverse.head?.bind SourceReadback.frameId = some t.proofId ∧
    t.workId = t.proofId ∧ t.proofId = b.app.id ∧
    t.proofId = row.command.cmd.id ∧ t.proofId = t.pending.number ∧
    t.old.number.toNat + 1 = t.proofId.toNat ∧
    t.tapeLE = NC4.Sparse.bytesOf b.app.nd ∧
    (∃ j, SubmissionBinding.index qs b.app.scope = some j ∧ qs[j]? = some row.command.cmd ∧
      ∀ i q, qs[i]? = some q → q.scope = b.app.scope → i = j) := by
  intro t
  have hist := (SourceLiveIndex.readback (check_iff.mp ok).2.1).1
  have cert := (SourceHistory.check_iff.mp hist).2
  have p := SourceReadback.certify_iff.mp cert
  obtain ⟨_, _, frame, req⟩ := SourceReadback.request p
  obtain ⟨_, label, tape, _⟩ := SourceReadback.credentials p
  obtain ⟨work, proof, num, adj, _⟩ := HistoryRead.batch p.source.batch
  have eq : t.proofId = b.app.id := proof.trans req
  exact ⟨frame.trans (congrArg some eq.symm), work.trans proof.symm, eq, label,
    proof.trans num, adj.trans (congrArg BitVec.toNat proof.symm), tape,
    (SourceReadback.original cert).1⟩

def submission (book : Book) (a : Record) (db : Index) (tx : Context)
    (t : HistoryRead.Runtime) : Submission :=
  ⟨SourceHistory.after book a, a.current.block :: SourceHistory.archive a.past,
    db, tx, t.addresses.diamond, t.old, t.pending⟩

theorem same_job (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let x := atHistory b m ev
    let o := submission book a db x.ctx row.observed.call
    x.batch = o.batch ∧ (selection b).batch = o.batch ∧
    o.observe.job.receipt = row.observed.files.carrier ∧
    o.observe.job.statement = row.command.cmd.sample.registers ∧
    V33.NativeRoute.observed o.observe.job row.report.tr.answer := by
  intro x o
  have live := (check_iff.mp ok).2.1
  obtain ⟨bound, _, batchOK, _⟩ := binding live
  have cert := (SourceHistory.check_iff.mp (SourceLiveIndex.readback live).1).2
  have regsEq := (SourceReadback.credentials (SourceReadback.certify_iff.mp cert)).2.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, same⟩ := HistoryRead.batch batchOK
  have job : x.batch = o.batch := same
  have picked : (selection b).batch = o.batch :=
    (OuterSource.batch_at (selection b) (OuterSource.program b m) ev.journal).symm.trans job
  refine ⟨job, picked, ?_, ?_, ?_⟩
  · change typed (receiptId o.batch) = _
    rw [← job]
    exact bound.tag.symm
  · change List.ofFn (outputStatement o.batch) = _
    rw [regsEq, V33.Guest.outputBytes_eq, picked]
  · have low : row.report.tr.answer.statement = regs (outputStatement o.observe.job.batch) :=
      bound.low.trans (congrArg (fun y => regs (outputStatement y)) job)
    exact (V33.NativeRoute.observed_iff (j := o.observe.job) bound.high low).mpr o.job_matches

/-- Replay of the exact registered guest, with the header on the same
byte tape. This uses the independent owner replay, never an implication
from a hash match to a guest execution. -/
theorem registered_job (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let t := row.observed.call
    let o := submission book a db (atHistory b m ev).ctx t
    row.command.cmd.sample.tape = t.tapeLE ∧
    V33.Guest.JobTape.check b.guest.image b.guest.text b.guest.budget
      t.tapeLE o.observe.job = true ∧
    V33.Guest.Boot.InputExecution b.guest.image b.guest.text b.guest.budget
      t.tapeLE o.batch := by
  intro t o
  have hist := (SourceLiveIndex.readback (check_iff.mp ok).2.1).1
  have cert := (SourceHistory.check_iff.mp hist).2
  have p := SourceReadback.certify_iff.mp cert
  have run := (ReleaseIndependent.owner_execution (SourceReadback.original cert).2.1).2.1
  obtain ⟨_, _, _, _, tape, _⟩ := HistoryRead.batch p.source.batch
  obtain ⟨_, _, raw, _⟩ := (GuestCoverage.binds_iff ..).mp p.guest
  change row.command.cmd.sample.tape = b.guest.raw at raw
  have same : row.command.cmd.sample.tape = t.tapeLE := raw.trans tape.symm
  have sample := (GuestPublication.sample row.command.ok).1
  have parsed := (HistoryProjection.inspect_sound (GuestSample.exact_data sample).1).2.1
  have header : V33.Guest.JobTape.hasHeader t.tapeLE = true := by
    rw [← same]
    unfold V33.Guest.JobTape.splitInput at parsed
    split at parsed
    · assumption
    · contradiction
  have executed : V33.Guest.Boot.InputExecution b.guest.image b.guest.text b.guest.budget
      t.tapeLE o.batch := by
    have input : t.tapeLE = b.guest.raw := tape
    have chosen : (selection b).batch = o.batch := (same_job ok).2.1
    rw [input, ← chosen]
    exact run
  exact ⟨same, V33.Guest.JobTape.check_iff.mpr ⟨header, executed, o.job_matches⟩, executed⟩

/-- Reconstruct the selected site again with the actual decoded index.
The ABI determines all old-record fields. For the pending record the
conclusions are the exact stored tuple and output bytes. Missing and
explicitly zero upgrades have the same encoding. The arbitrary old
record in the initial Bound is not identified by batch equality alone. -/
theorem decoded_site (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let x := atHistory b m ev
    let t := row.observed.call
    let s : GuestPublication.Site := ⟨db, x.ctx, t.addresses, t.calldata⟩
    let o := submission book a db x.ctx t
    GuestPublication.readOld t.addresses.diamond row.command.cmd.id t.calldata = some t.old ∧
    (∃ u, GuestPublication.selectSite row.command.cmd row.command.run s = some u ∧
      u.app = b.app ∧ u.site.db = db ∧ u.site.ctx = x.ctx ∧
      u.site.budget = b.site.budget ∧ u.site.old = t.old ∧
      intoStored u.site.pending = intoStored t.pending ∧
      V33.NativeRoute.Finalized.packedOutput u.site.pending =
        V33.NativeRoute.Finalized.packedOutput t.pending ∧
      (selection u).batch = o.batch ∧
      execution u.site.db u.site.ctx t.addresses.diamond u.site.old u.site.pending =
        some true) ∧
    a.cycles.toNat = row.command.run.cycles ∧
    0 < a.cycles.toNat ∧ a.cycles.toNat ≤ b.site.budget ∧
    V33.Guest.JobTape.check b.app.loaded.bin b.app.loaded.text a.cycles.toNat
      t.tapeLE o.observe.job = true := by
  intro x t s o
  have hist := (SourceLiveIndex.readback (check_iff.mp ok).2.1).1
  have p := SourceReadback.certify_iff.mp (SourceHistory.check_iff.mp hist).2
  obtain ⟨dispatchOK, proof, _⟩ := SourceReadback.credentials p
  obtain ⟨_, id, assigned, _⟩ := SubmissionBinding.assignment p.cmd dispatchOK p.source.batch proof
  obtain ⟨app, limit, result⟩ := (ReleaseIndependent.assigned_iff ..).mp assigned
  obtain ⟨_, _, _, _, _, _, eligibleHere, data, _, _, same⟩ := HistoryRead.batch p.source.batch
  have value : row.command.run.result.b = guestBatch t.old t.pending := result.trans same
  have num : row.command.cmd.id = t.pending.number := id
  have encoded : t.calldata = proveCall t.addresses.diamond t.old (intoStored t.pending) := data
  have old : GuestPublication.readOld t.addresses.diamond row.command.cmd.id t.calldata =
      some t.old := by
    rw [num, encoded]
    exact GuestPublication.read_old t.addresses.diamond t.old (intoStored t.pending)
  obtain ⟨_, pre, packed, _⟩ := GuestPublication.sample row.command.ok
  have hit := (GuestPublication.site_iff (s := s) row.command.ok).mpr
    ⟨t.old, t.pending, num, eligibleHere, encoded, by rw [← value, pre], by rw [← value, packed]⟩
  obtain ⟨u, selectedAt⟩ := Option.isSome_iff_exists.mp hit
  have link := GuestPublication.binding row.command.ok selectedAt
  have oldEq : u.site.old = t.old := Option.some.inj (link.old.symm.trans old)
  have normalized := link.next
  rw [num, value] at normalized
  have fields := GuestPublication.pending_stored t.old t.pending
  have appEq : u.app = b.app := link.app.trans app.symm
  have batchEq : (selection u).batch = o.batch := link.fields.trans value
  have executionEq : execution u.site.db u.site.ctx t.addresses.diamond u.site.old
      u.site.pending = some true := by
    apply (V33.NativeRoute.Finalized.execution_iff ..).mpr
    refine ⟨link.eligible, ?_⟩
    have claim : guestBatch u.site.old u.site.pending = x.batch :=
      batchEq.trans (same_job ok).1.symm
    rw [link.database, link.context, claim]
    exact (at_parent ok).2.2.2.2.1
  have labels := (GuestPublication.published p.pub).1
  unfold GuestPublication.matchesLabels at labels
  have count : a.cycles.toNat = row.command.run.cycles := (of_decide_eq_true labels).2.2
  obtain ⟨positive, bounded, _⟩ := GuestPublication.executed row.command.ok
  obtain ⟨tape, job, _⟩ := registered_job ok
  have header := (V33.Guest.JobTape.check_iff.mp job).1
  have run := (GuestPublication.selected row.command.ok selectedAt).2.2.2.2
  rw [appEq, batchEq, tape, ← count] at run
  refine ⟨old, ⟨u, selectedAt, appEq, link.database, link.context, link.cap.trans limit,
    oldEq, ?_, ?_, batchEq, executionEq⟩, count, ?_, ?_,
    V33.Guest.JobTape.check_iff.mpr ⟨header, run, o.job_matches⟩⟩
  · rw [normalized, fields.1]
  · rw [normalized, fields.2]
  · rw [count]
    exact positive
  · rw [count, ← limit]
    exact bounded

/-- The preselected site and the calldata site induce the same
verifier decision. Full call equality needs precisely the remaining
old tuple equality. No equality of indices is inferred from a read. -/
theorem settlement (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let x := atHistory b m ev
    let t := row.observed.call
    let d := t.addresses.diamond
    x.ctx = b.site.ctx ∧ x.db = b.site.db ∧
    t.pending.number = b.site.pending.number ∧ t.old.state = b.site.old.state ∧
    intoStored t.pending = intoStored b.site.pending ∧
    V33.NativeRoute.Finalized.packedOutput t.pending =
      V33.NativeRoute.Finalized.packedOutput b.site.pending ∧
    (t.calldata = proveCall d b.site.old (intoStored b.site.pending) ↔ t.old = b.site.old) ∧
    execution b.site.db b.site.ctx d b.site.old b.site.pending =
      execution db x.ctx d t.old t.pending := by
  intro x t d
  have live := (check_iff.mp ok).2.1
  have retained := FixedInputs.finish_eq (selection b) (OuterSource.program b m)
    (Chronology.seen ev.journal)
  have ctx : x.ctx = b.site.ctx := congrArg (fun z : Input K => z.ctx) retained
  have index : x.db = b.site.db := congrArg (fun z : Input K => z.db) retained
  have batch : x.batch = guestBatch b.site.old b.site.pending :=
    congrArg (fun z : Input K => z.batch) retained
  obtain ⟨bound, _, batchOK, _, active, _⟩ := binding live
  obtain ⟨_, _, _, _, _, _, go, encoded, _⟩ := HistoryRead.batch batchOK
  have labels := instance_id ok
  have number : t.pending.number = b.site.pending.number :=
    (labels.2.2.2.2.1.symm.trans labels.2.2.1).trans b.number
  have same : guestBatch t.old t.pending = guestBatch b.site.old b.site.pending :=
    (same_job ok).2.1.symm
  have fromCall := GuestPublication.pending_stored t.old t.pending
  rw [number, same] at fromCall
  have fromSite := GuestPublication.pending_stored b.site.old b.site.pending
  have next := fromCall.1.symm.trans fromSite.1
  have data : t.calldata = proveCall d t.old (intoStored t.pending) := encoded
  refine ⟨ctx, index, number, congrArg (fun y : Batch => y.prior) same,
    next, fromCall.2.symm.trans fromSite.2, ?_, ?_⟩
  · constructor
    · intro equal
      have old : GuestPublication.readOld d b.site.pending.number t.calldata = some t.old := by
        rw [← number, data]
        exact GuestPublication.read_old d t.old (intoStored t.pending)
      rw [equal] at old
      exact Option.some.inj (old.symm.trans
        (GuestPublication.read_old d b.site.old (intoStored b.site.pending)))
    · intro old
      rw [data, old, next]
  · have ready : eligible d b.site.old b.site.pending :=
      ⟨go.1, b.consecutive.trans (congrArg BitVec.toNat b.number)⟩
    have yes : verify keccak x.db (prior x.ctx) x.ctx.active key
        [uint (outputStatement x.batch)] [] :=
      (V33.NativeRoute.verify_iff ..).mpr
        ⟨bound.nonzero, active, (SourceLiveIndex.readback live).2.2.2.2.2.2.2⟩
    rw [index, ctx, batch] at yes
    exact ((V33.NativeRoute.Finalized.execution_iff b.site.db b.site.ctx d
      b.site.old b.site.pending).mpr ⟨ready, yes⟩).trans
      (at_parent ok).2.2.1.symm

/-- For arbitrary target binaries the uncovered semantic condition
is exactly validity of that target on this batch. -/
theorem fails_iff (ok : check bits env book a obs xs log qs b m ev = some (c, db, row))
    (image text : ByteArray) (budget : Nat) :
    let o := submission book a db (atHistory b m ev).ctx row.observed.call
    Submission.fails bits (recordedPolicy env book) image text budget o ↔
      ¬ V33.Guest.Exit.ValidExecution image text budget (selection b).batch := by
  intro o
  have live := (check_iff.mp ok).2.1
  have trace := SourceLiveIndex.folded (SourceLiveIndex.check_iff.mp live).2.1
  have persisted := (SourceLiveIndex.readback live).2.1
  have same : (selection b).batch = o.batch := (same_job ok).2.1
  rw [same]
  exact ⟨fun failed => failed.2.2.2,
    fun bad => ⟨trace, persisted, (at_parent ok).2.2.1, bad⟩⟩

theorem registered_acceptance (valid : Digest → Prop) (width : 32 ≤ bits)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let x := atHistory b m ev
    let o := submission book a db x.ctx row.observed.call
    let y := OuterDelivery.atWire (SourceLiveIndex.atIndex x db) a.wire
    let g := b.guest
    OuterDelivery.Selected valid bits env.bad y row.report.tr ∧
    execution o.db o.ctx o.diamond o.previous o.pending = some true ∧
    V33.NativeRoute.observed o.observe.job row.report.tr.answer ∧
    V33.Guest.JobTape.check g.image g.text g.budget row.observed.call.tapeLE o.observe.job = true ∧
    V33.Guest.Exit.ValidExecution g.image g.text g.budget o.batch ∧
    (∀ policy : Policy, ¬ Submission.fails bits policy g.image g.text g.budget o) ∧
    (∀ policy : Policy,
      ¬ V33.NativeRoute.Release.Events.Failure bits policy g.image g.text g.budget o.observe) := by
  intro x o y g
  obtain ⟨_, tested, run⟩ := registered_job ok
  have real := V33.Guest.Boot.erase_input run
  have parent : OuterDelivery.parent y := (at_parent ok).2.2.2.2.1
  have pub := (published width ok).1
  exact ⟨OuterDelivery.select valid width parent pub.parsed, (at_parent ok).2.2.1,
    (same_job ok).2.2.2.2, tested, real, fun _ bad => bad.2.2.2 real,
    fun _ bad => bad.2.2.2 real⟩

/-- Exact missing premise for transferring the result to a provider
query on a separately supplied context at the matching parent. The
provider's configuration on the transaction block is not reused. -/
theorem parent_preflight (ok : check bits env book a obs xs log qs b m ev = some (c, db, row))
    (provider : Provider) (ctx : Context)
    (view : selected ctx = ⟨a.current.block.height, a.current.block.nevm⟩) :
    let t := row.observed.call
    checkAt provider t.addresses db ctx (server t.old t.pending configHash) = some true ↔
      Configured provider t.addresses (selected ctx) ∧ ctx.active = true := by
  intro t
  have live := (check_iff.mp ok).2.1
  obtain ⟨bound, _, batchOK, _⟩ := binding live
  obtain ⟨_, _, _, _, _, _, _, _, _, _, same⟩ := HistoryRead.batch batchOK
  have batchEq : (atHistory b m ev).batch = guestBatch t.old t.pending := same
  have ready : V33.NativeRoute.readAt db (selected ctx) (typed (receiptId (atHistory b m ev).batch)) =
      some true := by
    rw [view, ← (at_parent ok).1]
    exact (SourceLiveIndex.readback live).2.2.2.2.2.2.1
  rw [V33.NativeRoute.Finalized.server_statement, ← batchEq,
    (V33.NativeRoute.Finalized.outcomes provider t.addresses db ctx (atHistory b m ev).batch).1]
  exact ⟨fun h => ⟨h.1, h.2.2.1⟩, fun h => ⟨h.1, bound.nonzero, h.2, ready⟩⟩

/-! ## Independent wire and original decisions -/

theorem coverage_iff (width : 32 ≤ bits)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) (r : Readback) :
    SubmissionBinding.readOK (SourceHistory.source book a) row.observed.files r = true ↔
      (verdict bits env.bad qs b m ev r (answer r.sent)).covered = true := by
  have live := (check_iff.mp ok).2.1
  have hist := (SourceLiveIndex.readback live).1
  have bytes := (binding live).1
  rw [(SourceHistory.outcomes width hist r (answer r.sent)).2.1]
  constructor
  · intro yes
    obtain ⟨_, _, resolved, eq, _⟩ := SubmissionBinding.read_bound
      (src := SourceHistory.source book a) width env.bad bytes.reader yes
    refine ⟨eq, ?_⟩
    rw [eq]
    exact resolved
  · rintro ⟨eq, resolved⟩
    rw [eq] at resolved
    exact (SourceReadback.read_iff (src := SourceHistory.source book a) width env.bad
      bytes.reader).mpr resolved

/-- Re-run selection at the decoded index on the independently sent
wire. Register equality alone never identifies the carrier attachment. -/
theorem independent (valid : Digest → Prop) (width : 32 ≤ bits)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row))
    (seen : SubmissionBinding.readOK (SourceHistory.source book a) row.observed.files r = true) :
    let x := atHistory b m ev
    let tag := typed (receiptId x.batch)
    let z := answer r.sent
    (verdict bits env.bad qs b m ev r z).covered = true ∧
    (verdict bits env.bad qs b m ev r z).review ≠ true ∧
    r.returned = true ∧ r.registers = row.command.cmd.sample.registers ++ List.ofFn key ∧
    row.observed.call.core = r.registers.drop 32 ++ r.registers.take 32 ∧
    (∃ w tr, r.sent = some w ∧
      OuterDelivery.Selected valid bits env.bad
        (OuterDelivery.atWire (SourceLiveIndex.atIndex x db) w) tr ∧
      some (OuterDelivery.pair tr) = z ∧
      (NC4.Sparse.ManyPilot.decode (w.drop 4) = some row.report.tr.retained ↔
        packet book a = some (w, tag)) ∧
      (packet book a = some (w, tag) → w = a.wire ∧ tr = row.report.tr)) := by
  intro x tag z
  have live := (check_iff.mp ok).2.1
  have hist := (SourceLiveIndex.readback live).1
  have cov := (coverage_iff width ok r).mp seen
  obtain ⟨flag, registers, tested⟩ :=
    (SourceHistory.outcomes width hist r (answer r.sent)).2.2.2.2.mp cov
  obtain ⟨_, clear, _, layout, _, core, w, tr, sent, _, sel, pair, retained, eq⟩ :=
    SourceHistory.selected valid (SourceHistory.recorded_interprets env book) width
      (SourceLiveIndex.readback (recorded_live live)).1 (r := r) flag registers tested
  have carrier : row.observed.files.carrier = tag := (binding live).1.tag
  rw [carrier] at retained eq
  have parent : OuterDelivery.parent (OuterDelivery.atWire (SourceLiveIndex.atIndex x db) w) :=
    (at_parent ok).2.2.2.2.1
  refine ⟨cov, clear, flag, layout, core, w, tr, sent, OuterDelivery.select valid width
    parent sel.source, pair, retained, ?_⟩
  intro atRaw
  exact ⟨(eq atRaw).1, (eq atRaw).2.1⟩

theorem refused (width : 32 ≤ bits)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row))
    (neg : r.returned = false ∨ SubmissionBinding.resolve r = none) :
    (∀ z, (verdict bits env.bad qs b m ev r z).covered ≠ true) ∧
    SubmissionBinding.readOK (SourceHistory.source book a) row.observed.files r ≠ true := by
  have original := ok
  rw [check_eq] at original
  have no := (SourceReads.failed width neg original).2.2.2.1
  exact ⟨no, fun yes => no _ ((coverage_iff width ok r).mp yes)⟩

/-- The report compared on the completed path is obtained from the
submitted prior and pending batch, without using the report's answer. -/
def expected (t : HistoryRead.Runtime) : Result :=
  some (regs key, regs (outputStatement (guestBatch t.old t.pending)))

theorem replay_eq (width : 32 ≤ bits)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let t := row.observed.call
    expected t = some row.report.pair ∧
    BudgetProjection.replayed (selection b) (OuterSource.program b m)
      ev.journal ev.provider ev.capture = expected t ∧
    ReleaseDebits.journalCost ev.journal =
      (row.observed.attempts.map ReleaseDebits.attemptCost).sum ∧
    ReleaseDebits.journalCost ev.journal ≤ ReleaseDebits.cpuLimit := by
  intro t
  have live := (check_iff.mp ok).2.1
  have bound := (binding live).1
  have same : (atHistory b m ev).batch = guestBatch t.old t.pending := (same_job ok).1
  have eq : expected t = some row.report.pair := by
    unfold expected
    rw [← same]
    exact congrArg some (Prod.ext bound.high.symm bound.low.symm)
  obtain ⟨_, _, replayed, cost⟩ := SourceHistory.stopped width (SourceLiveIndex.readback live).1
  exact ⟨eq, replayed.trans eq.symm, cost⟩

/-- Missing evidence or a failed flag/reference comparison takes the
original branch with the *original* report z. No per-case premise. -/
def review (bits : Nat) (env : Policy) (book : Book) (input : Option SourceReads.InputReads)
    (log : SourceReadback.Log) (qs : List (Command U)) (b : Bound U)
    (m : Engine B K A) (ev : Evidence D) (r : Readback) (z : Result) : Bool :=
  match input.bind (fun i => check bits env book i.1 i.2.1 i.2.2 log qs b m ev) with
  | none => (verdict bits env.bad qs b m ev r z).review
  | some result =>
    if r.returned && SubmissionBinding.matchesRead r then
      z.isSome && decide (z.map ReleaseIndependent.native ≠
        (expected result.2.2.observed.call).map ReleaseIndependent.native)
    else (verdict bits env.bad qs b m ev r z).review

theorem review_exact (width : 32 ≤ bits) (input : Option SourceReads.InputReads) (z : Result) :
    review bits env book input log qs b m ev r z = true ↔
      (verdict bits env.bad qs b m ev r z).review = true := by
  unfold review
  cases found : input.bind (fun i => check bits env book i.1 i.2.1 i.2.2 log qs b m ev) with
  | none => rfl
  | some result =>
    obtain ⟨c, db, row⟩ := result
    obtain ⟨i, _, ok⟩ := Option.bind_eq_some_iff.mp found
    have hist := (SourceLiveIndex.readback (check_iff.mp ok).2.1).1
    change (if r.returned && SubmissionBinding.matchesRead r then
      z.isSome && decide (z.map ReleaseIndependent.native ≠
        (expected row.observed.call).map ReleaseIndependent.native)
      else (verdict bits env.bad qs b m ev r z).review) = true ↔ _
    split
    · rw [Bool.and_eq_true, Option.isSome_iff_ne_none, decide_eq_true_eq,
        (replay_eq width ok).1, (SourceHistory.outcomes width hist r z).1]
      exact and_congr_right fun _ => not_congr (ReleaseIndependent.native_exact _ _)
    · rfl

section Population

open Finset
variable {C T : Type} (labels : C → T) (jobs : T → Bound U)
  (build : C → FixedExecution.App U → Engine B K A) (evidence : C → Evidence D)
  (commands : List (Command U)) (logs : C → SourceReadback.Log)
  (books : C → Book) (inputs : C → Option SourceReads.InputReads)
  (records : C → Readback) (result : C → Result) (cs : Finset C)

theorem audit_eq (width : 32 ≤ bits) :
    (cs.filter fun i => review bits env (books i) (inputs i) (logs i) commands
      (jobs (labels i)) (build i (jobs (labels i)).app)
      (evidence i) (records i) (result i) = true) =
    AcceptedClasses.audit (FixedExecution.family labels jobs build) evidence cs
      (AcceptedClasses.collect commands) result := by
  rw [← ReleaseIndependent.audit_eq labels jobs build evidence
    (fun i => SubmissionBinding.index commands (jobs (labels i)).app.scope)
    bits env.bad records result commands cs]
  ext i
  rw [mem_filter, mem_filter]
  exact and_congr_right fun _ => review_exact width (inputs i) (result i)

end Population

#print axioms tagId
#print axioms tagId_iff
#print axioms ordinary_rejected
#print axioms packet
#print axioms atOrdinal
#print axioms ordinal_iff
#print axioms lookupCall
#print axioms lookup_query
#print axioms lookup_result
#print axioms dispatch
#print axioms adapter
#print axioms singleton_sound
#print axioms dispatch_sound
#print axioms adapter_sound
#print axioms adapter_direct
#print axioms transaction
#print axioms transaction_eq
#print axioms transaction_sound
#print axioms read
#print axioms binding
#print axioms read_eq
#print axioms check
#print axioms check_eq
#print axioms check_iff
#print axioms completed
#print axioms at_parent
#print axioms wrong_view
#print axioms recorded_live
#print axioms published
#print axioms published_iff
#print axioms policy_publication
#print axioms stored_receipt
#print axioms true_reply
#print axioms route
#print axioms route_eq
#print axioms tip_decision
#print axioms provider_eq
#print axioms transport
#print axioms route_registered
#print axioms instance_id
#print axioms submission
#print axioms same_job
#print axioms registered_job
#print axioms decoded_site
#print axioms settlement
#print axioms fails_iff
#print axioms registered_acceptance
#print axioms parent_preflight
#print axioms coverage_iff
#print axioms independent
#print axioms refused
#print axioms expected
#print axioms replay_eq
#print axioms review
#print axioms review_exact
#print axioms audit_eq

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.SourceDecision
