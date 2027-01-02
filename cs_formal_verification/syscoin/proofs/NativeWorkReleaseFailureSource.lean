import NativeRouteHistoryReplay
import NativeWorkReleaseBinding
import NativeWorkReleaseCoverageCount
import NativeWorkReleaseDebits
import NativeWorkReleaseCensus
import NativeWorkReleaseSymbolic
import NativeWorkSourceDecision
import NativeWorkSourceReads
import NativeWorkSourceLiveIndex
import NativeWorkFixedExecution
import NativeWorkFixedInputs
import NativeWorkOuterSource
import NativeWorkLocalPrices
import NativeWorkBudgetProjection
import NativeWorkReceiptCoverage
import NativeFinalizedLink
import NativePublication
import NativeRelease
import NativeFinalPlan
import NativeEpilogue
import NativeWorkReleaseStream
import NativeEntry
import NC4Wire
import NC4Sparse

/-!
FF09 v33, failure and replay at the release boundary, Lean 4.35.0.

Airbender 248be22672d23f8fe3ddb8d16d0486ca787368f7
  tools/cli/README.md 57–86, cs_formal_verification/syscoin/README.md 274–304
  tools/cli/src/main.rs Commands::Prove 147–176, write_artifact and
  read_artifact 404–432, run_cli 482–521, work_audit.rs prove and once
  23–81, native_export.rs Profile::check and run 43–101.
  prover_pipeline/src/lib.rs 1296–1335,1987–2118. The separate example
  prover_pipeline/examples/ff09_readback.rs 8–40 takes an actual LE32
  input. It cannot recover bytes from an absent input.
  full_statement_verifier/src/native_sidecar/mod.rs Stream::replay,
  read_word 51–80, encode, verify and incomplete_statement_returns_failure
  133–177. See also native_sidecar/sparse.rs pack and unpack 24–113.

Server 3b9849da1e349594221550aac04a89e7e4c951d9
  node/bin/src/batcher/mod.rs 445–545, direct_gkr.rs export_job 86–162,
  direct_queue.rs announce, assignment, complete 44–76,
  direct_poda.rs signed journal and relay 379–478,
  read_result, read_native_sidecar, publish_result and
  publish_native 543–664, result tests 1194–1255.
  node/bin/src/prover_api/fri_proving_pipeline_step.rs 87–100,
  direct_receipts.rs retry_gateway_read 53–73, wait, wait_for_receipt,
  check_at and check_identity 109–253. lib/l1_sender/src/commands/prove.rs
  direct_gkr_prove_call and ProofCommand::direct 18–98.

Core 6d0deb02a6d31c14c78779d4f00be7480ecb1747
  src/native/src/lib.rs verify and sysnat_verify 6–49, src/native/proof.h
  CheckNativeReceipt 14–21, src/services/rpc/wallet/nevmwalletrpc.cpp
  PublicationData, syscoinpreparenevmblob and syscoinrelaynevmblob 32–83,154–181,
  src/validation.cpp 3354–3373, 5045–5093, 6310–6440, 6780–6798,
  11712–11718 and 12360. src/test/nevm_auxiliary_tests.cpp 273–293.
  Its src/native/Cargo.toml pins the verifier at e39610a689442d72f86576f8684bf3753fe11019.
  No binary or semantic identification with the PR verifier is made here.

Sysgeth e0c5eb3adcc0f66334bf8226d4622fb4053586be (limited pin)
  core/rawdb/accessors_execution.go 112–178 readPoDAHashAt and
  accessors_chain.go 904–934,1002–1019. The wire tag is also in
  syscoinwire 13f91732a8604939b281e44aecdf75afa1e3ff02 syscoin/wire/nevmblock.go.
  The limited pin does not supply EVM execution. Era adapter sources
  at 03ddca0860f8f40ffb3d527ec829ecce1b23354f and the e39610a6
  dependency were unavailable in the inspected local repositories.
  The transaction step uses the imported NativeFinalized model.

These are typed projections after the indicated checks and decodes.
A missing sidecar, a present empty file, an empty Solidity proof array
and an absent model body are four distinct cases. The actual model
still supplies proof data for none. No registration is changed.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4200000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseFailureSource

open Finset QueryOracle FreshTrials WorkView WorkStops.CPU WorkStops.CPU.Bridge
open NativeChain (Digest)
open NativeChain.Boundary (Hash typed)
open V33.Guest (Buf Batch key keccak outputStatement queryBytes receiptId)
open V33.NativeRoute (Context Index selected prior zero uint)
open V33.NativeRoute.Finalized (Address Provider Deployment Configured checkAt direct
  guestBatch execution prepare configHash server eraCall wide)
open FixedExecution (Bound Engine selection driver)
open FixedInputs (Selection)
open ReleaseBinding (Switches ExportArgs)
open ReleaseCensus (Inputs Study Target TableRow)
open ReleaseCoverageCount (bodyAt acceptsBody)
open ReleaseDebits (registered)
open BudgetProjection (Journal)
open LocalPrices (Assignment)
open NC4.Sidecar (Words)
open scoped Classical

attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Fintype.card
  V33.Guest.keccak V33.NativeRoute.Release.output V33.Pinned.digest
  ReleaseReadback.model RetainedEpilogue.Unified.Statement.hash
  GuestPublication.replay GuestPublication.publication
  V33.NativeRoute.Finalized.decode V33.NativeRoute.Finalized.contract

variable {U B K A C T D W : Type}

/-! ## The producer and the separate native export -/

/-- Successful-exit handoff of this invocation only. The ordinary
argument is the write result. On the audited path only the final
synced phase qualifies. A separately opened file has its own read. -/
def handoff (x : Switches) (exitCode : Nat) (ordinary : Option B)
    (phase : FixedExecution.Phase B) : Option B :=
  if exitCode = 0 then
    match ReleaseBinding.route x with
    | .ordinary => ordinary
    | .audited => match phase with
      | .complete a => some a
      | _ => none
    | .conflict => none
  else none

theorem handoff_iff (x : Switches) (rc : Nat) (disk : Option B)
    (phase : FixedExecution.Phase B) (a : B) :
    handoff x rc disk phase = some a ↔ rc = 0 ∧
      ((ReleaseBinding.route x = .ordinary ∧ disk = some a) ∨
       (ReleaseBinding.route x = .audited ∧ phase = .complete a)) := by
  cases r : ReleaseBinding.route x with
  | ordinary => by_cases e : rc = 0 <;> simp [handoff,r,e]
  | conflict => by_cases e : rc = 0 <;> simp [handoff,r,e]
  | audited => cases phase <;> by_cases e : rc = 0 <;> simp [handoff,r,e]

theorem failed_exit (x : Switches) {rc : Nat} (failed : rc ≠ 0)
    (disk : Option B) (phase : FixedExecution.Phase B) :
    handoff x rc disk phase = none := by
  unfold handoff
  exact ite_eq_right failed

theorem audited_rename (x : Switches) (route : ReleaseBinding.route x = .audited)
    (disk : Option B) (a : B) :
    handoff x 0 disk (.renamed a) = none ∧ handoff x 0 disk (.uncertain a) = none ∧
    (FixedExecution.Phase.renamed a).visible = some a ∧
    (FixedExecution.Phase.uncertain a).exit = .candidate ∧
    handoff x 0 disk (.complete a) = some a := by
  unfold handoff
  rw [route]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Profile, verification result and output of build_unified_stream
come from one separate explicit invocation. The two arrays are supplied
only after the artifact was read and verified. The comparison below
uses the actual register order before Core exchanges the halves. -/
structure VerifiedInput where
  bank : Buf
  words : Words

def encodeAt (p : ExportArgs) (input : Option VerifiedInput) : Option Buf :=
  if p.profileResult = p.recursion then
    input.bind fun a =>
      if a.bank = p.statement ++ p.recursion then
        NC4.Wire.encode V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan a.words
      else none
  else none

theorem encodeAt_iff (p : ExportArgs) (input : Option VerifiedInput) (w : Buf) :
    encodeAt p input = some w ↔ p.profileResult = p.recursion ∧
      ∃ a, input = some a ∧ a.bank = p.statement ++ p.recursion ∧
        NC4.Wire.encode V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
          a.words = some w := by
  unfold encodeAt
  split
  · rename_i yes
    rw [and_iff_right yes,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨a,read,pass⟩
      split at pass
      · exact ⟨a,read,by assumption,pass⟩
      · contradiction
    · rintro ⟨a,read,bank,run⟩
      exact ⟨a,read,by rw [ite_eq_left bank]; exact run⟩
  · rename_i no
    exact ⟨(fun h => by cases h),fun h => (no h.1).elim⟩

theorem no_artifact (p : ExportArgs) : encodeAt p none = none := by
  unfold encodeAt
  split <;> rfl

theorem no_words (p : ExportArgs) (bank : Buf) :
    encodeAt p (some ⟨bank,[]⟩) = none := by
  cases e : encodeAt p (some ⟨bank,[]⟩) with
  | none => rfl
  | some w =>
    obtain ⟨_,a,h,_,run⟩ := (encodeAt_iff _ _ _).mp e
    have ne := NC4.Wire.encode_iff.mp run
    obtain ⟨_,_,nonempty,_⟩ := ne
    rw [← Option.some.inj h] at nonempty
    exact (nonempty rfl).elim

/-- At the installation boundary of persist_noclobber, existing bytes
survive. A directory-sync failure occurs after this boundary. -/
def installed (before encoded : Option Buf) (persisted : Bool) : Option Buf :=
  match before with
  | some old => some old
  | none => if persisted then encoded else none

theorem install_cases (old w : Buf) (ok : Bool) (priorFile : Option Buf) :
    installed (some old) (some w) ok = some old ∧
    installed none (some w) true = some w ∧
    installed none (some w) false = none ∧
    installed priorFile none ok = priorFile := by
  cases priorFile <;> cases ok <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- No fresh bytes from a failed chained invocation, for ordinary and
audited switches. There is no prohibition on a later independent read. -/
theorem no_fresh (x : Switches) {rc : Nat} (failed : rc ≠ 0)
    (disk : Option VerifiedInput) (phase : FixedExecution.Phase VerifiedInput)
    (p : ExportArgs) (old : Option Buf) (saved : Bool) :
    installed old (encodeAt p (handoff x rc disk phase)) saved = old := by
  rw [failed_exit x failed,no_artifact]
  exact (install_cases [] [] saved old).2.2.2

/-! ## Server result-directory admission and independent Core refusal -/

def packedOK (n : Nat) : Bool := decide (4 ≤ n ∧ n ≤ 2097152 ∧ n % 4 = 0)

/-- read_native_sidecar. The packed length refers to retained words
after sparse expansion. No alignment constraint on the file length. -/
def headerOK (w : Buf) : Bool :=
  if 9 ≤ w.length ∧ w.length ≤ NC4.Wire.limit ∧ w.take 4 = NC4.Wire.header then
    match NC4.Sparse.readLe (w.drop 4) with
    | none => false
    | some (n,_) => packedOK n.toNat
  else false

private theorem packed_size (ws : Words) (lo : 0 < ws.length)
    (hi : ws.length ≤ NC4.Sparse.maxWords) :
    packedOK (BitVec.ofNat 32 (ws.length * 4)).toNat = true := by
  unfold NC4.Sparse.maxWords at hi
  have small : ws.length * 4 < 2^32 := by omega
  have eq : (BitVec.ofNat 32 (ws.length * 4)).toNat = ws.length * 4 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  rw [eq,packedOK,decide_eq_true_eq]
  omega

theorem header_necessary {R : Type} {t : NC4.Sidecar.Setup.Cache}
    {plan : NC4.Sidecar.Plan R} {w : Buf} {tr : NC4.Sidecar.Receipt R}
    (run : NC4.Wire.verify t plan w = some tr) : headerOK w = true := by
  obtain ⟨eq,lo,hi,full⟩ := NC4.Wire.verify_iff.mp run
  have cap : tr.retained.length ≤ NC4.Sparse.maxWords :=
    (NC4.Sidecar.reconstruct full).2.2.2.2
  have pos : 0 < tr.retained.length := by
    rw [eq] at lo
    by_contra bad
    have empty : tr.retained = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [empty] at lo
    exact (by decide : ¬ 9 ≤ (NC4.Wire.frame []).length) lo
  have head : w.take 4 = NC4.Wire.header := by rw [eq]; rfl
  have data : w.drop 4 = NC4.Sparse.pack tr.retained := by rw [eq]; rfl
  have gate : 9 ≤ w.length ∧ w.length ≤ NC4.Wire.limit ∧ w.take 4 = NC4.Wire.header :=
    ⟨lo,hi,head⟩
  rw [headerOK,ite_eq_left gate,data,NC4.Sparse.pack,ite_eq_left cap]
  dsimp only
  rw [NC4.Sparse.read_le]
  exact packed_size tr.retained pos cap

/-- This is a *release* constraint, separate from the file reader.
The 271 explicit words include the actual counts. The two component
walks may be empty for this lower bound, but the intervening BLAKE
count is explicit. The final 71 include the five required zeros. -/
def retainedOK (ws : Words) : Bool :=
  decide (343 ≤ ws.length) && RetainedEpilogue.validHead (ws.take 271) &&
    decide ((ws.drop (ws.length - 71)).take 5 = List.replicate 5 0)

private theorem terminal_shape {t : NC4.Sidecar.Setup.Cache}
    {g : RetainedEpilogue.ComponentChecks A B} {finish : RetainedEpilogue.FinalImage.EndCheck}
    (tr : ReleaseStream.Trace)
    (walk : NC4.Sidecar.Walk t (RetainedEpilogue.FinalImage.plan g finish) tr.events tr.answer) :
    retainedOK tr.retained = true := by
  obtain ⟨s,ok,events,_⟩ := RetainedEpilogue.FinalImage.plan_iff.mp walk
  have eq : tr.retained = s.h ++ s.middle ++ s.last := by
    rw [NC4.Sidecar.Receipt.retained,events,RetainedEpilogue.retained]
  have last : s.last.length = 71 := by simp [RetainedEpilogue.Slice.last,ok.tailLen]
  have mid : 1 ≤ s.middle.length := by
    rw [RetainedEpilogue.Slice.middle,List.length_append,List.length_append,
      List.length_singleton]
    omega
  have lo : 343 ≤ tr.retained.length := by
    rw [eq,List.length_append,List.length_append,ok.headlen,last]
    omega
  have front : tr.retained.take 271 = s.h := by
    rw [eq,List.append_assoc,← ok.headlen,List.take_left]
  have back : tr.retained.drop (tr.retained.length - 71) = s.last := by
    rw [eq,List.length_append,last,Nat.add_sub_cancel,List.drop_left]
  rw [retainedOK,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,front,back]
  exact ⟨⟨lo,ok.headOK⟩,rfl⟩

/-- Reject on cheap length or prefix failures before evaluating the
release verifier. This screen is necessary, never sufficient. -/
def frameOK (w : Buf) : Bool :=
  headerOK w &&
    match NC4.Sparse.unpack (w.drop 4) with
    | none => false
    | some ws => retainedOK ws

theorem frame_of_run {w : Buf} {tr : ReleaseStream.Trace}
    (run : NC4.Wire.verify V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
      w = some tr) : frameOK w = true := by
  obtain ⟨eq,_,_,full⟩ := NC4.Wire.verify_iff.mp run
  have cap : tr.retained.length ≤ NC4.Sparse.maxWords :=
    (NC4.Sidecar.reconstruct full).2.2.2.2
  have data : w.drop 4 = NC4.Sparse.pack tr.retained := by rw [eq]; rfl
  have walk := ((NC4.Sidecar.accepted _ _ _ _ _).mp full).1
  unfold V33.NativeRoute.Release.plan RetainedEpilogue.FinalImage.exactTerminal at walk
  have shape := terminal_shape tr walk
  rw [frameOK,header_necessary run,data,NC4.Sparse.unpack_pack cap]
  exact shape

theorem packed_floor {w : Buf} {n : NC4.Sidecar.Word} {tail : Buf}
    (read : NC4.Sparse.readLe (w.drop 4) = some (n,tail))
    (ok : frameOK w = true) : 1372 ≤ n.toNat := by
  rw [frameOK,Bool.and_eq_true] at ok
  have test := ok.2
  cases e : NC4.Sparse.unpack (w.drop 4) with
  | none => rw [e] at test; cases test
  | some ws =>
    rw [e] at test
    change retainedOK ws = true at test
    rw [retainedOK,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
    have lo := test.1.1
    obtain ⟨inv,cap⟩ := NC4.Sparse.pack_unpack e
    rw [← inv,NC4.Sparse.pack,ite_eq_left cap] at read
    dsimp only at read
    rw [NC4.Sparse.read_le] at read
    have val : (BitVec.ofNat 32 (ws.length * 4)).toNat = n.toNat :=
      congrArg BitVec.toNat (Prod.mk.inj (Option.some.inj read)).1
    unfold NC4.Sparse.maxWords at cap
    have lt : ws.length * 4 < 2^32 := by omega
    have eq : (BitVec.ofNat 32 (ws.length * 4)).toNat = ws.length * 4 := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
    rw [eq] at val
    omega

theorem refuses {w : Buf} (bad : frameOK w = false) {bits : Nat}
    (width : 32 ≤ bits) (fallback : Adapter.Reader) :
    V33.NativeRoute.Release.output bits fallback w = none ∧
    ∀ carrier, V33.NativeRoute.Release.accepts bits fallback w carrier = false := by
  have block {tr : ReleaseStream.Trace} (run : NC4.Wire.verify
      V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan w = some tr) : False :=
    Bool.false_ne_true (bad.symm.trans (frame_of_run run))
  constructor
  · cases h : V33.NativeRoute.Release.output bits fallback w with
    | none => rfl
    | some out =>
      rw [V33.NativeRoute.Release.all_outputs width,V33.NativeRoute.Release.evidence,
        RetainedEpilogue.Entry.check_iff] at h
      obtain ⟨_,_,_,run,_⟩ := h
      exact (block run).elim
  · intro carrier
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_,ok⟩ := (V33.NativeRoute.Release.accepts_iff width fallback w carrier).mp yes
    exact block ok.1

/-- Typed observations immediately after JSON decoding. The file
reader supplies the actual byte count, decoded fields, bytes and
independent SHA-256 measurement in lower-case hex. A successful
comparison cannot attest the source of these observations. -/
structure AssignmentId where
  batch : BitVec 64
  statement : Buf
  recursion : Buf
  qualification : String
  manifest : String
  deriving DecidableEq

structure ResultFiles where
  receiptSize : Nat
  labels : AssignmentId
  proofField : String
  sidecar : Buf
  proofMeasured : String

def takeResult (expected : AssignmentId) (f : ResultFiles) : Option Buf :=
  if 0 < f.receiptSize ∧ f.receiptSize ≤ 4096 ∧ f.labels = expected ∧
    headerOK f.sidecar = true ∧ f.proofMeasured = f.proofField then some f.sidecar else none

theorem take_iff (expected : AssignmentId) (f : ResultFiles) (w : Buf) :
    takeResult expected f = some w ↔
      0 < f.receiptSize ∧ f.receiptSize ≤ 4096 ∧ f.labels = expected ∧
      headerOK f.sidecar = true ∧ f.proofMeasured = f.proofField ∧ f.sidecar = w := by
  unfold takeResult
  split
  · rename_i h
    obtain ⟨a,b,c,d,e⟩ := h
    exact ⟨fun eq => ⟨a,b,c,d,e,Option.some.inj eq⟩,
      fun yes => congrArg some yes.2.2.2.2.2⟩
  · rename_i h
    exact ⟨(fun eq => by cases eq),fun ⟨a,b,c,d,e,_⟩ => (h ⟨a,b,c,d,e⟩).elim⟩

/-- On the registered profile only, use the sealed guest statement and
the deployment identity. Directory and configuration checks occur before
the poll. They are not inferred from the metadata. -/
def expectedAt (i : Selection W) (qualification manifest : String) : AssignmentId :=
  ⟨i.batchId,List.ofFn (outputStatement i.batch),List.ofFn key,qualification,manifest⟩

theorem sealed_key (i : Selection W) (q m : String) (f : ResultFiles) (w : Buf)
    (ok : takeResult (expectedAt i q m) f = some w) :
    f.labels.batch = i.batchId ∧ f.labels.qualification = q ∧ f.labels.manifest = m ∧
    typed (keccak (f.labels.recursion ++ f.labels.statement)) = typed (receiptId i.batch) ∧
    f.sidecar = w := by
  obtain ⟨_,_,labels,_,_,eq⟩ := (take_iff _ _ _).mp ok
  rw [labels]
  exact ⟨rfl,rfl,rfl,rfl,eq⟩

inductive PathRead where
  | missingDirectory
  | invalid
  | decoded (files : ResultFiles)

inductive Poll where
  | waiting
  | error
  | submit (wire : Buf)
  deriving DecidableEq

/-- NotFound on the result directory keeps polling. An already
visible directory with missing, unreadable or malformed files fails
the publication future. A submitted buffer still needs Core. -/
def poll (expected : AssignmentId) : PathRead → Poll
  | .missingDirectory => .waiting
  | .invalid => .error
  | .decoded f =>
    match takeResult expected f with
    | none => .error
    | some w => .submit w

theorem poll_iff (expected : AssignmentId) (path : PathRead) (w : Buf) :
    poll expected path = .submit w ↔
      ∃ f, path = .decoded f ∧ takeResult expected f = some w := by
  cases path with
  | missingDirectory => simp [poll]
  | invalid => simp [poll]
  | decoded f =>
    cases e : takeResult expected f <;> simp [poll,e]

theorem no_publish (id : AssignmentId) (f : ResultFiles) (bad : headerOK f.sidecar = false) :
    poll id .missingDirectory = .waiting ∧ poll id .invalid = .error ∧
    poll id (.decoded f) = .error := by
  have no : takeResult id f = none := by
    unfold takeResult
    split
    · rename_i h
      exact (Bool.false_ne_true (bad.symm.trans h.2.2.2.1)).elim
    · rfl
  rw [show poll id (.decoded f) = .error by rw [poll,no]]
  exact ⟨rfl,rfl,rfl⟩

/-! ## Core omission after a native commitment has been extracted

src/primitives/transaction.h 72,76 and src/validation.cpp 3354–3373,
6326–6440,6777–6799,11712–11718,12360 at the Core pin. The reference
is the actual helper argument, after selection by its caller. Integer
arithmetic assumes representable Core times and subtraction.
This is the absent or empty payload branch only. Every nonempty native
payload in the activated branch still goes to the blob checks. -/

inductive Omission where
  | legacyInvalid | dataRequired | uncovered | priorCheck | unchecked | rollforward
  deriving DecidableEq

structure Flags where
  indexed : Bool
  carrier : Bool
  unchecked : Bool
  ibdComplete : Bool
  authenticated : Bool

def omission (legacy : Bool) (mtp : Int) (reference : Option Int)
    (checkAtConnection : Bool) (f : Flags) : Omission :=
  if legacy then .legacyInvalid
  else if (reference.map (fun t => decide (t - 7200 ≤ mtp))).getD false then .dataRequired
  else if !checkAtConnection then .rollforward
  else if f.indexed && f.carrier && !f.unchecked then .priorCheck
  else if f.ibdComplete && !f.authenticated then .uncovered
  else .unchecked

theorem recent_required (mtp t : Int) (fresh : t - 7200 ≤ mtp) (f : Flags) :
    omission false mtp (some t) true f = .dataRequired := by
  unfold omission
  have e : decide (t - 7200 ≤ mtp) = true := decide_eq_true fresh
  simp only [Option.map_some,Option.getD_some,e, Bool.false_eq_true,ite_false,ite_true]

theorem disk_cases (mtp : Int) (f : Flags) :
    omission false mtp none false f = .rollforward ∧
    (omission false mtp none true f = .priorCheck ↔
      f.indexed = true ∧ f.carrier = true ∧ f.unchecked = false) ∧
    (omission false mtp none true f = .uncovered ↔
      ¬ (f.indexed = true ∧ f.carrier = true ∧ f.unchecked = false) ∧
      f.ibdComplete = true ∧ f.authenticated = false) := by
  simp only [omission,Option.map_none,Option.getD_none]
  rcases f with ⟨i,c,u,d,a⟩
  cases i <;> cases c <;> cases u <;> cases d <;> cases a <;> simp

/-- No connection flag witnesses the historical sidecar. The
represented checked carrier must supply a matching input for each
native key, and every such input has passed the very same reader. -/
theorem checked_requires {bits : Nat} (width : 32 ≤ bits)
    {env : V33.NativeRoute.History.Policy} {block : V33.NativeRoute.History.Carrier}
    {xs : List V33.NativeRoute.History.Input}
    (ok : V33.NativeRoute.History.Checked (V33.NativeRoute.Release.policy bits env) block xs)
    (q : Hash) (mem : q ∈ block.keys) :
    ∃ x ∈ xs, x.id = q ∧ env.attached block x.wire (typed q) ∧ frameOK x.wire = true := by
  obtain ⟨x,hx,eq⟩ := (ok.keys q).mp mem
  obtain ⟨attached,pass⟩ := ok.passed x hx
  change V33.NativeRoute.Release.accepts bits env.bad x.wire (typed x.id) = true at pass
  obtain ⟨_,run⟩ := (V33.NativeRoute.Release.accepts_iff width _ _ _).mp pass
  refine ⟨x,hx,eq,?_,frame_of_run run.1⟩
  rw [← eq]
  exact attached

theorem no_empty_history {bits : Nat} (width : 32 ≤ bits)
    {env : V33.NativeRoute.History.Policy} {block : V33.NativeRoute.History.Carrier}
    (q : Hash) (mem : q ∈ block.keys) :
    ¬ V33.NativeRoute.History.Checked (V33.NativeRoute.Release.policy bits env) block [] := by
  intro h
  obtain ⟨_,no,_⟩ := checked_requires width h q mem
  cases no

/-! ## The direct v33 queue and the certified read

Start after successful seal, any committed-batch comparison, worker
export/revalidation, identity checks and chain selection. For an announced
job the input to the wait loop is the original active marker read.
With no worker the batcher stops (after DA rehearsal for a new batch).
It never enters the receipt waiter as a replay. -/

inductive RequestMode where
  | stop
  | replay
  | announced (digest : String)
  deriving DecidableEq

def requestMode (worker : Bool) (number lastProved : Nat) (marker : Option String) :
    RequestMode :=
  if worker then
    if lastProved < number then
      match marker with
      | some digest => .announced digest
      | none => .stop
    else .replay
  else .stop

theorem mode_iff (worker : Bool) (n last : Nat) (marker : Option String) :
    (requestMode worker n last marker = .replay ↔ worker = true ∧ n ≤ last) ∧
    (∀ digest, requestMode worker n last marker = .announced digest ↔
      worker = true ∧ last < n ∧ marker = some digest) := by
  cases worker with
  | false => simp [requestMode]
  | true =>
    by_cases h : last < n
    · have no := Nat.not_le.mpr h
      cases marker <;> simp [requestMode,h,no]
    · have le := Nat.le_of_not_gt h
      simp [requestMode,h,le]

/-- The observed result of one select. With publication disabled
only the watcher can be selected. -/
inductive Turn where
  | waiting | changed | stopped | complete | error
  deriving DecidableEq

inductive Step where
  | noJob | readError | ready | waiting | watchError | publishError
  | recheck (publicationEnabled : Bool)
  | impossibleTurn
  deriving DecidableEq

def afterMiss (enabled : Bool) : Turn → Step
  | .waiting => .waiting
  | .stopped => .watchError
  | .changed => .recheck enabled
  | .complete => if enabled then .recheck false else .impossibleTurn
  | .error => if enabled then .publishError else .impossibleTurn

theorem miss_ne (enabled : Bool) (turn : Turn) : afterMiss enabled turn ≠ .ready := by
  cases turn <;> cases enabled <;> intro h <;> cases h

def onRead (mode : RequestMode) (published : Bool) (answer : Option Bool)
    (turn : Turn) : Step :=
  if mode = .stop then .noJob else
  match answer with
  | none => .readError
  | some true => .ready
  | some false => afterMiss (decide (mode ≠ .replay) && !published) turn

theorem ready_iff (mode : RequestMode) (published : Bool) (answer : Option Bool)
    (turn : Turn) :
    onRead mode published answer turn = .ready ↔ mode ≠ .stop ∧ answer = some true := by
  unfold onRead
  split
  · rename_i stopped
    simp [stopped]
  · rename_i live
    rw [and_iff_right live]
    cases answer with
    | none => simp
    | some b =>
      cases b with
      | true => simp
      | false => exact iff_of_false (miss_ne _ _) (by simp)

/-- A publication error matters only if that branch actually wins the
select. A concurrent watcher change may instead win. -/
theorem order (digest : String) (turn : Turn) :
    onRead (.announced digest) false (some true) turn = .ready ∧
    onRead (.announced digest) false (some false) .error = .publishError ∧
    onRead (.announced digest) false (some false) .complete = .recheck false ∧
    onRead .replay true (some false) .changed = .recheck false ∧
    onRead .replay true none turn = .readError := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- One full read at one selected canonical header after gateway retries.
This is before queue completion, forwarding and transaction execution. -/
def pollAt (mode : RequestMode) (published : Bool) (turn : Turn)
    (provider : Provider) (deployment : Deployment) (db : Index) (ctx : Context)
    (batch : Batch) : Step :=
  onRead mode published (checkAt provider deployment db ctx (outputStatement batch)) turn

theorem finalized_iff (mode : RequestMode) (published : Bool) (turn : Turn)
    (provider : Provider) (deployment : Deployment) (db : Index) (ctx : Context)
    (batch : Batch) :
    pollAt mode published turn provider deployment db ctx batch = .ready ↔
      mode ≠ .stop ∧ Configured provider deployment (selected ctx) ∧
      receiptId batch ≠ zero ∧ ctx.active = true ∧
      V33.NativeRoute.readAt db (selected ctx) (typed (receiptId batch)) = some true := by
  rw [pollAt,ready_iff,V33.NativeRoute.Finalized.ready]

/-- One previously checked carrier suffices for the modeled replay
transition without a second attachment. No history is manufactured
from a key. The statement and nonzero check use the pending batch. -/
theorem replay_ready {bits : Nat} {env : V33.NativeRoute.History.Policy}
    {s : V33.NativeRoute.History.State} {archive : List V33.NativeRoute.History.Carrier}
    {block : V33.NativeRoute.History.Carrier} {xs : List V33.NativeRoute.History.Input}
    (history : V33.NativeRoute.History.Trace (V33.NativeRoute.Release.policy bits env) s archive)
    (link : V33.NativeRoute.History.Extends (V33.NativeRoute.Release.policy bits env) s block)
    (checked : V33.NativeRoute.History.Checked (V33.NativeRoute.Release.policy bits env) block xs)
    (seek : V33.NativeRoute.History.Seek) (batch : Batch)
    (mem : receiptId batch ∈ block.keys) (nz : receiptId batch ≠ zero)
    (provider : Provider) (deployment : Deployment)
    (configured : Configured provider deployment ⟨block.height,block.nevm⟩) (turn : Turn) :
    let next := V33.NativeRoute.History.advance
      (V33.NativeRoute.History.rewind (V33.NativeRoute.History.advance s block)) block
    let ctx : Context := ⟨block.height,block.nevm,block.predecessor,true⟩
    pollAt .replay true turn provider deployment
      (V33.NativeRoute.History.snapshot next seek) ctx batch = .ready := by
  intro next ctx
  rw [finalized_iff]
  exact ⟨by decide,configured,nz,rfl,V33.NativeRoute.History.replay_hit history link checked mem seek⟩

/-! ## Transaction at the actual parent, independently of the worker -/

def parent (i : Selection W) : Option Bool :=
  V33.NativeRoute.Finalized.result keccak i.db (prior i.ctx) i.ctx.active key
    (direct (outputStatement i.batch))

theorem parent_iff (i : Selection W) :
    parent i = some true ↔ registered i = true := by
  rw [parent,V33.NativeRoute.Finalized.success]
  exact (V33.NativeRoute.verify_iff keccak i.db (prior i.ctx) i.ctx.active key
    (outputStatement i.batch)).trans (ReleaseDebits.registered_iff i).symm

theorem parent_cases (i : Selection W) :
    parent i = if List.ofFn (receiptId i.batch) == List.ofFn zero then some false
      else if i.ctx.active then V33.NativeRoute.readAt i.db (prior i.ctx) (typed (receiptId i.batch)) else none := by
  rw [parent,V33.NativeRoute.Finalized.exact_result]
  change V33.NativeRoute.Finalized.echo i.db (prior i.ctx) i.ctx.active (receiptId i.batch) = _
  by_cases h : receiptId i.batch = zero
  · rw [h,V33.NativeRoute.Finalized.zero_result]
    simp
  · have ne : List.ofFn (receiptId i.batch) ≠ List.ofFn zero :=
      fun e => h (NativeChain.Boundary.ofFn_eq e)
    simp only [V33.NativeRoute.Finalized.nonzero_result _ _ _ h,
      beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, ite_false]

theorem adjacency (b : Bound U) :
    b.site.old.number.toNat + 1 = b.site.pending.number.toNat :=
  b.consecutive.trans (congrArg BitVec.toNat b.number)

theorem executed (b : Bound U) (diamond : Address) :
    execution b.site.db b.site.ctx diamond b.site.old b.site.pending = some true ↔
      diamond ≠ 0 ∧ registered (selection b) = true := by
  rw [V33.NativeRoute.Finalized.execution_iff,V33.NativeRoute.verify_iff,
    ReleaseDebits.registered_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,adjacency b⟩,h.2⟩⟩

/-- A successful wait suffices for a matching sender payload after
the intervening forwarding steps. Only a new parent observation fixes
the execution outcome. No equality of the two snapshots is required. -/
theorem after_wait (b : Bound U) (provider : Provider) (deployment : Deployment)
    (db : Index) (ctx : Context) (mode : RequestMode) (published : Bool) (turn : Turn)
    (ready : pollAt mode published turn provider deployment db ctx (selection b).batch = .ready)
    (nz : deployment.diamond ≠ 0) :
    let old := b.site.old
    let p := b.site.pending
    let stmt := server old p configHash
    (prepare deployment.diamond old p configHash stmt).bind
      (eraCall deployment.diamond (wide p.number) (wide p.number)) = some (direct stmt) ∧
    execution b.site.db b.site.ctx deployment.diamond old p =
      if b.site.ctx.active then
        V33.NativeRoute.readAt b.site.db (prior b.site.ctx) (typed (receiptId (selection b).batch)) else none := by
  intro old p stmt
  rw [pollAt,ready_iff] at ready
  have yes : checkAt provider deployment db ctx (server old p configHash) = some true := by
    rw [V33.NativeRoute.Finalized.server_statement]
    exact ready.2
  constructor
  · have args := V33.NativeRoute.Finalized.on_checked_statement deployment.diamond old p
    dsimp only at args
    unfold stmt
    rw [V33.NativeRoute.Finalized.server_statement,args,ite_eq_left (And.intro nz (adjacency b))]
  · exact V33.NativeRoute.Finalized.later provider deployment db b.site.db ctx b.site.ctx
      old p ⟨nz,adjacency b⟩ yes

/-- No reported sender outcome or current wire is an input to this
recorded check. An unavailable read stays none. -/
def observedParent (obs : SourceReads.Observations) (calls : SourceReads.Calls)
    (tx : Context) (batch : Batch) : Option (Index × Bool) := do
  let c ← SourceReads.collect obs
  let db ← SourceLiveIndex.decode c
  let answer ← SourceDecision.adapter c (prior tx) tx.active
    (direct (outputStatement batch)) calls
  return (db,answer)

theorem observed_result (obs : SourceReads.Observations) (calls : SourceReads.Calls)
    (tx : Context) (batch : Batch) (index : Index) (answer : Bool)
    (ok : observedParent obs calls tx batch = some (index,answer)) :
    V33.NativeRoute.Finalized.result keccak index (prior tx) tx.active key
      (direct (outputStatement batch)) = some answer := by
  unfold observedParent at ok
  obtain ⟨c,raw,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨db,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,seen,eq⟩ := Option.bind_eq_some_iff.mp ok
  have pair : (db,v) = (index,answer) := Option.some.inj eq
  obtain ⟨dbEq,valEq⟩ := Prod.mk.inj pair
  have h := (SourceDecision.adapter_sound raw parsed seen).1
  rw [dbEq,valEq] at h
  exact h

theorem observed_exact (obs : SourceReads.Observations) (calls : SourceReads.Calls)
    (i : Selection W) (answer : Bool)
    (ok : observedParent obs calls i.ctx i.batch = some (i.db,answer)) :
    parent i = some answer :=
  observed_result obs calls _ _ _ _ ok

/-- Inputs actually available on a forwarded replay. There is no
proof ID, work ID, NC4 file or success bit supplied by the worker.
The ABI reply is compared only after reading the parent. -/
structure Delivery where
  diamond : Address
  calldata : Buf
  inner : Buf
  reply : Buf

def delivery (b : Bound U) (obs : SourceReads.Observations) (calls : SourceReads.Calls)
    (d : Delivery) : Option (Index × Bool) := do
  let s := outputStatement (selection b).batch
  if prepare d.diamond b.site.old b.site.pending configHash s = some d.calldata ∧
      d.inner = direct s then
    let pair ← observedParent obs calls b.site.ctx (selection b).batch
    if d.reply = V33.NativeRoute.Finalized.boolWord pair.2 then some pair else none
  else none

theorem delivery_iff (b : Bound U) (obs : SourceReads.Observations) (calls : SourceReads.Calls)
    (d : Delivery) (db : Index) (answer : Bool) :
    delivery b obs calls d = some (db,answer) ↔
      (prepare d.diamond b.site.old b.site.pending configHash
        (outputStatement (selection b).batch) = some d.calldata ∧
        d.inner = direct (outputStatement (selection b).batch)) ∧
      observedParent obs calls b.site.ctx (selection b).batch = some (db,answer) ∧
      d.reply = V33.NativeRoute.Finalized.boolWord answer := by
  unfold delivery
  dsimp only
  split
  · rename_i args
    rw [and_iff_right args]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨pair,read,h⟩
      split at h
      · rename_i reply
        have eq := Option.some.inj h
        subst pair
        exact ⟨read,reply⟩
      · cases h
    · rintro ⟨read,reply⟩
      exact ⟨(db,answer),read,ite_eq_left reply⟩
  · rename_i bad
    exact iff_of_false (by simp) (fun h => bad h.1)

/-- The decoded database itself is used for this judgment. Applying
it to an existing coin separately requires the original snapshot. -/
theorem delivery_sound (b : Bound U) (obs : SourceReads.Observations)
    (calls : SourceReads.Calls) (d : Delivery) (db : Index) (answer : Bool)
    (checked : delivery b obs calls d = some (db,answer)) :
    let n := wide b.site.pending.number
    eraCall d.diamond n n d.calldata = some d.inner ∧
    V33.NativeRoute.Finalized.decode d.inner =
      some ([uint (outputStatement (selection b).batch)],[]) ∧
    execution db b.site.ctx d.diamond b.site.old b.site.pending = some answer ∧
    d.reply = V33.NativeRoute.Finalized.boolWord answer := by
  intro n
  obtain ⟨⟨args,inner⟩,read,reply⟩ := (delivery_iff b obs calls d db answer).mp checked
  obtain ⟨nz,adj,_,encoded⟩ := V33.NativeRoute.Finalized.prepared.mp args
  refine ⟨?_,?_,?_,reply⟩
  · rw [encoded,inner]
    exact V33.NativeRoute.Finalized.era_calldata _ _ _
  · rw [inner]
    exact (V33.NativeRoute.Finalized.direct_shape _).2.2
  · rw [V33.NativeRoute.Finalized.dispatch db b.site.ctx d.diamond b.site.old b.site.pending
      ⟨nz,adj⟩]
    exact observed_result obs calls _ _ _ _ read

theorem earlier (i : Selection W) {bits : Nat} (width : 32 ≤ bits)
    {env : V33.NativeRoute.History.Policy} {s : V33.NativeRoute.History.State}
    {archive : List V33.NativeRoute.History.Carrier}
    (history : V33.NativeRoute.History.Trace (V33.NativeRoute.Release.policy bits env) s archive)
    (stored : V33.NativeRoute.History.Persisted s i.db)
    (hit : parent i = some true) :
    ∃ height wire tr, V33.NativeRoute.Release.Published bits env i.db i.ctx i.batch
      height wire tr := by
  unfold parent at hit
  rw [V33.NativeRoute.Finalized.success] at hit
  exact V33.NativeRoute.Release.from_hit width history stored hit

/-- Selected-read success precedes removal of the active marker.
For replay there is no marker to remove. This models the successful
forwarding edge only. Actual sending, inclusion and parent selection
remain observations. -/
def mayForward (mode : RequestMode) (step : Step) (removed sent : Bool) : Bool :=
  decide (step = .ready) && (decide (mode = .replay) || removed) && sent

def settles (b : Bound U) (provider : Provider) (deployment : Deployment)
    (db : Index) (ctx : Context) (mode : RequestMode) (published : Bool) (turn : Turn)
    (removed sent : Bool) : Bool :=
  mayForward mode (pollAt mode published turn provider deployment db ctx
    (selection b).batch) removed sent &&
  decide (execution b.site.db b.site.ctx deployment.diamond b.site.old b.site.pending = some true)

theorem settles_iff (b : Bound U) (provider : Provider) (deployment : Deployment)
    (db : Index) (ctx : Context) (mode : RequestMode) (published : Bool) (turn : Turn)
    (removed sent : Bool) :
    settles b provider deployment db ctx mode published turn removed sent = true ↔
      ((mode ≠ .stop ∧ Configured provider deployment (selected ctx) ∧
        receiptId (selection b).batch ≠ zero ∧ ctx.active = true ∧
        V33.NativeRoute.readAt db (selected ctx) (typed (receiptId (selection b).batch)) = some true) ∧
        (mode = .replay ∨ removed = true)) ∧ sent = true ∧
        deployment.diamond ≠ 0 ∧ registered (selection b) = true := by
  simp only [settles,mayForward,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    finalized_iff,executed,and_assoc]

/-- In particular, neither a publisher error that has not yet been
polled nor the failure of this invocation can displace a certified
hit. Success of the modeled transaction still needs its own parent. -/
theorem restart (b : Bound U) (provider : Provider) (deployment : Deployment)
    (db : Index) (ctx : Context) (turn : Turn) (x : Switches) {rc : Nat} (failed : rc ≠ 0)
    (disk : Option VerifiedInput) (phase : FixedExecution.Phase VerifiedInput)
    (p : ExportArgs) :
    encodeAt p (handoff x rc disk phase) = none ∧
    (settles b provider deployment db ctx .replay true turn false true = true ↔
      Configured provider deployment (selected ctx) ∧
      receiptId (selection b).batch ≠ zero ∧ ctx.active = true ∧
      V33.NativeRoute.readAt db (selected ctx) (typed (receiptId (selection b).batch)) = some true ∧
      deployment.diamond ≠ 0 ∧ registered (selection b) = true) := by
  rw [failed_exit x failed,no_artifact,settles_iff]
  simp [and_assoc]

/-! ## A byte decision for the *actual argument* of the registered callback

There is no default encoding for an unavailable observation. The test
below takes a buffer. It neither synthesizes one from a failed process
nor borrows a publication from the index. -/

def returnsFor (batch : Batch) (w : Buf) : Bool :=
  frameOK w && decide (V33.NativeRoute.Release.evidence w = some (queryBytes batch))

theorem returns_iff (batch : Batch) (w : Buf) {bits : Nat}
    (width : 32 ≤ bits) (fallback : Adapter.Reader) :
    returnsFor batch w = true ↔
      V33.NativeRoute.Release.output bits fallback w = some (queryBytes batch) := by
  rw [returnsFor,Bool.and_eq_true,decide_eq_true_eq,
    V33.NativeRoute.Release.all_outputs width fallback]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [V33.NativeRoute.Release.evidence,RetainedEpilogue.Entry.check_iff] at h
  obtain ⟨_,_,_,run,_⟩ := h
  exact frame_of_run run

theorem admitted (p : ExportArgs) (i : Selection W) {w : Buf}
    {f : ReleaseStream.Files} {r : ReleaseStream.Report}
    (ok : ReleaseBinding.admitWire p i w = some (f,r))
    {bits : Nat} (width : 32 ≤ bits) (fallback : Adapter.Reader) :
    returnsFor i.batch w = true ∧ parent i = some true :=
  ⟨(returns_iff _ _ width fallback).mpr
      (ReleaseBinding.admitted_bytes p i width fallback ok).2.2.1,
    (parent_iff i).mpr ((ReleaseBinding.admitWire_iff p i).mp ok).2.2⟩

/-- A limited, executable transfer verdict, not a truth default for
a missing observation. A successful miss at the transaction parent
needs no callback. A hit requires the exact separately bound bytes. -/
def inspectFailure (batch : Batch) (decision : Option Bool) (callback : Option Buf) :
    Option Bool :=
  match decision with
  | none => none
  | some false => some false
  | some true => callback.map fun w => !(returnsFor batch w)

theorem pending (batch : Batch) (bytes : Option Buf) :
    inspectFailure batch none bytes = none ∧
    inspectFailure batch (some false) bytes = some false ∧
    inspectFailure batch (some true) none = none ∧
    inspectFailure batch (some true) (some []) = some true := by
  have empty : frameOK [] = false := by decide
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [inspectFailure,Option.map_some,returnsFor,empty,Bool.false_and,Bool.not_false]

section Motion

variable (b : Bound U) (m : Engine B K A)
local notation "sel" => selection b
local notation "prog" => OuterSource.program b m
local notation "sc" => FixedInputs.stopped sel prog

/-- The audited driver has a total finish value even in a phase in
which the CLI cannot hand a complete input to a following invocation. -/
theorem audit_gap (x : Switches) (r : ReleaseBinding.route x = .audited)
    (v : Seen Request) (off : FixedInputs.status sel prog v ≠ .candidate)
    (rc : Nat) (disk : Option B) :
    handoff x rc disk (FixedExecution.atView (driver b.app m) v).state.phase = none ∧
    (FixedInputs.finish sel prog v).wire = (m.exportProof none).wire := by
  have empty := (ReleaseCoverageCount.none_iff b m v).mpr off
  constructor
  · cases got : handoff x rc disk (FixedExecution.atView (driver b.app m) v).state.phase with
    | none => rfl
    | some a =>
      have h := (handoff_iff _ _ _ _ _).mp got
      rcases h.2 with ordinary | audited
      · rw [r] at ordinary
        cases ordinary.1
      · unfold bodyAt at empty
        rw [audited.2] at empty
        cases empty
  · rw [ReleaseCoverageCount.finish_wire,empty,ReleaseCoverageCount.wireAt,Option.map_none]

def fallbackPass : Bool := returnsFor (sel).batch (m.exportProof none).wire

theorem fallback_iff {bits : Nat} (width : 32 ≤ bits) (fallback : Adapter.Reader) :
    fallbackPass b m = true ↔ acceptsBody b m bits fallback none = true := by
  rw [fallbackPass,returns_iff _ _ width fallback,acceptsBody,decide_eq_true_eq,
    ReleaseCoverageCount.wireAt,Option.map_none]

theorem needs_wire (ok : fallbackPass b m = true) :
    let wire := (m.exportProof none).wire
    frameOK wire = true ∧ ∃ tr : ReleaseStream.Trace,
      NC4.Wire.verify V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan wire = some tr ∧
      NC4.Wire.encode V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan tr.full =
        some wire ∧
      queryBytes (sel).batch = NativeChain.Boundary.payload tr.answer.digest tr.answer.statement := by
  rw [fallbackPass,returnsFor,Bool.and_eq_true,decide_eq_true_eq,
    V33.NativeRoute.Release.evidence,RetainedEpilogue.Entry.check_iff] at ok
  obtain ⟨screen,tr,_,_,run,_,bytes⟩ := ok
  exact ⟨screen,tr,run,(NC4.Wire.project run).1,bytes⟩

def transferAtFailure : Bool := decide (parent sel = some true) && !fallbackPass b m

theorem transfer_exact {bits : Nat} (width : 32 ≤ bits) (fallback : Adapter.Reader) :
    transferAtFailure b m = true ↔
      registered sel = true ∧ acceptsBody b m bits fallback none = false := by
  have neg (x : Bool) : (!x) = true ↔ x = false := by cases x <;> decide
  rw [transferAtFailure,Bool.and_eq_true,decide_eq_true_eq,parent_iff,neg,
    Bool.eq_false_iff,Bool.eq_false_iff]
  exact and_congr_right' (not_congr (fallback_iff b m width fallback))

theorem no_body {bits : Nat} (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (h : Log Request) (off : FixedInputs.status sel prog (visible sc h) ≠ .candidate) :
    LocalPrices.transportCheck sel prog bits fallback h ↔ transferAtFailure b m = true :=
  (ReleaseCoverageCount.no_candidate b m bits fallback h off).trans
    (transfer_exact b m width fallback).symm

theorem observed_transfer (obs : SourceReads.Observations) (calls : SourceReads.Calls)
    (ok : observedParent obs calls (sel).ctx (sel).batch = some ((sel).db,true)) :
    transferAtFailure b m = true ↔ fallbackPass b m = false := by
  have hit := observed_exact obs calls sel true ok
  rw [transferAtFailure,hit]
  cases fallbackPass b m <;> decide

theorem inspect_bound (obs : SourceReads.Observations) (calls : SourceReads.Calls)
    (answer : Bool)
    (ok : observedParent obs calls (sel).ctx (sel).batch = some ((sel).db,answer)) :
    inspectFailure (sel).batch (some answer) (some (m.exportProof none).wire) =
      some (transferAtFailure b m) := by
  rw [transferAtFailure,observed_exact obs calls sel answer ok]
  cases answer <;> rfl

theorem delivered_transfer (obs : SourceReads.Observations) (calls : SourceReads.Calls)
    (d : Delivery) (answer : Bool)
    (checked : delivery b obs calls d = some (b.site.db,answer))
    {bits : Nat} (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (h : Log Request) (off : FixedInputs.status sel prog (visible sc h) ≠ .candidate) :
    LocalPrices.transportCheck sel prog bits fallback h ↔
      inspectFailure (sel).batch (some answer) (some (m.exportProof none).wire) = some true := by
  have read := ((delivery_iff b obs calls d _ _).mp checked).2.1
  rw [no_body b m width fallback h off,inspect_bound b m obs calls answer read,Option.some.injEq]

theorem observed_refusal (obs : SourceReads.Observations) (calls : SourceReads.Calls)
    (ok : observedParent obs calls (sel).ctx (sel).batch = some ((sel).db,true))
    (bad : frameOK (m.exportProof none).wire = false)
    {bits : Nat} (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (h : Log Request) (off : FixedInputs.status sel prog (visible sc h) ≠ .candidate) :
    LocalPrices.transportCheck sel prog bits fallback h := by
  rw [no_body b m width fallback h off,observed_transfer b m obs calls ok]
  simp [fallbackPass,returnsFor,bad]

theorem observed_negative (obs : SourceReads.Observations) (calls : SourceReads.Calls)
    (ok : observedParent obs calls (sel).ctx (sel).batch = some ((sel).db,false))
    (bits : Nat) (fallback : Adapter.Reader) (a : Assignment) (valid : Digest → Prop) :
    LocalPrices.boundaryTags sel prog valid a bits fallback = ∅ ∧
      LocalPrices.transferTags sel prog a bits fallback = ∅ := by
  apply ReleaseDebits.inactive
  apply Bool.eq_false_iff.mpr
  intro yes
  have hit := (parent_iff sel).mpr yes
  rw [observed_exact obs calls sel false ok] at hit
  cases hit

theorem failed_row (a : Assignment) {bits : Nat} (width : 32 ≤ bits)
    (fallback : Adapter.Reader) (rs : Journal)
    (audit : ReleaseDebits.confirm sel prog rs = true)
    (off : FixedInputs.status sel prog (Chronology.seen rs) ≠ .candidate)
    (cost : transferAtFailure b m = true) :
    let z := LocalPrices.transferTags sel prog a bits fallback
    ReleaseCoverageCount.shown (Chronology.seen rs) z ∨ 2^192 ≤ z.card := by
  let pad : Request → Raw := fun j => (fun _ => j.1,j.1,j.1)
  let g := FixedInputs.fixedVector sel prog 0 pad
  have seen : visible sc (trace sc g) = Chronology.seen rs :=
    (ReleaseDebits.confirmed_jobs sel prog rs audit 0 pad).1
  have fail : FixedInputs.status sel prog (visible sc (trace sc g)) ≠ .candidate := by
    rw [seen]
    exact off
  have yes := (no_body b m width fallback (trace sc g) fail).mpr cost
  have alt := ReleaseCoverageCount.transfer_visible sel prog a bits fallback g yes
  rw [seen] at alt
  exact alt

theorem failed_price (a : Assignment) {bits : Nat} (width : 32 ≤ bits)
    (fallback : Adapter.Reader) (rs : Journal)
    (audit : ReleaseDebits.confirm sel prog rs = true)
    (off : FixedInputs.status sel prog (Chronology.seen rs) ≠ .candidate)
    (bare : (Chronology.seen rs).filterMap ReleaseDebits.readCode = [])
    (cost : transferAtFailure b m = true) :
    let z := LocalPrices.transferTags sel prog a bits fallback
    2^192 ≤ z.card ∧ 2^177 ≤ ReceiptCoverage.tagUnits z.card ∧
      ∀ paid : Finset ReleaseDebits.Code, 2^192 - paid.card ≤
        (ReleaseDebits.missing z paid).card := by
  let pad : Request → Raw := fun j => (fun _ => j.1,j.1,j.1)
  let g := FixedInputs.fixedVector sel prog 0 pad
  have seen : visible sc (trace sc g) = Chronology.seen rs :=
    (ReleaseDebits.confirmed_jobs sel prog rs audit 0 pad).1
  have fail : FixedInputs.status sel prog (visible sc (trace sc g)) ≠ .candidate := by
    rw [seen]
    exact off
  have yes := (no_body b m width fallback (trace sc g) fail).mpr cost
  exact ReleaseCoverageCount.probe_transfer sel prog a bits fallback g yes (by rw [seen,bare])

/-- Account even for a passing wire with a failed root or projection.
There is no assumption that the extra selector is constant on a class. -/
theorem all_channels (valid : Digest → Prop) (a : Assignment)
    {bits : Nat} (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (rs : Journal) (audit : ReleaseDebits.confirm sel prog rs = true)
    (off : FixedInputs.status sel prog (Chronology.seen rs) ≠ .candidate)
    (bare : (Chronology.seen rs).filterMap ReleaseDebits.readCode = [])
    (hit : parent sel = some true)
    (bad : ¬ ReleaseSymbolic.accepted b m valid bits fallback none) :
    2^192 ≤ (ReleaseCensus.unionTags b m valid a bits fallback).card := by
  let pad : Request → Raw := fun j => (fun _ => j.1,j.1,j.1)
  let g := FixedInputs.fixedVector sel prog 0 pad
  have seen : visible sc (trace sc g) = Chronology.seen rs :=
    (ReleaseDebits.confirmed_jobs sel prog rs audit 0 pad).1
  have force (f : TableRow) (same : visible sc (trace sc f) = visible sc (trace sc g)) :
      ∃ j, LocalPrices.tagAt sc f j ∈ ReleaseCensus.unionTags b m valid a bits fallback := by
    apply ReleaseSymbolic.mandatory b m valid bits fallback a width ((parent_iff sel).mp hit) f
    rw [same.trans seen,(ReleaseCoverageCount.none_iff b m _).mpr off]
    exact bad
  rcases ReleaseCoverageCount.full_or_large sc g _ force with small | large
  · obtain ⟨_,_,row⟩ := small
    rw [seen,bare] at row
    cases row
  · exact large

end Motion

/-! ## Original population, including undelivered reports

A flag is an exclusion test, never a replacement population. No
successful-report condition enters the all-table lower bound. -/

section Population

variable (d : Inputs C T U B K A D)
local notation "job" => d.boundAt
local notation "eng" => d.engineAt

def bareFailure (c : C) : Bool :=
  let b := job c
  let i := selection b
  let p := OuterSource.program b (eng c)
  let rs := (d.obs c).journal
  ReleaseDebits.confirm i p rs &&
    decide (FixedInputs.status i p (Chronology.seen rs) ≠ .candidate ∧
      ReleaseDebits.fullRows rs = [] ∧ parent i = some true)

def exclusionTest (valid : Digest → Prop) (c : C) : Bool :=
  bareFailure d c &&
    !(fallbackPass (job c) (eng c) &&
      ReleaseSymbolic.fields valid (ReleaseSymbolic.output (job c) (eng c) none))

variable [DecidableEq U] (study : Study C) (cs : Finset C) (valid : Digest → Prop)

private theorem cap_at (width : 32 ≤ d.bits) (paid : Target d study cs valid)
    (c : C) (hc : c ∈ cs) :
    let i := d.family.selected c
    let p := d.family.program c
    let x := LocalPrices.extraTags i p (study.choices c)
    let y := LocalPrices.boundaryTags i p valid (study.choices c) d.bits d.fallback
    let z := LocalPrices.transferTags i p (study.choices c) d.bits d.fallback
    (x ∪ y ∪ z).card < 2^192 ∧ z.card < 2^192 := by
  intro i p x y z
  have cap : x.card + y.card + z.card ≤ MeasuredBudget.publicRoom * 32768 :=
    (ReleaseCoverageCount.affordable d.family valid cs study.choices d.bits d.fallback _
      ((ReleaseCensus.target_eq d study cs valid width).mp paid) c hc).1
  have strict := Nat.lt_of_le_of_lt cap
    (show MeasuredBudget.publicRoom * 32768 < 2^192 by decide +kernel)
  exact ⟨Nat.lt_of_le_of_lt ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le x y) (le_refl z.card))) strict,
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) strict⟩

/-- No saving from choosing another selector on the same visible
class. The proof uses the sum for this coin in the original ledger. -/
theorem paid_requires (width : 32 ≤ d.bits) (paid : Target d study cs valid)
    (c : C) (hc : c ∈ cs) (flag : bareFailure d c = true) :
    ReleaseSymbolic.accepted (job c) (eng c) valid d.bits d.fallback none := by
  by_contra bad
  simp only [bareFailure,Bool.and_eq_true,decide_eq_true_eq] at flag
  obtain ⟨audit,off,bare,hit⟩ := flag
  have large := all_channels (job c) (eng c) valid (study.choices c) width d.fallback
    (d.obs c).journal audit off bare hit bad
  exact Nat.not_le_of_gt (cap_at d study cs valid width paid c hc).1 large

theorem exclusion (width : 32 ≤ d.bits) (c : C) (hc : c ∈ cs)
    (block : exclusionTest d valid c = true) : ¬ Target d study cs valid := by
  intro paid
  obtain ⟨flag,no⟩ := Bool.and_eq_true_iff.mp block
  have yes := paid_requires d study cs valid width paid c hc flag
  have pass := (fallback_iff (job c) (eng c) width d.fallback).mpr yes.1
  rw [pass,yes.2.2] at no
  exact Bool.false_ne_true no

theorem screen_excludes (width : 32 ≤ d.bits) (c : C) (hc : c ∈ cs)
    (flag : bareFailure d c = true)
    (bad : frameOK ((eng c).exportProof none).wire = false) :
    ¬ Target d study cs valid := by
  apply exclusion d study cs valid width c hc
  simp [exclusionTest,flag,fallbackPass,returnsFor,bad]

/-- If a transfer is charged on a failure under budget, a name
must occur in that very journal, even on an unfinished path. -/
theorem named_failure (width : 32 ≤ d.bits) (paid : Target d study cs valid)
    (c : C) (hc : c ∈ cs)
    (audit : ReleaseDebits.confirm (selection (job c)) (OuterSource.program (job c) (eng c))
      (d.obs c).journal = true)
    (off : FixedInputs.status (selection (job c)) (OuterSource.program (job c) (eng c))
      (Chronology.seen (d.obs c).journal) ≠ .candidate)
    (cost : transferAtFailure (job c) (eng c) = true) :
    ∃ u ∈ LocalPrices.transferTags (selection (job c)) (OuterSource.program (job c) (eng c))
      (study.choices c) d.bits d.fallback, ReleaseDebits.code u ∈ ReleaseDebits.fullRows
        (d.obs c).journal := by
  rcases failed_row (job c) (eng c) (study.choices c) width d.fallback (d.obs c).journal
      audit off cost with row | large
  · exact row
  · exact (Nat.not_le_of_gt (cap_at d study cs valid width paid c hc).2 large).elim

/-- An absent capture does not imply a particular phase. For
example, the rename can have succeeded before a final sync failed. -/
def unreportable (c : C) : Prop :=
  (d.obs c).capture = none ∨
    FixedInputs.status (d.family.selected c) (d.family.program c)
      (Chronology.seen (d.obs c).journal) ≠ .candidate

theorem failed_review (c : C) (missing : unreportable d c) :
    ReleaseCensus.review d c = (d.result c).isSome := by
  have absent : ReleaseCensus.plausible d c = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have plausible := (ReleaseCensus.plausible_iff d c).mp ok
    rcases missing with no | off
    · exact plausible.1 no
    · exact off plausible.2.2.2.1
  simp [ReleaseCensus.review,absent]

theorem failed_mem (c : C) (hc : c ∈ cs) (missing : unreportable d c)
    (reported : (d.result c).isSome = true) :
    c ∈ ReleaseCensus.faults d cs :=
  Finset.mem_filter.mpr ⟨hc,(failed_review d c missing).trans reported⟩

theorem small_exclusion (width : 32 ≤ d.bits) (small : cs.card ≤ 2^144)
    (c : C) (hc : c ∈ cs) (missing : unreportable d c)
    (reported : (d.result c).isSome = true) : ¬ Target d study cs valid := by
  intro paid
  have mem := failed_mem d cs c hc missing reported
  rw [ReleaseCensus.small_population d study cs valid width small paid] at mem
  simp at mem

theorem boundary_145 (width : 32 ≤ d.bits) (n : cs.card = 2^145)
    (c : C) (hc : c ∈ cs) (missing : unreportable d c)
    (reported : (d.result c).isSome = true) :
    Target d study cs valid ↔ (ReleaseCensus.faults d cs).card = 1 ∧
      ReleaseCoverageCount.debit d.family valid cs study.choices d.bits d.fallback ≤
        11637383071994478591 := by
  constructor
  · intro paid
    have lower := Finset.card_pos.mpr
      (show (ReleaseCensus.faults d cs).Nonempty from ⟨c,failed_mem d cs c hc missing reported⟩)
    have one : (ReleaseCensus.faults d cs).card = 1 := by
      by_contra ne
      have two : 2 ≤ (ReleaseCensus.faults d cs).card := by omega
      have fits := (ReleaseCensus.target_eq d study cs valid width).mp paid
      rw [n] at fits
      have impossible : ReceiptCoverage.countsFit (2^145) 2 0 :=
        ReceiptCoverage.countsFit_mono two (Nat.zero_le _) fits
      have ok := (ReleaseCensus.within_iff (2^145) 2 0).mpr ⟨by decide,impossible⟩
      rw [ReleaseCensus.within,ReleaseCensus.boundaries.2.2.1] at ok
      exact Bool.false_ne_true ok
    exact ⟨one,(ReleaseCensus.one_145 d study cs valid width n one).mp paid⟩
  · rintro ⟨one,cap⟩
    exact (ReleaseCensus.one_145 d study cs valid width n one).mpr cap

end Population

/-! ## Read-only fixtures

The first joins two upstream tests across the source pins. The
Server's mock RPC test passes a nine-byte proof. At the PR pin this is
precisely the input to incomplete_statement_returns_failure. All size
fields below are bytes. The fixture is unrelated to any release coin. -/

def sample (n : Nat) : Buf :=
  NC4.Wire.header ++ NC4.Sparse.le (BitVec.ofNat 32 n) ++ [3]

def zeros32 : Words := List.replicate 32 0

theorem fixture_wire :
    sample 128 = [0x4e,0x43,0x0c,0x04,0x80,0,0,0,3] ∧
    sample 128 = NC4.Wire.frame zeros32 ∧
    NC4.Sparse.unpack ((sample 128).drop 4) = some zeros32 ∧
    ReleaseCensus.possibleFrame (sample 128) = true ∧
    headerOK (sample 128) = true ∧ frameOK (sample 128) = false := by
  decide +kernel

theorem fixture_bounds :
    headerOK ((sample 128).take 8) = false ∧
    headerOK (sample 0) = false ∧ headerOK (sample 4) = true ∧
    headerOK (sample 5) = false ∧ headerOK (sample 2097152) = true ∧
    headerOK (sample 2097156) = false ∧
    NC4.Sparse.unpack ((sample 4).drop 4) = none ∧
    frameOK [] = false ∧ frameOK [0x61,0x62,0x63] = false := by
  decide +kernel

theorem fixture_reader :
    NC4.Wire.verify V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
        (sample 128) = none ∧
    NC4.Wire.encode V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
        zeros32 = none := by
  constructor
  · cases e : NC4.Wire.verify V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
        (sample 128) with
    | none => rfl
    | some tr =>
      have yes := frame_of_run e
      rw [fixture_wire.2.2.2.2.2] at yes
      cases yes
  · cases e : NC4.Wire.encode V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
        zeros32 with
    | none => rfl
    | some w =>
      obtain ⟨tr,run,_⟩ := NC4.Wire.encode_iff.mp e
      obtain ⟨walk,eq,_⟩ := (NC4.Sidecar.accepted _ _ _ _ _).mp run
      unfold V33.NativeRoute.Release.plan RetainedEpilogue.FinalImage.exactTerminal at walk
      have shape := terminal_shape tr walk
      rw [retainedOK,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at shape
      have lo := shape.1.1
      change zeros32 = tr.full at eq
      have le := (NC4.Sidecar.sizes tr).2
      rw [← (NC4.Sidecar.sizes tr).1,← eq] at le
      exact (Nat.not_le_of_gt (show zeros32.length < 343 by decide) (lo.trans le)).elim

theorem blocked_admission (p : ExportArgs) (i : Selection W) (w : Buf)
    (bad : frameOK w = false) :
    ReleaseBinding.admitWire p i w = none ∧
      inspectFailure i.batch (some true) (some w) = some true := by
  constructor
  · cases h : ReleaseBinding.admitWire p i w with
    | none => rfl
    | some pair =>
      obtain ⟨f,r⟩ := pair
      have yes := (admitted p i h (bits := 32) le_rfl (fun _ => 0)).1
      simp [returnsFor,bad] at yes
  · simp [inspectFailure,returnsFor,bad]

def fixtureId : AssignmentId :=
  ⟨7,List.replicate 32 13,List.replicate 32 12,
    "0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e",
    "0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f"⟩

def sampleHash := "85c7bd9a28131bf43d335179ee7cd1672f2104ea914150e8ec21e435547131df"

def sampleFiles : ResultFiles := ⟨445,fixtureId,sampleHash,sample 128,sampleHash⟩

theorem fixture_cross (p : ExportArgs) (i : Selection W)
    {bits : Nat} (width : 32 ≤ bits) (fallback : Adapter.Reader) :
    poll fixtureId (.decoded sampleFiles) = .submit (sample 128) ∧
    V33.NativeRoute.Release.output bits fallback (sample 128) = none ∧
    (∀ carrier, V33.NativeRoute.Release.accepts bits fallback (sample 128) carrier = false) ∧
    ReleaseBinding.admitWire p i (sample 128) = none ∧
    inspectFailure i.batch (some true) (some (sample 128)) = some true := by
  obtain ⟨screen,bad⟩ := fixture_wire.2.2.2.2
  obtain ⟨out,all⟩ := refuses bad width fallback
  refine ⟨(poll_iff _ _ _).mpr ⟨sampleFiles,rfl,?_⟩,out,all,blocked_admission p i _ bad⟩
  exact (take_iff _ _ _).mpr ⟨by decide,by decide,rfl,screen,rfl,rfl⟩

theorem fixture_damage :
    poll fixtureId .missingDirectory = .waiting ∧ poll fixtureId .invalid = .error ∧
    poll fixtureId (.decoded { sampleFiles with receiptSize := 4097 }) = .error ∧
    poll fixtureId (.decoded { sampleFiles with labels := { fixtureId with batch := 8 } }) =
      .error ∧
    poll fixtureId (.decoded { sampleFiles with proofMeasured := "" }) = .error ∧
    poll fixtureId (.decoded { sampleFiles with sidecar := [] }) = .error := by
  decide +kernel

theorem fixture_paths :
    requestMode false 7 7 none = .stop ∧
    requestMode true 7 6 none = .stop ∧
    requestMode true 7 7 none = .replay ∧
    requestMode true 7 6 (some fixtureId.manifest) = .announced fixtureId.manifest ∧
    onRead .replay true (some true) .waiting = .ready ∧
    onRead .replay true (some false) .waiting = .waiting ∧
    onRead (.announced fixtureId.manifest) false (some true) .error = .ready ∧
    onRead (.announced fixtureId.manifest) false (some false) .error = .publishError ∧
    mayForward (.announced fixtureId.manifest) .ready false true = false ∧
    mayForward .replay .ready false true = true := by
  decide +kernel

theorem fixture_cli (id : BitVec 64) (a : B) :
    let x := { ReleaseBinding.inventoryCLI with batchId := some id }
    handoff (ReleaseBinding.settlementCLI true id) 0 none (.complete a) = none ∧
    handoff (ReleaseBinding.settlementCLI true id) 0 (some a) .claimed = some a ∧
    handoff x 43 (some a) .pending = none ∧
    handoff x 0 (some a) (.proofWritten a) = none ∧
    handoff x 0 none (.uncertain a) = none ∧
    handoff x 0 none (.complete a) = some a := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fixture_omission :
    let f : Flags := ⟨false,true,false,true,false⟩
    omission true 100 (some 100) true f = .legacyInvalid ∧
    omission false 100 (some 100) true f = .dataRequired ∧
    omission false 100 (some 7300) true f = .dataRequired ∧
    omission false 100 (some 7301) true f = .uncovered ∧
    omission false 100 none true { f with ibdComplete := false } = .unchecked ∧
    omission false 100 none true { f with authenticated := true } = .unchecked ∧
    omission false 100 none true { f with indexed := true } = .priorCheck ∧
    omission false 100 none false f = .rollforward := by
  decide +kernel

/-
Source boundary and reproduction

The fixed CLI supports an artifact-to-NC4 command. To attribute
either command to this job, bind its input to the sealed assignment.
The ordinary proof may be JSON or zlib. Its write uses creation and
can leave old or limited data on error. The audited successful-exit
policy is stricter than the driver phase visibility. A failed final
directory sync can leave installed data. Do not reuse or retry a scope.
The pending ID in the README enables ReleaseBinding.successor_start,
subject to its preflight. It provides no failure export.

The Server exports jobs, reads atomic results and has a publication
adapter. No producer of a sealed worker result for this CLI, nor code
interpreting an absent proof as the registered engine's total callback,
was identified in the inspected paths. The explicit proof path must
open and decode in native_export::run. An unobserved callback is not an
empty byte vector. A present damaged result can fail publication on
a miss. A certified hit can instead precede polling on a fresh attempt
or restart. Already-proved replay still needs the worker and a successful
seal, but has no active result publication. A caller must also check
the actual direct v33 PoDA mode, configured chain, deployed adapter,
identity and batch metadata. The sender passes an empty proof array.
The parent lookup has no argument for a CLI artifact or current proof.
Core wallet preparation and relay do require the bytes. Recovering the
signed transaction alone is insufficient. An older checked publication
does not bind today's engine, challenge history or execution.

The observation needed by inspectFailure after a positive parent read
is the exact prebound callback wire for none. For the general price
also retain the projection, root and local check, all engine operations
and selectors, the complete stopped journal for each original coin,
and all reported or absent outcomes. Record the true assignment and
source of the callback, even if implemented by another process.
The control equations above are source projections, without a compiler,
filesystem, database, RPC or deployment refinement theorem.

The block below uses read-only Git and standard Python on the Mac pins.
After review, extract the lines between the two marker lines with sed,
and pipe them to python3 -IB - . It reads source as text only. No
argument runs the pinned literal scan and fixture checks. Optional
arguments in order are the absolute canonical result root, qualification,
manifest, decimal batch number, recursion and statement. Use independent
expected values in lowercase unprefixed hex for the four digests.
Use an immutable snapshot. The optional mode checks canonical JSON field
values only, with no claim of covering other serde spellings. A missing
directory waits. An error when reading a visible result is a failed check.
Neither a match nor a positive mock RPC run establishes a registration.

FF09_READ_ONLY_BEGIN
import hashlib, json, os, re, stat, subprocess, sys
from pathlib import Path
os.environ.update(GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1")
base = "/path/to/checkouts/"
pr = ("/path/to/zksync-airbender","248be22672d23f8fe3ddb8d16d0486ca787368f7")
sv = (base+"zksync-os-server","3b9849da1e349594221550aac04a89e7e4c951d9")
core = (base+"syscoin","6d0deb02a6d31c14c78779d4f00be7480ecb1747")
def source(repo,path,*need):
    text = subprocess.check_output(["git","-C",repo[0],"show",repo[1]+":"+path]).decode()
    pos = 0
    for token in need:
        pos = text.index(token,pos) + len(token)
    return text
source(pr,"tools/cli/src/main.rs","Commands::Prove {","work_audit::prove(","return;",
       ".prove_words(","write_artifact(")
source(pr,"tools/cli/src/work_audit.rs","prove_words_with_history","fn once",
       '"work.json"', '"proof.json"', "fs::rename", "exit(43)")
source(pr,"tools/cli/src/native_export.rs","args.profile.check()?","read_artifact(&args.proof)",
       "build_unified_stream(", "native_sidecar::encode", "persist_noclobber")
source(pr,"full_statement_verifier/src/native_sidecar/mod.rs",
       "fn incomplete_statement_returns_failure()", "let words = [0; 32];",
       "sparse::pack(&words)", "verify(&wire).is_none()", "encode(&words).is_none()")
source(pr,"full_statement_verifier/src/native_sidecar/sparse.rs",
       "if occupied == 0 {\n        3","pub(super) fn pack")
source(sv,"node/bin/src/batcher/mod.rs","direct_gkr::export_job(","ProverInput::DirectGkr(None)",
       "if batch_number > self.last_proved_batch","queue.announce","replay requires")
source(sv,"node/bin/src/prover_api/fri_proving_pipeline_step.rs","queue.assignment(",
       "checker.wait(","queue.complete(","send_and_record(")
source(sv,"node/bin/src/prover_api/direct_receipts.rs","let mut published = manifest.is_none()",
       "self.check_at(hash", "return Ok(FriProof::DirectGkrReceipt",
       "tokio::select!", "result = &mut publish, if !published")
poda = source(sv,"node/bin/src/batcher/direct_poda.rs",'join("proof.nc4")',
       'join("receipt.json")',"Sha256::digest(&proof)", "publish_native(")
source(core,"src/native/Cargo.toml","e39610a689442d72f86576f8684bf3753fe11019")
source(core,"src/validation.cpp","CheckMissingPoDA","ProcessNEVMDataHelper(",
       "enforceHaveData", "if (have_data)", "vChecks.emplace_back", "if (!disk_replay)")
source(core,"src/services/rpc/wallet/nevmwalletrpc.cpp","PublicationData(request.params[0])",
       "CheckNativeReceipt(data, digest)", "request.params[1].get_bool()")
for path,sha in (pr,sv):
    uses = subprocess.check_output(["git","-C",path,"grep","-nE",
        r"receipt\.json|proof\.nc4|ff09-audit-dir|export-native-proof",sha,
        "--","*.rs","*.sh","*.py"]).decode().splitlines()
    print(sha, "literal references")
    for row in uses:
        print(row.split(":",1)[1].strip())
limit = 2097152
def header(w):
    n = int.from_bytes(w[4:8],"little")
    return 9 <= len(w) <= limit and w[:4] == b"NC\x0c\x04" and 4 <= n <= limit and n%4 == 0
def sample(n):
    return b"NC\x0c\x04" + n.to_bytes(4,"little") + b"\x03"
w = bytes.fromhex(re.search(r'const NC4_PROOF: &str = "([0-9a-f]+)"',poda)[1])
assert w == sample(32*4) and header(w) and not header(w[:8])
assert [header(sample(n)) for n in [0,4,5,limit,limit+4]] == [False,True,False,True,False]
def fields(n,q,m,r,s,w):
    return dict(batch_number=n,public_input="0x"+s,recursion_hash="0x"+r,
        qualification_sha256=q,manifest_sha256=m,proof_sha256=hashlib.sha256(w).hexdigest())
f = fields(7,"0e"*32,"0f"*32,"0c"*32,"0d"*32,w)
assert len(json.dumps(f,separators=(",",":")).encode()) == 445
assert f["proof_sha256"] == "85c7bd9a28131bf43d335179ee7cd1672f2104ea914150e8ec21e435547131df"
print("PASS fixture",w.hex(),f["proof_sha256"],"Server header passes, 32 < 343 retained words")
if len(sys.argv) == 1:
    sys.exit(0)
root,q,m,n,r,s = sys.argv[1:]
assert all(re.fullmatch("[0-9a-f]{64}",x) for x in [q,m,r,s])
assert int(q,16) and int(r,16) and 0 <= int(n) < 2**64
assert Path(root).is_dir() and str(Path(root).resolve(strict=True)) == root
d = Path(root)/(q+"-"+m)
try:
    mode = d.lstat().st_mode
except FileNotFoundError:
    print("WAIT missing result directory")
    sys.exit(0)
assert stat.S_ISDIR(mode), "invalid result directory"
def read(name,cap):
    p = d/name
    assert stat.S_ISREG(p.lstat().st_mode), name
    with p.open("rb") as stream:
        data = stream.read(cap+1)
    assert 0 < len(data) <= cap, name
    return data
def distinct(pairs):
    assert len(dict(pairs)) == len(pairs), "duplicate field"
    return dict(pairs)
got = json.loads(read("receipt.json",4096).decode("utf8"),object_pairs_hook=distinct)
proof = read("proof.nc4",limit)
assert header(proof), "invalid Server header"
assert type(got["batch_number"]) is int and got == fields(int(n),q,m,r,s,proof), "canonical fields"
count = int.from_bytes(proof[4:8],"little")//4
print("canonical fields and SHA match",len(proof),count,got["proof_sha256"])
print("PR reader excluded by size" if count < 343 else "full verifier still required")
FF09_READ_ONLY_END
-/

#print axioms handoff
#print axioms handoff_iff
#print axioms failed_exit
#print axioms audited_rename
#print axioms VerifiedInput
#print axioms encodeAt
#print axioms encodeAt_iff
#print axioms no_artifact
#print axioms no_words
#print axioms installed
#print axioms install_cases
#print axioms no_fresh
#print axioms packedOK
#print axioms headerOK
#print axioms packed_size
#print axioms header_necessary
#print axioms retainedOK
#print axioms terminal_shape
#print axioms frameOK
#print axioms frame_of_run
#print axioms packed_floor
#print axioms refuses
#print axioms AssignmentId
#print axioms ResultFiles
#print axioms takeResult
#print axioms take_iff
#print axioms expectedAt
#print axioms sealed_key
#print axioms PathRead
#print axioms Poll
#print axioms poll
#print axioms poll_iff
#print axioms no_publish
#print axioms Omission
#print axioms Flags
#print axioms omission
#print axioms recent_required
#print axioms disk_cases
#print axioms checked_requires
#print axioms no_empty_history
#print axioms RequestMode
#print axioms requestMode
#print axioms mode_iff
#print axioms Turn
#print axioms Step
#print axioms afterMiss
#print axioms miss_ne
#print axioms onRead
#print axioms ready_iff
#print axioms order
#print axioms pollAt
#print axioms finalized_iff
#print axioms replay_ready
#print axioms parent
#print axioms parent_iff
#print axioms parent_cases
#print axioms adjacency
#print axioms executed
#print axioms after_wait
#print axioms observedParent
#print axioms observed_result
#print axioms observed_exact
#print axioms Delivery
#print axioms delivery
#print axioms delivery_iff
#print axioms delivery_sound
#print axioms earlier
#print axioms mayForward
#print axioms settles
#print axioms settles_iff
#print axioms restart
#print axioms returnsFor
#print axioms returns_iff
#print axioms admitted
#print axioms inspectFailure
#print axioms pending
#print axioms audit_gap
#print axioms fallbackPass
#print axioms fallback_iff
#print axioms needs_wire
#print axioms transferAtFailure
#print axioms transfer_exact
#print axioms no_body
#print axioms observed_transfer
#print axioms inspect_bound
#print axioms delivered_transfer
#print axioms observed_refusal
#print axioms observed_negative
#print axioms failed_row
#print axioms failed_price
#print axioms all_channels
#print axioms bareFailure
#print axioms exclusionTest
#print axioms cap_at
#print axioms paid_requires
#print axioms exclusion
#print axioms screen_excludes
#print axioms named_failure
#print axioms unreportable
#print axioms failed_review
#print axioms failed_mem
#print axioms small_exclusion
#print axioms boundary_145
#print axioms sample
#print axioms zeros32
#print axioms fixture_wire
#print axioms fixture_bounds
#print axioms fixture_reader
#print axioms blocked_admission
#print axioms fixtureId
#print axioms sampleHash
#print axioms sampleFiles
#print axioms fixture_cross
#print axioms fixture_damage
#print axioms fixture_paths
#print axioms fixture_cli
#print axioms fixture_omission

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseFailureSource
