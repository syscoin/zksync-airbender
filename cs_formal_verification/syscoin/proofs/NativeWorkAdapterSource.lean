import GuestABI
import GuestKeccak
import NativeReceipt
import NativeRoute
import NativeRouteIndex
import NativeRouteHistory
import NativeFinalizedSelectors
import NativeFinalizedABI
import NativeFinalizedAdapter
import NativeFinalizedRead
import NativeFinalizedImage
import NativeFinalizedPayload
import NativeFinalizedBatch
import NativeFinalizedLink
import NativeWorkFixedExecution
import NativeWorkBudgetProjection
import NativeWorkGuestPublication
import NativeWorkHistoryRead
import NativeWorkGuestInput
import NativeWorkOuterDelivery
import NativeWorkOuterSource
import NativeWorkSubmissionBinding
import NativeWorkSourceReadback
import NativeWorkSourceHistory
import NativeWorkSourceLiveIndex
import NativeWorkSourceReads
import NativeWorkSourceDecision
import NativeWorkSourceWire

/-!
FF09 v33. Lean 4.35.0. PR 7051d5d1567035cbf4e3880b0fe091664a27adcb.
Era 03ddca0860f8f40ffb3d527ec829ecce1b23354f, tree
1300097f02149a02e83c0c844f5792e0ba9216e2. Paths below are relative
to l1-contracts/contracts unless indicated. Sysgeth e0c5eb3a.

Direct sender frame -> BatchDecoder -> ExecutorFacet -> IVerifier ->
ZKsyncOSGkrVerifier -> proofReceipt.Run. Formalization of the selected
source branches with explicit observations. No compiled-code semantics,
gas sufficiency, state provenance or causal production claim.

The outer reader intentionally recognizes the normal sender envelope.
Its failure is outside this refinement, not necessarily a Solidity revert.
For the inner call the two dynamic offsets are followed independently,
including noncanonical offsets. Static returns use the first full word.
See NativeFinalizedImage.runtime, PCs 0x272..0x2dd and 0x22a..0x271
(offsets, lengths, array ends), 0x1e9..0x1f7 (STATICCALL, revert data),
0x30b..0x321 (bytes32), 0x21d (EQ), 0xdf (bool return). Unbounded
natural arithmetic models non-wrapping byte positions in realizable
calldata. No claim about reverts caused by memory or gas exhaustion.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.AdapterSource

open NativeChain.Boundary (Hash typed)
open V33.Guest (Buf Batch be keccak key outputStatement receiptId)
open V33.NativeRoute (Context View Index prior selected uint uint_bytes abiWords zero query query_bytes)
open V33.NativeRoute.Finalized (Address Scalar Scalars Stored Pending Deployment
  word scalar body dynamic proofOffset fits encode verifyId pop pop_iff readMany many_iff
  word_length sizes direct direct_shape method selector_arg
  boolWord bool_roundtrip parseBool runtime runtime_size runtime_check runtimeDigest
  keyMaterial key_bytes expectedVK wide widen fields tuple proofPayload proveCall
  payloadFrom intoStored packedOutput guestBatch eraInput era_statement
  server_statement projection eraCall era_calldata)
open SourceLiveIndex (Capture)
open SourceReads (Calls Observations)
open SourceHistory (Book Record)
open FixedExecution (Bound Engine)
open GuestPublication (Command)
open BudgetProjection (Evidence)
open SubmissionBinding (atHistory)

attribute [local irreducible] V33.Guest.keccak V33.Pinned.digest
  V33.NativeRoute.Release.output ReleaseStream.check ReleaseStream.readWire
  GuestPublication.replay GuestPublication.publication ReleaseReadback.model
  V33.NativeRoute.Finalized.decode V33.NativeRoute.Finalized.contract

/-! ## Two offsets relative to the ABI head

Each pointed-to array has its own count. A failed pop, truncated item,
offset outside the buffer or unsupported width produces no arguments.
readMany fails at the first absent word. No zero-extension of short data.
-/

variable {α : Type}

def offsets (bs : Buf) : Option (Nat × Nat) := do
  let a ← pop bs
  let b ← pop a.2
  some (a.1, b.1)

theorem read_offsets {a b : Nat} (ha : a < 256^32) (hb : b < 256^32) (rest : Buf) :
    offsets (word a ++ (word b ++ rest)) = some (a, b) := by
  unfold offsets
  refine Option.bind_eq_some_iff.mpr ⟨(a, word b ++ rest), pop_iff.mpr ⟨ha, rfl⟩, ?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨(b, rest), pop_iff.mpr ⟨hb, rfl⟩, rfl⟩

abbrev Reader (α : Type) := Nat → Buf → Option (α × Buf)

def arrayAt (read : Reader α) (bs : Buf) (off : Nat) : Option α :=
  if off < 2^64 then do
    let p ← pop (bs.drop off)
    if p.1 < 2^64 then (read p.1 p.2).map Prod.fst else none
  else none

theorem at_array (read : Reader α) {pre rest tail : Buf} {n off : Nat} {xs : α}
    (size : pre.length = off) (ho : off < 2^64) (hn : n < 2^64)
    (parsed : read n rest = some (xs, tail)) :
    arrayAt read (pre ++ (word n ++ rest)) off = some xs := by
  rw [arrayAt, ite_eq_left ho, List.drop_left' size]
  have fit : n < 256^32 := Nat.lt_trans hn (by decide)
  refine Option.bind_eq_some_iff.mpr ⟨(n, rest), pop_iff.mpr ⟨fit, rfl⟩, ?_⟩
  change (if n < 2^64 then (read n rest).map Prod.fst else none) = some xs
  rw [ite_eq_left hn, parsed, Option.map_some]

theorem at_words {pre : Buf} {off : Nat} (xs : Scalars) (tail : Buf)
    (len : pre.length = off) (ho : off < 2^64) (hn : xs.length < 2^64) :
    arrayAt readMany (pre ++ (dynamic xs ++ tail)) off = some xs := by
  rw [dynamic, List.append_assoc (word xs.length)]
  exact at_array readMany (tail := tail) len ho hn (many_iff.mpr ⟨rfl, rfl⟩)

def verifyArgs (msg : Buf) : Option (Scalars × Scalars) :=
  if msg.take 4 = verifyId then do
    let bs := msg.drop 4
    let p ← offsets bs
    let xs ← arrayAt readMany bs p.1
    let ys ← arrayAt readMany bs p.2
    some (xs, ys)
  else none

def inRange (xs ys : Scalars) : Prop :=
  xs.length < 2^64 ∧ ys.length < 2^64 ∧ proofOffset xs < 2^64

theorem range_fits {xs ys : Scalars} (ok : inRange xs ys) : fits xs ys :=
  ⟨Nat.lt_trans ok.1 (by decide), Nat.lt_trans ok.2.1 (by decide),
    Nat.lt_trans ok.2.2 (by decide)⟩

theorem verify_encode {xs ys : Scalars} (ok : inRange xs ys) (tail : Buf) :
    verifyArgs (encode xs ys ++ tail) = some (xs, ys) := by
  let a := word 64 ++ word (proofOffset xs)
  let bs := a ++ (dynamic xs ++ (dynamic ys ++ tail))
  have size : a.length = 64 := by simp [a]
  have frame : encode xs ys ++ tail = verifyId ++ bs := by
    simp only [encode, bs, a, List.append_assoc]
  have first : offsets bs = some (64, proofOffset xs) := by
    unfold bs a
    rw [List.append_assoc (word 64)]
    exact read_offsets (a := 64) (b := proofOffset xs) (by decide) (range_fits ok).2.2 _
  have left : arrayAt readMany bs 64 = some xs :=
    at_words xs (dynamic ys ++ tail) size (by decide) ok.1
  have right : arrayAt readMany bs (proofOffset xs) = some ys := by
    have n : (a ++ dynamic xs).length = proofOffset xs := by
      rw [List.length_append, size, proofOffset]
    have sub := at_words ys tail n ok.2.2 ok.2.1
    rw [List.append_assoc a] at sub
    exact sub
  have four : verifyId.length = 4 := rfl
  rw [frame, verifyArgs, List.take_left' four, List.drop_left' four, ite_eq_left rfl]
  refine Option.bind_eq_some_iff.mpr ⟨(64, proofOffset xs), first, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨xs, left, ?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨ys, right, rfl⟩

theorem verify_normal {xs ys : Scalars} (ok : inRange xs ys) :
    verifyArgs (encode xs ys) = some (xs, ys) := by
  simpa only [List.append_nil] using verify_encode ok []

theorem verify_direct (s : Hash) :
    verifyArgs (direct s) = some ([uint s], []) := by
  apply verify_normal
  unfold inRange
  rw [(sizes _).2.2, List.length_singleton, List.length_nil]
  decide

/-! ## Constructor, immutables and identity

ZKsyncOSGkrVerifier.sol 15-24,36-39. Read the getter's literal, then
compare the entire image including all three slots. Matching a digest
or a getter alone would not justify substituting this runtime.
-/

def construct (k : Hash) : Option Buf :=
  if List.ofFn k = List.ofFn zero then none else some (runtime k)

def verificationKey (k : Hash) := List.ofFn (keccak (word 0x67 ++ List.ofFn k))

def immutableKey (code : Buf) : Hash :=
  SourceHistory.unpack ((code.drop 72).take 32)

def identify (code : Buf) : Option Hash :=
  let k := immutableKey code
  if construct k = some code then some k else none

theorem immutable_runtime (k : Hash) : immutableKey (runtime k) = k := by
  let lead := be 32 0x608060405234801561000f575f5ffd5b506004361061003f575f3560e01c8063 ++
    be 32 0x7f429cba146100435780639e8945d21461007d578063b864f5a9146100cc575b ++
    be 8 0x5f5ffd5b61006a7f
  have len : lead.length = 72 := by simp [lead]
  have part : ∃ tail, runtime k = lead ++ (List.ofFn k ++ tail) := by
    unfold runtime lead
    simp only [List.append_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨rest, image⟩ := part
  rw [immutableKey, image, List.drop_left' len, List.take_left' List.length_ofFn,
    SourceHistory.unpack_encode]

attribute [local irreducible] runtime

theorem identify_iff {code : Buf} {k : Hash} :
    identify code = some k ↔ k ≠ zero ∧ code = runtime k := by
  unfold identify
  dsimp only
  constructor
  · intro seen
    split at seen
    · rename_i made
      have eq := Option.some.inj seen
      rw [eq, construct] at made
      split at made
      · contradiction
      · rename_i nz
        exact ⟨fun e => nz (congrArg List.ofFn e), (Option.some.inj made).symm⟩
    · contradiction
  · rintro ⟨nz, named⟩
    have diff : List.ofFn k ≠ List.ofFn zero :=
      fun e => nz (NativeChain.Boundary.ofFn_eq e)
    rw [named, immutable_runtime, construct, ite_eq_right diff, ite_eq_left rfl]

theorem release_key : key ≠ zero := by
  have unequal : key ⟨0, by decide⟩ ≠ zero ⟨0, by decide⟩ := by decide +kernel
  exact fun eq => unequal (congrFun eq _)

theorem release_image :
    identify (runtime key) = some key ∧ (runtime key).length = 856 ∧
    List.ofFn (keccak (runtime key)) = runtimeDigest ∧
    verificationKey key = expectedVK ∧ construct zero = none :=
  ⟨identify_iff.mpr ⟨release_key, rfl⟩, runtime_size, runtime_check, key_bytes,
    by rw [construct, ite_eq_left rfl]⟩

/-! ## Calls and returns

A reverted subcall carries its bytes. Missing or inconsistent evidence
has no EVM return status. In particular a failed database read can
produce a transient zero word and a latched context error. It cannot be
used as an observed, completed false. An inactive 0x67 is outside the
active hook model. No assumption is made about unrelated account code.
-/

inductive Reply where
  | returned (bytes : Buf)
  | reverted (bytes : Buf)
  | unresolved
  deriving DecidableEq

abbrev Static := Address → Buf → Reply

def packed : Option Bool → Reply
  | some b => .returned (boolWord b)
  | none => .unresolved

def indexReturn (q : Hash) : Reply → Reply
  | .returned raw =>
    if 32 ≤ raw.length then .returned (boolWord (decide (raw.take 32 = List.ofFn q)))
    else .reverted []
  | .reverted bytes => .reverted bytes
  | .unresolved => .unresolved

theorem short_receipt (q : Hash) {raw : Buf} (h : raw.length < 32) :
    indexReturn q (.returned raw) = .reverted [] := by
  rw [indexReturn, ite_eq_right (Nat.not_le_of_lt h)]

theorem receipt_word (q : Hash) {w : Buf} (size : w.length = 32) (tail : Buf) :
    indexReturn q (.returned (w ++ tail)) =
      .returned (boolWord (decide (w = List.ofFn q))) := by
  have bound : 32 ≤ (w ++ tail).length := by rw [List.length_append, size]; omega
  rw [indexReturn, ite_eq_left bound, List.take_left' size]

theorem receipt_exact (q : Hash) {raw : Buf} :
    indexReturn q (.returned raw) = .returned (boolWord true) ↔
      ∃ tail, raw = List.ofFn q ++ tail := by
  constructor
  · intro ok
    rw [indexReturn] at ok
    split at ok
    · have seen := congrArg parseBool (Reply.returned.inj ok)
      rw [(bool_roundtrip _).2, (bool_roundtrip true).2] at seen
      have eq := of_decide_eq_true (Option.some.inj seen)
      exact ⟨raw.drop 32, by rw [← eq, List.take_append_drop]⟩
    · contradiction
  · rintro ⟨tail, rfl⟩
    rw [receipt_word q List.length_ofFn]
    simp

/-- The normalization of a successful false at the caller is InvalidProof.
Solidity checks the first bool word for 0/1. Extra return data is unused.
The actual verifier always emits exactly one word on normal return. -/
inductive Verdict where
  | verified
  | invalidProof
  | badBool
  | reverted (bytes : Buf)
  | unresolved
  deriving DecidableEq

def finish : Reply → Verdict
  | .returned raw =>
    match parseBool (raw.take 32) with
    | some true => .verified
    | some false => .invalidProof
    | none => .badBool
  | .reverted raw => .reverted raw
  | .unresolved => .unresolved

def projectAnswer : Option Bool → Verdict
  | none => .unresolved
  | some true => .verified
  | some false => .invalidProof

theorem finish_word (b : Bool) (tail : Buf) :
    finish (.returned (boolWord b ++ tail)) = projectAnswer (some b) := by
  rw [finish, List.take_left' (bool_roundtrip b).1, (bool_roundtrip b).2]
  cases b <;> rfl

theorem finish_packed (answer : Option Bool) :
    finish (packed answer) = projectAnswer answer := by
  cases answer with
  | none => rfl
  | some b => simpa only [List.append_nil, packed] using finish_word b []

theorem malformed_bool {raw : Buf} (bad : raw.take 32 ≠ boolWord true)
    (other : raw.take 32 ≠ boolWord false) :
    finish (.returned raw) = .badBool := by
  simp only [finish, parseBool, beq_eq_false_iff_ne.mpr bad, beq_eq_false_iff_ne.mpr other,
    Bool.false_eq_true, ↓reduceIte]

theorem short_bool {raw : Buf} (h : raw.length < 32) :
    finish (.returned raw) = .badBool := by
  have bad (b : Bool) : raw.take 32 ≠ boolWord b := by
    intro eq
    have n := congrArg List.length eq
    rw [List.length_take, (bool_roundtrip b).1] at n
    omega
  exact malformed_bool (bad true) (bad false)

/-- ZKsyncOSGkrVerifier.sol 28-34. Absence of a request is the
short circuit, including a zero digest. No lookup is made in that case. -/
def request (k : Hash) : Scalars → Scalars → Option Hash
  | [s], [] =>
    let q := keccak (abiWords k s)
    if List.ofFn q = List.ofFn zero then none else some q
  | _, _ => none

def runArgs (k : Hash) (xs ys : Scalars) (call : Static) : Reply :=
  match request k xs ys with
  | none => .returned (boolWord false)
  | some q => indexReturn q (call 0x67 (method "receipt(bytes32)" ++ List.ofFn q))

def run (k : Hash) (msg : Buf) (call : Static) : Reply :=
  match verifyArgs msg with
  | none => .reverted []
  | some (xs, ys) => runArgs k xs ys call

theorem wrong_shape (k : Hash) (xs ys : Scalars) (call : Static)
    (wrong : xs.length ≠ 1 ∨ ys ≠ []) :
    runArgs k xs ys call = .returned (boolWord false) := by
  cases xs with
  | nil => cases ys <;> rfl
  | cons x rest =>
    cases rest with
    | cons y more => cases ys <;> rfl
    | nil =>
      cases ys with
      | nil => simp at wrong
      | cons y more => rfl

theorem request_iff {k q : Hash} {xs ys : Scalars} :
    request k xs ys = some q ↔
      ∃ s, xs = [s] ∧ ys = [] ∧ q = keccak (abiWords k s) ∧ q ≠ zero := by
  constructor
  · intro issued
    cases xs with
    | nil => cases ys <;> simp [request] at issued
    | cons s rest =>
      cases rest with
      | cons x more => cases ys <;> simp [request] at issued
      | nil =>
        cases ys with
        | cons x more => simp [request] at issued
        | nil =>
          change (if List.ofFn (keccak (abiWords k s)) = List.ofFn zero then none
            else some (keccak (abiWords k s))) = some q at issued
          split at issued
          · contradiction
          · rename_i nz
            have eq := Option.some.inj issued
            exact ⟨s, rfl, rfl, eq.symm, fun bad => nz (congrArg List.ofFn (eq.trans bad))⟩
  · rintro ⟨s, rfl, rfl, rfl, nz⟩
    have diff : List.ofFn (keccak (abiWords k s)) ≠ List.ofFn zero :=
      fun e => nz (NativeChain.Boundary.ofFn_eq e)
    exact ite_eq_right diff

/-- Keep the two matches separate. Neither a digest computation nor the
selector and callback on the other branch need to reduce in the kernel. -/
theorem no_request {k : Hash} {xs ys : Scalars} (call : Static)
    (h : request k xs ys = none) :
    runArgs k xs ys call = .returned (boolWord false) := by
  rw [runArgs, h]

theorem zero_request (k : Hash) (s : Scalar) (zeroID : keccak (abiWords k s) = zero) :
    request k [s] [] = none := by
  cases h : request k [s] [] with
  | none => rfl
  | some q =>
    obtain ⟨u, one, _, eq, nz⟩ := request_iff.mp h
    have us : u = s := (List.cons.inj one).1.symm
    have same := congrArg (fun w => keccak (abiWords k w)) us
    exact (nz (eq.trans (same.trans zeroID))).elim

theorem zero_short (k : Hash) (s : Scalar) (call : Static)
    (zeroID : keccak (abiWords k s) = zero) :
    runArgs k [s] [] call = .returned (boolWord false) :=
  no_request call (zero_request k s zeroID)

theorem run_decoded {msg : Buf} {xs ys : Scalars} (k : Hash) (call : Static)
    (h : verifyArgs msg = some (xs, ys)) : run k msg call = runArgs k xs ys call := by
  rw [run, h]

theorem normal_run {xs ys : Scalars} (ok : inRange xs ys) (k : Hash) (call : Static) :
    run k (encode xs ys) call = runArgs k xs ys call :=
  run_decoded k call (verify_normal ok)

theorem exact_echo (q : Hash) (r : Reply) :
    finish (indexReturn q r) = .verified ↔
      ∃ tail, r = .returned (List.ofFn q ++ tail) := by
  cases r with
  | reverted b => simp [indexReturn, finish]
  | unresolved => simp [indexReturn, finish]
  | returned raw =>
    constructor
    · intro h
      have pass : indexReturn q (.returned raw) = .returned (boolWord true) := by
        rw [indexReturn] at h ⊢
        split
        · rename_i enough
          rw [ite_eq_left enough] at h
          cases eq : decide (raw.take 32 = List.ofFn q) with
          | false =>
            rw [eq] at h
            change finish (packed (some false)) = .verified at h
            rw [finish_packed, projectAnswer] at h
            contradiction
          | true => rfl
        · rename_i short
          rw [ite_eq_right short, finish] at h
          contradiction
      obtain ⟨tail, bytes⟩ := (receipt_exact q).mp pass
      exact ⟨tail, congrArg Reply.returned bytes⟩
    · rintro ⟨tail, eq⟩
      rw [eq, receipt_word q List.length_ofFn, decide_eq_true (Eq.refl (List.ofFn q))]
      exact finish_packed (some true)

theorem accepted_args (k : Hash) (xs ys : Scalars) (call : Static) :
    finish (runArgs k xs ys call) = .verified ↔
      ∃ q, request k xs ys = some q ∧
        ∃ tail, call 0x67 (query q) = .returned (List.ofFn q ++ tail) := by
  unfold runArgs
  cases seen : request k xs ys with
  | none =>
    have no : finish (.returned (boolWord false)) = .invalidProof := finish_packed (some false)
    simp [no]
  | some q =>
    change finish (indexReturn q (call 0x67 (method "receipt(bytes32)" ++ List.ofFn q))) =
      .verified ↔ _
    rw [selector_arg, exact_echo]
    constructor
    · exact fun h => ⟨q, rfl, h⟩
    · rintro ⟨y, eq, rest⟩
      have same := Option.some.inj eq
      subst y
      exact rest

/-! ## Sysgeth callback refinement for all observation lists

core/vm/contracts.go 225-238,1242-1260, core/evm.go 77-90,
core/execution_context.go 159-166 and core/state_processor.go 58-65.
lookupCall checks activation, 0x67, 36 bytes and big-endian selector
before reading the typed storage entry. A valid miss returns 32 zeros.
A missing callback or a failed context has no usable answer.
-/

def observed (c : Capture) (tx : Context) (calls : Calls) : Static :=
  fun addr input =>
    match SourceDecision.lookupCall c (prior tx) tx.active addr input calls with
    | none => .unresolved
    | some false => .returned (List.ofFn zero)
    | some true => .returned (input.drop 4)

theorem not_a_lookup (c : Capture) (tx : Context) (calls : Calls) (a : Address) (msg : Buf)
    (bad : tx.active = false ∨ a ≠ 0x67 ∨ msg.length ≠ 36 ∨
      msg.take 4 ≠ V33.NativeRoute.selector) :
    observed c tx calls a msg = .unresolved := by
  rw [observed, SourceDecision.lookupCall, ite_eq_left bad]

theorem observed_echo (c : Capture) (tx : Context) (calls : Calls) (q : Hash)
    (nz : List.ofFn q ≠ List.ofFn zero) :
    indexReturn q (observed c tx calls 0x67 (query q)) =
      packed (SourceDecision.lookupCall c (prior tx) tx.active 0x67 (query q) calls) := by
  unfold observed
  cases SourceDecision.lookupCall c (prior tx) tx.active 0x67 (query q) calls with
  | none => rfl
  | some hit =>
    cases hit with
    | false =>
      have a := receipt_word q (w := List.ofFn zero) List.length_ofFn []
      rw [List.append_nil, decide_eq_false (Ne.symm nz)] at a
      exact a
    | true =>
      have a := receipt_word q (w := List.ofFn q) List.length_ofFn []
      rw [List.append_nil, decide_eq_true (Eq.refl (List.ofFn q))] at a
      rw [(query_bytes q).2.2.1]
      exact a

theorem dispatch_all (c : Capture) (tx : Context) (calls : Calls) (xs ys : Scalars) :
    runArgs key xs ys (observed c tx calls) =
      packed (SourceDecision.dispatch c (prior tx) tx.active xs ys calls) := by
  cases xs with
  | nil => cases ys <;> rfl
  | cons s rest =>
    cases rest with
    | cons x more => cases ys <;> rfl
    | nil =>
      cases ys with
      | cons y more => rfl
      | nil =>
        let q := keccak (abiWords key s)
        by_cases z : List.ofFn q = List.ofFn zero
        · rw [zero_short key s _ (NativeChain.Boundary.ofFn_eq z)]
          change Reply.returned (boolWord false) = packed (if List.ofFn q = List.ofFn zero
            then some false else SourceDecision.lookupCall c (prior tx) tx.active 0x67 (query q) calls)
          have short : (if List.ofFn q = List.ofFn zero then some false
              else SourceDecision.lookupCall c (prior tx) tx.active 0x67 (query q) calls) =
              some false := ite_eq_left z
          exact (congrArg packed short).symm
        · have asked : request key [s] [] = some q :=
            request_iff.mpr ⟨s, rfl, rfl, rfl, fun e => z (congrArg List.ofFn e)⟩
          rw [runArgs, asked]
          change indexReturn q (observed c tx calls 0x67 (method "receipt(bytes32)" ++
            List.ofFn q)) = packed (if List.ofFn q = List.ofFn zero then some false
              else SourceDecision.lookupCall c (prior tx) tx.active 0x67 (query q) calls)
          rw [selector_arg, ite_eq_right z]
          exact observed_echo c tx calls q z

theorem direct_all (c : Capture) (tx : Context) (calls : Calls) (s : Hash) :
    run key (direct s) (observed c tx calls) =
      packed (SourceDecision.adapter c (prior tx) tx.active (direct s) calls) := by
  rw [run, verify_direct, SourceDecision.adapter, (direct_shape s).2.2, Option.bind_some]
  exact dispatch_all c tx calls [uint s] []

theorem normal_all (c : Capture) (tx : Context) (calls : Calls)
    {xs ys : Scalars} (ok : inRange xs ys) :
    run key (encode xs ys) (observed c tx calls) =
      packed (SourceDecision.adapter c (prior tx) tx.active (encode xs ys) calls) := by
  have canonical : V33.NativeRoute.Finalized.decode (encode xs ys) = some (xs, ys) :=
    V33.NativeRoute.Finalized.decode_iff.mpr ⟨range_fits ok, rfl⟩
  rw [normal_run ok, SourceDecision.adapter, canonical, Option.bind_some]
  exact dispatch_all c tx calls xs ys

/-! ## BatchDecoder and StoredBatchHashing

IExecutor.sol 54-78. Keep all nine ABI words, including the full uint256
L1 count. Only the batch number and repeated-storage index are uint64.
The narrower host Stored record is used only for the concrete sender.
BatchDecoder.sol 25,180-199,211-241 indexes byte 0 before checking
version 1, decodes the tail with two relative offsets and checks only
the first and last numbers. No interior adjacency test is added.
-/

structure Info where
  number : Scalar
  state : Scalar
  repeated : Scalar
  l1 : Scalar
  priority : Scalar
  dependencies : Scalar
  logs : Scalar
  timestamp : Scalar
  commitment : Scalar
  deriving DecidableEq

def Info.words (b : Info) : Scalars :=
  [b.number, b.state, b.repeated, b.l1, b.priority, b.dependencies,
    b.logs, b.timestamp, b.commitment]

def Info.legacy (b : Info) : Scalars :=
  [b.number, b.state, b.repeated, b.l1, b.priority, b.logs, b.timestamp, b.commitment]

def Info.digest (b : Info) := List.ofFn (keccak (body b.words))
def Info.oldDigest (b : Info) := List.ofFn (keccak (body b.legacy))

def ofStored (s : Stored) : Info :=
  ⟨wide s.number, uint s.state, 0, wide s.l1, uint s.priority, uint s.dependencies,
    uint s.logs, 0, uint s.commitment⟩

theorem stored_encodings (s : Stored) :
    (ofStored s).words = fields s ∧
    (body (ofStored s).words).length = 288 ∧
    (body (ofStored s).legacy).length = 256 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [(sizes _).1]
    rfl
  · rw [(sizes _).1]
    rfl

def readInfo (bs : Buf) : Option (Info × Buf) := do
  let p ← readMany 9 bs
  match p.1 with
  | [n, s, i, l, pr, d, logs, ts, out] =>
    if n.toNat < 2^64 ∧ i.toNat < 2^64 then
      some (⟨n, s, i, l, pr, d, logs, ts, out⟩, p.2)
    else none
  | _ => none

def readInfos : Reader (List Info)
  | 0, bs => some ([], bs)
  | n+1, bs => do
    let b ← readInfo bs
    let t ← readInfos n b.2
    some (b.1 :: t.1, t.2)

theorem read_stored (s : Stored) (rest : Buf) :
    readInfo (body (fields s) ++ rest) = some (ofStored s, rest) := by
  have h : (wide s.number).toNat < 2^64 := by rw [widen]; exact s.number.isLt
  unfold readInfo
  refine Option.bind_eq_some_iff.mpr ⟨(fields s, rest), many_iff.mpr ⟨rfl, rfl⟩, ?_⟩
  change (if (wide s.number).toNat < 2^64 ∧ (0 : Scalar).toNat < 2^64
    then some (ofStored s, rest) else none) = _
  exact ite_eq_left ⟨h, by decide⟩

theorem read_single (s : Stored) (rest : Buf) :
    readInfos 1 (body (fields s) ++ rest) = some ([ofStored s], rest) := by
  rw [readInfos]
  refine Option.bind_eq_some_iff.mpr ⟨(ofStored s, rest), read_stored s rest, ?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨([], rest), rfl, rfl⟩

structure Data where
  prev : Info
  batches : List Info
  proof : Scalars
  deriving DecidableEq

def decodeTail (raw : Buf) : Option Data := do
  let prev ← readInfo raw
  let p ← offsets prev.2
  let batches ← arrayAt readInfos raw p.1
  let proof ← arrayAt readMany raw p.2
  some ⟨prev.1, batches, proof⟩

def single (old next : Stored) : Data := ⟨ofStored old, [ofStored next], []⟩

theorem body_append (xs ys : Scalars) : body (xs ++ ys) = body xs ++ body ys :=
  List.flatMap_append

def heads (old : Stored) := body (fields old) ++ (word 352 ++ word 672)

theorem head_size (old : Stored) : (heads old).length = 352 := by
  have n : (body (fields old)).length = 288 := (stored_encodings old).2.1
  rw [heads, List.length_append, n, List.length_append, word_length, word_length]

theorem tuple_layout (old next : Stored) :
    body (tuple old next) =
      heads old ++ (word 1 ++ (body (fields next) ++ word 0)) := by
  have middle : body [11*32, 21*32, 1] = word 352 ++ (word 672 ++ word 1) := by
    change scalar (11*32) ++ (scalar (21*32) ++ (scalar 1 ++ [])) = _
    rewrite [List.append_nil]
    rfl
  have last : body [0] = word 0 := by
    change scalar 0 ++ [] = _
    rewrite [List.append_nil]
    rfl
  simp only [tuple, body_append, middle, last, heads, List.append_assoc]

theorem decode_tuple (old next : Stored) :
    decodeTail (body (tuple old next)) = some (single old next) := by
  let tail := word 1 ++ (body (fields next) ++ word 0)
  let rest := word 352 ++ (word 672 ++ tail)
  let raw := body (tuple old next)
  have layout : raw = heads old ++ tail := tuple_layout old next
  have start : readInfo raw = some (ofStored old, rest) := by
    rw [layout, heads, List.append_assoc, List.append_assoc (word 352)]
    exact read_stored old rest
  have positions : offsets rest = some (352, 672) :=
    read_offsets (a := 352) (b := 672) (by decide) (by decide) tail
  have batches : arrayAt readInfos raw 352 = some [ofStored next] := by
    rw [layout]
    exact at_array readInfos (n := 1) (head_size old) (by decide) (by decide)
      (read_single next (word 0))
  have proof : arrayAt readMany raw 672 = some [] := by
    let front := heads old ++ (word 1 ++ body (fields next))
    have sz : front.length = 672 := by
      have n : (body (fields next)).length = 288 := (stored_encodings next).2.1
      unfold front
      rw [List.length_append, head_size, List.length_append, word_length, n]
    have split : raw = front ++ (word 0 ++ []) := by
      rw [layout]
      simp only [front, tail, List.append_nil, List.append_assoc]
    rw [split]
    exact at_array readMany (n := 0) (tail := []) sz (by decide) (by decide) rfl
  unfold decodeTail
  refine Option.bind_eq_some_iff.mpr ⟨(ofStored old, rest), start, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(352, 672), positions, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨[ofStored next], batches, ?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨[], proof, rfl⟩

inductive Stop where
  | uninitialized
  | reentrant
  | unauthorized
  | notSettlement
  | emptyPanic
  | unsupported
  | malformed
  | emptyData
  | wrongBounds
  | previousHash
  | currentHash
  | aboveCommitted
  | oneBatch
  deriving DecidableEq

def bounds (lo hi : Scalar) (x : Data) : Except Stop Data :=
  match x.batches with
  | [] => .error .emptyData
  | b :: bs =>
    if b.number = lo ∧ (bs.getLast?.getD b).number = hi then .ok x
    else .error .wrongBounds

def proofData (lo hi : Scalar) : Buf → Except Stop Data
  | [] => .error .emptyPanic
  | v :: raw =>
    if v = 1 then
      match decodeTail raw with
      | none => .error .malformed
      | some x => bounds lo hi x
    else .error .unsupported

theorem proof_data (lo hi : Scalar) (old next : Stored) :
    proofData lo hi (proofPayload old next) =
      if wide next.number = lo ∧ wide next.number = hi then .ok (single old next)
      else .error .wrongBounds := by
  rewrite [proofPayload, proofData, ite_eq_left rfl, decode_tuple]
  rfl

/-- The ignored address in Executor.sol 204 is checked here solely
as part of recognizing the sender's exact frame. -/
def outer (d : Address) (lo hi : Scalar) (msg : Buf) : Option (Except Stop Data) :=
  (payloadFrom d lo hi msg).map (proofData lo hi)

theorem outer_call (d : Address) (old next : Stored) :
    outer d (wide next.number) (wide next.number) (proveCall d old next) =
      some (.ok (single old next)) := by
  rw [outer, V33.NativeRoute.Finalized.envelope d old next, Option.map_some, proof_data,
    ite_eq_left (And.intro (Eq.refl (wide next.number)) (Eq.refl (wide next.number)))]

/-! ## ExecutorFacet control flow

common/ReentrancyGuard.sol 72-98, ZKChainBase.sol 89-96,155-160,
216-222,235-252. Slot values and sender are observations at execution.
Executor.sol 203-303, common/Config.sol 70,151. The field types are
from ZKChainStorage.sol, including uint256 chainId and both counters.
The two pubdata modes have values 0 and 1 (system-contracts Constants).
Only the non-OS branch shifts. The OS branch feeds the entire uint256.
-/

structure State where
  lock : Scalar
  sender : Address
  priority : Bool
  permissionless : Address
  validators : Address → Bool
  settlement : Address
  verified : Scalar
  committed : Scalar
  cached : Scalar → Buf
  os : Bool
  chain : Scalar
  gas : BitVec 64
  logsOnly : Bool
  verifier : Address

def authorized (s : State) : Bool :=
  if s.priority then decide (s.sender = s.permissionless) else s.validators s.sender

def access (s : State) : Option Stop :=
  if s.lock = 0 then some .uninitialized
  else if s.lock ≠ 1 then some .reentrant
  else if authorized s = false then some .unauthorized
  else if s.settlement ≠ 0 then some .notSettlement
  else none

theorem access_iff (s : State) :
    access s = none ↔ s.lock = 1 ∧ authorized s = true ∧ s.settlement = 0 := by
  constructor
  · intro ok
    unfold access at ok
    split at ok
    · contradiction
    · split at ok
      · contradiction
      · rename_i one
        split at ok
        · contradiction
        · rename_i allowed
          split at ok
          · contradiction
          · rename_i sl
            refine ⟨Decidable.byContradiction one, ?_, Decidable.byContradiction sl⟩
            cases value : authorized s with
            | false => exact (allowed value).elim
            | true => rfl
  · rintro ⟨one, yes, sl⟩
    simp [access, one, yes, sl]

def effectiveGas (s : State) : Scalar := if s.gas = 0 then 2^24 else wide s.gas

def publicWord (s : State) (prev b : Info) : Scalar :=
  if s.os then
    eraInput s.chain (effectiveGas s) (if s.logsOnly then 1 else 0)
      ⟨prev.state, b.state, b.commitment⟩
  else (uint (keccak (scalar prev.commitment ++ scalar b.commitment))) >>> 32

def inputs (s : State) : Info → List Info → Scalars
  | _, [] => []
  | prev, b :: bs => publicWord s prev b :: inputs s b bs

theorem inputs_size (s : State) (prev : Info) (bs : List Info) :
    (inputs s prev bs).length = bs.length := by
  induction bs generalizing prev with
  | nil => rfl
  | cons b bs ih => rw [inputs, List.length_cons, ih, List.length_cons]

/-- UncheckedMath.uncheckedInc wraps in uint256. Each current lookup is
at the incremented counter. Only the previous slot accepts the 8-word hash.
The two pure projections here factor the loop into reads and input words. -/
def current (s : State) : Scalar → List Info → Option Scalar
  | n, [] => some n
  | n, b :: bs =>
    if s.cached (n + 1) = b.digest then current s (n + 1) bs else none

def previous (s : State) (b : Info) : Bool :=
  decide (s.cached s.verified = b.digest ∨ s.cached s.verified = b.oldDigest)

inductive Phase where
  | outside
  | stopped (why : Stop)
  | send (target : Address) (counter : Scalar) (xs proof : Scalars)
  deriving DecidableEq

def schedule (s : State) (d : Data) : Phase :=
  if previous s d.prev then
    match current s s.verified d.batches with
    | none => .stopped .currentHash
    | some n =>
      if ¬ n ≤ s.committed then .stopped .aboveCommitted
      else if s.os = false ∧ d.batches.length ≠ 1 then .stopped .oneBatch
      else .send s.verifier n (inputs s d.prev d.batches) d.proof
  else .stopped .previousHash

def enter (s : State) (d : Address) (lo hi : Scalar) (msg : Buf) : Phase :=
  match payloadFrom d lo hi msg with
  | none => .outside
  | some payload =>
    match access s with
    | some failure => .stopped failure
    | none =>
      match proofData lo hi payload with
      | .error failure => .stopped failure
      | .ok data => schedule s data

theorem schedule_send {s : State} {data : Data} {addr : Address} {n : Scalar}
    {xs ys : Scalars} (ok : schedule s data = .send addr n xs ys) :
    addr = s.verifier ∧ previous s data.prev = true ∧
    current s s.verified data.batches = some n ∧ n ≤ s.committed ∧
    (s.os = false → data.batches.length = 1) ∧
    xs = inputs s data.prev data.batches ∧ ys = data.proof := by
  unfold schedule at ok
  split at ok
  · rename_i prev
    cases seq : current s s.verified data.batches with
    | none => rw [seq] at ok; contradiction
    | some i =>
      rw [seq] at ok
      change (if ¬ i ≤ s.committed then Phase.stopped .aboveCommitted
        else if s.os = false ∧ data.batches.length ≠ 1 then .stopped .oneBatch
        else .send s.verifier i (inputs s data.prev data.batches) data.proof) = _ at ok
      split at ok
      · contradiction
      · rename_i le
        split at ok
        · contradiction
        · rename_i allowed
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Phase.send.inj ok
          refine ⟨rfl, prev, ?_, Decidable.byContradiction le, ?_, rfl, rfl⟩
          · rfl
          · exact fun era => Decidable.byContradiction (fun ne => allowed ⟨era, ne⟩)
  · contradiction

theorem one_required {s : State} {data : Data} {addr : Address} {n : Scalar}
    {xs ys : Scalars} (sent : schedule s data = .send addr n xs ys)
    {k : Hash} {call : Static} (within : inRange xs ys)
    (success : finish (run k (encode xs ys) call) = .verified) :
    data.batches.length = 1 ∧ data.proof = [] ∧
      ∃ q, q ≠ zero ∧ ∃ tail, call 0x67 (query q) = .returned (List.ofFn q ++ tail) := by
  obtain ⟨_, _, _, _, _, ins, proof⟩ := schedule_send sent
  rw [normal_run within] at success
  obtain ⟨q, ask, echo⟩ := (accepted_args k xs ys call).mp success
  obtain ⟨_, shape, empty, _, nz⟩ := request_iff.mp ask
  refine ⟨?_, proof.symm.trans empty, q, nz, echo⟩
  rw [← inputs_size s data.prev data.batches, ← ins, shape, List.length_singleton]

/-- These are concrete reads, including the actual stored values in
the two slots. There is no assumed verifier answer or call shape. -/
def slots (s : State) (old next : Stored) : Bool :=
  decide (s.lock = 1 ∧ authorized s = true ∧ s.settlement = 0 ∧
    (s.cached s.verified = (ofStored old).digest ∨
      s.cached s.verified = (ofStored old).oldDigest) ∧
    s.cached (s.verified + 1) = (ofStored next).digest ∧
    s.verified + 1 ≤ s.committed)

theorem single_entry (s : State) (d : Address) (old next : Stored) :
    enter s d (wide next.number) (wide next.number) (proveCall d old next) =
      match access s with
      | some why => Phase.stopped why
      | none => schedule s (single old next) := by
  have framed := V33.NativeRoute.Finalized.envelope d old next
  have good : proofData (wide next.number) (wide next.number) (proofPayload old next) =
      .ok (single old next) := by
    rw [proof_data, ite_eq_left (And.intro (Eq.refl (wide next.number)) (Eq.refl (wide next.number)))]
  cases gate : access s with
  | none => simp only [enter, framed, gate, good]
  | some why => simp only [enter, framed, gate]

theorem schedule_ok (s : State) (data : Data) (n : Scalar)
    (prev : previous s data.prev = true)
    (seq : current s s.verified data.batches = some n)
    (le : n ≤ s.committed) (allowed : ¬ (s.os = false ∧ data.batches.length ≠ 1)) :
    schedule s data = .send s.verifier n (inputs s data.prev data.batches) data.proof := by
  rw [schedule, ite_eq_left prev, seq]
  change (if ¬ n ≤ s.committed then Phase.stopped .aboveCommitted
    else if s.os = false ∧ data.batches.length ≠ 1 then .stopped .oneBatch
    else .send s.verifier n (inputs s data.prev data.batches) data.proof) = _
  have notOver : ¬ ¬ n ≤ s.committed := fun h => h le
  rw [ite_eq_right notOver, ite_eq_right allowed]

theorem single_iff (s : State) (d : Address) (old next : Stored) :
    enter s d (wide next.number) (wide next.number) (proveCall d old next) =
      .send s.verifier (s.verified + 1) [publicWord s (ofStored old) (ofStored next)] [] ↔
      slots s old next = true := by
  rw [single_entry s d old next, slots, decide_eq_true_eq]
  constructor
  · intro ok
    cases gate : access s with
    | some why => rw [gate] at ok; contradiction
    | none =>
      rw [gate] at ok
      change schedule s (single old next) = Phase.send s.verifier (s.verified + 1)
        [publicWord s (ofStored old) (ofStored next)] [] at ok
      obtain ⟨_, prev, seq, le, _⟩ := schedule_send ok
      obtain ⟨lock, auth, sl⟩ := (access_iff s).mp gate
      change current s s.verified [ofStored next] = _ at seq
      rw [current] at seq
      split at seq
      · rename_i hit
        exact ⟨lock, auth, sl, of_decide_eq_true prev, hit, le⟩
      · contradiction
  · rintro ⟨lock, auth, sl, prev, hit, le⟩
    rw [(access_iff s).mpr ⟨lock, auth, sl⟩]
    have oldOK : previous s (ofStored old) = true := decide_eq_true prev
    have seq : current s s.verified [ofStored next] = some (s.verified + 1) := by
      rw [current, ite_eq_left hit, current]
    exact schedule_ok s (single old next) (s.verified + 1) oldOK seq le (fun h => h.2 rfl)

/-! ## Specialize from independent execution reads

Do not replace the live OS flag, target or settings by deployment-script
intent. Storage gas 0 and explicit 2^24 both give the release value.
The verified counter comparison below is sender/history consistency,
not an extra Solidity comparison with prevBatch.batchNumber.
-/

def profile (s : State) (a : Deployment) : Bool :=
  decide (s.os = true ∧ s.chain = 5757 ∧ (s.gas = 0 ∨ s.gas = 16777216) ∧
    s.logsOnly = false ∧ s.verifier = a.adapter)

theorem profile_fields {s : State} {a : Deployment} (p : profile s a = true) :
    s.os = true ∧ s.chain = 5757 ∧ effectiveGas s = 2^24 ∧ s.logsOnly = false ∧
    s.verifier = a.adapter := by
  unfold profile at p
  obtain ⟨os, chain, gas, mode, target⟩ := of_decide_eq_true p
  refine ⟨os, chain, ?_, mode, target⟩
  rcases gas with z | cap
  · rw [effectiveGas, ite_eq_left z]
  · rw [effectiveGas, cap]
    decide

theorem normal_word {s : State} {a : Deployment} (p : profile s a = true)
    (old : Stored) (pending : Pending) :
    publicWord s (ofStored old) (ofStored (intoStored pending)) =
      uint (outputStatement (guestBatch old pending)) := by
  obtain ⟨os, chain, gas, mode, _⟩ := profile_fields p
  rw [publicWord, ite_eq_left os, chain, gas, mode]
  exact (era_statement old pending).trans (congrArg uint (server_statement old pending))

theorem next_number {old : Stored} {pending : Pending}
    (seq : old.number.toNat + 1 = pending.number.toNat) :
    wide old.number + 1 = wide pending.number := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_add, widen, widen]
  have one : (1 : Scalar).toNat = 1 := by decide
  have fit : pending.number.toNat < 2^256 := Nat.lt_trans pending.number.isLt (by decide)
  rw [one, seq, Nat.mod_eq_of_lt fit]

def site (s : State) (t : HistoryRead.Runtime) : Phase :=
  enter s t.addresses.diamond (wide t.pending.number) (wide t.pending.number) t.calldata

def ready (s : State) (t : HistoryRead.Runtime) : Bool :=
  profile s t.addresses && decide (s.verified = wide t.old.number) &&
  slots s t.old (intoStored t.pending)

theorem ready_parts {s : State} {t : HistoryRead.Runtime} (ok : ready s t = true) :
    profile s t.addresses = true ∧ s.verified = wide t.old.number ∧
    slots s t.old (intoStored t.pending) = true := by
  unfold ready at ok
  obtain ⟨both, cells⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p, i⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨p, of_decide_eq_true i, cells⟩

/-- Specialize the number projection once, before referring to the
observed calldata. Keep the full ABI on both sides of the equality. -/
theorem pending_call (d : Address) (old : Stored) (p : Pending) :
    outer d (wide p.number) (wide p.number) (proveCall d old (intoStored p)) =
      some (.ok (single old (intoStored p))) :=
  outer_call d old (intoStored p)

theorem pending_send (s : State) (a : Deployment) (old : Stored) (p : Pending)
    (prof : profile s a = true) (index : s.verified = wide old.number)
    (cells : slots s old (intoStored p) = true)
    (seq : old.number.toNat + 1 = p.number.toNat) :
    enter s a.diamond (wide p.number) (wide p.number) (proveCall a.diamond old (intoStored p)) =
      .send a.adapter (wide p.number) [uint (outputStatement (guestBatch old p))] [] := by
  have sent : enter s a.diamond (wide p.number) (wide p.number)
      (proveCall a.diamond old (intoStored p)) =
      .send s.verifier (s.verified + 1) [publicWord s (ofStored old) (ofStored (intoStored p))] [] :=
    (single_iff s a.diamond old (intoStored p)).mpr cells
  rw [(profile_fields prof).2.2.2.2, index, next_number (old := old) (pending := p) seq,
    normal_word prof old p] at sent
  exact sent

theorem normal_site {s : State} {t : HistoryRead.Runtime} {batch : Batch}
    {g : GuestInput.Data} (state : ready s t = true)
    (bound : HistoryRead.batchOK g t batch = true) :
    site s t = .send t.addresses.adapter (wide t.pending.number)
      [uint (outputStatement batch)] [] ∧
    t.calldata.length = 900 ∧
    outer t.addresses.diamond (wide t.pending.number) (wide t.pending.number) t.calldata =
      some (.ok (single t.old (intoStored t.pending))) ∧
    eraCall t.addresses.diamond (wide t.pending.number) (wide t.pending.number) t.calldata =
      some (direct (outputStatement batch)) := by
  obtain ⟨p, index, slotsOK⟩ := ready_parts state
  obtain ⟨_, _, _, _, _, _, eligible, encoded, _, _, same⟩ := HistoryRead.batch bound
  have sent := pending_send s t.addresses t.old t.pending p index slotsOK eligible.2
  have frame := pending_call t.addresses.diamond t.old t.pending
  have args := era_calldata t.addresses.diamond t.old t.pending
  rw [← same] at sent args
  let n := wide t.pending.number
  exact ⟨(congrArg (enter s t.addresses.diamond n n) encoded).trans sent,
    (congrArg List.length encoded).trans
      (V33.NativeRoute.Finalized.total t.addresses.diamond t.old (intoStored t.pending)),
    (congrArg (outer t.addresses.diamond n n) encoded).trans frame,
    (congrArg (eraCall t.addresses.diamond n n) encoded).trans args⟩

/-- The public input has no final shift. Re-encoding follows both
dynamic pointers. The argument of receipt has no storage tag. -/
theorem normal_bytes (batch : Batch) :
    let h := outputStatement batch
    let q := receiptId batch
    encode [uint h] [] =
      [0xb8, 0x64, 0xf5, 0xa9] ++ (word 64 ++ (word 128 ++
        (word 1 ++ (List.ofFn h ++ word 0)))) ∧
    (direct h).length = 164 ∧
    verifyArgs (direct h) = some ([uint h], []) ∧
    abiWords key (uint h) = V33.Guest.queryBytes batch ∧
    (abiWords key (uint h)).length = 64 ∧
    method "receipt(bytes32)" ++ List.ofFn q = query q ∧
    (query q).length = 36 ∧ (query q).drop 4 = List.ofFn q ∧
    2 :: (query q).drop 4 = typed q := by
  intro h q
  have bytes : abiWords key (uint h) = V33.Guest.queryBytes batch := by
    rewrite [abiWords, uint_bytes]
    rfl
  obtain ⟨len, _, bare, tagged⟩ := query_bytes q
  refine ⟨(direct_shape h).1, (direct_shape h).2.1, verify_direct h,
    bytes, ?_, selector_arg q, len, bare, tagged⟩
  rw [bytes, V33.Guest.queryBytes, List.length_append, List.length_ofFn, List.length_ofFn]

/-- Preserve the stage of a failure. An unrecognized image is outside
the source comparison even if it would return an ABI boolean. -/
inductive Result where
  | outside
  | stopped (why : Stop)
  | unknownCode (addr : Address)
  | called (target : Address) (proposed : Scalar) (msg : Buf) (reply : Reply)
  deriving DecidableEq

abbrev Code := Address → Option Buf

def evaluate (code : Code) (call : Static) : Phase → Result
  | .outside => .outside
  | .stopped why => .stopped why
  | .send addr n xs ys =>
    match (code addr).bind identify with
    | none => .unknownCode addr
    | some k =>
      let msg := encode xs ys
      .called addr n msg (run k msg call)

/-- Logical post-state of the source region assuming completion of
the event and store. Missing observations have no known post-state. -/
def after (before : Scalar) : Result → Option Scalar
  | .outside | .unknownCode _ => none
  | .stopped _ => some before
  | .called _ n _ r =>
    match finish r with
    | .verified => some n
    | .unresolved => none
    | _ => some before

theorem rollback (before n : Scalar) (toAddr : Address) (msg reason : Buf) :
    after before (.called toAddr n msg (.returned (boolWord false))) = some before ∧
    after before (.called toAddr n msg (.reverted reason)) = some before ∧
    after before (.called toAddr n msg .unresolved) = none := by
  have no : finish (.returned (boolWord false)) = .invalidProof := finish_packed (some false)
  refine ⟨?_, rfl, rfl⟩
  rw [after, no]

theorem post (before n : Scalar) (addr : Address) (msg : Buf) (ans : Option Bool) :
    after before (.called addr n msg (packed ans)) =
      ans.map (fun b => if b then n else before) := by
  rw [after, finish_packed]
  cases ans with
  | none => rfl
  | some b => cases b <;> rfl

/-- Even before a successful decision or history, the call is derived
from the submitted frame, the cached slots and the executable code. -/
theorem normal_execution {s : State} {t : HistoryRead.Runtime} {batch : Batch}
    {g : GuestInput.Data} {code : Code}
    (state : ready s t = true) (bound : HistoryRead.batchOK g t batch = true)
    (image : code t.addresses.adapter = some (runtime key))
    (c : Capture) (tx : Context) (calls : Calls) :
    evaluate code (observed c tx calls) (site s t) =
      .called t.addresses.adapter (wide t.pending.number) (direct (outputStatement batch))
        (packed (SourceDecision.adapter c (prior tx) tx.active (direct (outputStatement batch)) calls)) := by
  rw [(normal_site state bound).1, evaluate, image, Option.bind_some, release_image.1]
  change Result.called _ _ (direct (outputStatement batch))
    (run key (direct (outputStatement batch)) (observed c tx calls)) = _
  rw [direct_all]

/-! ## Join to the checked release without assuming an EVM answer

The independent arrays of observations are kept separate. In particular,
code comes from the selected view while execution reads the transaction's
parent. Using that code at the call site requires the usual same-code
provenance. The binding below quantifies over every callback sequence.
-/

section Joined

variable {U B K A D : Type} {bits : Nat} {env : V33.NativeRoute.History.Policy}
  {book : Book} {a : Record} {fork : Option Nat} {r : SourceWire.Request}
  {v : SourceWire.Decoded} {log : SourceReadback.Log} {qs : List (Command U)}
  {b : Bound U} {m : Engine B K A} {ev : Evidence D} {c : Capture}
  {db : Index} {row : SubmissionBinding.Row U D}
  {obs : Observations} {calls : Calls} {s : State}

variable [DecidableEq U]

theorem selected_image (width : 32 ≤ bits)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row)) :
    let x := atHistory b m ev
    let t := row.observed.call
    ev.provider.code (selected x.ctx) t.addresses.adapter = some (runtime key) ∧
    ev.provider.view (selected x.ctx) t.addresses.adapter [0x9e, 0x89, 0x45, 0xd2] =
      some (verificationKey key) ∧
    (ev.provider.code (selected x.ctx) t.addresses.adapter).bind identify = some key := by
  intro x t
  obtain ⟨auth, cert⟩ := SourceHistory.consistency (SourceLiveIndex.readback live).1
  have front := (SourceReadback.front (env := SourceHistory.recordedPolicy env book)
    width auth cert).2.1
  have here : OuterDelivery.Site ev.provider x t := front.site
  refine ⟨here.code, here.vk, ?_⟩
  rw [here.code, Option.bind_some, release_image.1]

theorem wire_execution (width : 32 ≤ bits)
    (parsed : SourceWire.inspect fork book a r = some v)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row))
    (state : ready s row.observed.call = true) (xs : Calls) :
    let x := atHistory b m ev
    let t := row.observed.call
    let answer := SourceWire.wireCall fork book a v.frame c x.ctx xs
    evaluate (ev.provider.code (selected x.ctx)) (observed c x.ctx xs) (site s t) =
      .called t.addresses.adapter (wide t.pending.number) t.adapterInput (packed answer) ∧
    finish (packed answer) = projectAnswer answer ∧
    answer = SourceDecision.transaction c x.ctx t xs := by
  intro x t answer
  obtain ⟨bound, _, batchOK, _, enabled, _⟩ := SourceDecision.binding live
  have code := (selected_image width live).1
  have same : answer = SourceDecision.adapter c (prior x.ctx) x.ctx.active
      (direct (outputStatement x.batch)) xs := by
    have raw := (SourceWire.callback_eq parsed live xs).trans (SourceDecision.read_eq live xs)
    rw [SourceDecision.adapter_direct c (prior x.ctx) x.ctx.active x.batch xs bound.nonzero,
      ite_eq_left enabled]
    exact raw
  have arg : t.adapterInput = direct (outputStatement x.batch) := bound.call
  refine ⟨?_, finish_packed answer, ?_⟩
  · rw [same, arg]
    exact normal_execution state batchOK code c x.ctx xs
  · rw [SourceDecision.transaction_eq batchOK arg, arg]
    exact same

theorem wire_post (width : 32 ≤ bits)
    (parsed : SourceWire.inspect fork book a r = some v)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row))
    (state : ready s row.observed.call = true) (xs : Calls) :
    let x := atHistory b m ev
    let t := row.observed.call
    after s.verified (evaluate (ev.provider.code (selected x.ctx))
      (observed c x.ctx xs) (site s t)) =
      (SourceDecision.transaction c x.ctx t xs).map
        (fun hit => if hit then wide t.pending.number else s.verified) := by
  intro x t
  obtain ⟨runEq, _, answer⟩ := wire_execution width parsed live state xs
  rw [runEq, post, answer]

theorem registered (width : 32 ≤ bits)
    (ok : SourceWire.check fork r bits env book a obs calls log qs b m ev = some (v, c, db, row))
    (state : ready s row.observed.call = true) :
    let x := atHistory b m ev
    let t := row.observed.call
    let q := receiptId x.batch
    let action := evaluate (ev.provider.code (selected x.ctx))
      (observed c x.ctx calls) (site s t)
    verifyArgs t.adapterInput = some ([uint (outputStatement x.batch)], []) ∧
    request key [uint (outputStatement x.batch)] [] = some q ∧
    observed c x.ctx calls 0x67 (query q) = .returned (List.ofFn q) ∧
    action = .called t.addresses.adapter (wide t.pending.number) t.adapterInput
      (.returned t.adapterReply) ∧
    finish (.returned t.adapterReply) = .verified ∧
    after s.verified action = some (wide t.pending.number) ∧
    V33.NativeRoute.Finalized.execution db x.ctx t.addresses.diamond t.old t.pending =
      some true ∧
    V33.Guest.adapter keccak (V33.NativeRoute.projected db (prior x.ctx))
      key [outputStatement x.batch] [] ∧
    SourceDecision.route ev.provider c x.ctx x.batch t calls = some true := by
  intro x t q action
  obtain ⟨parsed, old⟩ := SourceWire.check_iff.mp ok
  have live := (SourceDecision.check_iff.mp old).2.1
  have bound := (SourceDecision.binding live).1
  have arg : t.adapterInput = direct (outputStatement x.batch) := bound.call
  have answer : t.adapterReply = boolWord true :=
    (SourceDecision.transport width old).2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, exec, _, _, guest, lookup, _⟩ := SourceDecision.at_parent old
  have seen : SourceWire.wireCall fork book a v.frame c x.ctx calls = some true :=
    (SourceWire.callback_eq parsed live calls).trans (SourceDecision.completed old).1
  have actual : action = .called t.addresses.adapter (wide t.pending.number)
      t.adapterInput (packed (some true)) := by
    rw [← seen]
    exact (wire_execution width parsed live state calls).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, exec, guest, SourceDecision.route_registered width old⟩
  · rw [arg, verify_direct]
  · apply request_iff.mpr
    refine ⟨uint (outputStatement x.batch), rfl, rfl, ?_, bound.nonzero⟩
    rewrite [abiWords, uint_bytes]
    rfl
  · have hit : SourceDecision.lookupCall c (prior x.ctx) x.ctx.active 0x67 (query q) calls =
        some true := lookup
    rw [observed, hit, (query_bytes q).2.2.1]
  · rw [answer]
    exact actual
  · have yes : finish (.returned (boolWord true)) = .verified := finish_packed (some true)
    exact (congrArg (fun raw => finish (.returned raw)) answer).trans yes
  · rewrite [actual, post]
    rfl

end Joined

/-! ## Direct 5757 release

Era 03ddca08, SyscoinDeploymentConfig.sol 6-12 (blob 25d8d0cb)
and tools/zksync-os-genesis-gen/qualification/5757-v33.2.json
(blob a167b695). These are the actual byte constants. The first is
the configured SHA-256 of the exact 2121 profile bytes. The second
is genesis_sha256 from that profile. No parsing or SHA-256 theorem
is claimed. File identity, VM field reads and return provenance are
external. The JSON describes native-ext6-nc1 and unrolled_prefix 1.
A profile string does not establish equivalence to a worker export.

SyscoinDirect5757.sol 19-43 and common/SyscoinConfig.sol.
Check the independent fields even when the two supplied copies agree.
Only the selected projection of checkAdapter and checkCTM is here.
genesisPath is a separate deployment gate. The runtime and VK
comparisons do not imply full image equality.
-/

def releaseSHA : Buf :=
  word 0x79281bff35295dfa26212cb7c4e5eff2f7d39fde8b8ae73235737a2e6e6e5296

def releaseGenesisSHA : Buf :=
  word 0x8f9777759c12a8410299de96a239f4da09772136c3022c6e6a7abada99013c16

def releaseRuntime : Buf :=
  word 0x08e90c883c0d7373c0163dc53fa23b3f547da13a0d1baf92b13bd57d989f28ae

def releaseVK : Buf :=
  word 0x784c21f27251e134f498cdc7fc48c6c59d4764c034077a16fc40aef49a5fc673

def releaseRecursion : Buf :=
  word 0x5a752aa7920add421d7ed8c1608cda26ecc8aafcc465c86bce268e54175f99c0

def releaseRoot : Scalar :=
  0xd373df44666f2f014bb091ff669144ead67500b5d29ad19952543d8b0ef94eff

def releaseZero : Buf :=
  word 0xd1ea5af56a570abacb04af5eee3997e0b4697dfb4560e9716b402b8970f04651

theorem recursion_bytes : List.ofFn key = releaseRecursion := by decide +kernel

theorem release_adapter :
    construct key = some (runtime key) ∧ identify (runtime key) = some key ∧
    (runtime key).length = 856 ∧ List.ofFn (keccak (runtime key)) = releaseRuntime ∧
    verificationKey key = releaseVK := by
  have nz : List.ofFn key ≠ List.ofFn zero :=
    fun eq => release_key (NativeChain.Boundary.ofFn_eq eq)
  have made : construct key = some (runtime key) := by rw [construct, ite_eq_right nz]
  exact ⟨made, release_image.1, runtime_size, runtime_check, key_bytes⟩

/-- ChainCreationParamsLib.sol 20-28, SemVer.sol 4-12,38-46.
The arguments are the uint32 casts of the three genesis reads. -/
def packVersion (major minor patch : BitVec 32) : Scalar :=
  let v : BitVec 96 := patch.zeroExtend 96 ||| (minor.zeroExtend 96 <<< 32) |||
    (major.zeroExtend 96 <<< 64)
  v.zeroExtend 256

theorem release_version : packVersion 0 33 2 = 33 * 2^32 + 2 := by decide

/-- ChainCreationParamsLib 25-30, DeployCTMUtils 242-248,
ZKsyncOSChainTypeManager 26-55, ChainTypeManagerBase 251-263,
IExecutor 54-64, Config 18-23. In the OS branch the repeated index
is the default zero. genesis_leaf_count = 92 is a different field.
The priority hash is the EMPTY_STRING_KECCAK constant. -/
def genesisInfo (root : Scalar) : Info :=
  ⟨0, root, 0, 0, 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470,
    0, 0, 0, 1⟩

theorem genesis_size (root : Scalar) :
    (body (genesisInfo root).words).length = 288 := by
  rw [(sizes _).1]
  rfl

/-- Materialize the permutation once, as in NativeFinalizedImage. -/
theorem genesis_vector :
    (V33.Guest.hashVector (body (genesisInfo releaseRoot).words)).toList = releaseZero := by
  decide +kernel

theorem genesis_digest : (genesisInfo releaseRoot).digest = releaseZero := by
  rw [Info.digest, ← genesis_vector, V33.Guest.keccak, ← Vector.toList_ofFn]
  apply congrArg Vector.toList
  ext i h
  rw [Vector.getElem_ofFn]
  rfl

structure Registration where
  l1 : Scalar
  profileSHA : Buf
  expectedSHA : Buf
  profileRuntime : Buf
  profileVK : Buf
  profileZero : Buf
  codeHash : Buf
  vkReply : Reply
  ctmOS : Bool
  version : Scalar
  verifierAtVersion : Scalar → Address
  batchZero : Buf

def pinnedFields (r : Registration) : Bool :=
  decide (r.expectedSHA = releaseSHA ∧ r.profileRuntime = releaseRuntime ∧
    r.profileVK = releaseVK ∧ r.profileZero = releaseZero)

def ctmChecks (a : Address) (r : Registration) : Bool :=
  decide (r.l1 = 57 ∧ r.profileSHA.length = 32 ∧ r.profileSHA = r.expectedSHA ∧
    r.codeHash = r.profileRuntime ∧ r.profileRuntime = runtimeDigest ∧
    r.profileVK = expectedVK ∧ r.ctmOS = true ∧ r.version = (33 * 2^32 + 2) ∧
    r.verifierAtVersion r.version = a ∧ r.batchZero = r.profileZero) &&
    match r.vkReply with
    | .returned bytes => decide (bytes.take 32 = r.profileVK)
    | _ => false

def registration (a : Address) (r : Registration) : Bool :=
  pinnedFields r && ctmChecks a r

theorem ctm_fields {r : Registration} {a : Address} (ok : ctmChecks a r = true) :
    r.l1 = 57 ∧ r.profileSHA = r.expectedSHA ∧
    r.codeHash = List.ofFn (keccak (runtime key)) ∧
    (∃ extra, r.vkReply = .returned (verificationKey key ++ extra)) ∧
    r.ctmOS = true ∧ r.version = (33 * 2^32 + 2) ∧
    r.verifierAtVersion (33 * 2^32 + 2) = a ∧ r.batchZero = r.profileZero := by
  unfold ctmChecks at ok
  obtain ⟨checks, getter⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨l1, _, sha, code, runtimeEq, vk, os, version, selectedAt, genesis⟩ :=
    of_decide_eq_true checks
  rw [version] at selectedAt
  refine ⟨l1, sha, (code.trans runtimeEq).trans runtime_check.symm,
    ?_, os, version, selectedAt, genesis⟩
  cases reply : r.vkReply with
  | unresolved => rw [reply] at getter; contradiction
  | reverted raw => rw [reply] at getter; contradiction
  | returned raw =>
    rw [reply] at getter
    have bytes : raw.take 32 = r.profileVK := of_decide_eq_true getter
    have eq : raw.take 32 = verificationKey key :=
      (bytes.trans vk).trans release_image.2.2.2.1.symm
    exact ⟨raw.drop 32, by rw [← eq, List.take_append_drop]⟩

theorem registration_fields {r : Registration} {a : Address} (ok : registration a r = true) :
    r.l1 = 57 ∧ r.profileSHA = r.expectedSHA ∧
    r.codeHash = List.ofFn (keccak (runtime key)) ∧
    (∃ extra, r.vkReply = .returned (verificationKey key ++ extra)) ∧
    r.ctmOS = true ∧ r.version = (33 * 2^32 + 2) ∧
    r.verifierAtVersion (33 * 2^32 + 2) = a ∧ r.batchZero = r.profileZero := by
  unfold registration at ok
  exact ctm_fields (Bool.and_eq_true_iff.mp ok).2

theorem registration_release {r : Registration} {a : Address} (ok : registration a r = true) :
    r.l1 = 57 ∧ r.profileSHA = releaseSHA ∧ r.expectedSHA = releaseSHA ∧
    r.profileRuntime = releaseRuntime ∧ r.codeHash = releaseRuntime ∧
    r.profileVK = releaseVK ∧ (∃ extra, r.vkReply = .returned (releaseVK ++ extra)) ∧
    r.ctmOS = true ∧ r.version = packVersion 0 33 2 ∧
    r.verifierAtVersion r.version = a ∧ r.profileZero = releaseZero ∧
    r.batchZero = releaseZero := by
  obtain ⟨l1, sha, code, ⟨extra, reply⟩, os, ver, lookup, batch⟩ := registration_fields ok
  unfold registration at ok
  have pins := (Bool.and_eq_true_iff.mp ok).1
  unfold pinnedFields at pins
  obtain ⟨expected, image, vk, first⟩ := of_decide_eq_true pins
  rw [release_adapter.2.2.2.2] at reply
  rw [← ver] at lookup
  exact ⟨l1, sha.trans expected, expected, image, code.trans runtime_check, vk,
    ⟨extra, reply⟩, os, ver.trans release_version.symm, lookup, first, batch.trans first⟩

/-! ### Positive specialization from the deployment inputs

Project the named-production path in DeployCTMUtils.s.sol 157-175,
236-265 and DeployCTM.s.sol 223-227. An absent or zero named address
does not establish this path. The other resolver is outside this test.
ChainTypeManagerBase.sol 222-228 and 359-364 writes one verifier entry.
The OS class reports true independently of the caller's config flag.
The initial table may contain arbitrary entries. This checks the named
adapter and CTM slice, not a whole deployment. Other constructor
requirements and transaction completion remain external.

The three JSON fields in osRecord are instantiated from the qualified
file. For independent readings use registration directly. RegisterZKChain
207-229 adds chain, token, multiplier, operator and DA checks outside
this projection. In particular checkCTM does not read the guest binary.
-/

structure InitReads where
  named : Option Address
  os : Bool
  testnet : Bool
  settlement : Scalar
  upgrade : Address
  profileSHA : Buf
  genesisSHA : Buf
  major : BitVec 32
  minor : BitVec 32
  patch : BitVec 32
  root : Scalar
  image : Buf
  getter : Reply

def setVerifier (table : Scalar → Address) (v : Scalar) (a : Address) : Scalar → Address :=
  fun i => if i = v then a else table i

theorem setVerifier_at (table : Scalar → Address) (v : Scalar) (a : Address) :
    setVerifier table v a v = a := by
  rw [setVerifier, ite_eq_left (Eq.refl v)]

theorem setVerifier_other (table : Scalar → Address) (v : Scalar) (a : Address)
    {i : Scalar} (different : i ≠ v) : setVerifier table v a i = table i := by
  rw [setVerifier, ite_eq_right different]

def osRecord (a : Address) (x : InitReads) (table : Scalar → Address) : Registration where
  l1 := x.settlement
  profileSHA := x.profileSHA
  expectedSHA := releaseSHA
  profileRuntime := releaseRuntime
  profileVK := releaseVK
  profileZero := releaseZero
  codeHash := List.ofFn (keccak x.image)
  vkReply := x.getter
  ctmOS := true
  version := packVersion x.major x.minor x.patch
  verifierAtVersion := setVerifier table (packVersion x.major x.minor x.patch) a
  batchZero := (genesisInfo x.root).digest

/-- Composite check of the direct branch and the resulting registration.
The genesis digest check belongs to genesisPath. Upstream parse failures
cannot supply InitReads. The independently supplied address is the one
that will be passed to checkCTM. -/
def direct5757 (a : Address) (x : InitReads) (table : Scalar → Address) : Bool :=
  decide (x.named = some a ∧ x.os = true ∧ x.testnet = false ∧ a ≠ 0 ∧
    x.upgrade ≠ 0 ∧ x.genesisSHA = releaseGenesisSHA ∧ x.root ≠ 0) &&
  registration a (osRecord a x table)

theorem direct_fields {a : Address} {x : InitReads} {table : Scalar → Address}
    (ok : direct5757 a x table = true) :
    x.named = some a ∧ x.os = true ∧ x.testnet = false ∧ a ≠ 0 ∧
    x.upgrade ≠ 0 ∧ x.genesisSHA = releaseGenesisSHA ∧ x.root ≠ 0 ∧
    x.settlement = 57 ∧ x.profileSHA = releaseSHA ∧
    List.ofFn (keccak x.image) = releaseRuntime ∧
    (∃ extra, x.getter = .returned (releaseVK ++ extra)) ∧
    packVersion x.major x.minor x.patch = packVersion 0 33 2 ∧
    (genesisInfo x.root).digest = releaseZero := by
  unfold direct5757 at ok
  obtain ⟨branch, good⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨named, os, prod, nz, upgrade, genesis, root⟩ := of_decide_eq_true branch
  obtain ⟨l1, sha, _, _, code, _, reply, _, ver, _, _, batch⟩ := registration_release good
  exact ⟨named, os, prod, nz, upgrade, genesis, root, l1, sha, code, reply, ver, batch⟩

/-- Source specialization. The GENESIS_PATH file is a separate read.
For this instantiation its genesis_root is the profile's state
commitment and its three semantic fields read 0,33,2. The image bytes
and getter model the exact release implementation. There is no address
literal for the adapter in the profile. -/
def releaseInputs (a upgrade : Address) (extra : Buf) : InitReads where
  named := some a
  os := true
  testnet := false
  settlement := 57
  upgrade := upgrade
  profileSHA := releaseSHA
  genesisSHA := releaseGenesisSHA
  major := 0
  minor := 33
  patch := 2
  root := releaseRoot
  image := runtime key
  getter := .returned (verificationKey key ++ extra)

theorem release_registration (a upgrade : Address) (extra : Buf) (table : Scalar → Address) :
    registration a (osRecord a (releaseInputs a upgrade extra) table) = true := by
  unfold registration
  apply Bool.and_eq_true_iff.mpr
  constructor
  · unfold pinnedFields
    exact decide_eq_true ⟨rfl, rfl, rfl, rfl⟩
  · unfold ctmChecks
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      have size : releaseSHA.length = 32 := by unfold releaseSHA; exact word_length _
      exact ⟨rfl, size, rfl, runtime_check, rfl, rfl, rfl, release_version,
        by dsimp only [osRecord, releaseInputs]; exact setVerifier_at table (packVersion 0 33 2) a,
        genesis_digest⟩
    · change decide ((verificationKey key ++ extra).take 32 = releaseVK) = true
      apply decide_eq_true
      have size : (verificationKey key).length = 32 := List.length_ofFn
      rewrite [List.take_left' size]
      exact release_adapter.2.2.2.2

/-- The deployment branch also requires both addresses to be nonzero.
No hypothesis about the prior verifier lookup or the stored hash. -/
theorem release_specialization (a upgrade : Address) (extra : Buf) (table : Scalar → Address) :
    direct5757 a (releaseInputs a upgrade extra) table = true ↔ a ≠ 0 ∧ upgrade ≠ 0 := by
  constructor
  · intro ok
    obtain ⟨_, _, _, addr, up, _⟩ := direct_fields ok
    exact ⟨addr, up⟩
  · rintro ⟨addr, up⟩
    unfold direct5757
    refine Bool.and_eq_true_iff.mpr ⟨?_, release_registration a upgrade extra table⟩
    have root : releaseRoot ≠ 0 := by decide
    exact decide_eq_true ⟨rfl, rfl, rfl, addr, up, rfl, root⟩

/-! ### Registration to the first Executor call

ChainTypeManagerBase 622-638 supplies chain, version and storedBatchZero
to the initializer. DiamondInit.sol 80,91-105,122 copies the chain,
looks up the verifier at that version, rejects zero, stores slot zero
and sets the OS flag from its own immutable. These are distinct from
subsequent CTM views. Compare the actual execution fields with the
specific initialization observations. Never infer their persistence
from a script invocation. Gas and pubdata mode are independent reads.

The old record is compared word for word. No inference of a unique
preimage from a stored hash. Only the first transition uses this test.
-/

def firstReads (s : State) (t : HistoryRead.Runtime) (r : Registration) : Bool :=
  decide (s.os = true ∧ s.chain = 5757 ∧ (s.gas = 0 ∨ s.gas = 16777216) ∧
    s.logsOnly = false ∧ s.verifier ≠ 0 ∧ s.verifier = r.verifierAtVersion r.version ∧
    s.verified = 0 ∧ s.cached 0 = r.batchZero ∧ ofStored t.old = genesisInfo releaseRoot)

theorem first_fields {s : State} {t : HistoryRead.Runtime} {r : Registration}
    (reg : registration t.addresses.adapter r = true) (reads : firstReads s t r = true) :
    profile s t.addresses = true ∧ t.addresses.adapter ≠ 0 ∧
    s.verified = wide t.old.number ∧ s.verified + 1 = 1 ∧
    s.cached s.verified = (ofStored t.old).digest := by
  obtain ⟨_, _, _, _, _, _, _, _, _, entry, _, stored⟩ := registration_release reg
  unfold firstReads at reads
  obtain ⟨os, chain, gas, mode, nz, target, start, slot, old⟩ := of_decide_eq_true reads
  have selectedTarget := target.trans entry
  have number : wide t.old.number = 0 := congrArg Info.number old
  have inc : s.verified + 1 = 1 :=
    (congrArg (fun i : Scalar => i + 1) start).trans (by decide : (0 : Scalar) + 1 = 1)
  have priorSlot : s.cached s.verified = releaseZero :=
    (congrArg s.cached start).trans (slot.trans stored)
  have bytes := (congrArg Info.digest old).trans genesis_digest
  refine ⟨?_, fun e => nz (selectedTarget.trans e), start.trans number.symm,
    inc, priorSlot.trans bytes.symm⟩
  unfold profile
  exact decide_eq_true ⟨os, chain, gas, mode, selectedTarget⟩

/-- Exact residual obligations for ready at the first transition.
This gives the state argument of normal_site, wire_execution and
wire_post without postulating acceptance of the previous batch.
The authenticated sender/history checks remain in those theorems. -/
theorem first_ready_iff {s : State} {t : HistoryRead.Runtime} {r : Registration}
    (reg : registration t.addresses.adapter r = true) (reads : firstReads s t r = true) :
    ready s t = true ↔ access s = none ∧
      s.cached 1 = (ofStored (intoStored t.pending)).digest ∧ (1 : Scalar) ≤ s.committed := by
  obtain ⟨prof, _, index, inc, prev⟩ := first_fields reg reads
  constructor
  · intro ok
    have cells := (ready_parts ok).2.2
    unfold slots at cells
    obtain ⟨lock, auth, sl, _, hit, le⟩ := of_decide_eq_true cells
    rw [inc] at hit le
    exact ⟨(access_iff s).mpr ⟨lock, auth, sl⟩, hit, le⟩
  · rintro ⟨gate, hit, le⟩
    obtain ⟨lock, auth, sl⟩ := (access_iff s).mp gate
    rw [← inc] at hit le
    unfold ready slots
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨prof, decide_eq_true index⟩,
      decide_eq_true ⟨lock, auth, sl, Or.inl prev, hit, le⟩⟩

section FirstWire

variable {U B K A D : Type} {bits : Nat} {env : V33.NativeRoute.History.Policy}
  {book : Book} {a : Record} {fork : Option Nat} {r : SourceWire.Request}
  {v : SourceWire.Decoded} {log : SourceReadback.Log} {qs : List (Command U)}
  {b : Bound U} {m : Engine B K A} {ev : Evidence D} {c : Capture}
  {db : Index} {row : SubmissionBinding.Row U D} {s : State} {ctm : Registration}

variable [DecidableEq U]

/-- The history and readback certification is still required. For the
first batch there is no additional ready premise and no condition on
the answer to this sequence of callbacks. False keeps zero and a
missing or inconsistent observation has no known post-state. -/
theorem first_wire_post (width : 32 ≤ bits)
    (parsed : SourceWire.inspect fork book a r = some v)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row))
    (reg : registration row.observed.call.addresses.adapter ctm = true)
    (reads : firstReads s row.observed.call ctm = true)
    (gate : access s = none)
    (fresh : s.cached 1 = (ofStored (intoStored row.observed.call.pending)).digest)
    (limit : (1 : Scalar) ≤ s.committed) (xs : Calls) :
    let x := atHistory b m ev
    let t := row.observed.call
    s.verified = 0 ∧ wide t.pending.number = 1 ∧
    after s.verified (evaluate (ev.provider.code (selected x.ctx))
      (observed c x.ctx xs) (site s t)) =
      (SourceWire.wireCall fork book a v.frame c x.ctx xs).map
        (fun hit => if hit then (1 : Scalar) else 0) := by
  intro x t
  have state : ready s t = true :=
    (first_ready_iff (s := s) (t := t) reg reads).mpr ⟨gate, fresh, limit⟩
  obtain ⟨_, _, index, inc, _⟩ := first_fields (s := s) (t := t) reg reads
  have batchOK : HistoryRead.batchOK b.guest t x.batch = true :=
    (SourceDecision.binding live).2.2.1
  obtain ⟨_, _, _, _, _, _, eligible, _⟩ := HistoryRead.batch batchOK
  have adjacent := next_number (old := t.old) (pending := t.pending) eligible.2
  have one : wide t.pending.number = 1 :=
    adjacent.symm.trans ((congrArg (fun i : Scalar => i + 1) index.symm).trans inc)
  have start : s.verified = 0 := by
    unfold firstReads at reads
    exact (of_decide_eq_true reads).2.2.2.2.2.2.1
  have action : evaluate (ev.provider.code (selected x.ctx)) (observed c x.ctx xs) (site s t) =
      .called t.addresses.adapter (wide t.pending.number) t.adapterInput
        (packed (SourceWire.wireCall fork book a v.frame c x.ctx xs)) :=
    (wire_execution width parsed live state xs).1
  refine ⟨start, one, ?_⟩
  rw [action, post, start, one]

end FirstWire

/-! ## Reproducible source controls

Era tree objects (full IDs from era-tree.json)
* GkrTestConstants.sol       6783ec46b40ace3f56ac961032dc9bfa633d2ec3
* NativeExecutor.t.sol       3004e24974824392a30a36bcce65e57b2b32626a
* ZKsyncOSGkrVerifier.t.sol  a1e72f5916b83ff9c5376edc4cc48d5817cce229
* Release5757.t.sol          17c5d2901eb74d0ba9a3551f98ebb1bbbeb3aaae

NativeExecutorHarness seeds previous and current slots, gas storage
defaults to zero. The address below is a test placeholder for the
ignored argument, not a claim about the Foundry deployment address.
Only the proof payload is address independent. Case 100 serialization
is 01 || ABI(previous,[current],[]), offsets 352,672, length 705,
SHA-256 7b646238bf277ff9554d40613e9496faef621d2520ca8bf126823593b10c4f54.
Call b864f5a9 || word(64) || word(128) || word(1) || batch || word(0).
Lookup 198a27aa || id. A zero mock causes InvalidProof, then the exact
mock echo permits 0 -> 1. The historical recursion key differs from
Guest.key. The derived release ID below is a computation only.
-/

def hashWord (n : Nat) : Hash := SourceHistory.unpack (word n)

def historical := hashWord 0x923addb7af69f5d66778eab877c1166f9d1207915e9c859bcb4a5852a7b11d68
def previous100 : Stored :=
  ⟨0, hashWord 0x9c721420e6851cfbb8582cb133640fab1eaea875a7d4b0d8f5154bd4640c011f,
   0, keccak [], zero, zero, hashWord 1⟩
def next100 : Stored :=
  ⟨1, hashWord 0xeaabcd126126bd1a1b0bf238c8074c37e4455cc8a191330ccf97fe9b4ee4d6f2,
   0, keccak [], zero,
   hashWord 0xd76f53da6c180dc0ddc4a301011e8ed1dc3fad1b023044999dabbd3fd6038a11,
   hashWord 0x90662b826fe281292bc37558910c967caceffa40a41c9adb3d74f8fd085fe948⟩
def statement100 : Scalar :=
  0x5aa3b6bfdee8f8bef4ed78a37f3ab8be0488c94f62ca642fb146374641545c38
def id100 := word 0x26d6a0f4054c8048a504702098b1096e1b9b533e521f699df2c3a087a4e430a5
def release100 := word 0x64605375367ba415a17ee56664efa1fcaa0cf3e5cc187e5d0fa70a4f8d0eac34
def call100 := verifyId ++ word 64 ++ word 128 ++ word 1 ++ scalar statement100 ++ word 0

def fixture : State where
  lock := 1
  sender := 4
  priority := false
  permissionless := 0
  validators := fun a => decide (a = 4)
  settlement := 0
  verified := 0
  committed := 1
  cached := fun i =>
    if i = 0 then word 0xe4f3d3fb641e03adc0458d61a5ab146c58b8644ffc43a2e701c51c54e26aa330
    else if i = 1 then word 0xcdf2130b57336b7286a2eca542fb49853950bf53f58d8d97c092a9d9f5a1a5e9
    else word 0
  os := true
  chain := 5757
  gas := 0
  logsOnly := false
  verifier := 2

def testPhase (s : State) := enter s 1 1 1 (proveCall 1 previous100 next100)

def mock (want : Buf) (answer : Reply) : Static := fun a msg =>
  if a = 0x67 ∧ msg = [0x19, 0x8a, 0x27, 0xaa] ++ want then answer
  else .returned (word 0)

def testCall (k : Hash) (want : Buf) (answer : Reply) : Result :=
  evaluate (fun a => if a = 2 then some (runtime k) else none)
    (mock want answer) (testPhase fixture)

def isStop (out : Except Stop Data) (why : Stop) : Bool :=
  match out with
  | .error e => decide (e = why)
  | .ok _ => false

#guard List.ofFn (keccak (proofPayload previous100 next100)) ==
  word 0xcbfcee772c469463b4286160c56e00c510d11f772df7fbc59a8670416fcfe51e
#guard decide (testPhase fixture = .send 2 1 [statement100] [])
#guard decide (testPhase { fixture with gas := 16777216 } = .send 2 1 [statement100] [])
#guard encode [statement100] [] == call100
#guard List.ofFn (keccak (abiWords historical statement100)) == id100
#guard List.ofFn (keccak (abiWords key statement100)) == release100
#guard decide (testCall historical id100 (.returned id100) =
  .called 2 1 call100 (.returned (boolWord true)))
#guard after 0 (testCall historical id100 (.returned id100)) == some 1
#guard after 0 (testCall historical id100 (.returned (word 0))) == some 0
#guard after 0 (testCall key id100 (.returned id100)) == some 0
#guard after 0 (testCall key release100 (.returned release100)) == some 1
#guard decide (testCall historical id100 (.reverted [7]) = .called 2 1 call100 (.reverted [7]))
#guard decide (run historical call100 (mock id100 (.returned (id100.take 31))) = .reverted [])
#guard decide (run historical call100 (mock id100 (.returned (id100 ++ [8]))) =
  .returned (boolWord true))
#guard decide (run historical call100 (mock id100 (.returned release100)) =
  .returned (boolWord false))
#guard decide (run historical (encode [statement100] [1]) (mock id100 (.reverted [7])) =
  .returned (boolWord false))
#guard decide (run historical (encode [statement100, statement100] []) (mock id100 .unresolved) =
  .returned (boolWord false))
#guard decide (finish (.returned (word 2)) = .badBool)
#guard decide (finish (.returned (List.replicate 31 0)) = .badBool)
#guard decide (finish (.returned (word 1 ++ [7])) = .verified)
#guard decide (finish (.returned (word 0)) = .invalidProof)
#guard (verifyArgs (call100.take 163)).isNone
#guard (verifyArgs (verifyId ++ word (2^64) ++ word 128 ++ word 1 ++ scalar statement100 ++ word 0)).isNone
#guard verifyArgs (call100 ++ [7]) == some ([statement100], [])
#guard (V33.NativeRoute.Finalized.decode (call100 ++ [7])).isNone
#guard (identify (runtime key ++ [0])).isNone
#guard (construct zero).isNone
#guard decide (testPhase { fixture with lock := 2 } = .stopped .reentrant)
#guard decide (testPhase { fixture with priority := true } = .stopped .unauthorized)
#guard decide (testPhase { fixture with settlement := 1 } = .stopped .notSettlement)
#guard decide (testPhase { fixture with committed := 0 } = .stopped .aboveCommitted)
#guard decide (testPhase { fixture with cached := fun _ => word 0 } = .stopped .previousHash)
#guard decide (testPhase { fixture with cached := fun i =>
  if i = 0 then (ofStored previous100).oldDigest else (ofStored next100).oldDigest } =
  .stopped .currentHash)
#guard isStop (proofData 1 1 []) .emptyPanic
#guard isStop (proofData 1 1 [2]) .unsupported
#guard isStop (proofData 1 1 [1]) .malformed
#guard isStop (proofData 1 2 (proofPayload previous100 next100)) .wrongBounds

#guard isStop (proofData 1 1 (1 :: (body (fields previous100) ++ word 352 ++
  word 384 ++ word 0 ++ word 0))) .emptyData
#guard decide (testPhase { fixture with lock := 0 } = .stopped .uninitialized)
#guard decide (testPhase { fixture with cached := fun i =>
  if i = 0 then (ofStored previous100).oldDigest else (ofStored next100).digest } =
  .send 2 1 [statement100] [])
#guard decide (testPhase { fixture with os := false } = .send 2 1
  [(uint (keccak (word 1 ++ List.ofFn next100.commitment))) >>> 32] [])
#guard decide (run historical (encode [] []) (mock id100 .unresolved) =
  .returned (boolWord false))
#guard after 0 (testCall historical id100 .unresolved) == none

/-! The following addresses and initial mapping are test data only.
The two paired substitutions also satisfy the corresponding pairwise
equalities. Pinning the constants independently must reject them. -/
def initExample : InitReads := releaseInputs 2 3 []
def ctmExample : Registration := osRecord 2 initExample (fun _ => 7)

#guard direct5757 2 initExample (fun _ => 7)
#guard registration 2 ctmExample
#guard ctmExample.verifierAtVersion (33 * 2^32 + 2) == 2
#guard ctmExample.verifierAtVersion (33 * 2^32 + 1) == 7
#guard ctmExample.batchZero == releaseZero
#guard (genesisInfo releaseRoot).digest == releaseZero
#guard (Info.digest { (genesisInfo releaseRoot) with repeated := 92 }) != releaseZero
#guard (Info.digest { (genesisInfo releaseRoot) with commitment := 0 }) != releaseZero
#guard !(direct5757 2 { initExample with named := none } (fun _ => 7))
#guard !(direct5757 2 { initExample with testnet := true } (fun _ => 7))
#guard !(direct5757 2 { initExample with genesisSHA := word 0 } (fun _ => 7))
#guard !(direct5757 2 { initExample with patch := 1 } (fun _ => 7))
#guard !(direct5757 2 { initExample with image := runtime key ++ [0] } (fun _ => 7))
#guard !(registration 2 { ctmExample with profileSHA := word 0, expectedSHA := word 0 })
#guard !(registration 2 { ctmExample with profileZero := word 0, batchZero := word 0 })
#guard !(registration 2 { ctmExample with verifierAtVersion := fun _ => 7 })
#guard !(registration 2 { ctmExample with vkReply := .returned (releaseVK.take 31) })
#guard !(registration 2 { ctmExample with vkReply := .returned (word 0) })
#guard !(registration 2 { ctmExample with vkReply := .reverted [] })
#guard !(registration 2 { ctmExample with vkReply := .unresolved })
#guard registration 2 { ctmExample with vkReply := .returned (releaseVK ++ [7]) }

/-!
Replay instructions. With the pinned proof oleans and Lean 4.35.0,
run lean -DwarningAsError=true NativeWorkAdapterSource.lean, followed
by the project's independent replay. The guards use the real
GkrTestConstants and the seeded NativeExecutor.t.sol 28-83 pattern.
Independent CLI checks of the two inner frames with Foundry cast:

    cast calldata 'verify(uint256[],uint256[])' '[0x5aa3b6bfdee8f8bef4ed78a37f3ab8be0488c94f62ca642fb146374641545c38]' '[]'
    cast calldata 'receipt(bytes32)' 0x26d6a0f4054c8048a504702098b1096e1b9b533e521f699df2c3a087a4e430a5

All explicit Lean imports are from the proofs directory at PR
7051d5d1567035cbf4e3880b0fe091664a27adcb. No staged import.
Additional release paths, checked by Era tree blob ID:

    SyscoinDeploymentConfig.sol   25d8d0cbc2b6b529571d9265fb5d5706ca48645c
    5757-v33.2.json               a167b69576abe2c5af5eb4c747a8585f337f63cf
    ChainCreationParamsLib.sol    53bcc940f289120fd7f3b0ed19515952cb145973
    SemVer.sol                    c460516263f657c7094b3789497b1f1f2f32ae71
    DeployCTMUtils.s.sol          eab5bd3fec90adbfb0e4854b26a90e92253c13d0
    DeployCTM.s.sol               f8e8b041c99f00bbd53647731092a40009df747c
    ChainTypeManagerBase.sol      9b686aee18b030d43ae621c2e4e7c60f791eb12b
    ZKsyncOSChainTypeManager.sol  4ae08a76b0dd4cade60adaf6b0a7e22a01af4137
    RegisterZKChain.s.sol         b521dc386412fbbce258bb424cbf91fd2cef3c7c
    DiamondInit.sol               0fccf51356ee42d25ef054e2520a501d335f338e

The verify calldata SHA-256 is
cb269c9f304fae847c1f87c06fc9e5d00e7dc0e6813184aebdb0b4d820082a2b.
The 900-byte proveCall with ignored address argument 1 has SHA-256
6875cdda7e8d4e64d2b6151a7e80527deaf6e711fb580be765e874e7920aa6f7.

Provenance and scope. Additional Era objects were read by Git blob ID
and checked against the supplied tree. BatchDecoder aa7417f5,
StoredBatchHashing e1461e5f, ZKChainStorage bf718ee1, UncheckedMath
a41a9c6e, ReentrancyGuard ea40f342, Constants 6e519f80, Committer
4c621366 and ICommitter 31b4c455. Committer.sol 481-527 is the
scheme-5 / settlement-57 specialization in packedOutput and intoStored.
Actual commitment admission is external. SHA-256 authentication of
the qualification JSON is a separate offline check. The supplied
profile and deployment config were compared against Era tree blobs
a167b695 and 25d8d0cb. The genesis file read and VM parser are
independent observations. The qualification JSON is not that file.

Core 6d0deb02 src/native/src/lib.rs 6-22 emits the two 32-byte halves
in the order used in normal_bytes. e39610a6 native_sidecar and
native_count source identity was compared at the boundary only. No
Rust verifier equivalence is assumed as a theorem of this module.

The return model requires a zero-value typed call, ordinary ABI and
STATICCALL behavior, usable gas/memory, working storage and the actual
relevant binaries. The caller's bool decoder and revert propagation
are modeled without a compiler theorem. The zero digest branch skips
the lookup. Generic adapter failures are separated from invalid proof.
after only describes the logical verified counter with successful
completion of the surrounding stores, event and lock restoration.
It does not assert a physical write or surviving outer transaction.

Independent evidence still includes actual facet selection and storage,
the source and time of code/configuration reads, the committed batch
history, selected canonical parent, storage observations, the receipt
provider, and the original release, command, worker and sender records.
No evidence is manufactured for stopped, failed or absent invocations.
The family, review, parent-publication requirement, failed and repeated
attempts and all budget terms of SourceWire remain unchanged.
-/

#print axioms offsets
#print axioms read_offsets
#print axioms Reader
#print axioms arrayAt
#print axioms at_array
#print axioms at_words
#print axioms verifyArgs
#print axioms inRange
#print axioms range_fits
#print axioms verify_encode
#print axioms verify_normal
#print axioms verify_direct
#print axioms construct
#print axioms verificationKey
#print axioms immutableKey
#print axioms identify
#print axioms immutable_runtime
#print axioms identify_iff
#print axioms release_key
#print axioms release_image
#print axioms Reply
#print axioms Static
#print axioms packed
#print axioms indexReturn
#print axioms short_receipt
#print axioms receipt_word
#print axioms receipt_exact
#print axioms Verdict
#print axioms finish
#print axioms projectAnswer
#print axioms finish_word
#print axioms finish_packed
#print axioms malformed_bool
#print axioms short_bool
#print axioms request
#print axioms runArgs
#print axioms run
#print axioms wrong_shape
#print axioms request_iff
#print axioms no_request
#print axioms zero_request
#print axioms zero_short
#print axioms run_decoded
#print axioms normal_run
#print axioms exact_echo
#print axioms accepted_args
#print axioms observed
#print axioms not_a_lookup
#print axioms observed_echo
#print axioms dispatch_all
#print axioms direct_all
#print axioms normal_all
#print axioms Info
#print axioms Info.words
#print axioms Info.legacy
#print axioms Info.digest
#print axioms Info.oldDigest
#print axioms ofStored
#print axioms stored_encodings
#print axioms readInfo
#print axioms readInfos
#print axioms read_stored
#print axioms read_single
#print axioms Data
#print axioms decodeTail
#print axioms single
#print axioms body_append
#print axioms heads
#print axioms head_size
#print axioms tuple_layout
#print axioms decode_tuple
#print axioms Stop
#print axioms bounds
#print axioms proofData
#print axioms proof_data
#print axioms outer
#print axioms outer_call
#print axioms State
#print axioms authorized
#print axioms access
#print axioms access_iff
#print axioms effectiveGas
#print axioms publicWord
#print axioms inputs
#print axioms inputs_size
#print axioms current
#print axioms previous
#print axioms Phase
#print axioms schedule
#print axioms enter
#print axioms schedule_send
#print axioms one_required
#print axioms slots
#print axioms single_entry
#print axioms schedule_ok
#print axioms single_iff
#print axioms profile
#print axioms profile_fields
#print axioms normal_word
#print axioms next_number
#print axioms site
#print axioms ready
#print axioms ready_parts
#print axioms pending_call
#print axioms pending_send
#print axioms normal_site
#print axioms normal_bytes
#print axioms Result
#print axioms Code
#print axioms evaluate
#print axioms after
#print axioms rollback
#print axioms post
#print axioms normal_execution
#print axioms selected_image
#print axioms wire_execution
#print axioms wire_post
#print axioms registered
#print axioms releaseSHA
#print axioms releaseGenesisSHA
#print axioms releaseRuntime
#print axioms releaseVK
#print axioms releaseRecursion
#print axioms releaseRoot
#print axioms releaseZero
#print axioms recursion_bytes
#print axioms release_adapter
#print axioms packVersion
#print axioms release_version
#print axioms genesisInfo
#print axioms genesis_size
#print axioms genesis_vector
#print axioms genesis_digest
#print axioms Registration
#print axioms pinnedFields
#print axioms ctmChecks
#print axioms registration
#print axioms ctm_fields
#print axioms registration_fields
#print axioms registration_release
#print axioms InitReads
#print axioms setVerifier
#print axioms setVerifier_at
#print axioms setVerifier_other
#print axioms osRecord
#print axioms direct5757
#print axioms direct_fields
#print axioms releaseInputs
#print axioms release_registration
#print axioms release_specialization
#print axioms firstReads
#print axioms first_fields
#print axioms first_ready_iff
#print axioms first_wire_post
#print axioms hashWord
#print axioms historical
#print axioms previous100
#print axioms next100
#print axioms statement100
#print axioms id100
#print axioms release100
#print axioms call100
#print axioms fixture
#print axioms testPhase
#print axioms mock
#print axioms testCall
#print axioms isStop
#print axioms initExample
#print axioms ctmExample

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.AdapterSource
