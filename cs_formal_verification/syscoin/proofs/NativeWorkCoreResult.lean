import NativeWorkSourceHistory
import NC1
import NC1Decode
import NC4Sticky
import NC4Return
import NC4Wire
import NC4ManyWire
import NativeEntry
import NativeFinalImage
import NativeFinalPlan
import NativeReceipt
import NativeCounter
import NativeRoute
import NativeRelease
import NativeWorkReleaseStream
import NativeWorkSubmissionBinding
import NativeWorkReleaseIndependent
import NativeWorkReleaseBinding
import NativeWorkReleaseFailureSource
import NativeWorkReleaseCensus
import NativeWorkFixedExecution

/-!
FF09 v33. Core return, caller comparison and metadata retention.
Lean 4.35.0. Airbender PR 31b0a5e9bc7bbee30471c99920ee6b36a929ab5b.

Core 6d0deb02a6d31c14c78779d4f00be7480ecb1747
  src/native/src/lib.rs 6–49 verify, sysnat_verify
  src/native/proof.h 14–21 CheckNativeReceipt
  src/nevm/sha3.cpp 307–330, src/primitives/transaction.cpp 44–61
  src/primitives/transaction.h 72–76,492–509 MapPoDAPayloadMeta
  src/validation.cpp 6300–6388 CBlobCheck, ProcessNEVMDataHelper,
    ExtractNEVMData, 6406–6428 ProcessNEVMData, src/checkqueue.h 81–124
  src/services/rpc/wallet/nevmwalletrpc.cpp 71–83,168–186.

Core's full_statement_verifier pin e39610a689442d72f86576f8684bf3753fe11019
  src/native_sidecar/mod.rs 20–77,96–101,150–157,170–177
  src/native_sidecar/sparse.rs 24–113, src/native_count.rs 16–54
  src/soundness_modes.rs 126–140,177–180, src/statement_common.rs 9–16
  src/unified_circuit_statement.rs 38–91,349–416
  verifier_common/src/lib.rs 449–469, verifier_common/src/structs.rs 132–159.
  The cap width, timestamp, challenge and extension constants in
  prover/src/definitions/{mod,hash_like_holder}.rs, common_constants/src/timestamps.rs,
  cs/src/definitions/constants.rs and field/src/baby_bear/ext6.rs were
  read at the PR pin and matched to the recovered dependency's Git blobs.
  blake2s_u32/src/lib.rs 26 supplies the eight-word digest size.

These are functional projections of returning calls. The input list
is exactly the supplied slice. A false pointer flag means null. For
a real non-null call one needs a live immutable input, representable
length and a disjoint live writable 64-byte output. Thread outcomes
and a failed try_reserve_exact in sparse::unpack are external events.
A path names an event if reached, without claiming a host failure is
possible at an arbitrary position. No external success bit, output bytes
or counter are used to decide the joined case. Process termination, undefined
behavior and a non-returning host are outside this return relation.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreResult

open NativeChain (Digest Receipt)
open NativeChain.Boundary (Hash typed payload checked)
open V33.Guest (Buf Batch queryBytes keccak key)
open NC4.Sidecar (Word Words)
open RetainedEpilogue (coreProfile)
open ReleaseStream (Trace)
open SubmissionBinding (readNative bank core)
open ReleaseFailureSource (sample zeros32)
open ReleaseCensus (Inputs Study Target)
open WorkStops.CPU

attribute [local irreducible] V33.Guest.keccak V33.Pinned.digest
  V33.NativeRoute.Release.output RetainedEpilogue.Unified.Statement.hash
  ReleaseStream.check ReleaseStream.readWire ReleaseReadback.model

variable {A B C T U K D : Type} {bits : Nat}

/-! ## What can reach Count::decode, before the positive profile test -/

private theorem inherited_bound {l n : Nat} {w state : NC1.Regs} (bound : l ≤ 4095)
    (ok : NC1.inherit l w = some (state,n)) : n ≤ 4095 := by
  unfold NC1.inherit at ok
  obtain ⟨⟨s,k⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨m,step,done⟩ := Option.bind_eq_some_iff.mp next
  have eq : (s,m) = (state,n) := Option.some.inj done
  have same := (Prod.mk.inj eq).2
  unfold NC1.charge at step
  split at step
  · have value := Option.some.inj step
    omega
  · contradiction

private theorem finished {c : NativeChain.Checks} {digest : Words → Digest}
    {h xs : Words} {b : Word} {a : Receipt}
    (bound : RetainedEpilogue.unified h + b.toNat ≤ 4095)
    (ok : RetainedEpilogue.FinalImage.full c digest h b xs = some a) :
    ∃ s n, NC1.decode a.wire = some (s,n) := by
  unfold RetainedEpilogue.FinalImage.full at ok
  obtain ⟨⟨s,total⟩,prior,guards⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at guards
  split at guards
  · contradiction
  split at guards
  · contradiction
  obtain ⟨i,_,next⟩ := Option.bind_eq_some_iff.mp guards
  obtain ⟨wire,done,ret⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj ret
  exact ⟨_,_,(NC1.finish_spec (inherited_bound bound prior)).mp done⟩

private theorem terminal_counts {t : NC4.Sidecar.Setup.Cache}
    {g : RetainedEpilogue.ComponentChecks A B} {c : NativeChain.Checks}
    {digest : Words → Digest} {es : List NC4.Sidecar.Event} {a : Receipt}
    (walk : NC4.Sidecar.Walk t (RetainedEpilogue.FinalImage.exactTerminal g c digest) es a) :
    ∃ s n, NC1.decode a.wire = some (s,n) := by
  unfold RetainedEpilogue.FinalImage.exactTerminal at walk
  obtain ⟨s,ok,_,last⟩ := RetainedEpilogue.FinalImage.plan_iff.mp walk
  exact finished ok.cap last

def meter (a : Receipt) :=
  (NC1.U32.decode (NC1.U32.narrow a.wire)).map NC1.U32.pair

/-- Even a successful sidecar that subsequently fails Core's profile
cannot have a malformed count in this reader. In particular, projecting
the four registers to machine words here never truncates a value. -/
theorem decoded {w : Buf} {tr : Trace} (ok : ReleaseStream.readWire w = some tr) :
    ∃ s n, NC1.U32.view (NC1.U32.narrow tr.answer.wire) = tr.answer.wire ∧
      meter tr.answer = some (s,n) ∧ NC1.decode tr.answer.wire = some (s,n) ∧
      NC1.depth s ≤ 10 ∧ NC1.depth s ≤ n ∧ n ≤ 4095 := by
  rw [ReleaseStream.fast_reader] at ok
  have full := (NC4.Wire.verify_iff.mp ok).2.2.2
  have walk := ((NC4.Sidecar.accepted _ _ _ _ _).mp full).1
  unfold V33.NativeRoute.Release.plan at walk
  obtain ⟨s,n,h⟩ := terminal_counts walk
  obtain ⟨_,_,depth,lo,hi⟩ := (NC1.decode_spec ..).mp h
  exact ⟨s,n,(NC1.U32.fits h).1,(NC1.U32.backed h).1,h,depth,lo,hi⟩

/-- None for sidecar rejection, a failed decode or a profile mismatch.
The meter is checked before the ABI copy. -/
def worker (w : Buf) : Option Receipt := do
  let tr ← ReleaseStream.readWire w
  let (s,_) ← meter tr.answer
  if s.unrolled = 0 ∧ 0 < s.unified ∧ s.compression = 0 ∧ s.word = 3 then
    some tr.answer
  else none

theorem worker_eq (w : Buf) : worker w = readNative w := by
  unfold worker readNative
  cases e : ReleaseStream.readWire w with
  | none => rfl
  | some tr =>
    obtain ⟨_,_,_,m,n,_⟩ := decoded e
    simp only [Option.bind_eq_bind,Option.bind_some,m,n]

theorem worker_iff {w : Buf} {a : Receipt} :
    worker w = some a ↔ ∃ tr r n, ReleaseStream.readWire w = some tr ∧
      tr.answer = a ∧ coreProfile a r n := by
  rw [worker_eq]
  unfold readNative
  constructor
  · intro h
    obtain ⟨tr,ok,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟨u,r,c,p⟩,n⟩,dec,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i yes
      obtain ⟨rfl,pos,rfl,rfl⟩ := yes
      cases Option.some.inj h
      exact ⟨tr,r,n,ok,rfl,pos,dec⟩
    · contradiction
  · rintro ⟨tr,r,n,read,rfl,pos,dec⟩
    exact Option.bind_eq_some_iff.mpr ⟨tr,read,Option.bind_eq_some_iff.mpr
      ⟨(⟨0,r,0,3⟩,n),dec,ite_eq_left ⟨rfl,pos,rfl,rfl⟩⟩⟩

/-! ## Borrowed slice, protected execution and C++ consumption -/

inductive ThreadPath where
  | spawnFailed
  | joinFailed
  | outerUnwind
  | reserveFailed
  | joined
  deriving DecidableEq

/-- joined denotes ordinary replay including rejection. reserveFailed
also joins, with None from the fallible allocation before replay.
A panic caught by Stream::replay is a normal join returning none. -/
def sysnat (dataPtr outPtr : Bool) (path : ThreadPath) (w : Buf) : Option Buf :=
  if dataPtr = true ∧ outPtr = true ∧ 0 < w.length ∧ w.length ≤ 2^21 then
    match path with
    | .spawnFailed | .joinFailed | .outerUnwind | .reserveFailed => none
    | .joined => (worker w).map core
  else none

/-- Return flag and post-call buffer. A real incoming buffer has size
64. Generality in the initial contents also covers the test sentinel. -/
def effect (before : Buf) (result : Option Buf) : Bool × Buf :=
  (result.isSome,result.getD before)

theorem no_copy (before : Buf) (result : Option Buf) :
    (effect before result).1 = false ↔ result = none ∧ (effect before result).2 = before := by
  cases result <;> simp [effect]

theorem preflight_stop (dp op : Bool) (path : ThreadPath) (w old : Buf)
    (bad : dp = false ∨ op = false ∨ w = [] ∨ 2^21 < w.length) :
    effect old (sysnat dp op path w) = (false,old) := by
  have no : ¬ (dp = true ∧ op = true ∧ 0 < w.length ∧ w.length ≤ 2^21) := by
    rintro ⟨rfl,rfl,pos,bound⟩
    rcases bad with h | h | h | h
    · contradiction
    · contradiction
    · rw [h] at pos
      exact (Nat.lt_irrefl 0) pos
    · exact Nat.not_lt_of_ge bound h
  unfold sysnat
  rw [ite_eq_right no]
  rfl

theorem stopped (dp op : Bool) (path : ThreadPath) (w : Buf) (aborted : path ≠ .joined) :
    sysnat dp op path w = none := by
  unfold sysnat
  split
  · cases path <;> first | rfl | contradiction
  · rfl

private theorem range_of_return {w : Buf} {a : Receipt} (ok : worker w = some a) :
    0 < w.length ∧ w.length ≤ 2^21 := by
  obtain ⟨_,_,_,run,_⟩ := worker_iff.mp ok
  rw [ReleaseStream.fast_reader] at run
  obtain ⟨_,lo,hi,_⟩ := NC4.Wire.verify_iff.mp run
  exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < 9) lo,hi⟩

theorem joined (w : Buf) : sysnat true true .joined w = (worker w).map core := by
  unfold sysnat
  split
  · rfl
  · rename_i bad
    cases e : worker w with
    | none => rfl
    | some a => exact (bad ⟨rfl,rfl,range_of_return e⟩).elim

theorem returned (width : 32 ≤ bits) (fallback : Adapter.Reader) (w : Buf) :
    sysnat true true .joined w = V33.NativeRoute.Release.output bits fallback w := by
  rw [joined,worker_eq,SubmissionBinding.native_reference width]

/-- Capture all checks at once. A caller that observes a copy gets
the raw register bank in the exact Core order, the same decoded meter,
and an exhausted stream whose verification-mode retained vector is
empty. The mathematical retained words are the consumed input. -/
theorem copied {dp op : Bool} {path : ThreadPath} {w bytes : Buf}
    (ok : sysnat dp op path w = some bytes) :
    dp = true ∧ op = true ∧ path = .joined ∧ bytes.length = 64 ∧
    ∃ tr : Trace, ∃ r n : Nat,
      ReleaseStream.readWire w = some tr ∧
      bytes = (bank tr.answer).drop 32 ++ (bank tr.answer).take 32 ∧
      bytes = payload tr.answer.digest tr.answer.statement ∧
      meter tr.answer = some (⟨0,r,0,3⟩,n) ∧
      0 < r ∧ r + 3 ≤ 10 ∧ r + 3 ≤ n ∧ n ≤ 4095 ∧
      NC4.Sparse.ManyPilot.decode (w.drop 4) = some tr.retained ∧
      NC4.Sidecar.replay V33.NativeRoute.Settlement.cache false
        V33.NativeRoute.Release.plan tr.retained = some tr ∧
      tr.rest = [] ∧ tr.expanded = tr.full.length ∧ tr.full.length ≤ 524288 ∧
      NC4.Sidecar.Cursor.project false tr = (tr.answer,[]) := by
  have live : path = .joined := by
    by_contra h
    rw [stopped dp op path w h] at ok
    contradiction
  subst path
  unfold sysnat at ok
  split at ok
  · rename_i guard
    change (worker w).map core = some bytes at ok
    obtain ⟨a,success,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨tr,r,n,read,rfl,pos,dec⟩ := worker_iff.mp success
    have m := (NC1.U32.backed dec).1
    obtain ⟨_,_,maxP,low,high⟩ := (NC1.decode_spec ..).mp dec
    have depth : NC1.depth ⟨0,r,0,3⟩ = r + 3 := by simp [NC1.depth,NC1.bits]; omega
    rw [depth] at maxP low
    rw [ReleaseStream.fast_reader] at read
    have decode := (NC4.Sparse.ManyPilot.retained read).1
    have back := NC4.Sidecar.reconstruct (NC4.Wire.verify_iff.mp read).2.2.2
    have size := (NC4.Wire.project read).2.2.2.1
    have half := SubmissionBinding.order tr.answer
    rw [← ReleaseStream.fast_reader] at read
    exact ⟨guard.1,guard.2.1,rfl,(V33.NativeRoute.copy_halves tr.answer).2.2.1,
      tr,r,n,read,half.2.2.1,half.2.2.2,m,pos,maxP,low,high,
      decode,back.1,back.2.2.1,back.2.2.2.1,size,rfl⟩
  · contradiction

/-- An outer none means the caller rejected the carrier before the
FFI. An inner none means a call returned false. No digest calculation
reads an unchanged buffer. -/
def consume (path : ThreadPath) (w carrier : Buf) : Option (Option Buf) :=
  if carrier.length ≠ 33 ∨ carrier.head? ≠ some 2 then none
  else some (sysnat true true path w)

def compareReceipt (carrier : Buf) : Option (Option Buf) → Bool
  | some (some bytes) => decide (carrier.drop 1 = List.ofFn (keccak bytes))
  | _ => false

def check (path : ThreadPath) (w carrier : Buf) : Bool :=
  compareReceipt carrier (consume path w carrier)

theorem consumed_iff (path : ThreadPath) (w carrier : Buf) (out : Option Buf) :
    consume path w carrier = some out ↔ carrier.length = 33 ∧
      carrier.head? = some 2 ∧ sysnat true true path w = out := by
  unfold consume
  split
  · rename_i bad
    exact iff_of_false (by simp) (fun h => bad.elim (fun ne => ne h.1) (fun ne => ne h.2.1))
  · rename_i good
    simp only [not_or,ne_eq,Decidable.not_not] at good
    exact ⟨fun h => ⟨good.1,good.2,Option.some.inj h⟩,fun h => congrArg some h.2.2⟩

theorem call_iff (path : ThreadPath) (w carrier : Buf) :
    check path w carrier = true ↔
      ∃ bytes, sysnat true true path w = some bytes ∧ carrier = typed (keccak bytes) := by
  constructor
  · intro yes
    unfold check at yes
    cases e : consume path w carrier with
    | none => rw [e] at yes; cases yes
    | some result =>
      cases result with
      | none => rw [e] at yes; cases yes
      | some bytes =>
        obtain ⟨_,tag,ret⟩ := (consumed_iff _ _ _ _).mp e
        rw [e,compareReceipt,decide_eq_true_eq] at yes
        refine ⟨bytes,ret,?_⟩
        cases carrier with
        | nil => cases tag
        | cons head tail =>
          have hh : head = 2 := Option.some.inj tag
          change tail = _ at yes
          rw [hh,yes]
          rfl
  · rintro ⟨bytes,ret,rfl⟩
    have used := (consumed_iff path w (typed (keccak bytes)) (some bytes)).mpr
      ⟨by simp [typed],rfl,ret⟩
    rw [check,used,compareReceipt,decide_eq_true_eq]
    rfl

theorem checked_iff (path : ThreadPath) (w carrier : Buf) :
    check path w carrier = true ↔ path = .joined ∧
      ∃ tr, checked V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
        keccak w carrier tr := by
  rw [call_iff]
  constructor
  · rintro ⟨bytes,ok,rfl⟩
    have live := (copied ok).2.2.1
    subst path
    rw [joined] at ok
    obtain ⟨a,run,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨tr,r,n,read,rfl,profile⟩ := worker_iff.mp run
    rw [ReleaseStream.fast_reader] at read
    exact ⟨rfl,tr,read,⟨r,n,profile⟩,congrArg (fun b => typed (keccak b))
      (V33.NativeRoute.copy_exact tr.answer)⟩
  · rintro ⟨rfl,tr,read,⟨r,n,profile⟩,rfl⟩
    rw [← ReleaseStream.fast_reader] at read
    have run := worker_iff.mpr ⟨tr,r,n,read,rfl,profile⟩
    exact ⟨core tr.answer,by rw [joined,run,Option.map_some],
      congrArg (fun b => typed (keccak b)) (V33.NativeRoute.copy_exact tr.answer).symm⟩

theorem match_release (path : ThreadPath) (w carrier : Buf) (width : 32 ≤ bits)
    (fallback : Adapter.Reader) :
    check path w carrier = true ↔ path = .joined ∧
      V33.NativeRoute.Release.accepts bits fallback w carrier = true := by
  rw [checked_iff,V33.NativeRoute.Release.accepts_iff width]

/-- The caller can reject after Rust returned true and copied the
entire result. The mismatch does not undo this local copy. -/
theorem wrong_receipt {w bytes carrier : Buf} (path : ThreadPath) (old : Buf)
    (ret : sysnat true true path w = some bytes)
    (len : carrier.length = 33) (tag : carrier.head? = some 2)
    (ne : carrier ≠ typed (keccak bytes)) :
    consume path w carrier = some (some bytes) ∧
    effect old (sysnat true true path w) = (true,bytes) ∧ check path w carrier = false := by
  refine ⟨(consumed_iff _ _ _ _).mpr ⟨len,tag,ret⟩,by rw [ret]; rfl,?_⟩
  apply Bool.eq_false_iff.mpr
  unfold Ne
  rw [call_iff]
  rintro ⟨z,h,eq⟩
  have same : bytes = z := Option.some.inj (ret.symm.trans h)
  exact ne (by rw [same]; exact eq)

/-! ## Truncation and the nine-byte diagnostic -/

theorem read_refusal {w : Buf} (no : ReleaseStream.readWire w = none)
    (path : ThreadPath) (old carrier : Buf) :
    effect old (sysnat true true path w) = (false,old) ∧ check path w carrier = false := by
  have ret : sysnat true true path w = none := by
    by_cases h : path = .joined
    · subst path
      simp only [joined,worker,no,Option.bind_eq_bind,Option.bind_none,Option.map_none]
    · exact stopped _ _ _ _ h
  refine ⟨by rw [ret]; rfl,Bool.eq_false_iff.mpr ?_⟩
  unfold Ne
  rw [call_iff]
  rintro ⟨_,ok,_⟩
  rw [ret] at ok
  contradiction

theorem short_slice {w tail : Buf} {tr : Trace}
    (full : ReleaseStream.readWire (w ++ tail) = some tr) (cut : tail ≠ [])
    (path : ThreadPath) (old carrier : Buf) :
    effect old (sysnat true true path w) = (false,old) ∧ check path w carrier = false := by
  apply read_refusal
  rw [ReleaseStream.fast_reader] at full ⊢
  exact NC4.Wire.no_prefix full cut

section Front
open NC4.Sidecar.Cursor (State init execute no_recovery)

/-- Verification mode does not append to the retained array on EOF. -/
def advanceReads (valid : Word → Bool) (bad : Word → Word) : Nat → State → State
  | 0,s => s
  | n+1,s => advanceReads valid bad n (NC4.Sidecar.Cursor.get false valid bad s).2

theorem after_eof (valid : Word → Bool) (bad : Word → Word) (n i : Nat) :
    advanceReads valid bad n ⟨[],[],i,false⟩ = ⟨[],[],i+n,false⟩ := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [advanceReads]
    change advanceReads valid bad n ⟨[],[],i+1,false⟩ = _
    rw [ih,show i+1+n = i+(n+1) by omega]

def rawRead := NC4.Sidecar.Cursor.get false (fun _ => true) id
def skipRaw := advanceReads (fun _ => true) id

inductive FrontStop where
  | x0 | countOverflow | zeroUnified | next
  deriving DecidableEq

def countGuard (n : Word) : FrontStop :=
  match NC1.U32.add 4095 0 n with
  | none => .countOverflow
  | some _ => if 0 < n.toNat then .next else .zeroUnified

/-- The first register is checked after all 32 triples. The final
read below is the unified count. The trailing I/T count comes later.
Only the explicit reads and assertions through this point are modeled. -/
def registerFront (bad : Word → Word) (s : State) : FrontStop × State :=
  let first := rawRead s
  let regs := skipRaw (32*3-1) first.2
  if first.1 ≠ 0 then (.x0,regs) else
  let pc := skipRaw 3 regs
  let ch := advanceReads (fun w => decide (w.toNat < 2013265921)) bad ((6+1)*6) pc
  let last := rawRead ch
  (countGuard last.1,last.2)

def front (bad : Word → Word) (w : Buf) : Option (FrontStop × State) :=
  if 9 ≤ w.length ∧ w.length ≤ NC4.Wire.limit ∧ w.take 4 = NC4.Wire.header then
    (NC4.Sparse.unpack (w.drop 4)).map fun xs =>
      registerFront bad (skipRaw (16*8) (init xs))
  else none

theorem first_miss :
    skipRaw 32 (init zeros32) = ⟨[],[],32,true⟩ ∧
    rawRead (skipRaw 32 (init zeros32)) = (0,⟨[],[],33,false⟩) := by
  exact ⟨rfl,rfl⟩

private theorem end_setup :
    skipRaw (16*8) (init zeros32) = ⟨[],[],128,false⟩ :=
  after_eof (fun _ => true) id 95 33

theorem assertion (bad : Word → Word) :
    front bad (sample 128) = some (.zeroUnified,⟨[],[],270,false⟩) := by
  have bytes := ReleaseFailureSource.fixture_wire.2.2.1
  have header : 9 ≤ (sample 128).length ∧ (sample 128).length ≤ NC4.Wire.limit ∧
      (sample 128).take 4 = NC4.Wire.header := by decide +kernel
  rw [front,ite_eq_left header,bytes,Option.map_some,end_setup]
  have ch : advanceReads (fun w => decide (w.toNat < 2013265921)) bad 42
      ⟨[],[],227,false⟩ = ⟨[],[],269,false⟩ :=
    after_eof _ bad 42 227
  let next := fun s : State => some (countGuard (rawRead s).1,(rawRead s).2)
  exact congrArg next ch

theorem invalid_suffix {R : Type} (cache : NC4.Sidecar.Setup.Cache)
    (plan : NC4.Sidecar.Plan R) (bad : Word → Word)
    {why : FrontStop} {s : State} (atStop : front bad (sample 128) = some (why,s)) :
    why = .zeroUnified ∧ s.expanded - zeros32.length = 238 ∧
    s.input = [] ∧ s.retained = [] ∧ s.valid = false ∧
    execute cache false bad plan s = none := by
  rw [assertion] at atStop
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj atStop.symm)
  exact ⟨rfl,by decide,rfl,rfl,rfl,no_recovery bad _ rfl⟩

end Front

def sentinel : Buf := List.replicate 64 0x5a

theorem mock (path : ThreadPath) (carrier old : Buf) :
    effect old (sysnat true true path (sample 128)) = (false,old) ∧
      check path (sample 128) carrier = false := by
  apply read_refusal
  rw [ReleaseStream.fast_reader]
  exact ReleaseFailureSource.fixture_reader.1

theorem diagnostic :
    effect sentinel (sysnat true true .joined []) = (false,sentinel) ∧
    effect sentinel (sysnat true true .joined (sample 128)) = (false,sentinel) ∧
    effect sentinel (sysnat true true .spawnFailed (sample 128)) = (false,sentinel) ∧
    effect sentinel (sysnat true true .joinFailed (sample 128)) = (false,sentinel) ∧
    effect sentinel (sysnat true true .outerUnwind (sample 128)) = (false,sentinel) ∧
    effect sentinel (sysnat true true .reserveFailed (sample 128)) = (false,sentinel) :=
  ⟨preflight_stop true true .joined [] sentinel (.inr (.inr (.inl rfl))),
    (mock .joined [] sentinel).1,(mock .spawnFailed [] sentinel).1,
    (mock .joinFailed [] sentinel).1,(mock .outerUnwind [] sentinel).1,
    (mock .reserveFailed [] sentinel).1⟩

/-! ## Historical identity, independent readback and the original ledger -/

/-- Convert an observed Core buffer back to the register order used
in the independent record only on a true return. The false branch
retains the supplied bytes. The sent field survives either return. -/
def record (w old : Buf) (path : ThreadPath) : ReleaseIndependent.Readback :=
  match sysnat true true path w with
  | none => ⟨false,old,some w⟩
  | some bytes => ⟨true,SubmissionBinding.swap bytes,some w⟩

/-- A stopped host on a wire the pure reader would accept is detected.
Failure of this check must not be converted to a missing submission. -/
theorem record_iff (w old : Buf) (path : ThreadPath) :
    SubmissionBinding.matchesRead (record w old path) = true ↔
      path = .joined ∨ worker w = none := by
  have base : SubmissionBinding.emitted (some w) = (worker w).map bank := by
    rw [worker_eq,SubmissionBinding.emitted,Option.bind_some]
  by_cases live : path = .joined
  · subst path
    refine ⟨fun _ => .inl rfl,fun _ => ?_⟩
    rw [SubmissionBinding.matchesRead,decide_eq_true_eq,record,joined]
    cases h : worker w with
    | none =>
      change SubmissionBinding.emitted (some w) = none
      rw [base,h,Option.map_none]
    | some a =>
      change SubmissionBinding.emitted (some w) = some (SubmissionBinding.swap (core a))
      have order : core a = SubmissionBinding.swap (bank a) :=
        (SubmissionBinding.order a).2.2.1
      rw [base,h,Option.map_some,order,SubmissionBinding.involution (SubmissionBinding.order a).2.1]
  · rw [or_iff_right live,SubmissionBinding.matchesRead,decide_eq_true_eq,record,
      stopped true true path w live]
    change SubmissionBinding.emitted (some w) = none ↔ _
    rw [base]
    cases worker w <;> simp

/-- Public 320-transfer control. See full_statement_verifier/tests/common/
miri_stream.rs 12–19, docs/native_ext6_erc320.json 6,47–61 and
the separate inspect_core_pin.rs diagnostic. Its printed prefix check
alone establishes neither the remaining 32 bytes nor the tagged meter. -/
def archiveBytes := SubmissionBinding.swap ReleaseBinding.ercRegisters
def archiveCounts := NC4.Sparse.bytesOf [0,2,0,0xe6010363]

theorem archive_wrong :
    archiveBytes.length = 64 ∧ archiveBytes.take 32 ≠ List.ofFn key ∧
      ReleaseStream.stateOf archiveCounts = some ReleaseBinding.ercMeter := by
  have len := ReleaseBinding.historical_values.1
  have half : (ReleaseBinding.ercRegisters.drop 32).length = 32 := by
    rw [List.length_drop,len]
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  rw [archiveBytes,SubmissionBinding.swap,List.take_left' half]
  exact ReleaseBinding.historical_mismatch

/-- These are checks on the raw bank and meter, not assumptions about
the archive's origin. The carrier used at this call need not identify
an approved release job. -/
theorem archive_call {w : Buf} {f : ReleaseStream.Files} {d : ReleaseStream.Report}
    (read : ReleaseStream.check w f = some d)
    (registers : f.registers = ReleaseBinding.ercRegisters) (counts : f.counts = archiveCounts) :
    sysnat true true .joined w = some archiveBytes ∧
    f.carrier = typed (keccak archiveBytes) ∧ check .joined w f.carrier = true ∧
    d.totals = (5,54) ∧ meter d.tr.answer = some (⟨0,2,0,3⟩,54) := by
  have v := ReleaseStream.verified read
  have state : ReleaseStream.stateOf f.counts = some d.a.meter := by
    rw [ReleaseStream.stateOf,ReleaseStream.vector_iff.mpr v.parsed.counts]
    rfl
  rw [counts,archive_wrong.2.2] at state
  have raw : d.tr.answer.wire = ReleaseBinding.ercMeter :=
    v.meter.symm.trans (Option.some.inj state).symm
  have dec := ReleaseBinding.historical_values.2.2.2.1
  rw [← raw] at dec
  have both := Prod.mk.inj (Option.some.inj (v.profile.2.symm.trans dec))
  have rounds : d.rounds = 2 := congrArg NC1.Regs.unified both.1
  have fields := ReleaseStream.layout read
  have out : d.value = archiveBytes := by
    rw [fields.2.1,registers]
    rfl
  have ret := (ReleaseStream.returned_bytes (bits := 32) le_rfl (fun _ => 0) read).1
  rw [← returned (bits := 32) le_rfl (fun _ => 0),out] at ret
  have tag := fields.2.2.1.trans (congrArg (fun bs => typed (keccak bs)) out)
  refine ⟨ret,tag,(call_iff _ _ _).mpr ⟨_,ret,tag⟩,?_,(NC1.U32.backed dec).1⟩
  change (d.rounds + 3,d.components) = (5,54)
  exact Prod.ext (show d.rounds + 3 = 5 by omega) both.2

/-- Directly cover the diagnostic's last-byte cut on any positive
common replay. A host failure on the original accepted wire causes
an independent readback mismatch, even with the same sentinel. -/
theorem control_pair {w : Buf} {f : ReleaseStream.Files} {d : ReleaseStream.Report}
    (read : ReleaseStream.check w f = some d)
    (path : ThreadPath) (interrupted : path ≠ .joined) :
    effect sentinel (sysnat true true .joined (w.take (w.length-1))) = (false,sentinel) ∧
    check .joined (w.take (w.length-1)) f.carrier = false ∧
    effect sentinel (sysnat true true path w) = (false,sentinel) ∧
    SubmissionBinding.matchesRead (record w sentinel path) = false := by
  have run := (ReleaseStream.verified read).source.1
  have lo := (NC4.Wire.verify_iff.mp run).2.1
  have tail : w.drop (w.length-1) ≠ [] := by
    intro empty
    have eq := congrArg List.length empty
    rw [List.length_drop,List.length_nil] at eq
    omega
  have whole : ReleaseStream.readWire
      (w.take (w.length-1) ++ w.drop (w.length-1)) = some d.tr := by
    rw [List.take_append_drop,ReleaseStream.fast_reader]
    exact run
  have cut := short_slice whole tail .joined sentinel f.carrier
  have good : worker w = some d.tr.answer :=
    worker_iff.mpr ⟨d.tr,d.rounds,d.components,
      by rw [ReleaseStream.fast_reader]; exact run,rfl,(ReleaseStream.verified read).profile⟩
  refine ⟨cut.1,cut.2,?_,Bool.eq_false_iff.mpr ?_⟩
  · rw [stopped _ _ _ _ interrupted]
    rfl
  · unfold Ne
    rw [record_iff,good]
    intro h
    cases h.resolve_left interrupted

/-- Comparing the bytes consumed by Core suffices for this release
test. No inequality between two hash results is inferred. -/
theorem wrong_bank {w bytes : Buf} (batch : Batch)
    (returnedBytes : sysnat true true .joined w = some bytes)
    (wrong : bytes.take 32 ≠ List.ofFn key) :
    ReleaseFailureSource.returnsFor batch w = false := by
  apply Bool.eq_false_iff.mpr
  unfold Ne
  rw [ReleaseFailureSource.returns_iff batch w (bits := 32) le_rfl (fun _ => 0),
    ← returned (bits := 32) le_rfl (fun _ => 0),returnedBytes]
  intro h
  apply wrong
  rw [Option.some.inj h,queryBytes,List.take_left' List.length_ofFn]

theorem archive_excludes [DecidableEq U] (d : Inputs C T U B K A D)
    (study : Study C) (cs : Finset C) (valid : Digest → Prop) (width : 32 ≤ d.bits)
    (c : C) (hc : c ∈ cs) (flag : ReleaseFailureSource.bareFailure d c = true)
    {f : ReleaseStream.Files} {r : ReleaseStream.Report}
    (replay : ReleaseStream.check ((d.engineAt c).exportProof none).wire f = some r)
    (registers : f.registers = ReleaseBinding.ercRegisters) :
    ¬ Target d study cs valid := by
  have out : r.value = archiveBytes := by
    rw [(ReleaseStream.layout replay).2.1,registers]
    rfl
  have ret := (ReleaseStream.returned_bytes width d.fallback replay).1
  rw [← returned width d.fallback,out] at ret
  have off := wrong_bank (FixedExecution.selection (d.boundAt c)).batch ret archive_wrong.2.1
  apply ReleaseFailureSource.exclusion d study cs valid width c hc
  simp [ReleaseFailureSource.exclusionTest,flag,ReleaseFailureSource.fallbackPass,off]

/-- Minimal observation test. No count file, full stream archive, or
chain hash inverse is needed. An observed negative, short result, or
wrong recursion half on this precise no-body callback cannot coexist
with both a matching independent readback and the original price.
In particular a failed host on a good wire can fail matchesRead.
This alone does not charge review or remove the coin. -/
theorem callback_conflict [DecidableEq U] (d : Inputs C T U B K A D)
    (study : Study C) (cs : Finset C) (valid : Digest → Prop) (width : 32 ≤ d.bits)
    (c : C) (hc : c ∈ cs) (flag : ReleaseFailureSource.bareFailure d c = true)
    (sent : (d.raw c).sent = some ((d.engineAt c).exportProof none).wire)
    (bad : (d.raw c).returned = false ∨ (d.raw c).registers.length ≠ 64 ∨
      (d.raw c).registers.drop 32 ≠ List.ofFn key) :
    SubmissionBinding.matchesRead (d.raw c) = false ∨ ¬ Target d study cs valid := by
  by_cases agree : SubmissionBinding.matchesRead (d.raw c) = true
  · right
    intro paid
    have must := ReleaseFailureSource.paid_requires d study cs valid width paid c hc flag
    have pass := (ReleaseFailureSource.fallback_iff (d.boundAt c) (d.engineAt c)
      width d.fallback).mpr must.1
    rw [ReleaseFailureSource.fallbackPass,
      ReleaseFailureSource.returns_iff _ _ width d.fallback] at pass
    rw [SubmissionBinding.reference_eq width d.fallback,SubmissionBinding.reference,
      sent,Option.bind_some,pass] at agree
    change ((d.raw c).returned && decide ((d.raw c).registers.length = 64 ∧
      queryBytes (FixedExecution.selection (d.boundAt c)).batch =
        SubmissionBinding.swap (d.raw c).registers)) = true at agree
    rw [Bool.and_eq_true,decide_eq_true_eq] at agree
    obtain ⟨yes,len,eq⟩ := agree
    rcases bad with no | short | wrong
    · exact Bool.noConfusion (yes.symm.trans no)
    · exact short len
    · have half : ((d.raw c).registers.drop 32).length = 32 := by
        rw [List.length_drop,len]
      have heads := congrArg (List.take 32) eq
      rw [queryBytes,SubmissionBinding.swap,List.take_left' List.length_ofFn,
        List.take_left' half] at heads
      exact wrong heads.symm
  · exact .inl (Bool.eq_false_iff.mpr agree)

/-! ## Native claims before key deduplication

Projection to already extracted native type 02 entries. The whole
block still needs the original 32-blob limit, selected data outputs
and checks on all other types. A native key retains its tag at
DecodeNEVMVersionHash. The helper can permit an old omission. The
later connection and finality decisions remain ReleaseFailureSource.omission.
Queue cancellation is a separate failure. Using all for the verdict
does not claim workers actually ran after a peer had failed.
-/

structure Claim where
  txid : BitVec 256
  receipt : Hash
  data : Option Buf
  path : ThreadPath

def Claim.wire (x : Claim) : Buf := x.data.getD []
def Claim.tag (x : Claim) : Buf := typed x.receipt
def Claim.input (x : Claim) : V33.NativeRoute.History.Input := ⟨x.receipt,x.wire⟩

def Claim.queueOK (x : Claim) : Bool :=
  if x.wire = [] then true else check x.path x.wire x.tag

structure Context where
  legacy : Bool
  mtp : Int
  reference : Option Int
  cancelled : Bool

def required (c : Context) : Bool :=
  (c.reference.map (fun t => decide (t - 7200 ≤ c.mtp))).getD false

def screen (c : Context) (x : Claim) : Bool :=
  decide (x.wire.length ≤ 2097152 ∧ (required c = true → x.wire ≠ []))

inductive Verdict where
  | consensusInvalid | auxiliaryInvalid | valid
  deriving DecidableEq

def verdict (c : Context) (xs : List Claim) : Verdict :=
  if xs.isEmpty then .valid
  else if c.legacy then .consensusInvalid
  else if xs.all (screen c) then
    if c.cancelled && xs.any (fun x => !x.wire.isEmpty) then .auxiliaryInvalid
    else if xs.all Claim.queueOK then .valid else .auxiliaryInvalid
  else .auxiliaryInvalid

theorem each (c : Context) (xs : List Claim) (ok : verdict c xs = .valid)
    (x : Claim) (hx : x ∈ xs) :
    c.legacy = false ∧ x.wire.length ≤ 2097152 ∧
    (required c = true → x.wire ≠ []) ∧
    (x.wire ≠ [] → check x.path x.wire x.tag = true) := by
  have nonempty : xs.isEmpty = false := by
    cases xs with
    | nil => cases hx
    | cons => rfl
  rw [verdict,nonempty] at ok
  simp only [Bool.false_eq_true,ite_false] at ok
  split at ok
  · contradiction
  rename_i active
  split at ok
  · rename_i sizes
    split at ok
    · contradiction
    split at ok
    · rename_i queue
      have pass := List.all_eq_true.mp sizes x hx
      rw [screen,decide_eq_true_eq] at pass
      refine ⟨Bool.eq_false_iff.mpr active,pass.1,pass.2,?_⟩
      intro has
      have verified := List.all_eq_true.mp queue x hx
      rw [Claim.queueOK,ite_eq_right has] at verified
      exact verified
    · contradiction
  · contradiction

/-- The memory pointer is retained along with the three persistent
metadata fields. Missing and present-but-empty data remain distinct. -/
structure Meta where
  txid : BitVec 256
  size : Nat
  mtp : Int
  data : Option Buf

def metadata (c : Context) (x : Claim) : Meta :=
  ⟨x.txid,x.wire.length,c.mtp,x.data⟩

abbrev Store := Buf → Option Meta

def emptyStore : Store := fun _ => none

def emplace (c : Context) (db : Store) (x : Claim) : Store := fun tag =>
  match db tag with
  | some m => some m
  | none => if tag = x.tag then some (metadata c x) else none

def retain (c : Context) (db : Store) (xs : List Claim) : Store :=
  if verdict c xs = .valid then xs.foldl (emplace c) db else db

theorem preserve (c : Context) (db : Store) (xs : List Claim) (tag : Buf) (m : Meta)
    (old : db tag = some m) :
    xs.foldl (emplace c) db tag = some m := by
  induction xs generalizing db with
  | nil => exact old
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    simp [emplace,old]

theorem first_at (c : Context) (db : Store) (x : Claim) (xs : List Claim)
    (ok : verdict c (x :: xs) = .valid) (free : db x.tag = none) :
    retain c db (x :: xs) x.tag = some (metadata c x) := by
  rw [retain,ite_eq_left ok,List.foldl_cons]
  apply preserve
  simp [emplace,free]

private theorem has_key (c : Context) (xs : List Claim) (db : Store) (tag : Buf)
    (free : db tag = none) :
    (xs.foldl (emplace c) db tag).isSome = true ↔ ∃ x ∈ xs, x.tag = tag := by
  induction xs generalizing db with
  | nil => simp [free]
  | cons x xs ih =>
    rw [List.foldl_cons]
    by_cases eq : tag = x.tag
    · have here : emplace c db x tag = some (metadata c x) := by
        rw [emplace,free]
        simp [eq]
      rw [preserve c _ xs _ _ here]
      exact ⟨fun _ => ⟨x,List.mem_cons_self ..,eq.symm⟩,fun _ => rfl⟩
    · have miss : emplace c db x tag = none := by
        rw [emplace,free]
        simp [eq]
      rw [ih _ miss]
      constructor
      · rintro ⟨y,mem,same⟩
        exact ⟨y,List.mem_cons_of_mem _ mem,same⟩
      · rintro ⟨y,mem,same⟩
        rcases List.mem_cons.mp mem with rfl | tail
        · exact (eq same.symm).elim
        · exact ⟨y,tail,same⟩

theorem rollback (c : Context) (db : Store) (xs : List Claim) (x : Claim)
    (mem : x ∈ xs) (present : x.wire ≠ []) (bad : check x.path x.wire x.tag = false) :
    verdict c xs ≠ .valid ∧ retain c db xs = db := by
  have no : verdict c xs ≠ .valid := fun ok =>
    Bool.false_ne_true (bad.symm.trans ((each c xs ok x mem).2.2.2 present))
  exact ⟨no,by rw [retain,ite_eq_right no]⟩

theorem duplicate_mock (c : Context) (db : Store) (pre post : List Claim)
    (first : Claim) (later : BitVec 256) (path : ThreadPath) :
    let second : Claim := ⟨later,first.receipt,some (sample 128),path⟩
    let batch := pre ++ first :: second :: post
    verdict c batch ≠ .valid ∧ retain c db batch = db := by
  intro second batch
  apply rollback c db batch second
  · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · change sample 128 ≠ []
    decide +kernel
  · exact (mock path second.tag []).2

/-! ## Exactly when these helper inputs suffice for SourceHistory.inputsOK

Check the observed native key set against the native projection of
the newly constructed, initially empty map. No sorting hypothesis is
used for coverage. Header order, raw attachment order and chain checks
remain in SourceHistory.step. Never regenerate the input list by
iterating a map. -/

def populate (base : SourceHistory.Commit) (xs : List Claim) : SourceHistory.Commit :=
  { base with inputs := xs.map Claim.input }

def keyCheck (c : Context) (base : SourceHistory.Commit) (xs : List Claim) : Bool :=
  let keys := base.block.keys
  let db := retain c emptyStore xs
  decide (keys.map typed).Nodup &&
    (keys.all fun k => (db (typed k)).isSome) &&
    (xs.all fun x => decide (x.tag ∈ keys.map typed))

private theorem nonempty_input (width : 32 ≤ bits) (env : V33.NativeRoute.History.Policy)
    (base : SourceHistory.Commit) (xs : List Claim)
    (yes : SourceHistory.inputsOK bits env (populate base xs) = true) :
    ∀ x ∈ xs, x.wire ≠ [] := by
  intro x hx
  have mem : x.input ∈ (populate base xs).inputs := List.mem_map.mpr ⟨x,hx,rfl⟩
  have ok := (SourceHistory.input_checks yes).2.2 x.input mem
  obtain ⟨tr,run⟩ := (V33.NativeRoute.Release.accepts_iff width _ _ _).mp ok
  have lo : 9 ≤ x.wire.length := (NC4.Wire.verify_iff.mp run.1).2.1
  intro zero
  rw [zero] at lo
  exact (by decide : ¬ 9 ≤ ([] : Buf).length) lo

theorem inputs_iff (width : 32 ≤ bits) (env : V33.NativeRoute.History.Policy)
    (c : Context) (base : SourceHistory.Commit) (xs : List Claim)
    (passed : verdict c xs = .valid) (keys : keyCheck c base xs = true) :
    SourceHistory.inputsOK bits env (populate base xs) = true ↔
      ∀ x ∈ xs, x.wire ≠ [] := by
  constructor
  · exact nonempty_input width env base xs
  · intro present
    simp only [keyCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at keys
    obtain ⟨⟨uniq,lookup⟩,included⟩ := keys
    unfold SourceHistory.inputsOK
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true uniq,List.all_eq_true.mpr ?_⟩,List.all_eq_true.mpr ?_⟩
    · intro k hk
      have h := lookup k hk
      rw [retain,ite_eq_left passed] at h
      obtain ⟨x,mem,tag⟩ := (has_key c xs emptyStore (typed k) rfl).mp h
      apply decide_eq_true
      exact List.mem_map.mpr ⟨x.input,List.mem_map.mpr ⟨x,mem,rfl⟩,tag⟩
    · intro u hu
      change u ∈ xs.map Claim.input at hu
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hu
      have yes := (each c xs passed x mem).2.2.2 (present x mem)
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (included x mem),
        ((match_release x.path x.wire x.tag width env.bad).mp yes).2⟩

/-- A fresh required-data block supplies the whole native acceptance
test, including duplicates. The other three checks are unchanged. -/
theorem required_step (width : 32 ≤ bits) (env : V33.NativeRoute.History.Policy)
    (book : SourceHistory.Book) (prior : V33.NativeRoute.History.State)
    (c : Context) (base : SourceHistory.Commit) (xs : List Claim)
    (passed : verdict c xs = .valid) (due : required c = true)
    (keys : keyCheck c base xs = true) :
    let recd := populate base xs
    SourceHistory.step bits env book prior recd = true ↔
      SourceHistory.headerOK env.first book prior recd = true ∧
      SourceHistory.widths prior recd = true ∧ SourceHistory.rawOK book recd = true := by
  intro recd
  have checks : SourceHistory.inputsOK bits env recd = true :=
    (inputs_iff width env c base xs passed keys).mpr
      (fun x mem => (each c xs passed x mem).2.2.1 due)
  rw [SourceHistory.step,checks,Bool.and_true,Bool.and_eq_true,Bool.and_eq_true,and_assoc]

/-- Even with a matching final map and a permitted historical omission,
the empty occurrence cannot instantiate a checked source step. -/
theorem omitted (width : 32 ≤ bits) (env : V33.NativeRoute.History.Policy)
    (book : SourceHistory.Book) (prior : V33.NativeRoute.History.State)
    (c : Context) (base : SourceHistory.Commit) (xs : List Claim)
    (passed : verdict c xs = .valid)
    (x : Claim) (mem : x ∈ xs) (absent : x.wire = []) :
    required c = false ∧ SourceHistory.step bits env book prior (populate base xs) = false := by
  refine ⟨Bool.eq_false_iff.mpr (fun h => (each c xs passed x mem).2.2.1 h absent),
    Bool.eq_false_iff.mpr ?_⟩
  intro success
  have inputs := (SourceHistory.parts success).2.2.2
  exact nonempty_input width env base xs inputs x mem absent

/- Scope of the source link
The Rust and C++ branch projections use the pinned Lean verifier,
counter and hash functions. Compilation, ABI layout, successful
allocation where required, unwind behavior, queue observations and
the live deployment need independent evidence. Map keys denote the
native projection in a single successful helper call. Construction of
the ordered claims, native activation, the selected MTP reference
(including disk replay), representable time arithmetic, the actual
map, prior state and the corresponding book are external. Neither the
test fixture nor this projection supplies a release engine, an origin
for a callback, a completed chain, or an observed population.
-/

#print axioms inherited_bound
#print axioms finished
#print axioms terminal_counts
#print axioms meter
#print axioms decoded
#print axioms worker
#print axioms worker_eq
#print axioms worker_iff
#print axioms ThreadPath
#print axioms sysnat
#print axioms effect
#print axioms no_copy
#print axioms preflight_stop
#print axioms stopped
#print axioms range_of_return
#print axioms joined
#print axioms returned
#print axioms copied
#print axioms consume
#print axioms compareReceipt
#print axioms check
#print axioms consumed_iff
#print axioms call_iff
#print axioms checked_iff
#print axioms match_release
#print axioms wrong_receipt
#print axioms read_refusal
#print axioms short_slice
#print axioms advanceReads
#print axioms after_eof
#print axioms rawRead
#print axioms skipRaw
#print axioms FrontStop
#print axioms countGuard
#print axioms registerFront
#print axioms front
#print axioms first_miss
#print axioms end_setup
#print axioms assertion
#print axioms invalid_suffix
#print axioms sentinel
#print axioms mock
#print axioms diagnostic
#print axioms record
#print axioms record_iff
#print axioms archiveBytes
#print axioms archiveCounts
#print axioms archive_wrong
#print axioms archive_call
#print axioms control_pair
#print axioms wrong_bank
#print axioms archive_excludes
#print axioms callback_conflict
#print axioms Claim
#print axioms Claim.wire
#print axioms Claim.tag
#print axioms Claim.input
#print axioms Claim.queueOK
#print axioms Context
#print axioms required
#print axioms screen
#print axioms Verdict
#print axioms verdict
#print axioms each
#print axioms Meta
#print axioms metadata
#print axioms Store
#print axioms emptyStore
#print axioms emplace
#print axioms retain
#print axioms preserve
#print axioms first_at
#print axioms has_key
#print axioms rollback
#print axioms duplicate_mock
#print axioms populate
#print axioms keyCheck
#print axioms nonempty_input
#print axioms inputs_iff
#print axioms required_step
#print axioms omitted

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreResult
