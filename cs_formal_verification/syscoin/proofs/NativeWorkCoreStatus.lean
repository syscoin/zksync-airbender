import NativeWorkCoreResult
import NativeWorkGuestRun

/-!
Returning native receipt checks in syscoin/syscoin at
e154b0dbc70b667fcd52fef3f56534f96e001f61, src/native/src/lib.rs:6-83,
src/native/proof.h:12-25 and src/validation.cpp:6359-6368.

Keep failure to start a worker distinct from a proof verdict. Recover the
old acceptance predicate by projection, including early returns. The caller
only hashes the output actually produced by this invocation. ThreadPath
has the external meaning and pointer preconditions of NativeWorkCoreResult.
This is a functional model. It does not establish compiler equivalence or
supply an execution witness for the inherited child.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreStatus

open CoreResult (ThreadPath)
open V33.Guest (Buf keccak)
open NativeChain.Boundary (checked payload typed)
open RetainedEpilogue
open RetainedEpilogue.Unified.Statement (iterations CompleteSlice)
open WorkStops.CPU

attribute [local irreducible] V33.Pinned.digest V33.Guest.keccak
  V33.NativeRoute.Release.output ReleaseStream.readWire

inductive Status where
  | invalid
  | valid
  | unavailable
  deriving DecidableEq

/-- Exactly one returning branch supplies bytes for the caller. -/
inductive Reply where
  | invalid
  | valid (bytes : Buf)
  | unavailable

def Reply.output : Reply → Option Buf
  | .valid b => some b
  | _ => none

def Reply.status : Reply → Status
  | .valid _ => .valid
  | .unavailable => .unavailable
  | .invalid => .invalid

def Reply.write (old : Buf) : Reply → Buf
  | .valid b => b
  | _ => old

def fromWorker : Option Buf → Reply
  | some b => .valid b
  | none => .invalid

/-- An allocation failure inside replay is a joined rejection. Only
worker creation failure after preflight returns Unavailable. -/
def invoke (dp op : Bool) (path : ThreadPath) (w : Buf) : Reply :=
  if dp = true ∧ op = true ∧ 0 < w.length ∧ w.length ≤ 2^21 then
    match path with
    | .spawnFailed => .unavailable
    | .joinFailed | .outerUnwind | .reserveFailed => .invalid
    | .joined => fromWorker ((CoreResult.worker w).map SubmissionBinding.core)
  else .invalid

def compareCarrier (carrier : Buf) : Reply → Status
  | .valid bytes =>
      if carrier.drop 1 = List.ofFn (keccak bytes) then .valid else .invalid
  | .invalid => .invalid
  | .unavailable => .unavailable

def verify (path : ThreadPath) (w carrier : Buf) : Status :=
  if carrier.length ≠ 33 ∨ carrier.head? ≠ some 2 then .invalid
  else compareCarrier carrier (invoke true true path w)

theorem fromWorker_output (x : Option Buf) : (fromWorker x).output = x := by
  cases x <;> rfl

theorem outputs (dp op : Bool) (path : ThreadPath) (w : Buf) :
    (invoke dp op path w).output = CoreResult.sysnat dp op path w := by
  unfold invoke CoreResult.sysnat
  split
  · cases path with
    | joined => exact fromWorker_output _
    | spawnFailed | joinFailed | outerUnwind | reserveFailed => rfl
  · rfl

theorem buffer (dp op : Bool) (path : ThreadPath) (w old : Buf) :
    (decide ((invoke dp op path w).status = .valid),
      Reply.write old (invoke dp op path w)) =
      CoreResult.effect old (CoreResult.sysnat dp op path w) := by
  rw [← outputs]
  cases (invoke dp op path w) <;> rfl

theorem fromWorker_available (out : Option Buf) : (fromWorker out).status ≠ .unavailable := by
  cases out <;> intro h <;> cases h

theorem unavailable (dp op : Bool) (path : ThreadPath) (w : Buf) :
    (invoke dp op path w).status = .unavailable ↔
      (dp = true ∧ op = true ∧ 0 < w.length ∧ w.length ≤ 2^21) ∧
      path = .spawnFailed := by
  constructor
  · intro h
    unfold invoke at h
    split at h
    · rename_i ok
      refine ⟨ok,?_⟩
      cases path with
      | spawnFailed => rfl
      | joined => exact (fromWorker_available ((CoreResult.worker w).map SubmissionBinding.core) h).elim
      | joinFailed | outerUnwind | reserveFailed => cases h
    · cases h
  · rintro ⟨ok,rfl⟩
    simp only [invoke,ite_eq_left ok,Reply.status]

theorem propagate (carrier : Buf) (r : Reply) :
    compareCarrier carrier r = .unavailable ↔ r.status = .unavailable := by
  cases r with
  | valid bytes =>
    by_cases h : carrier.drop 1 = List.ofFn (keccak bytes)
    · simp [compareCarrier,Reply.status,h]
    · simp [compareCarrier,Reply.status,h]
  | invalid => exact Iff.rfl
  | unavailable => exact Iff.rfl

/-- Tag and size checks run before worker creation. A local startup
failure propagates through the C++ comparison only on that path. -/
theorem unavailable_iff (path : ThreadPath) (w carrier : Buf) :
    verify path w carrier = .unavailable ↔
      carrier.length = 33 ∧ carrier.head? = some 2 ∧
      0 < w.length ∧ w.length ≤ 2^21 ∧ path = .spawnFailed := by
  unfold verify
  split
  · rename_i early
    exact iff_of_false (by intro h; cases h)
      (fun h => early.elim (fun ne => ne h.1) (fun ne => ne h.2.1))
  · rename_i late
    simp only [not_or,ne_eq,Decidable.not_not] at late
    rw [propagate,unavailable]
    exact ⟨fun h => ⟨late.1,late.2,h.1.2.2.1,h.1.2.2.2,h.2⟩,
      fun h => ⟨⟨rfl,rfl,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩⟩

theorem comparison (carrier : Buf) (r : Reply) :
    compareCarrier carrier r = .valid ↔
      CoreResult.compareReceipt carrier (some r.output) = true := by
  cases r with
  | valid b =>
    simp only [compareCarrier, Reply.output, CoreResult.compareReceipt, decide_eq_true_eq]
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by intro h; cases h) (by assumption)
  | invalid => simp [compareCarrier, Reply.output, CoreResult.compareReceipt]
  | unavailable => simp [compareCarrier, Reply.output, CoreResult.compareReceipt]

theorem valid_iff (path : ThreadPath) (w carrier : Buf) :
    verify path w carrier = .valid ↔ CoreResult.check path w carrier = true := by
  unfold verify CoreResult.check CoreResult.consume
  split
  · simp [CoreResult.compareReceipt]
  · rw [comparison,outputs]

theorem release_iff (path : ThreadPath) (w carrier : Buf) {bits : Nat}
    (width : 32 ≤ bits) (fallback : Adapter.Reader) :
    verify path w carrier = .valid ↔ path = .joined ∧
      V33.NativeRoute.Release.accepts bits fallback w carrier = true := by
  rw [valid_iff, CoreResult.match_release path w carrier width fallback]

theorem payload_of_trace {w carrier : Buf} {tr : ReleaseStream.Trace}
    (src : checked V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
      keccak w carrier tr) :
    CoreResult.sysnat true true .joined w =
      some (payload tr.answer.digest tr.answer.statement) := by
  have ret := V33.NativeRoute.Release.payload_of_checked (bits := 32) le_rfl (fun _ => 0) src
  rw [← CoreResult.returned (bits := 32) le_rfl (fun _ => 0), V33.NativeRoute.copy_exact] at ret
  exact ret

/-- Every accepted status has a single checked replay. Both the machine
and delegation walks, the two versions of the memory message, and the
meter below use exactly that replay. The child is its decoded input. -/
theorem accepted_trace {path : ThreadPath} {w carrier : Buf}
    (pass : verify path w carrier = .valid) :
    path = .joined ∧ ∃ (tr : ReleaseStream.Trace) (s : CompleteSlice), ∃ us bs r n k,
      checked V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan keccak w carrier tr ∧
      (invoke true true path w).output = some (payload tr.answer.digest tr.answer.statement) ∧
      NC4.Wire.encode V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
        tr.full = some w ∧ tr.rest = [] ∧
      Counted.Partition V33.NativeRoute.Settlement.cache iterations s us bs ∧
      tr.events = s.events ∧ s.h = tr.full.take 271 ∧
      tr.full[271 + (Counted.words true us).length]? = some s.b ∧
      Unified.Whir.Complete.Replays V33.NativeRoute.Settlement.cache
        (Unified.Delegation.Complete.join Unified.Statement.fixed) s us bs tr ∧
      Unified.Delegation.Complete.Replays V33.NativeRoute.Settlement.cache
        Unified.Statement.fixed s us bs tr ∧
      (∀ enc, s.d.message = Unified.Statement.preimage s.h s.b enc us bs) ∧
      NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      CoreResult.meter tr.answer = some (⟨0,r,0,3⟩,n) ∧
      4 ≤ r+3 ∧ r+3 ≤ 10 ∧ r+3 ≤ n ∧ n ≤ 4095 ∧
      n = k + us.length + bs.length ∧ k < n ∧ n ≤ k+6 ∧
      tr.answer.statement = (child s.h).statement ∧
      V33.Pinned.imageHash (image s.xs) = (child s.h).digest ∧
      tr.answer.digest = V33.Pinned.imageHash
        (NativeChain.record (prev (r-1)) (image s.xs) (RetainedEpilogue.program V33.Pinned.digest s.h)) := by
  obtain ⟨joined,tr,src⟩ := (CoreResult.checked_iff _ _ _).mp ((valid_iff _ _ _).mp pass)
  have normal := FinalImage.to_checked src
  obtain ⟨s,r,n,k,matched,ev,_,profile,prior,total,lt,cap,carry,incoming,outgoing,_⟩ :=
    fromChecked normal
  obtain ⟨us,bs,cut⟩ := Counted.partition (v := iterations) matched
  rw [← cut.machineCount,← cut.blakeCount] at total
  have frame := cut.source ev true
  change tr.full = _ at frame
  rw [List.append_assoc,List.append_assoc,List.append_assoc] at frame
  have header : s.h = tr.full.take 271 := by
    rw [frame,List.take_left' cut.matched.headlen]
  have limit := (Unified.Delegation.Complete.meter
    (v := Unified.Statement.fixed) normal.1 cut ev).total
  obtain ⟨_,_,hi,lo,_⟩ := (NC1.decode_spec ..).mp profile.2
  have depth : NC1.depth ⟨0,r,0,3⟩ = r + 3 := by simp [NC1.depth,NC1.bits]; omega
  rw [depth] at hi lo
  obtain ⟨enc,_,_,_,rest⟩ := NC4.Wire.project src.1
  refine ⟨joined,tr,s,us,bs,r,n,k,src,?_,enc,rest,cut,ev,header,(cut.totals ev true).1,
    Unified.Whir.Complete.inspect_all
      (v := Unified.Delegation.Complete.join Unified.Statement.fixed) cut ev,
    Unified.Delegation.Complete.inspect_all (v := Unified.Statement.fixed) cut ev,
    fun b => (Unified.Statement.exact_message b cut).1,prior,(NC1.U32.backed profile.2).1,
    by have := profile.1; omega,hi,lo,cap,total,lt,by omega,carry,incoming,outgoing⟩
  rw [outputs,joined]
  exact payload_of_trace src

open V33.Guest (Batch queryBytes outputBytes outputStatement regs key receiptId)

/-- Offline corroboration for a specific guest tape. Compare the actual
64 returned bytes with the expected key and statement before independently
replaying the guest. This is stronger than testing a digest alone. -/
def checkReplay (path : ThreadPath) (w : Buf) (code : GuestRun.Code)
    (text : ByteArray) (budget : Nat) (tape : Buf) (b : Batch) : Bool :=
  decide ((invoke true true path w).output = some (queryBytes b)) &&
    GuestRun.check code text budget tape (outputBytes b)

/-- Both directions quantify over the same raw tape, exact budget and
proof. No assumption on Keccak injectivity is needed. The independent
execution check is only for offline evidence and is absent in Core. -/
theorem replay_iff (path : ThreadPath) (w : Buf) (code : GuestRun.Code)
    (text : ByteArray) (budget : Nat) (tape : Buf) (b : Batch) :
    checkReplay path w code text budget tape b = true ↔
      path = .joined ∧
      (∃ tr : ReleaseStream.Trace, checked V33.NativeRoute.Settlement.cache
        V33.NativeRoute.Release.plan keccak w (typed (receiptId b)) tr ∧
        tr.answer.digest = regs key ∧ tr.answer.statement = regs (outputStatement b)) ∧
      V33.Guest.Boot.InputExecution code.image text budget tape b := by
  rw [checkReplay, Bool.and_eq_true, decide_eq_true_eq, outputs, GuestRun.check_iff]
  have agree : payload (regs key) (regs (outputStatement b)) = queryBytes b :=
    V33.Guest.abi_input _ _
  constructor
  · rintro ⟨ret,ran⟩
    have ok := (CoreResult.call_iff path w (typed (receiptId b))).mpr ⟨queryBytes b,ret,rfl⟩
    obtain ⟨joined,tr,src⟩ := (CoreResult.checked_iff _ _ _).mp ok
    subst path
    have eq := Option.some.inj ((payload_of_trace src).symm.trans ret)
    exact ⟨rfl,⟨tr,src,NativeChain.Boundary.payload_eq (eq.trans agree.symm)⟩,ran⟩
  · rintro ⟨rfl,⟨tr,src,id,claim⟩,ran⟩
    exact ⟨by rw [payload_of_trace src,id,claim,agree],ran⟩

theorem replay_accepts {path : ThreadPath} {w : Buf} {code : GuestRun.Code}
    {text : ByteArray} {budget : Nat} {tape : Buf} {b : Batch}
    (ok : checkReplay path w code text budget tape b = true) :
    verify path w (typed (receiptId b)) = .valid := by
  obtain ⟨joined,⟨tr,src,_⟩,_⟩ := (replay_iff ..).mp ok
  exact (valid_iff ..).mpr ((CoreResult.checked_iff ..).mpr ⟨joined,tr,src⟩)

#print axioms fromWorker_output
#print axioms outputs
#print axioms buffer
#print axioms fromWorker_available
#print axioms unavailable
#print axioms propagate
#print axioms unavailable_iff
#print axioms comparison
#print axioms valid_iff
#print axioms release_iff
#print axioms payload_of_trace
#print axioms accepted_trace
#print axioms replay_iff
#print axioms replay_accepts

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreStatus
