import NativeWorkDispatchRecord
import NativeWorkRegisterTrace

/-! Check the ordered transition from a CPU proof and its setup to the
input of the next guest. Compare the actual sliced words, preserving
the observed setup length. The checked samples are specific to the
one-block test and require both dispatch and exit observations. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.DispatchExit
open V33.Guest (Buf regs)
open NC4.Sparse (bytesOf wordsOf)
open NC4.Sidecar (Words)
open DispatchRecord (Snapshot)
open RegisterTrace (cycles observed tick)
open GuestRun (Machine view)
attribute [local irreducible] RegisterTrace.check GuestRun.compile

structure Output where
  caps : Words
  registers : Words

structure Entry where
  input : Snapshot
  result : Output

def joined (x y : Entry) : Bool :=
  match wordsOf y.input.tape with
  | none => false
  | some ws =>
    decide (x.result.caps ≠ [] ∧ x.result.registers.length = 99 ∧
      ws.take x.result.caps.length = x.result.caps ∧
      (ws.drop x.result.caps.length).take 99 = x.result.registers)

def next (x y : Entry) (ws : Words) : Prop :=
  wordsOf y.input.tape = some ws ∧ x.result.caps ≠ [] ∧ x.result.registers.length = 99 ∧
  ∃ suffix, ws = x.result.caps ++ (x.result.registers ++ suffix)

theorem joined_iff (x y : Entry) : joined x y = true ↔ ∃ ws, next x y ws := by
  cases h : wordsOf y.input.tape with
  | none => simp [joined,next,h]
  | some ws =>
    simp only [joined,h,decide_eq_true_eq,next,Option.some.injEq]
    constructor
    · rintro ⟨a,b,c,d⟩
      refine ⟨ws,rfl,a,b,(ws.drop x.result.caps.length).drop 99,?_⟩
      conv => rhs; arg 2; lhs; rw [← d]
      rw [List.take_append_drop]
      exact (List.take_append_drop x.result.caps.length ws).symm.trans (by rw [c])
    · rintro ⟨_,rfl,a,b,suffix,rfl⟩
      exact ⟨a,b,by rw [List.take_left],by rw [List.drop_left,List.take_left' b]⟩

def audit : List Entry → Bool
  | [] => false
  | [_] => true
  | x :: y :: rest => joined x y && audit (y :: rest)

theorem adjacent {xs : List Entry} {x y : Entry} {i : Nat}
    (ok : audit xs = true) (left : xs[i]? = some x) (right : xs[i+1]? = some y) :
    ∃ ws, next x y ws := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons u us =>
      cases us with
      | nil => contradiction
      | cons v vs =>
        have l : u = x := Option.some.inj left
        have r : v = y := Option.some.inj right
        subst u v
        rw [audit] at ok
        exact (joined_iff _ _).mp (Bool.and_eq_true_iff.mp ok).1
  | succ i ih =>
    cases xs with
    | nil => simp at left
    | cons u us =>
      cases us with
      | nil => simp at left
      | cons v vs =>
        rw [audit] at ok
        exact ih (Bool.and_eq_true_iff.mp ok).2 left right

variable {B C : Type} {a : FixedExecution.App C} {f : FixedExecution.Fsv B}
  {frames : List Buf} {xs : List Entry} {rs : List (FixedExecution.Row B)}
  {r : FixedExecution.Row B} {x y : Entry} {i : Nat}

theorem ordered (snap : DispatchRecord.checkRows a f rs frames (xs.map Entry.input) = true)
    (ok : audit xs = true) (left : xs[i]? = some x)
    (atRow : rs[i+1]? = some r) :
    ∃ y suffix, xs[i+1]? = some y ∧ frames[i+1]? = some (r.frame a.id) ∧
      x.result.caps ≠ [] ∧ x.result.registers.length = 99 ∧
      (FixedExecution.request a f r.task).nd = x.result.caps ++ (x.result.registers ++ suffix) := by
  obtain ⟨fr,atInput,nd,_⟩ := DispatchRecord.occurrence snap atRow
  rw [List.getElem?_map] at atInput nd
  cases ey : xs[i+1]? with
  | none => simp [ey] at atInput
  | some y =>
    obtain ⟨ws,wire,nonempty,len,suffix,eq⟩ := adjacent ok left ey
    rw [ey] at nd
    have got : wordsOf y.input.tape = some (FixedExecution.request a f r.task).nd := nd
    exact ⟨y,suffix,rfl,fr,nonempty,len,(Option.some.inj (got.symm.trans wire)).trans eq⟩

/-- The proof record supplies the exit words to the VM comparison. The
second request supplies the flattened unrolled verifier input. -/
def sample (x y : Entry) (a : GuestSample.Input) (log : Buf) :=
  if joined x y && decide (x.input.tape = a.tape) then
    RegisterTrace.check (GuestRun.compile x.input.bin) x.input.text a log
      (bytesOf x.result.registers)
  else none

theorem actual {a : GuestSample.Input} {log : Buf} {s t : Machine}
    (ok : sample x y a log = some (s,t)) :
    x.input.tape = a.tape ∧ x.result.registers = observed ∧ x.result.caps ≠ [] ∧
    ∃ flat, wordsOf y.input.tape = some (x.result.caps ++ flat) ∧
      SampleCrosscheck.baseRead (flat.take 96) = some (regs SampleCrosscheck.statement) ∧
      V33.Guest.Exit.checkOutput SampleCrosscheck.job (view (GuestRun.compile x.input.bin).image t) = true ∧
      ∀ prior, flat.take 99 =
        RegisterTrace.flatten (RegisterTrace.values (view (GuestRun.compile x.input.bin).image t))
          (RegisterTrace.clocks (view (GuestRun.compile x.input.bin).image s) prior) t.pc (tick cycles) := by
  unfold sample at ok
  split at ok
  · rename_i test
    obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨_,wire,nonempty,len,suffix,rfl⟩ := (joined_iff _ _).mp h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,bytes,_⟩ := RegisterTrace.verified ok
    have eq := congrArg wordsOf bytes
    rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes,Option.some.injEq] at eq
    have hook : RegisterTrace.prefixOK (x.result.registers ++ suffix)
        (bytesOf x.result.registers) = true := by
      rw [RegisterTrace.prefixOK,List.take_left' len,decide_eq_true_eq]
    obtain ⟨base,out,_,clock⟩ := RegisterTrace.proof_join ok hook
    exact ⟨of_decide_eq_true k,eq,nonempty,_,wire,base,out,clock⟩
  · contradiction

#print axioms joined_iff
#print axioms adjacent
#print axioms ordered
#print axioms actual
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.DispatchExit
