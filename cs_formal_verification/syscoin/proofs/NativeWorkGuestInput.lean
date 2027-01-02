import NativeWorkIntegrated
import NativeExecution

/-!
Tie both sides of the finite experiment to one serialized application
input chosen before the oracle play. The replay relation uses the guest
image and the bounded RV execution. Choosing this classification can
change the public loss. It does not make a fixed hash a random oracle.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GuestInput
open Finset NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open WorkView WorkStops.CPU DecisionTransfer
open V33.Guest V33.NativeRoute.Execution
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit

/-- The decoded tape is determined by the bytes. A malformed input
cannot supply this witness. -/
structure Data where
  image : ByteArray
  text : ByteArray
  budget : Nat
  raw : Buf
  tape : List RV.Word
  decoded : NC4.Sparse.wordsOf raw = some tape
  inventory : V33.Group4.Guest.accepts image text = true

def app (p : Data) : ReturnBridge.Application RV.State :=
  ⟨p.tape,p.raw,p.budget,fun ws n => Exit.run n (Exit.boot p.image ws),Exit.stopped,Exit.result⟩

def runs (p : Data) (c : Digest) := (app p).finishes p.tape c

theorem input_iff (p : Data) (b : Batch) :
    runs p (regs (outputStatement b)) ↔ Boot.InputExecution p.image p.text p.budget p.raw b := by
  constructor
  · rintro ⟨n,t,budget,run,post⟩
    exact ⟨p.inventory,p.tape,n,t,NC4.Sparse.bytes_words p.decoded,budget,run,post⟩
  · rintro ⟨_,ws,n,t,bytes,le,run,post⟩
    have eq := p.decoded
    rw [← bytes,NC4.Sparse.words_bytes,Option.some.injEq] at eq
    subst ws
    exact ⟨n,t,le,run,post⟩

theorem of_segment (p : Data) {j : Exit.Job} (pr : Program p.image p.text)
    (x : Segment p.image j) (bytes : NC4.Sparse.bytesOf x.tape = p.raw)
    (limit : Boot.initSteps + x.n + 31 ≤ p.budget) : runs p (regs (outputStatement j.batch)) := by
  apply (input_iff p j.batch).mpr
  exact (congrArg (fun raw => Boot.InputExecution p.image p.text p.budget raw j.batch) bytes).mp
    (joined pr x limit)

variable {Ω A C J K L : Type}

theorem no_erosion [Fintype Ω] (x y : Ω → Option A) (p q : Ω → Prop)
    (hp : ∀ w, x w ≠ none → p w) (hq : ∀ w, y w ≠ none → q w) :
    erosion x y p q = 0 := by
  have eq (z : Ω → Option A) (r : Ω → Prop) (h : ∀ w, z w ≠ none → r w) :
      DecisionTransfer.keep z r = z := by
    funext w
    by_cases h0 : z w = none
    · simp only [DecisionTransfer.keep,h0,ite_self]
    · exact ite_eq_left (h w h0)
  simp only [erosion,eq x p hp,eq y q hq,Nat.sub_self,sum_const_zero]

variable (coins : Finset C) (e : Nat) (v : Release) (key : Boundary.Hash)
  (game : C → Scenario J K) (tag : C → L) (input : L → Data)

def fixedInput (s : Scenario J K) (p : Data) : Scenario J K :=
  {s with executes := fun _ => runs p}

def classified (c : C) := fixedInput (game c) (input (tag c))

theorem execution_link (s : Scenario J K) (p : Data) (h : Seen J)
    (out : Outcome) (claim : Digest) (actual : runs p claim → out.executes claim) :
    ReturnBridge.ExecutionLink (app p) ((fixedInput s p).executes h) out claim :=
  ⟨p.decoded,fun run => ⟨p.tape,NC4.Sparse.bytes_words p.decoded,run⟩,actual⟩

variable (b : Quota) (plans : C → Plan J)

def gatedGame (c : C) := gated b (plans c) (classified game tag input c)

theorem zero_execution_loss :
    executionLoss coins e v key (gatedGame game tag input b plans) tag (runs ∘ input) = 0 := by
  apply no_erosion
  · intro w _ c hc
    exact hc
  · intro w _ c hc
    exact hc

theorem comparison {pub : Nat}
    (bound : publicLoss coins e v key (fun c => gated b (plans c) (game c)) tag * 2^256 ≤
      pub * (coins.card * Fintype.card (Table e))) :
    DecisionTransfer.Comparison coins e v key (gatedGame game tag input b plans)
      tag (runs ∘ input) pub 0 := by
  refine ⟨bound,?_⟩
  rw [zero_execution_loss,zero_mul,zero_mul]

#print axioms input_iff
#print axioms of_segment
#print axioms no_erosion
#print axioms execution_link
#print axioms zero_execution_loss
#print axioms comparison
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GuestInput
end
