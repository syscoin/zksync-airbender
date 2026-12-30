import NativeWorkAppDenseLabels

/-!
Every used sibling has eight words, including the values popped
from the pending stack. Derive this from the actual empty initial
stack and successful reads.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSavedWidth
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Stack Round digest authenticate)
open DensePaths (defer reuse)
attribute [local irreducible] DenseWhir.digest
local notation "dec6" => Host.Tower.decode
def Well (s : Stack) := ∀ q ∈ s.saved, q.2.length = 8

variable {m : Bool} {l i n : Nat} {s t : Stack} {w d cap : Words} {near : Option Nat}

theorem good {x : Words} : (DenseWhir.digest x).length = 8 := by
  simp only [DenseWhir.digest,List.length_ofFn]

theorem word (h : DensePaths.read m l i s = some (w,t)) (ok : Well s) :
    w.length = 8 ∧ Well t := by
  unfold DensePaths.read at h
  split at h
  · cases e : s.saved with
    | nil => simp [e] at h
    | cons v vs =>
      simp only [e,pure] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      unfold Well at ok
      rw [e] at ok
      exact ⟨ok _ List.mem_cons_self,fun q mem => ok q (List.mem_cons_of_mem v mem)⟩
  · simp only [guard,pure,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,check,eq⟩ := h
    split at check <;> try contradiction
    rename_i len
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨beq_iff_eq.mp len,ok⟩

theorem path (h : DenseWhir.path cap m near n l i d s = some t)
    (size : d.length = 8) (ok : Well s) : Well t := by
  induction n generalizing s l i d with
  | zero =>
    rw [DenseWhir.path] at h
    split at h <;> try contradiction
    cases h
    exact ok
  | succ n ih =>
    rw [DensePaths.recurse] at h
    split at h
    · cases h
      intro q mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact size
      · exact ok q tail
    · obtain ⟨⟨_,u⟩,read,rest⟩ := Option.bind_eq_some_iff.mp h
      exact ih rest good (word read ok).2

theorem authenticated {r : Round} (h : authenticate r cap i near s = some (w,t))
    (ok : Well s) : Well t := by
  simp only [authenticate,guard,Bind.bind,pure,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,rest⟩ := h
  cases hd : s.duplicate <;> simp only [hd,Option.bind_eq_some_iff] at rest
  case' some z => obtain ⟨_,_,rest⟩ := rest
  all_goals
    split at rest
    · cases rest
      exact ok
    · obtain ⟨u,step,result⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj result)
      exact path step good ok

#print axioms good
#print axioms word
#print axioms path
#print axioms authenticated

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSavedWidth
