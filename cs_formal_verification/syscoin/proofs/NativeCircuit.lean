import MainCascade
import MLEJoint
/-!
SYSCOIN. Joint starting evaluations and all layers at the counted
native shapes. The commitment continuation and the discrepancy of
the initial table are explicit premises.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer

def slack (k : Ledger.Kind) : Nat :=
  let m := reserves k
  m.1 + m.2.1 + m.2.2

set_option maxHeartbeats 1000000 in
theorem layer_cost (k : Ledger.Kind) :
    4 + familyWeight k (mainShapes k) + slack k = (Ledger.table .ff09 k).layer := by
  cases k <;> decide

#print axioms layer_cost
end NativeSampler.Layer

namespace Syscoin.BabyBear6.E39610A6.Native
attribute [local instance] pPrime quadFact cubicFact
open scoped Classical
open NativeSampler NativeSampler.Layer NativeSampler.Layer.MLE
attribute [local irreducible] support

theorem native_layer (k : Ledger.Kind) (bottom : List (Table L))
    (last : Next L) (t cost : Nat) (binding : Budgeted (support limit) bottom t cost last)
    (ls : Levels L) (ss : List (Standard L)) (rs : ls.map Prod.fst = routing k)
    (ms : ss.map Standard.shape = mainShapes k) (claimed : List (Table L)) (h : History)
    (i : Nat) (ha : i < (target (mainRows bottom ss) ls).length)
    (hc : i < claimed.length) (v : Fin 16)
    (diff : claimed[i] (bits v) ≠ (target (mainRows bottom ss) ls)[i] (bits v)) :
    joint (support limit) encoding claimed (nativeRun (support limit) encoding bottom last ls ss) h *
      2^192 ≤
    (729 * (Ledger.table .ff09 k).layer + cost) *
      ((2^192)^4 * ((2^192)^familyDraws ls ss * t)) := by
  have rb := family (support limit) encoding (by intro _ hx; exact hx) k bottom last t cost
    binding ls ss rs
  have hh := mle_joint _ claimed _ _ _ rb h i ha hc v diff
  rw [ms, size, ext6_scale] at hh
  refine hh.trans (Nat.mul_le_mul_right _ ?_)
  rw [← layer_cost, ← Nat.add_assoc, Nat.mul_comm 4, ← Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_refl _)

#print axioms native_layer
end Syscoin.BabyBear6.E39610A6.Native
end
