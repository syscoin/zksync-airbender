import JointPrice

/-! SYSCOIN. Extend a priced pair to a six-answer event on the same table. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
noncomputable section
namespace Ledger.QueryOracle.Block
open Finset
open scoped Classical
variable {A : Type}

def split (d : Fin 6 → A) : (A × A) × (Fin 4 → A) :=
  ((d 0,d 1),fun i => d ⟨i.val+2, by omega⟩)

theorem split_injective : Function.Injective (split (A := A)) := by
  intro x y eq
  obtain ⟨p,t⟩ := Prod.mk.inj eq
  obtain ⟨a,b⟩ := Prod.mk.inj p
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact congrFun t 0
  · exact congrFun t 1
  · exact congrFun t 2
  · exact congrFun t 3

variable [DecidableEq A] [Fintype A] (pairs : Finset (A × A))

def short := univ.filter fun d : Fin 2 → A => (d 0,d 1) ∈ pairs
def padded := univ.filter fun d : Fin 6 → A => (d 0,d 1) ∈ pairs

theorem short_price {P : Nat} (p : pairs.card ≤ P * Fintype.card A) :
    (short pairs).card ≤ P * Fintype.card A ^ 1 := by
  rw [pow_one]
  apply le_trans _ p
  refine card_le_card_of_injOn (fun d : Fin 2 → A => (d 0,d 1))
    (fun d h => (mem_filter.mp h).2) ?_
  intro x _ y _ eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  funext i
  fin_cases i
  · exact a
  · exact b

theorem padded_price {P : Nat} (p : pairs.card ≤ P * Fintype.card A) :
    (padded pairs).card ≤ P * Fintype.card A ^ 5 := by
  have bound : (padded pairs).card ≤ (pairs ×ˢ (univ : Finset (Fin 4 → A))).card :=
    card_le_card_of_injOn split (fun _ h => mem_product.mpr ⟨(mem_filter.mp h).2,mem_univ _⟩)
      split_injective.injOn
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin] at bound
  exact bound.trans ((Nat.mul_le_mul_right _ p).trans (by
    rw [Nat.mul_assoc _ (Fintype.card A), ← Nat.pow_succ']))

#print axioms split_injective
#print axioms short_price
#print axioms padded_price
end Ledger.QueryOracle.Block
end
