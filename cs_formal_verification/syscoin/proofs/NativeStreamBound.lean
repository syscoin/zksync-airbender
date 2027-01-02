import NativeSharedStream

/-!
SYSCOIN. Compare the adaptive shared-table experiment with the projected
vector experiment on the same terminal history predicate. Charge overlap
of addresses before any conversion to a bit bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks
open NativeSampler.DrawLayout
open NativeMemoryTrials (Draw space)
open Finset QueryOracle FreshTrials
open scoped Classical
attribute [local irreducible] Fintype.card draws space NativeSampler.limit

variable {J : Type} [Fintype J]
    (req : J → Request) (mode : J → Bool) (ask : Strategy J (Reply Draw)) (q e : Nat)

abbrev Joint (J : Type) (e : Nat) := Table e × (J → Raw)

def sharedBad (bad : Log J → Prop) : Finset (Joint J e) :=
  univ.filter fun w => bad (run req mode ask q w.1 w.2)

def overlap : Finset (J → Raw) :=
  univ.filter fun y => ¬ Separate req mode ask q e y

theorem switch (bad : Log J → Prop) :
    (sharedBad req mode ask q e bad).card ≤
      Fintype.card (Table e) * ((univ.filter fun y => bad (log mode ask q y)).card +
        (overlap req mode ask q e).card) := by
  let good := fun w : Joint J e => ¬ bad (run req mode ask q w.1 w.2)
  let ok := fun w : Joint J e => ¬ bad (log mode ask q w.2) ∧ Separate req mode ask q e w.2
  have lift : (univ.filter ok).card ≤ (univ.filter good).card := by
    apply card_le_card_of_injOn (place req mode ask q)
    · rintro ⟨f,y⟩ h
      obtain ⟨right,sep⟩ := (mem_filter.mp h).2
      apply mem_filter.mpr
      exact ⟨mem_univ _,by simpa only [good,place,replay req mode ask q f y sep] using right⟩
    · exact (reversible req mode ask q).mono fun _ h => (mem_filter.mp h).2.2
  let issue := fun w : Joint J e => bad (log mode ask q w.2)
  let clash := fun w : Joint J e => ¬ Separate req mode ask q e w.2
  have cover : (univ.filter fun w => ¬ ok w) ⊆ (univ.filter issue) ∪ (univ.filter clash) := by
    intro w h
    simp only [issue,clash,mem_union,mem_filter,mem_univ,true_and]
    exact or_iff_not_imp_left.mpr fun nb s => (mem_filter.mp h).2 ⟨nb,s⟩
  have budget := (card_le_card cover).trans (card_union_le _ _)
  have both := card_filter_add_card_filter_not (s := (univ : Finset (Joint J e))) ok
  have live := card_filter_add_card_filter_not (s := (univ : Finset (Joint J e)))
    (fun w => bad (run req mode ask q w.1 w.2))
  change (sharedBad req mode ask q e bad).card + (univ.filter good).card = _ at live
  have cost : (sharedBad req mode ask q e bad).card ≤
      (univ.filter issue).card + (univ.filter clash).card := by omega
  unfold issue clash at cost
  rw [← univ_product_univ,filter_product_right (fun y => bad (log mode ask q y)),
    filter_product_right (fun y => ¬ Separate req mode ask q e y),
    card_product,card_product,← Nat.mul_add,card_univ] at cost
  exact cost

theorem switch_units (bad : Log J → Prop) {t d : Nat}
    (ideal : ((tables J space).filter fun f => bad (Audit.calls ask q f)).card * 2^209 ≤
      t * (tables J space).card)
    (aliases : (overlap req mode ask q e).card * 2^209 ≤ d * Fintype.card (J → Raw)) :
    (sharedBad req mode ask q e bad).card * 2^209 ≤ (t+d) * Fintype.card (Joint J e) := by
  have mass : Fintype.card (J → Raw) = (tables J space).card * Fintype.card (J → Tail) := by
    rw [Fintype.card_congr (splitTable mode),Fintype.card_prod,tables,card_univ]
  have clean : (univ.filter fun y => bad (log mode ask q y)).card * 2^209 ≤
      t * Fintype.card (J → Raw) := by
    change (univ.filter fun y => bad (Audit.calls ask q (answers mode y))).card * 2^209 ≤ _
    rw [uniform mode (fun f => bad (Audit.calls ask q f)),mass,Nat.mul_right_comm,← Nat.mul_assoc t]
    exact Nat.mul_le_mul_right _ ideal
  refine (Nat.mul_le_mul_right _ (switch req mode ask q e bad)).trans ?_
  rw [Nat.mul_assoc,Nat.add_mul,Fintype.card_prod (Table e) (J → Raw),
    Nat.mul_left_comm (t+d),Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add clean aliases)

#print axioms switch
#print axioms switch_units
end Ledger.NativeAdaptiveOracle.Blocks
end
