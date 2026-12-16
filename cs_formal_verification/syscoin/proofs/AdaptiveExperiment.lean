import NativeExperiment
import QueryReuse

/-!
SYSCOIN. Reuse the modeled statement, false claim and fault definition
from NativeExperiment. Charge first tests from actual histories, including
discarded queries. Count faults outside that price in two disjoint classes,
with no assumption that either class is small.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace NativeChain.Experiment.Adaptive
open Finset Ledger Ledger.QueryOracle Ledger.QueryOracle.History
open scoped Classical

variable {N K A : Type} (v : Profile) [Fintype K] [Fintype A] [DecidableEq K]
    (out : (K → A) → Outcome N) (ask : Strategy K A) (q : Nat)
    (bad : Rule K A (Finset A))

def unpaid := univ.filter fun f => Fault v (out f) ∧ f ∉ anyHitAt ask q bad

def repeated := (lateOnly ask q bad).filter fun f => Fault v (out f)

def other := univ.filter fun f => Fault v (out f) ∧ f ∉ observed ask q bad

theorem exact_split :
    (unpaid v out ask q bad).card =
      (repeated v out ask q bad).card + (other v out ask q bad).card := by
  have disj : Disjoint (repeated v out ask q bad) (other v out ask q bad) := by
    rw [disjoint_left]
    intro f h₁ h₂
    exact (mem_filter.mp h₂).2.2 (mem_sdiff.mp (mem_filter.mp h₁).1).1
  rw [← card_union_of_disjoint disj]
  congr 1
  ext f
  simp only [unpaid,repeated,other,lateOnly,mem_filter,mem_univ,true_and,mem_union,mem_sdiff]
  have := @first_observed K A _ _ _ ask q bad f
  tauto

theorem repeated_zero (sub : ∀ f past k, visit ask f past k q [] →
    k ∈ past.map Prod.fst → bad past k ⊆ bad (before ask f k q []) k) :
    repeated v out ask q bad = ∅ := by
  rw [repeated,covered ask q bad sub,filter_empty]

theorem recover_fixed (fixed : K → Finset A) :
    repeated v out ask q (fun _ => fixed) = ∅ ∧
    other v out ask q (fun _ => fixed) = residual v out ask q fixed := by
  exact ⟨repeated_zero v out ask q _ (fun _ _ _ _ _ => Subset.rfl),
    by rw [other,static_observed]; rfl⟩

theorem partition_at : (failures v out).card ≤ (anyHitAt ask q bad).card +
    ((repeated v out ask q bad).card + (other v out ask q bad).card) := by
  rw [← exact_split]
  apply le_trans _ (card_union_le (anyHitAt ask q bad) (unpaid v out ask q bad))
  apply card_le_card
  intro f hf
  by_cases h : f ∈ anyHitAt ask q bad
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ f,
      false_implies_fault v (mem_filter.mp hf).2,h⟩)

/-- Selection of entries to keep can depend on the full table. Prices
must depend only on the history before the key was first queried. -/
theorem charged_at (cost : Rule K A Nat) (keep : (K → A) → Finset K)
    (scale : Nat) (pos : 0 < Fintype.card A)
    (prices : ∀ f k, k ∈ seen ask f q [] →
      (bad (before ask f k q []) k).card * scale ≤
        cost (before ask f k q []) k * Fintype.card A)
    (sub : ∀ f, keep f ⊆ seen ask f q []) :
    (failures v out).card * scale ≤
      (∑ f, ∑ k ∈ keep f, cost (before ask f k q []) k) +
      (∑ f, ∑ k ∈ seen ask f q [] \ keep f, cost (before ask f k q []) k) +
      ((repeated v out ask q bad).card + (other v out ask q bad).card) * scale := by
  apply (Nat.mul_le_mul_right scale (partition_at v out ask q bad)).trans
  rw [Nat.add_mul]
  refine Nat.add_le_add ?_ (le_refl _)
  apply (accounting_at ask q bad cost scale pos prices).trans
  rw [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun f _ =>
    split_cost ask q (fun k => cost (before ask f k q []) k) keep f (sub f))

open FreshTrials
variable {M : Type} {space : Finset M}
  (runs : (K → Answer space) → Outcome N) (strategy : Strategy K (Answer space))
  (tests : Tests K space)

attribute [local irreducible] draws

theorem fresh_at (keep : (K → Answer space) → Finset K)
    (pos : (draws space).Nonempty) (sub : ∀ f, keep f ⊆ seen strategy f q []) :
    (failures v runs).card * 2^209 ≤
      (∑ f, ∑ k ∈ keep f, price (tests (before strategy f k q []) k)) +
      (∑ f, ∑ k ∈ seen strategy f q [] \ keep f, price (tests (before strategy f k q []) k)) +
      ((repeated v runs strategy q (faults tests)).card +
        (other v runs strategy q (faults tests)).card) * 2^209 := by
  have h : 0 < Fintype.card (Answer space) := by
    rw [Fintype.card_coe]
    exact card_pos.mpr pos
  exact charged_at v runs strategy q (faults tests) (fun h k => price (tests h k))
    keep (2^209) h (fun f k _ => answer_cost (tests (before strategy f k q []) k)) sub

/-- The budget here counts distinct table inputs, including unsuccessful
and unused work. It is independent of the number of accepted components. -/
theorem distinct_budget (r : Nat) (pos : (draws space).Nonempty)
    (resources : ∀ f, (seen strategy f q []).card ≤ r) :
    (failures v runs).card * 2^209 ≤
      r * 25433366102802432 * Fintype.card (K → Answer space) +
      ((repeated v runs strategy q (faults tests)).card +
        (other v runs strategy q (faults tests)).card) * 2^209 := by
  apply (Nat.mul_le_mul_right _ (partition_at v runs strategy q (faults tests))).trans
  rw [Nat.add_mul,← FreshTrials.prices.1]
  exact Nat.add_le_add (distinct_at strategy tests q r pos resources) (Nat.le_refl _)

#print axioms exact_split
#print axioms repeated_zero
#print axioms recover_fixed
#print axioms partition_at
#print axioms charged_at
#print axioms fresh_at
#print axioms distinct_budget
end NativeChain.Experiment.Adaptive
end
