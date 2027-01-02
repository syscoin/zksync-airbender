import NativeWorkDecisionTransfer

/-!
A finite public test realizes the entire directed deficit. It observes
only a classification and public return. Its choice may depend on the
two distributions. A reduction for efficient tests alone therefore
requires additional justification. The same test can be carried through
many intermediate distributions, charging each transition once.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.PublicTest
open Finset DecisionTransfer
open scoped Classical
variable {Ω A : Type} [Fintype Ω] (x y : Ω → Option A)

def mass (s : Finset (Option A)) := (univ.filter fun w => x w ∈ s).card

def excessBins := ((univ.image x).erase none).filter fun a => countAt y a < countAt x a

theorem rejects : none ∉ excessBins x y :=
  fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl

theorem count (s : Finset (Option A)) : mass x s = ∑ a ∈ s, countAt x a := by
  unfold mass countAt
  rw [sum_card_fiberwise_eq_card_filter]

theorem attained :
    mass x (excessBins x y) = mass y (excessBins x y) + shortfall x y := by
  rw [count,count,excessBins,sum_filter,sum_filter,shortfall,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  split <;> omega

theorem maximal (s : Finset (Option A)) (no : none ∉ s) :
    mass x s ≤ mass y s + shortfall x y := by
  have le (t : Finset (Option A)) (sub : t ⊆ s) :
      (∑ a ∈ t, (countAt x a - countAt y a)) ≤ shortfall x y := by
    let support := (univ.image x).erase none
    have same : (∑ a ∈ t, (countAt x a - countAt y a)) =
        ∑ a ∈ t ∩ support, (countAt x a - countAt y a) := by
      symm
      apply sum_subset inter_subset_left
      intro a ha outside
      have ne : a ≠ none := fun eq => no (eq ▸ sub ha)
      have miss : a ∉ univ.image x :=
        fun h => outside (mem_inter.mpr ⟨ha,mem_erase.mpr ⟨ne,h⟩⟩)
      have zero : countAt x a = 0 := by
        rw [countAt,card_eq_zero,filter_eq_empty_iff]
        exact fun w hw eq => miss (mem_image.mpr ⟨w,hw,eq⟩)
      rw [zero,Nat.zero_sub]
    rw [same]
    exact sum_le_sum_of_subset inter_subset_right
  rw [count,count]
  refine le_trans ?_ (Nat.add_le_add_left (le s Subset.rfl) _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun a _ => by omega

theorem test_iff (scale allowance : Nat) :
    shortfall x y * scale ≤ allowance ↔
      ∀ s : Finset (Option A), none ∉ s → mass x s * scale ≤ mass y s * scale + allowance := by
  constructor
  · intro h s no
    have le := Nat.mul_le_mul_right scale (maximal x y s no)
    rw [Nat.add_mul] at le
    exact le.trans (Nat.add_le_add_left h _)
  · intro h
    have le := h _ (rejects x y)
    rw [attained,Nat.add_mul] at le
    exact Nat.le_of_add_le_add_left le

/-- No factor for the number of possible tickets. Each step has to
cover a whole public event, with no conditioning on success. -/
structure Chain (scale allowance : Nat) where
  steps : Nat
  play : Nat → Ω → Option A
  cost : Nat → Nat
  start : play 0 = x
  finish : play steps = y
  step : ∀ i < steps, ∀ s : Finset (Option A), none ∉ s →
    mass (play i) s * scale ≤ mass (play (i+1)) s * scale + cost i
  total : (∑ i ∈ range steps, cost i) ≤ allowance

theorem telescope {scale allowance : Nat} (c : Chain x y scale allowance) :
    shortfall x y * scale ≤ allowance := by
  apply (test_iff x y _ _).mpr
  intro s no
  have walk (n : Nat) (le : n ≤ c.steps) : mass x s * scale ≤
      mass (c.play n) s * scale + ∑ i ∈ range n, c.cost i := by
    induction n with
    | zero => simp only [c.start,range_zero,sum_empty,Nat.add_zero,le_refl]
    | succ i ih =>
      have via := (ih (Nat.le_of_succ_le le)).trans
        (Nat.add_le_add_right (c.step i le s no) _)
      rw [sum_range_succ]
      omega
  have bound := walk c.steps (Nat.le_refl _)
  rw [c.finish] at bound
  exact bound.trans (Nat.add_le_add_left c.total _)

#print axioms rejects
#print axioms count
#print axioms attained
#print axioms maximal
#print axioms test_iff
#print axioms telescope
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.PublicTest
end
