import MemorySlice

/-!
SYSCOIN. A fresh query and any finite number of chained digest
queries. Each step charges the complete bad tail if the selected child
was queried before, including a return to an earlier step of this walk.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Ledger.QueryOracle.Block
open Finset
open scoped Classical
variable {K A : Type} [DecidableEq K] [DecidableEq A] [Fintype A]

def slack : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, c => c + 1 + slack n (c+1)

theorem six (q : Nat) : slack 5 q = 5*q + 15 := by simp only [slack]; omega

variable {pool : Finset (K → A)} {known : Finset K} {k : K} {step : A → K}

theorem combine {n : Nat} (bad : Finset (Fin (n+1) → A)) (penalty : A → Nat)
    (openAt : Free pool known) (fresh : k ∉ known)
    (each : ∀ a, (hits (select pool k a) step (step a) (restrict bad a)).card *
      Fintype.card A ^ n ≤ (select pool k a).card * ((restrict bad a).card + penalty a)) :
    (hits pool step k bad).card * Fintype.card A ^ (n+1) ≤
      pool.card * (bad.card + ∑ a, penalty a) := by
  rw [sum_hits,Nat.pow_succ,sum_mul,← sum_restrict bad,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← Nat.mul_assoc]
  apply (Nat.mul_le_mul_right _ (each a)).trans
  rw [Nat.mul_right_comm,selected openAt fresh]

omit [DecidableEq K] [Fintype A] in
theorem any_tail {n : Nat} (bad : Finset (Fin n → A)) :
    (hits pool step k bad).card ≤ pool.card * bad.card := by
  by_cases x : bad = ∅
  · simp [x,hits]
  apply (card_filter_le _ _).trans
  exact Nat.le_mul_of_pos_right _ (card_pos.mpr (nonempty_iff_ne_empty.mpr x))

/-- At most c earlier keys are fixed. Beyond the current word there are
n child input selections, all in the original table. -/
theorem price (inject : Function.Injective step) (n : Nat) (bad : Finset (Fin (n+1) → A))
    (openAt : Free pool known) (fresh : k ∉ known) (c : Nat) (small : known.card ≤ c) :
    (hits pool step k bad).card * Fintype.card A ^ (n+1) ≤
      pool.card * (bad.card + slack n c * Fintype.card A ^ n) := by
  induction n generalizing pool known k c with
  | zero =>
    have h : ∀ a, (hits (select pool k a) step (step a) (restrict bad a)).card *
        Fintype.card A ^ 0 ≤ (select pool k a).card * ((restrict bad a).card + 0) := by
      intro a
      rw [Nat.pow_zero,Nat.mul_one,Nat.add_zero]
      exact any_tail _
    simpa only [sum_const_zero,slack,Nat.zero_mul] using
      combine bad (fun _ => 0) openAt fresh h
  | succ n ih =>
    let next := insert k known
    let seen := univ.filter fun a => step a ∈ next
    have size : next.card ≤ c+1 :=
      (card_insert_le k known).trans (Nat.succ_le_succ small)
    have old : seen.card ≤ c+1 := by
      apply le_trans _ size
      exact card_le_card_of_injOn step (fun _ h => (mem_filter.mp h).2) inject.injOn
    let N := Fintype.card A
    let tax (a : A) := (if a ∈ seen then N^(n+1) else 0) + slack n (c+1) * N^n
    have each (a : A) : (hits (select pool k a) step (step a) (restrict bad a)).card *
        N ^ (n+1) ≤ (select pool k a).card * ((restrict bad a).card + tax a) := by
      by_cases yes : a ∈ seen
      · apply (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans
        apply Nat.mul_le_mul_left
        unfold tax; rw [ite_eq_left yes]
        omega
      · have absent : step a ∉ next := fun h => yes (mem_filter.mpr ⟨mem_univ _,h⟩)
        unfold tax; rw [ite_eq_right yes,Nat.zero_add]
        exact ih (restrict bad a) (free_select openAt k a) absent (c+1) size
    apply (combine bad tax openAt fresh each).trans
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_left
    unfold tax
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const]
    simp only [smul_eq_mul,card_univ,slack]
    apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ old) _).trans
    unfold N
    exact le_of_eq (by ring)

#print axioms six
#print axioms combine
#print axioms any_tail
#print axioms price
end Ledger.QueryOracle.Block
end
