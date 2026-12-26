import MemoryHistory

/-!
SYSCOIN. Only old inputs in the image of the next-link function can
affect an adaptive digest walk. A root outside this image costs no
extra child. Later steps can each introduce one more child coordinate.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ledger.QueryOracle.Block
open Finset History
open scoped Classical
variable {K A : Type} [DecidableEq K] [DecidableEq A] [Fintype A]

def children (step : A → K) (known : Finset K) : Finset A :=
  univ.filter fun a => step a ∈ known

theorem child_bound {step : A → K} (inj : Function.Injective step)
    (k : K) (known : Finset K) :
    (children step (insert k known)).card ≤ (children step known).card + 1 := by
  by_cases h : ∃ a, step a = k
  · obtain ⟨x, rfl⟩ := h
    refine le_trans (card_le_card ?_) (card_insert_le x _)
    intro a ha
    rcases mem_insert.mp (mem_filter.mp ha).2 with eq | mem
    · exact mem_insert.mpr (.inl (inj eq))
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,mem⟩))
  · apply le_trans _ (Nat.le_succ _)
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_insert.mp (mem_filter.mp ha).2).resolve_left
      (fun e => h ⟨a,e⟩)⟩

omit [DecidableEq A] in
theorem root_children {step : A → K} {k : K} (apart : ∀ a, step a ≠ k)
    (known : Finset K) :
    children step (insert k known) = children step known := by
  ext a
  simp [children,apart]

def penalty : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, c => c + penalty n (c+1)

theorem one (c : Nat) : penalty 1 c = c := by simp [penalty]

theorem five (c : Nat) : penalty 5 c = 5*c + 10 := by simp only [penalty]; omega

variable {pool : Finset (K → A)} {known : Finset K} {k : K} {step : A → K}

/-- The bound c includes the current coordinate if it is a possible child.
It ignores all earlier coordinates outside the child input space. -/
theorem walk (inject : Function.Injective step) (n : Nat) (bad : Finset (Fin (n+1) → A))
    (openAt : Free pool known) (fresh : k ∉ known)
    (c : Nat) (small : (children step (insert k known)).card ≤ c) :
    (hits pool step k bad).card * Fintype.card A ^ (n+1) ≤
      pool.card * (bad.card + penalty n c * Fintype.card A ^ n) := by
  induction n generalizing pool known k c with
  | zero =>
    have h : ∀ a, (hits (select pool k a) step (step a) (restrict bad a)).card *
        Fintype.card A ^ 0 ≤ (select pool k a).card * ((restrict bad a).card + 0) := by
      intro a
      rw [Nat.pow_zero,Nat.mul_one,Nat.add_zero]
      exact any_tail _
    simpa only [sum_const_zero,penalty,Nat.zero_mul,Nat.add_zero] using
      combine bad (fun _ => 0) openAt fresh h
  | succ n ih =>
    let next := insert k known
    let old := children step next
    let N := Fintype.card A
    let tax (a : A) := (if a ∈ old then N^(n+1) else 0) + penalty n (c+1) * N^n
    have each (a : A) : (hits (select pool k a) step (step a) (restrict bad a)).card *
        N ^ (n+1) ≤ (select pool k a).card * ((restrict bad a).card + tax a) := by
      by_cases yes : a ∈ old
      · apply (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans
        apply Nat.mul_le_mul_left
        unfold tax
        rw [ite_eq_left yes]
        omega
      · have absent : step a ∉ next := fun h => yes (mem_filter.mpr ⟨mem_univ _,h⟩)
        unfold tax
        rw [ite_eq_right yes,Nat.zero_add]
        exact ih (restrict bad a) (free_select openAt k a) absent (c+1)
          ((child_bound inject _ _).trans (Nat.succ_le_succ small))
    apply (combine bad tax openAt fresh each).trans
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_left
    unfold tax
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const]
    simp only [smul_eq_mul,card_univ,penalty]
    apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ small) _).trans
    unfold N
    exact le_of_eq (by ring)

#print axioms child_bound
#print axioms root_children
#print axioms one
#print axioms five
#print axioms walk
end Ledger.QueryOracle.Block
end
