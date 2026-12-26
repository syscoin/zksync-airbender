import NC4Round

/-! Word bounds for the setup sibling projection, without assuming distinct leaves. -/
set_option autoImplicit false
namespace NC4.Sidecar.Stack
open Setup

theorem short_append (m : Tree) (ps qs : List Position) :
    short m (ps ++ qs) = short m ps ++ short m qs := List.flatMap_append

theorem short_length (m : Tree) (ps : List Position) :
    (short m ps).length = (ps.filter (fun p => p.2 < 9)).length * 8 := by
  unfold short
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.filter_cons]
    by_cases h : p.2 < 9
    · simp only [h,ite_true,List.length_ofFn,decide_true,List.length_cons]
      omega
    · simp [h]

/-- A climb at level l can read at most the explicit levels from l through 8. -/
theorem ship_short (m : Tree) (i j n l : Nat) (levels : List Nat) :
    (short m ((ship i j n l levels).1.map fun a => (i,a))).length ≤ (9-l)*8 := by
  induction n generalizing l levels with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [ship]
    split
    · exact Nat.le_trans (ih _ _) (by omega)
    · split
      · exact Nat.zero_le _
      · simp only [List.map_cons]
        have limit := ih (l+1) levels
        unfold short at limit ⊢
        rw [List.flatMap_cons,List.length_append]
        by_cases h : l < 9
        · rw [ite_eq_left h,List.length_ofFn]
          omega
        · rw [ite_eq_right h,List.length_nil]
          omega

theorem emitted_short (m : Tree) (terminal : Nat) (xs : List Nat)
    (prev : Option Nat) (levels : List Nat) {ps : List Position}
    (h : emit terminal xs prev levels = some ps) :
    (short m ps).length ≤ xs.length*72 := by
  induction xs generalizing prev levels ps with
  | nil =>
    rw [emit] at h
    split at h
    · cases h
      exact Nat.le_refl _
    · cases h
  | cons i xs ih =>
    rw [emit,Option.bind_eq_some_iff] at h
    obtain ⟨stack,_,h⟩ := h
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    dsimp only at h
    split at h
    · exact Nat.le_trans (ih _ _ h) (Nat.le_add_right _ _)
    · obtain ⟨tail,t,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [short_append,List.length_append,Nat.add_comm]
      exact Nat.add_le_add (ih _ _ t) (ship_short m i _ 21 0 stack)

theorem setup_limits (m : Tree) {terminal : Nat} (xs : List Nat)
    {ps : List Position} (h : emit terminal xs none [] = some ps) :
    (xs.length = 201 → (complete m ps).length ≤ 33768 ∧ (short m ps).length ≤ 14472) ∧
    (xs.length = 164 → (complete m ps).length ≤ 27552 ∧ (short m ps).length ≤ 11808) := by
  have large := (words m ps).2.2
  have first := emitted_size _ _ _ h
  have second := emitted_short m _ _ _ _ h
  constructor <;> intro count <;> omega

/-- Each full plain path reaches the same cap slice. The projected compressed
    and uncompressed inputs for the pruned path reach the identical receipt,
    and no more than nine siblings per query need explicit data. -/
theorem ordered_equivalence (m : Tree) (terminal : Nat) (stop : 2^25 ≤ terminal)
    (xs : List Nat) (indices : ∀ i ∈ xs, i < 2^25) (size : xs.length ≤ 201) :
    (∀ i ∈ xs, plain m i 21 = readCap m.u i) ∧
    ∃ ps, emit terminal xs none [] = some ps ∧
      (complete m ps).length ≤ xs.length*168 ∧ (short m ps).length ≤ xs.length*72 ∧
      replay m.cache true (program terminal m xs) (complete m ps) = some (receipt m ps) ∧
      replay m.cache false (program terminal m xs) (short m ps) = some (receipt m ps) := by
  refine ⟨?_,?_⟩
  · intro i hi
    rw [plain_node m (indices i hi) (by decide),top m (indices i hi)]
  · obtain ⟨ps,out,_,full,retained⟩ := checked_round m stop xs indices size
    refine ⟨ps,out,?_,emitted_short m _ _ _ _ out,full,retained⟩
    have := emitted_size _ _ _ out
    rw [(words m ps).2.2]
    omega

#print axioms ordered_equivalence
#print axioms short_length
#print axioms ship_short
#print axioms emitted_short
#print axioms setup_limits
end NC4.Sidecar.Stack
