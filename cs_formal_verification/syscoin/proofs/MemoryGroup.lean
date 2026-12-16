import MemoryRow

/-!
SYSCOIN. Preserve repeated factors as multiplicities, never as field
weights. A row that occurs more often on one side can lose that strict
inequality only by merging with a different row on the other side.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace NativeSampler.Memory
open Finset Polynomial
open scoped Classical

attribute [local irreducible] limit support

variable {K : Type} [Field K] {A : Type} [Fintype A] (v₀ : A → K)
abbrev Rows (K : Type) := Multiset (Row K)

def aliases (x : Row K) (ys : Rows K) : Finset (Linear A) :=
  univ.filter fun t => ∃ y ∈ ys, x ≠ y ∧ mix v₀ t x = mix v₀ t y

theorem alias_price (hp : Bounded v₀) (x : Row K) (ys : Rows K) :
    (aliases v₀ x ys).card * Fintype.card A ≤ ys.card * (729 * Fintype.card (Linear A)) := by
  induction ys using Multiset.induction_on with
  | empty => simp [aliases]
  | cons y ys ih =>
    rw [Multiset.card_cons,Nat.succ_mul]
    by_cases eq : x = y
    · have same : aliases v₀ x (y ::ₘ ys) = aliases v₀ x ys := by
        ext t
        simp [aliases,eq]
      rw [same]
      exact ih.trans (Nat.le_add_right _ _)
    have sub : aliases v₀ x (y ::ₘ ys) ⊆ aliases v₀ x ys ∪ coincide v₀ x y := by
      intro t hit
      obtain ⟨_,z,mem,diff,h⟩ := mem_filter.mp hit
      rcases Multiset.mem_cons.mp mem with rfl|mem
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,z,mem,diff,h⟩)
    apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_union_le _ _))).trans
    rw [Nat.add_mul]
    exact Nat.add_le_add ih (linear_price v₀ hp x y eq)

def packed (t : Linear A) (xs : Rows K) : Multiset K := xs.map fun x => -mix v₀ t x

omit [Fintype A] in
theorem packed_lower (t : Linear A) (x : Row K) (xs : Rows K) :
    xs.count x ≤ (packed v₀ t xs).count (-mix v₀ t x) := by
  induction xs using Multiset.induction_on with
  | empty => simp [packed]
  | cons y ys ih =>
    by_cases eq : x = y
    · subst y
      simpa [packed] using ih
    rw [Multiset.count_cons_of_ne eq]
    exact ih.trans (Multiset.count_le_of_le _ (Multiset.map_le_map (Multiset.le_cons_self ys y)))

theorem packed_exact (t : Linear A) (x : Row K) (ys : Rows K) (safe : t ∉ aliases v₀ x ys) :
    (packed v₀ t ys).count (-mix v₀ t x) = ys.count x := by
  induction ys using Multiset.induction_on with
  | empty => simp [packed]
  | cons y ys ih =>
    have tail : t ∉ aliases v₀ x ys := by
      intro h
      obtain ⟨_,z,mem,ne,eq⟩ := mem_filter.mp h
      exact safe (mem_filter.mpr ⟨mem_univ _,z,Multiset.mem_cons_of_mem mem,ne,eq⟩)
    by_cases eq : x = y
    · subst y
      simpa [packed] using ih tail
    have diff : -mix v₀ t x ≠ -mix v₀ t y := by
      intro h
      exact safe (mem_filter.mpr ⟨mem_univ _,y,Multiset.mem_cons_self _ _,eq,neg_injective h⟩)
    rw [packed,Multiset.map_cons,Multiset.count_cons_of_ne diff,Multiset.count_cons_of_ne eq]
    exact ih tail

def merges (xs ys : Rows K) : Finset (Linear A) :=
  univ.filter fun t => packed v₀ t xs = packed v₀ t ys

theorem merge_one (hp : Bounded v₀) {xs ys : Rows K} (x : Row K) (more : ys.count x < xs.count x) :
    (merges v₀ xs ys).card * Fintype.card A ≤ ys.card * (729 * Fintype.card (Linear A)) := by
  apply le_trans _ (alias_price v₀ hp x ys)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro t hit
  by_contra safe
  have lower := packed_lower v₀ t x xs
  rw [(mem_filter.mp hit).2,packed_exact v₀ t x ys safe] at lower
  exact (Nat.not_le_of_lt more) lower

theorem merge_price (hp : Bounded v₀) {xs ys : Rows K} (neq : xs ≠ ys) :
    (merges v₀ xs ys).card * Fintype.card A ≤ max xs.card ys.card * (729 * Fintype.card (Linear A)) := by
  obtain ⟨x,diff⟩ := not_forall.mp (mt Multiset.ext.mpr neq)
  rcases lt_or_gt_of_ne diff with less | more
  · have flip : merges v₀ xs ys = merges v₀ ys xs := by ext; simp [merges,eq_comm]
    rw [flip]
    exact (merge_one v₀ hp x less).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · exact (merge_one v₀ hp x more).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

#print axioms alias_price
#print axioms packed_lower
#print axioms packed_exact
#print axioms merge_one
#print axioms merge_price
end NativeSampler.Memory
end
