import LookupFamily

/-!
SYSCOIN. Price all poles for the very same list as the signed fraction
identity. The bound for a tuple width w ≥ 2 needs w−1 units per factor
in the cleared numerator. The remaining one unit suffices for poles.
No claim that every live denominator belongs to this list.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace NativeSampler.LookupWork
open Finset Polynomial LookupClearing Ledger
open scoped Classical

variable {K : Type} [Field K]

def pole (xs : List (K × K[X])) (α γ : K) : Prop :=
  ∃ t ∈ xs, eval α t.2 + γ = 0

def poles (e : Encoding K) (xs : List (K × K[X])) : Finset Pair :=
  domain.filter fun x => pole xs (e.point x.1) (e.point x.2)

attribute [local irreducible] support

/-- For fixed α each denominator has one exceptional field value for γ.
Keep all its raw preimages. Repeated denominators can only overcount. -/
theorem fiber_poles (e : Encoding K) (xs : List (K × K[X])) (α : K) :
    ((support limit).filter fun y => pole xs α (e.point y)).card ≤ 729 * xs.length := by
  let bad := (support limit).filter fun y => pole xs α (e.point y)
  let targets := xs.map fun t => e.coeffs (-eval α t.2)
  have width : ∀ r ∈ targets, r.length = 6 := by
    intro r hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    exact e.width _
  have valid_y (y : List Nat) (hy : y ∈ bad.toList) : y ∈ support limit :=
    (mem_filter.mp (mem_toList.mp hy)).1
  have cover : ∀ y ∈ bad.toList, y.map reduce ∈ targets := by
    intro y hy
    obtain ⟨t,mem,hit⟩ := (mem_filter.mp (mem_toList.mp hy)).2
    refine List.mem_map.mpr ⟨t,mem,?_⟩
    have eq : -eval α t.2 = e.point y :=
      (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hit)).symm
    rw [eq]
    exact e.exactPoint y (valid (valid_y y hy)).1 (valid (valid_y y hy)).2
  have h := six_word_mass targets bad.toList width bad.nodup_toList
    (fun y hy => (valid (valid_y y hy)).2) cover
  simpa only [length_toList,targets,List.length_map] using h

theorem pole_count (e : Encoding K) (xs : List (K × K[X])) :
    (poles e xs).card ≤ xs.length * 729 * 2^192 := by
  rw [poles,domain,card_filter,sum_product]
  calc
    _ ≤ ∑ _x ∈ support limit, 729 * xs.length := by
      refine sum_le_sum fun x _ => ?_
      rw [← card_filter]
      exact fiber_poles e xs (e.point x)
    _ = _ := by rw [sum_const,smul_eq_mul,size,ext6_scale]; ac_rfl

attribute [local irreducible] domain poles agrees

theorem include_poles (e : Encoding K) (xs : List (K × K[X])) (w : Nat) (hw : 2 ≤ w)
    (width : ∀ t ∈ xs, t.2.natDegree < w) (nz : numerator xs ≠ 0) :
    (agrees e xs ∪ poles e xs).card ≤ xs.length * w * 729 * 2^192 := by
  have deg := numerator_degree_le xs (show 1 ≤ w-1 by omega)
    (fun t ht => Nat.le_sub_one_of_lt (width t ht))
  have regular := (card_le_card (agrees_subset e xs)).trans
    (bivariate_count e (numerator xs) _ nz deg)
  apply ((card_union_le _ _).trans (Nat.add_le_add regular (pole_count e xs))).trans
  rw [← Nat.add_mul,← Nat.add_mul,← Nat.mul_succ,show (w-1).succ = w by omega]

open Syscoin.BabyBear6.E39610A6 Syscoin.BabyBear6.E39610A6.Native
attribute [local instance] pPrime quadFact cubicFact

theorem layout_active (k : Kind) :
    (lookupLayout k).fractions = 0 ∨ 2 ≤ (lookupLayout k).width := by
  cases k <;> decide +kernel

/-- Include every pole, even on matching tuples. Count regular agreement
only for a nonzero aggregate signed field weight after grouping. -/
def exceptions {k : Kind} (xs : List (L × Tuple k)) : Finset Pair :=
  if ∃ v, tupleWeight xs v ≠ 0 then
    agrees encoding (projectTuples xs) ∪ poles encoding (projectTuples xs)
  else poles encoding (projectTuples xs)

theorem layout_exceptions {k : Kind} {xs : List (L × Tuple k)}
    (size : xs.length ≤ (lookupLayout k).fractions) :
    (exceptions xs).card ≤ (table .ff09 k).lookup * 729 * 2^192 := by
  have n : (projectTuples xs).length = xs.length := by simp [projectTuples]
  rw [exceptions]
  split
  · rename_i mismatch
    obtain ⟨v,weightMismatch⟩ := mismatch
    have width : 2 ≤ (lookupLayout k).width := by
      rcases layout_active k with zero|h
      · have nil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [tupleWeight,nil] at weightMismatch
      · exact h
    have cols : ∀ t ∈ projectTuples xs, t.2.natDegree < (lookupLayout k).width := by
      intro t ht
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
      exact rlc_degree _ (by omega)
    apply (include_poles encoding _ _ width cols (layout_fixed size weightMismatch).nonzero).trans
    rw [n,← lookup_degree]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size))
  · apply (pole_count encoding _).trans
    rw [n,← lookup_degree]
    have w : 1 ≤ (lookupLayout k).width := Nat.le_max_right _ _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (size.trans (Nat.le_mul_of_pos_right _ w)))

theorem layout_with_poles {k : Kind} {xs : List (L × Tuple k)}
    (size : xs.length ≤ (lookupLayout k).fractions) :
    (trials (table .ff09 k).work (exceptions xs)).card * 2^209 ≤ charge k * all.card :=
  per_trial (work_limit k) _ (layout_exceptions size)

#print axioms fiber_poles
#print axioms pole_count
#print axioms include_poles
#print axioms layout_active
#print axioms layout_exceptions
#print axioms layout_with_poles
end NativeSampler.LookupWork
end
