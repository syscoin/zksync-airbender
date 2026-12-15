import LookupCollision

/-!
SYSCOIN. Coordinates are coefficients in ascending powers of α. Compare
formal polynomials before sampling. Use one width for all rows, including
any table identifiers that must distinguish different domains. A shorter
tuple and its zero extension have identical formal encodings, so the
mismatch must survive both grouping and reduction in the field.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.LookupWork
open Polynomial LookupClearing
open scoped Classical

variable {K : Type} [Field K] {w n : ℕ}

def rlc (v : Fin w → K) : K[X] := ∑ i : Fin w, monomial i.val (v i)

theorem rlc_eval (v : Fin w → K) (α : K) :
    eval α (rlc v) = ∑ i : Fin w, v i * α ^ i.val := by
  simp only [rlc, eval_finsetSum, eval_monomial]

theorem rlc_coeff (v : Fin w → K) (i : Fin w) : (rlc v).coeff i.val = v i := by
  simp only [rlc, finsetSum_coeff, coeff_monomial, ← Fin.ext_iff]
  simp

theorem rlc_injective : Function.Injective (rlc (K := K) (w := w)) := by
  intro u v e
  funext i
  rw [← rlc_coeff u i, e, rlc_coeff]

private theorem rlc_outside (v : Fin w → K) (i : ℕ) (hi : w ≤ i) :
    (rlc v).coeff i = 0 := by
  rw [rlc, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  exact coeff_monomial.trans (ite_eq_right (ne_of_lt (lt_of_lt_of_le j.isLt hi)))

theorem rlc_degree (v : Fin w → K) (hw : 1 ≤ w) : (rlc v).natDegree < w := by
  by_cases h : rlc v = 0
  · rw [h, natDegree_zero]
    exact hw
  rw [natDegree_lt_iff_degree_lt h, degree_lt_iff_coeff_zero]
  exact rlc_outside v

def padTuple (_width : n ≤ w) (v : Fin n → K) (i : Fin w) : K :=
  if hi : i.val < n then v ⟨i.val, hi⟩ else 0

theorem rlc_pad (width : n ≤ w) (v : Fin n → K) : rlc (padTuple width v) = rlc v := by
  ext i
  by_cases hi : i < w
  · rw [rlc_coeff _ (⟨i, hi⟩ : Fin w)]
    by_cases h : i < n
    · simpa [padTuple, h] using (rlc_coeff v (⟨i, h⟩ : Fin n)).symm
    · simp [padTuple, h, rlc_outside v i (le_of_not_gt h)]
  · rw [rlc_outside _ i (le_of_not_gt hi), rlc_outside v i (width.trans (le_of_not_gt hi))]

def projectTuples (xs : List (K × (Fin w → K))) : List (K × K[X]) :=
  xs.map fun x => (x.1, rlc x.2)

def tupleWeight (xs : List (K × (Fin w → K))) (v : Fin w → K) : K :=
  ((xs.filter fun x => decide (x.2 = v)).map Prod.fst).sum

theorem projected_weight (xs : List (K × (Fin w → K))) (v : Fin w → K) :
    signedWeight (projectTuples xs) (rlc v) = tupleWeight xs v := by
  simp only [signedWeight, projectTuples, List.filter_map, List.map_map,
    Function.comp_def, rlc_injective.eq_iff, tupleWeight]

theorem projected_weight_pad (xs : List (K × (Fin w → K))) (width : n ≤ w) (v : Fin n → K) :
    signedWeight (projectTuples xs) (rlc v) = tupleWeight xs (padTuple width v) := by
  rw [← rlc_pad width v, projected_weight]

theorem Fixed.of_tupleWeight (k : Ledger.Kind) (xs : List (K × (Fin w → K)))
    (v : Fin w → K) (hw : 1 ≤ w) (cost : xs.length * w ≤ (Ledger.table .ff09 k).lookup)
    (mismatch : tupleWeight xs v ≠ 0) : Fixed k (projectTuples xs) := by
  refine Fixed.of_signedWeight k _ (rlc v) hw ?_ ?_ ?_
  · intro t ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
    exact rlc_degree x.2 hw
  · simpa only [projectTuples, List.length_map] using cost
  · rwa [projected_weight]

#print axioms rlc_eval
#print axioms rlc_coeff
#print axioms rlc_injective
#print axioms rlc_degree
#print axioms rlc_pad
#print axioms projected_weight
#print axioms projected_weight_pad
#print axioms Fixed.of_tupleWeight
end NativeSampler.LookupWork
end
