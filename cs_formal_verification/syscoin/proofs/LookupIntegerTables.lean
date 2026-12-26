import LookupMultiplicity

/-!
SYSCOIN. An optional specialization to natural table multiplicities.
For one padded tuple, injectivity needs a bound on the grouped count.
It suffices to have at most one matching table row and canonical counts.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.LookupWork.Component
open Ledger Syscoin.BabyBear6.E39610A6
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact

variable {k : Kind} {rows : List (List (Tuple k))} {xs : List (L × Tuple k)} {u : L}

def tableCount (ms : List (ℕ × Tuple k)) (v : Tuple k) :=
  ((ms.filter fun t => decide (t.2 = v)).map Prod.fst).sum

def tableTerms (ms : List (ℕ × Tuple k)) (s : L) : List (L × Tuple k) :=
  ms.map fun t => (-((t.1 : L) * s), t.2)

theorem table_weight (ms : List (ℕ × Tuple k)) (s : L) (v : Tuple k) :
    tupleWeight (tableTerms ms s) v = -((tableCount ms v : L) * s) := by
  simp only [tableTerms, tupleWeight, List.filter_map, List.map_map, Function.comp_def, tableCount]
  generalize (ms.filter fun t => decide (t.2 = v)) = ys
  induction ys with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add,
      add_mul, neg_add]

theorem exact_residue {ms : List (ℕ × Tuple k)}
    (h : Component rows (tableTerms ms u) xs u) (v : Tuple k) :
    tupleWeight xs v ≠ 0 ↔ occurrences rows v ≠ tableCount ms v % p :=
  h.mismatch_iff v (table_weight ms u v)

theorem canonical_unique {ms : List (ℕ × Tuple k)}
    (h : Component rows (tableTerms ms u) xs u) (v : Tuple k)
    (canonical : ∀ t ∈ ms, t.1 < p)
    (unique : (ms.filter fun t => decide (t.2 = v)).length ≤ 1) :
    tupleWeight xs v ≠ 0 ↔ occurrences rows v ≠ tableCount ms v := by
  rw [h.exact_residue v, Nat.mod_eq_of_lt]
  unfold tableCount
  let matchRows := ms.filter fun t => decide (t.2 = v)
  have cap := List.sum_le_length_nsmul (matchRows.map Prod.fst) (p - 1) (by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
    exact Nat.le_sub_one_of_lt (canonical t (List.mem_of_mem_filter ht)))
  rw [List.length_map, smul_eq_mul] at cap
  exact lt_of_le_of_lt (cap.trans (Nat.mul_le_mul_right _ unique)) (by decide)

#print axioms exact_residue
#print axioms canonical_unique
end NativeSampler.LookupWork.Component
