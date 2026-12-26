import LookupTuple
import LookupInputs

/-!
SYSCOIN. A family-specific bound for a list of field-weighted, padded
tuples. The mismatch is measured after grouping and field reduction.
Only challenge pairs with regular denominators enter the agreement event.
-/
set_option autoImplicit false
namespace NativeSampler.LookupWork
open Ledger
open Syscoin.BabyBear6.E39610A6 Syscoin.BabyBear6.E39610A6.Native
attribute [local instance] pPrime quadFact cubicFact

abbrev Tuple (k : Kind) := Fin (lookupLayout k).width → L

theorem layout_fixed {k : Kind} {xs : List (L × Tuple k)} {v : Tuple k}
    (size : xs.length ≤ (lookupLayout k).fractions)
    (mismatch : tupleWeight xs v ≠ 0) : Fixed k (projectTuples xs) := by
  apply Fixed.of_tupleWeight k xs v (Nat.le_max_right _ _) _ mismatch
  exact (Nat.mul_le_mul_right _ size).trans_eq (lookup_degree k)

theorem layout_price {k : Kind} {xs : List (L × Tuple k)} {v : Tuple k}
    (size : xs.length ≤ (lookupLayout k).fractions)
    (mismatch : tupleWeight xs v ≠ 0) :
    (agrees encoding (projectTuples xs)).card ≤ (table .ff09 k).lookup * 729 * 2^192 ∧
    (trials (table .ff09 k).work (agrees encoding (projectTuples xs))).card * 2^209 ≤
      charge k * all.card := by
  have h := layout_fixed size mismatch
  exact ⟨count encoding h, bounded encoding h⟩

#print axioms layout_fixed
#print axioms layout_price
end NativeSampler.LookupWork
