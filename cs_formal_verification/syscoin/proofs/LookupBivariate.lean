import Adaptive
import BabyBear6Encoding

/-!
SYSCOIN: The lookup degree in prover/src/gkr/prover_config/pow_bits.rs
is a bound on total degree in α and γ. Count pairs of raw six-word draws
for a fixed nonzero polynomial in γ whose coefficients are polynomials
in α. The probability interpretation requires conditional uniformity on
the raw product space. Deriving this polynomial from a particular
lookup identity and connecting the draws to a transcript are separate.
-/

set_option autoImplicit false
namespace NativeSampler
open Polynomial Finset
open scoped Classical
attribute [local irreducible] support
variable {K : Type} [CommRing K]

/-- Keep the preimages of field elements distinct across both samples. -/
noncomputable def vanishingPairs (e : Encoding K) (P : Polynomial (Polynomial K)) :
    Finset (List Nat × List Nat) :=
  ((support limit) ×ˢ (support limit)).filter fun x =>
    (P.map (evalRingHom (e.point x.1))).eval (e.point x.2) = 0

theorem mem_vanishingPairs (e : Encoding K) (P : Polynomial (Polynomial K))
    (x y : List Nat) :
    (x, y) ∈ vanishingPairs e P ↔ (x ∈ support limit ∧ y ∈ support limit) ∧
      (P.map (evalRingHom (e.point x))).eval (e.point y) = 0 := by
  rw [vanishingPairs, mem_filter, mem_product]

theorem raw_pair_count :
    ((support limit) ×ˢ (support limit)).card = (2 ^ 192) ^ 2 := by
  rw [card_product, size, ext6_scale, pow_two]

variable [IsDomain K]

theorem vanishing_words (e : Encoding K) (f : K[X]) (nz : f ≠ 0) :
    ((support limit).filter fun x => f.eval (e.point x) = 0).card ≤ 729 * f.natDegree := by
  let hits := (support limit).filter fun x => f.eval (e.point x) = 0
  have ok : ∀ x ∈ hits.toList, x ∈ support limit ∧ f.eval (e.point x) = 0 :=
    fun _ h => mem_filter.mp (mem_toList.mp h)
  have h := one_polynomial e f nz hits.toList hits.nodup_toList
    (fun x hx => (valid (ok x hx).1).1)
    (fun x hx => (valid (ok x hx).1).2)
    (fun x hx => (ok x hx).2)
  simpa only [length_toList] using h

/-- If the top coefficient survives specializing α, count the roots
in γ. Charge every γ when this coefficient vanishes. -/
theorem bivariate_leading (e : Encoding K) (P : Polynomial (Polynomial K))
    (nz : P ≠ 0) :
    (vanishingPairs e P).card ≤
      (P.leadingCoeff.natDegree + P.natDegree) * 729 * (support limit).card := by
  let S := support limit
  let bad := fun x => P.leadingCoeff.eval (e.point x) = 0
  have bad_count : (S.filter bad).card ≤ 729 * P.leadingCoeff.natDegree :=
    vanishing_words e _ (leadingCoeff_ne_zero.mpr nz)
  unfold vanishingPairs
  rw [card_filter, sum_product]
  calc
    _ ≤ ∑ x ∈ S, ((if bad x then S.card else 0) + 729 * P.natDegree) := by
      refine sum_le_sum fun x _ => ?_
      let f := P.map (evalRingHom (e.point x))
      change (∑ y ∈ S, if f.eval (e.point y) = 0 then 1 else 0) ≤ _
      rw [← card_filter]
      by_cases h : bad x
      · rw [ite_eq_left h]
        exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
      · rw [ite_eq_right h, zero_add]
        have hn : f ≠ 0 := by
          intro zero
          apply h
          change evalRingHom (e.point x) P.leadingCoeff = 0
          rw [← coeff_natDegree, ← coeff_map, show P.map _ = 0 from zero, coeff_zero]
        exact (vanishing_words e f hn).trans (Nat.mul_le_mul_left _ natDegree_map_le)
    _ = (S.filter bad).card * S.card + S.card * (729 * P.natDegree) := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const]
      simp only [smul_eq_mul]
    _ ≤ 729 * P.leadingCoeff.natDegree * S.card + S.card * (729 * P.natDegree) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ bad_count) _
    _ = _ := by unfold S; ring

theorem bivariate_count (e : Encoding K) (P : Polynomial (Polynomial K)) (d : Nat)
    (nz : P ≠ 0) (degree : ∀ i ∈ P.support, (P.coeff i).natDegree + i ≤ d) :
    (vanishingPairs e P).card ≤ d * 729 * 2 ^ 192 := by
  have hd := degree _ (natDegree_mem_support_of_nonzero nz)
  rw [coeff_natDegree] at hd
  have h := bivariate_leading e P nz
  rw [size, ext6_scale] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd))

#print axioms mem_vanishingPairs
#print axioms raw_pair_count
#print axioms vanishing_words
#print axioms bivariate_leading
#print axioms bivariate_count
end NativeSampler

namespace Syscoin.BabyBear6.E39610A6.Native
attribute [local instance] pPrime quadFact cubicFact

theorem bivariate_count (P : Polynomial (Polynomial L)) (d : Nat)
    (nz : P ≠ 0) (degree : ∀ i ∈ P.support, (P.coeff i).natDegree + i ≤ d) :
    (NativeSampler.vanishingPairs encoding P).card ≤ d * 729 * 2 ^ 192 :=
  NativeSampler.bivariate_count encoding P d nz degree

#print axioms Syscoin.BabyBear6.E39610A6.Native.bivariate_count
end Syscoin.BabyBear6.E39610A6.Native
