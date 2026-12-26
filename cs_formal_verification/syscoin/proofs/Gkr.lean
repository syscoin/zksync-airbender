import Round
import Mathlib.Tactic.Ring
open Polynomial

/-!
SYSCOIN: The sum-check in verifier_generator/src/gkr/mod.rs compares
weighted endpoint sums, commits four coefficients, then draws the point
for the next claim and equality factor. The discrepancy is fixed before
the draw. These local bounds concern an ideal challenge, not hash security.
-/

set_option autoImplicit false
namespace NativeSampler
variable {K : Type} [CommRing K]

noncomputable def cubic (a b c d : K) : K[X] :=
  C a + (C b + (C c + C d * X) * X) * X

theorem cubic_eval (a b c d x : K) :
    (cubic a b c d).eval x = a + (b + (c + d * x) * x) * x := by
  simp [cubic]

theorem cubic_degree (a b c d : K) :
    (cubic a b c d).natDegree ≤ 3 := by
  have horner {f : K[X]} {n : Nat} (k : K) (h : f.natDegree ≤ n) :
      (C k + f * X).natDegree ≤ n+1 :=
    natDegree_add_le_of_degree_le (by simp)
      (le_trans natDegree_mul_le (Nat.add_le_add h natDegree_X_le))
  exact horner a (horner b (horner c (by simp)))

noncomputable def eqLine (p : K) : K[X] := C (p + p - 1) * X + C (1 - p)

theorem eq_eval (p r : K) :
    (eqLine p).eval r = r * p + r * p - r - p + 1 := by
  simp [eqLine]
  ring

theorem eq_ne_zero [Nontrivial K] (p : K) : eqLine p ≠ 0 := by
  intro h
  have at0 := eq_eval p 0
  have at1 := eq_eval p 1
  rw [h, eval_zero] at at0 at1
  have sum : (0 : K) + 0 = 1 := by
    exact (congrArg₂ (· + ·) at0 at1).trans (by ring)
  simp at sum

theorem eq_degree (p : K) : (eqLine p).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le
    (le_trans (natDegree_C_mul_le _ _) natDegree_X_le) (by simp)

/-- Both functions and the old weight are fixed by the history. A state
with equal weighted endpoint sums does not satisfy this premise. -/
structure Discrepancy (K : Type) [CommRing K] where
  proposed : K[X]
  actual : K[X]
  weight : K
  coordinate : K
  short₁ : proposed.natDegree ≤ 3
  short₂ : actual.natDegree ≤ 3
  different : (proposed.eval 0 + proposed.eval 1) * weight ≠
    (actual.eval 0 + actual.eval 1) * weight

namespace Discrepancy

def zeroAt (s : Discrepancy K) (r : K) : Prop :=
  s.proposed.eval r = s.actual.eval r ∨
  r * s.coordinate + r * s.coordinate - r - s.coordinate + 1 = 0

theorem weighted_round [IsDomain K] (e : Encoding K) (s : Discrepancy K)
    (inputs : List (List Nat)) (unique : inputs.Nodup)
    (width : ∀ xs ∈ inputs, xs.length = 6)
    (domain : ∀ xs ∈ inputs, ∀ x ∈ xs, x < limit)
    (hit : ∀ xs ∈ inputs, s.zeroAt (e.point xs)) :
    inputs.length ≤ 729 * 4 := by
  let delta := s.proposed - s.actual
  have nz : delta ≠ 0 := sub_ne_zero.mpr fun h => s.different (by rw [h])
  have small := le_trans (natDegree_sub_le s.proposed s.actual) (max_le s.short₁ s.short₂)
  have degree : (delta * eqLine s.coordinate).natDegree ≤ 4 :=
    le_trans natDegree_mul_le (Nat.add_le_add small (eq_degree s.coordinate))
  apply Nat.le_trans _ (Nat.mul_le_mul_left 729 degree)
  apply one_polynomial e _ (mul_ne_zero nz (eq_ne_zero _)) inputs unique width domain
  intro xs hx
  rw [eval_mul, eq_eval]
  rcases hit xs hx with equal | vanish
  · simp [delta, equal]
  · rw [vanish, mul_zero]

end Discrepancy

#print axioms cubic_eval
#print axioms cubic_degree
#print axioms eq_eval
#print axioms eq_ne_zero
#print axioms eq_degree
#print axioms Discrepancy.weighted_round

end NativeSampler
