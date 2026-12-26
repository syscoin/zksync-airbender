import Sampler
import Mathlib.Algebra.Polynomial.Roots

/-!
SYSCOIN: A local, one-challenge lemma. A fixed, nonzero polynomial over an
integral domain can vanish at at most its degree many points. Compose that
fact with the six-word sampler. Use after fixing the polynomial, before
drawing the challenge. This does not justify Fiat–Shamir or the work credit.
-/

set_option autoImplicit false

namespace NativeSampler
open Polynomial

variable {K : Type} [CommRing K] [IsDomain K]

/-- `coeffs` reads the six raw representatives of a field element. Only the
representation of actual samples has to round-trip. -/
structure Encoding (K : Type) where
  coeffs : K → List Nat
  point : List Nat → K
  width : ∀ x, (coeffs x).length = 6
  exactPoint : ∀ xs : List Nat, xs.length = 6 →
    (∀ x ∈ xs, x < limit) → coeffs (point xs) = xs.map reduce

theorem one_polynomial (e : Encoding K) (f : K[X]) (nonzero : f ≠ 0)
    (inputs : List (List Nat)) (unique : inputs.Nodup)
    (width : ∀ xs ∈ inputs, xs.length = 6)
    (domain : ∀ xs ∈ inputs, ∀ x ∈ xs, x < limit)
    (hit : ∀ xs ∈ inputs, f.eval (e.point xs) = 0) :
    inputs.length ≤ 729 * f.natDegree := by
  let roots := f.roots.toList.map e.coeffs
  have size : ∀ r ∈ roots, r.length = 6 := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    exact e.width x
  have coversRoots : ∀ xs ∈ inputs, xs.map reduce ∈ roots := by
    intro xs hx
    have hr : e.point xs ∈ f.roots := (Polynomial.mem_roots nonzero).mpr (hit xs hx)
    exact List.mem_map.mpr ⟨_, Multiset.mem_toList.mpr hr, e.exactPoint xs (width xs hx) (domain xs hx)⟩
  refine Nat.le_trans (six_word_mass roots inputs size unique domain coversRoots) ?_
  apply Nat.mul_le_mul_left
  simpa [roots] using (Polynomial.card_roots' f)

/-- A discrepancy in the sum of the two endpoints cannot be the zero
polynomial. This covers the degree-two and degree-three cases. -/
theorem one_round (e : Encoding K) (f g : K[X]) (d : Nat)
    (df : f.natDegree ≤ d) (dg : g.natDegree ≤ d)
    (different : f.eval 0 + f.eval 1 ≠ g.eval 0 + g.eval 1)
    (inputs : List (List Nat)) (unique : inputs.Nodup)
    (width : ∀ xs ∈ inputs, xs.length = 6)
    (domain : ∀ xs ∈ inputs, ∀ x ∈ xs, x < limit)
    (hit : ∀ xs ∈ inputs, f.eval (e.point xs) = g.eval (e.point xs)) :
    inputs.length ≤ 729 * d := by
  have nonzero : f - g ≠ 0 := sub_ne_zero.mpr (fun eq => different (by rw [eq]))
  have deg := le_trans (Polynomial.natDegree_sub_le f g) (max_le df dg)
  have matchAt : ∀ xs ∈ inputs, (f - g).eval (e.point xs) = 0 := by
    intro xs hx
    rw [Polynomial.eval_sub, hit xs hx, sub_self]
  exact Nat.le_trans (one_polynomial e (f-g) nonzero inputs unique width domain matchAt)
    (Nat.mul_le_mul_left _ deg)

#print axioms one_polynomial
#print axioms one_round

end NativeSampler
