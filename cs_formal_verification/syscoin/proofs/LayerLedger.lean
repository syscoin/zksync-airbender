import Reduction
/-!
SYSCOIN. Count a dimension reduction including the initial batching draw.
A different vector is fixed before batching. After the draw the coefficients
may depend on it, and each message may depend on all earlier coordinates.
The terminal check in this file uses the true multilinear table evaluations.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer
open Finset
open scoped Classical

theorem extend {A : Type} [DecidableEq A] (d hit : Finset A) (b c t : Nat)
    (f : A → Nat) (few : hit.card ≤ b)
    (all : ∀ x ∈ d, f x ≤ t)
    (rest : ∀ x ∈ d, x ∉ hit → f x * d.card ≤ c * t) :
    (∑ x ∈ d, f x) * d.card ≤ (b + c) * (d.card * t) := by
  have sub : d.filter (· ∈ hit) ⊆ hit := fun _ hx => (mem_filter.mp hx).2
  have cover := (card_le_card sub).trans few
  rw [sum_mul]
  calc
    _ ≤ ∑ x ∈ d, ((if x ∈ hit then t*d.card else 0) + c*t) := by
      refine sum_le_sum fun x hx => ?_
      by_cases h : x ∈ hit
      · rw [ite_eq_left h]
        exact le_trans (Nat.mul_le_mul_right _ (all x hx)) (Nat.le_add_right _ _)
      · rw [ite_eq_right h, zero_add]
        exact rest x hx h
    _ = (d.filter (· ∈ hit)).card * (t*d.card) + d.card*(c*t) := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const]
      simp only [smul_eq_mul]
    _ ≤ b * (t*d.card) + d.card*(c*t) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ cover) (le_refl _)
    _ = _ := by ring

variable {K : Type} [Field K]
def sameBatch (D : Finset (List Nat)) (e : Encoding K) (xs ys : List K) :=
  D.filter (fun x => horner (e.point x) xs = horner (e.point x) ys)

theorem matched {D : Finset (List Nat)} {x : List Nat} {e : Encoding K}
    {xs ys : List K} (hx : x ∈ D) (eq : horner (e.point x) xs = horner (e.point x) ys) :
    x ∈ sameBatch D e xs ys := mem_filter.mpr ⟨hx,eq⟩

variable [DecidableEq K]
variable (D : Finset (List Nat)) (e : Encoding K) (reply : List Nat → Reply K)

def truth (inputs : List (Reduce K)) (ps : List K) :=
  (outputs inputs).map (fun t => interp t ps)

def reduceSurvivors (inputs : List (Reduce K)) (ps xs : List K) : Nat :=
  ∑ beta ∈ D,
    surviving D e (reply beta) ps (reduceAt (e.point beta) inputs) []
        (horner (e.point beta) xs) 1

attribute [local irreducible] support

theorem reduction_with_batch (hd : D ⊆ support limit)
    (inputs : List (Reduce K)) (ps xs : List K)
    (width : xs.length = (truth inputs ps).length)
    (diff : xs ≠ truth inputs ps) :
    reduceSurvivors D e reply inputs ps xs * D.card ≤
      729 * (xs.length + 3 * ps.length) * D.card ^ (ps.length + 1) := by
  let hit := sameBatch D e xs (truth inputs ps)
  have aux := extend D hit (729 * xs.length) (ps.length * (729 * 3)) (D.card ^ ps.length)
    (fun beta => surviving D e (reply beta) ps (reduceAt (e.point beta) inputs) []
       (horner (e.point beta) xs) 1)
    (batch_count D e hd width diff)
    (fun _ _ => ceiling _ _ _ _ _ _ _ _)
  have bound : reduceSurvivors D e reply inputs ps xs * D.card ≤
      (729*xs.length + ps.length * (729*3)) * (D.card * D.card ^ ps.length) := by
    refine aux ?_
    intro x hx miss
    refine propagation D e (reply x) hd _ _ _ _ _ (reduction_degree _ _) ?_
    rw [mul_one,reduction_claim]
    exact fun eq => miss (matched hx eq)
  rw [pow_succ']
  exact bound.trans_eq (by ring)

end NativeSampler.Layer

namespace Syscoin.BabyBear6.E39610A6.Native
attribute [local instance] pPrime quadFact cubicFact
open scoped Classical
open NativeSampler NativeSampler.Layer

attribute [local irreducible] support

theorem native_reduction (reply : List Nat → Reply L)
    (inputs : List (Reduce L)) (ps xs : List L)
    (width : xs.length = (truth inputs ps).length)
    (diff : xs ≠ truth inputs ps) :
    reduceSurvivors (support limit) encoding reply inputs ps xs * 2^192 ≤
      729 * (xs.length + 3 * ps.length) * (2^192) ^ (ps.length + 1) := by
  have h := reduction_with_batch (support limit) encoding reply
    (by intro _ hx; exact hx) inputs ps xs width diff
  rw [size,ext6_scale] at h
  exact h

end Syscoin.BabyBear6.E39610A6.Native
end
#print axioms NativeSampler.Layer.matched
#print axioms NativeSampler.Layer.extend
#print axioms NativeSampler.Layer.reduction_with_batch
#print axioms Syscoin.BabyBear6.E39610A6.Native.native_reduction
