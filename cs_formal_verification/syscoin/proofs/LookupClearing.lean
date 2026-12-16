import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.Basic

/-!
SYSCOIN. Each list entry is a fixed field weight and a polynomial in α.
Use weight 1 for accesses and negative multiplicity for table entries.
The outer variable is γ. Repeated denominators still count separately.
Vanishing of the polynomial is equivalent to the sampled identity away
from poles. Nonvanishing as a formal polynomial is a separate premise.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.LookupClearing
open Polynomial

variable {K : Type} [Field K]

def denominator : List (K × K[X]) → K[X][X]
  | [] => 1
  | x :: xs => denominator xs * (C x.2 + X)

def numerator : List (K × K[X]) → K[X][X]
  | [] => 0
  | x :: xs => denominator xs * C (C x.1) + numerator xs * (C x.2 + X)

private def Bounded (p : K[X][X]) (b : ℕ) : Prop :=
  ∀ i ∈ p.support, (p.coeff i).natDegree + i ≤ b

variable {p q : K[X][X]} {b w : ℕ}

private theorem Bounded.add (hp : Bounded p b) (hq : Bounded q b) :
    Bounded (p + q) b := by
  intro i hi
  rw [mem_support_iff, coeff_add] at hi
  rw [coeff_add]
  by_cases ep : p.coeff i = 0
  · rw [ep, zero_add] at hi ⊢
    exact hq i (mem_support_iff.mpr hi)
  by_cases eq : q.coeff i = 0
  · rw [eq, add_zero]
    exact hp i (mem_support_iff.mpr ep)
  have := natDegree_add_le (p.coeff i) (q.coeff i)
  have := hp i (mem_support_iff.mpr ep)
  have := hq i (mem_support_iff.mpr eq)
  omega

private theorem Bounded.mulC (hp : Bounded p b) (f : K[X]) (hf : f.natDegree ≤ w) :
    Bounded (p * C f) (b + w) := by
  intro i hi
  rw [mem_support_iff, coeff_mul_C] at hi
  have := hp i (mem_support_iff.mpr (left_ne_zero_of_mul hi))
  rw [coeff_mul_C]
  have : (p.coeff i * f).natDegree ≤ (p.coeff i).natDegree + f.natDegree :=
    natDegree_mul_le
  omega

private theorem Bounded.shift (hp : Bounded p b) (hw : 1 ≤ w)
    (f : K[X]) (hf : f.natDegree ≤ w) :
    Bounded (p * (C f + X)) (b + w) := by
  rw [mul_add]
  refine (hp.mulC f hf).add ?_
  intro i hi
  rw [mem_support_iff] at hi
  cases i with
  | zero => exact (hi (coeff_mul_X_zero p)).elim
  | succ i =>
    rw [coeff_mul_X] at hi ⊢
    have := hp i (mem_support_iff.mpr hi)
    omega

private theorem degree_pair (xs : List (K × K[X])) (hw : 1 ≤ w)
    (width : ∀ t ∈ xs, t.2.natDegree ≤ w) :
    Bounded (denominator xs) (xs.length * w) ∧
    Bounded (numerator xs) (xs.length * w) := by
  induction xs with
  | nil =>
    constructor
    · intro i hi
      have : i = 0 := by
        by_contra e
        simp [denominator, mem_support_iff, coeff_one, e] at hi
      simp [denominator, this]
    · simp [Bounded, numerator]
  | cons x xs ih =>
    obtain ⟨hd, hn⟩ := ih (fun t ht => width t (List.mem_cons_of_mem x ht))
    have fx := width x List.mem_cons_self
    rw [List.length_cons, Nat.succ_mul, denominator, numerator]
    exact ⟨hd.shift hw x.2 fx, (hd.mulC (C x.1) (by simp)).add (hn.shift hw x.2 fx)⟩

/-- A factor of degree at most w also covers its single extra γ term
once w ≥ 1. This tighter form leaves room to charge denominator poles. -/
theorem numerator_degree_le (xs : List (K × K[X])) (hw : 1 ≤ w)
    (width : ∀ t ∈ xs, t.2.natDegree ≤ w) :
    ∀ i ∈ (numerator xs).support, ((numerator xs).coeff i).natDegree + i ≤ xs.length * w :=
  (degree_pair xs hw width).2

theorem numerator_degree (xs : List (K × K[X])) (hw : 1 ≤ w)
    (width : ∀ t ∈ xs, t.2.natDegree < w) :
    ∀ i ∈ (numerator xs).support, ((numerator xs).coeff i).natDegree + i ≤ xs.length * w :=
  numerator_degree_le xs hw (fun t ht => (width t ht).le)

theorem denominator_degree (xs : List (K × K[X])) (hw : 1 ≤ w)
    (width : ∀ t ∈ xs, t.2.natDegree < w) :
    ∀ i ∈ (denominator xs).support, ((denominator xs).coeff i).natDegree + i ≤ xs.length * w :=
  (degree_pair xs hw (fun t ht => (width t ht).le)).1

/-- The explicit product also identifies the poles of the cleared model. -/
theorem denominator_eval (xs : List (K × K[X])) (α γ : K) :
    eval α (eval (C γ) (denominator xs)) =
      (xs.map fun t => eval α t.2 + γ).prod := by
  induction xs with
  | nil => simp [denominator]
  | cons x xs ih =>
    rw [denominator, eval_mul, eval_mul, ih, eval_add, eval_C, eval_X,
      eval_add, eval_C, List.map_cons, List.prod_cons, mul_comm]

theorem denominator_ne (xs : List (K × K[X])) (α γ : K)
    (regular : ∀ t ∈ xs, eval α t.2 + γ ≠ 0) :
    eval α (eval (C γ) (denominator xs)) ≠ 0 := by
  rw [denominator_eval]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_ne_zero (regular x List.mem_cons_self)
      (ih (fun t ht => regular t (List.mem_cons_of_mem x ht)))

theorem numerator_eval (xs : List (K × K[X])) (α γ : K)
    (regular : ∀ t ∈ xs, eval α t.2 + γ ≠ 0) :
    eval α (eval (C γ) (numerator xs)) =
      (xs.map fun t => t.1 / (eval α t.2 + γ)).sum * eval α (eval (C γ) (denominator xs)) := by
  induction xs with
  | nil => simp [numerator]
  | cons x xs ih =>
    have nz := regular x List.mem_cons_self
    simp only [numerator, denominator, eval_add, eval_mul, eval_C, eval_X, List.map_cons,
      List.sum_cons, ih (fun t ht => regular t (List.mem_cons_of_mem x ht))]
    rw [add_mul, mul_left_comm (x.1 / _), div_mul_cancel₀ _ nz, mul_assoc]

theorem numerator_zero_iff (xs : List (K × K[X])) (α γ : K)
    (regular : ∀ t ∈ xs, eval α t.2 + γ ≠ 0) :
    eval α (eval (C γ) (numerator xs)) = 0 ↔
      (xs.map fun t => t.1 / (eval α t.2 + γ)).sum = 0 := by
  rw [numerator_eval xs α γ regular, mul_eq_zero, or_iff_left (denominator_ne xs α γ regular)]

/-- One regular point witnessing a mismatch suffices for formal nonvanishing. -/
theorem numerator_ne (xs : List (K × K[X])) (α γ : K)
    (regular : ∀ t ∈ xs, eval α t.2 + γ ≠ 0)
    (different : (xs.map fun t => t.1 / (eval α t.2 + γ)).sum ≠ 0) :
    numerator xs ≠ 0 := by
  intro eq
  apply different
  exact (numerator_zero_iff xs α γ regular).mp (by rw [eq, eval_zero, eval_zero])

#print axioms numerator_degree_le
#print axioms numerator_degree
#print axioms denominator_degree
#print axioms denominator_eval
#print axioms denominator_ne
#print axioms numerator_eval
#print axioms numerator_zero_iff
#print axioms numerator_ne
end NativeSampler.LookupClearing
end
