import LookupTuple
import Mathlib.Algebra.BigOperators.Fin

/-!
SYSCOIN. Field model of vector_lookup_as_flattened_relation at a4110837.
A finite address universe contains the referenced cells. Coefficients
and constants have already been embedded into the challenge field.
The map is represented by its values with missing entries read as zero.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.LookupWork.Flatten
open Polynomial

variable {A K : Type} [DecidableEq A] [Field K]

structure Column (A K : Type) where
  terms : List (K × A)
  constant : K

def step (power : K) (m : A → K) (term : K × A) : A → K :=
  fun a => m a + if term.2 = a then power * term.1 else 0

def terms (v : A → K) : List (K × A) → K
  | [] => 0
  | (weight,a) :: tail => weight * v a + terms v tail

def value (v : A → K) (col : Column A K) : K := terms v col.terms + col.constant

def build (α : K) : List (Column A K) → K → (A → K) → K → (A → K) × K
  | [], _, m, c => (m,c)
  | col :: tail, power, m, c =>
    build α tail (power * α) (col.terms.foldl (step power) m) (c + power * col.constant)

variable [Fintype A]

def dot (v m : A → K) : K := ∑ a, m a * v a

theorem add_term (v m : A → K) (power weight : K) (a : A) :
    dot v (step power m (weight,a)) = dot v m + power * (weight * v a) := by
  simp only [dot, step, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  simp [mul_assoc]

theorem collect_terms (v : A → K) (power : K) (xs : List (K × A)) (m : A → K) :
    dot v (xs.foldl (step power) m) = dot v m + power * terms v xs := by
  induction xs generalizing m with
  | nil => simp [terms]
  | cons head tail ih =>
    obtain ⟨w,a⟩ := head
    rw [List.foldl_cons, ih, add_term, terms]
    ring

def applyMap (v : A → K) (b : (A → K) × K) := dot v b.1 + b.2

/-- Every weighted occurrence contributes, including multiple appearances
of one address inside a column or across columns. -/
theorem collect (v : A → K) (α : K) {n : Nat} (cols : Fin n → Column A K)
    (power : K) (m : A → K) (c : K) :
    applyMap v (build α (List.ofFn cols) power m c) =
      dot v m + c + power * ∑ i : Fin n, value v (cols i) * α ^ i.val := by
  induction n generalizing power m c with
  | zero => simp [build, applyMap]
  | succ n ih =>
    rw [List.ofFn_succ, build, ih, collect_terms, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
      ← Finset.sum_mul]
    unfold value
    ring

/-- The Rust flag selects the additive challenge or zero for c. -/
theorem eval_rlc (v : A → K) (α c : K) {n : Nat} (cols : Fin n → Column A K) :
    applyMap v (build α (List.ofFn cols) 1 (fun _ => 0) c) =
      c + eval α (rlc (fun i => value v (cols i))) := by
  rw [collect, rlc_eval]
  simp [dot]

omit [Fintype A] in
theorem two_copies (a : A) (α : K) :
    step α (step 1 (fun _ => 0) (1,a)) (1,a) a = 1 + α := by
  simp [step]

#print axioms add_term
#print axioms collect_terms
#print axioms collect
#print axioms eval_rlc
#print axioms two_copies
end NativeSampler.LookupWork.Flatten
end
