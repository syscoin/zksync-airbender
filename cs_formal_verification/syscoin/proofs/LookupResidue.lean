import LookupClearing
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring

/-!
SYSCOIN. Collect weights by formal RLC polynomial before testing whether
the cleared numerator vanishes. The sum is in K. Different integer
multiplicities can agree in positive characteristic. Distinct tuples
need a separate argument that their formal encodings differ.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.LookupClearing
open Polynomial
open scoped Classical

variable {K : Type} [Field K]

def signedWeight (xs : List (K × K[X])) (f : K[X]) : K :=
  ((xs.filter fun x => decide (x.2 = f)).map Prod.fst).sum

private def others (xs : List (K × K[X])) (f : K[X]) : List (K × K[X]) :=
  xs.filter fun x => decide (x.2 ≠ f)

private theorem factor_ne (f : K[X]) : (C f + X : K[X][X]) ≠ 0 := by
  intro h
  have hh := congrArg (fun p : K[X][X] => p.coeff 1) h
  simp at hh

theorem denominator_formal_ne (xs : List (K × K[X])) : denominator xs ≠ 0 := by
  induction xs with
  | nil => simp [denominator]
  | cons x xs ih =>
    rw [denominator]
    exact mul_ne_zero ih (factor_ne _)

private theorem others_ne (xs : List (K × K[X])) (f : K[X]) :
    eval (-f) (denominator (others xs f)) ≠ 0 := by
  induction xs with
  | nil => simp [others, denominator]
  | cons x xs ih =>
    by_cases h : x.2 = f
    · simpa [others, h] using ih
    have rest : others (x :: xs) f = x :: others xs f := by simp [others, h]
    rw [rest, denominator, eval_mul, eval_add, eval_C, eval_X]
    exact mul_ne_zero ih (mt add_neg_eq_zero.mp h)

/-- Cross multiply before specializing γ. This isolates the entire group
even when substitution in the original numerator would give zero just
because the same linear factor occurs twice. -/
private theorem isolate (xs : List (K × K[X])) (f : K[X]) :
    numerator xs * (C f + X) * denominator (others xs f) =
    denominator xs * (C (C (signedWeight xs f)) * denominator (others xs f) +
      (C f + X) * numerator (others xs f)) := by
  induction xs with
  | nil => simp [numerator, others, signedWeight]
  | cons x xs ih =>
    by_cases h : x.2 = f
    · have rest : others (x :: xs) f = others xs f := by simp [others, h]
      have add : signedWeight (x :: xs) f = x.1 + signedWeight xs f := by
        simp [signedWeight, h]
      rw [numerator, denominator, rest, add, map_add, map_add, h]
      calc
        _ = denominator xs * C (C x.1) * (C f + X) * denominator (others xs f) +
            (C f + X) * (numerator xs * (C f + X) * denominator (others xs f)) := by ring
        _ = _ := by rw [ih]; ring
    · have rest : others (x :: xs) f = x :: others xs f := by simp [others, h]
      have skip : signedWeight (x :: xs) f = signedWeight xs f := by
        simp [signedWeight, h]
      rw [numerator, denominator, rest, skip, denominator, numerator]
      calc
        _ = denominator xs * C (C x.1) * (C f + X) * denominator (others xs f) * (C x.2 + X) +
            (C x.2 + X)^2 * (numerator xs * (C f + X) * denominator (others xs f)) := by ring
        _ = _ := by rw [ih]; ring

theorem numerator_ne_of_signedWeight (xs : List (K × K[X])) (f : K[X])
    (nz : signedWeight xs f ≠ 0) : numerator xs ≠ 0 := by
  intro h
  have e := isolate xs f
  rw [h, zero_mul, zero_mul] at e
  have z := eq_zero_of_ne_zero_of_mul_left_eq_zero (denominator_formal_ne xs) e.symm
  have ev := congrArg (eval (-f)) z
  rw [eval_add, eval_mul, eval_C, eval_mul, eval_add, eval_C, eval_X,
    add_neg_cancel, zero_mul, add_zero, eval_zero] at ev
  exact mul_ne_zero (C_ne_zero.mpr nz) (others_ne xs f) ev

theorem signedWeight_distinct (xs : List (K × K[X])) (distinct : (xs.map Prod.snd).Nodup)
    (x : K × K[X]) (hx : x ∈ xs) : signedWeight xs x.2 = x.1 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp hx with e | m
    · subst y
      have nil : (ys.filter fun t => decide (t.2 = x.2)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz e
        exact distinct.1 (List.mem_map.mpr ⟨z, hz, of_decide_eq_true e⟩)
      simp [signedWeight, nil]
    · have e : y.2 ≠ x.2 := fun eq =>
        distinct.1 (List.mem_map.mpr ⟨x, m, eq.symm⟩)
      simpa [signedWeight, e] using ih distinct.2 m

theorem numerator_ne_of_distinct (xs : List (K × K[X])) (distinct : (xs.map Prod.snd).Nodup)
    (x : K × K[X]) (hx : x ∈ xs) (nz : x.1 ≠ 0) : numerator xs ≠ 0 :=
  numerator_ne_of_signedWeight xs x.2 (by rw [signedWeight_distinct xs distinct x hx]; exact nz)

private theorem signedWeight_others (xs : List (K × K[X])) (f g : K[X]) :
    signedWeight (others xs f) g = if g = f then 0 else signedWeight xs g := by
  unfold signedWeight others
  rw [List.filter_filter]
  by_cases h : g = f
  · subst g
    simp
  · rw [ite_eq_right h]
    have eq : xs.filter (fun x => decide (x.2 = g) && decide (x.2 ≠ f)) =
        xs.filter (fun x => decide (x.2 = g)) := by
      apply List.filter_congr
      intro x _
      by_cases e : x.2 = g <;> simp [e, h]
    rw [eq]

private theorem all_cancel (xs : List (K × K[X])) (zero : ∀ f, signedWeight xs f = 0) :
    numerator xs = 0 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have lt : (others (x :: xs) x.2).length < n := by
        have rest : others (x :: xs) x.2 = others xs x.2 := by simp [others]
        rw [rest]
        have := List.length_filter_le (fun t : K × K[X] => decide (t.2 ≠ x.2)) xs
        unfold others
        simp at hn
        omega
      have cancel : numerator (others (x :: xs) x.2) = 0 := by
        apply ih _ lt _ _ rfl
        intro g
        rw [signedWeight_others, zero]
        simp
      have e := isolate (x :: xs) x.2
      rw [zero, cancel, map_zero, map_zero, zero_mul, mul_zero, add_zero, mul_zero] at e
      exact eq_zero_of_ne_zero_of_mul_right_eq_zero (factor_ne _)
        (eq_zero_of_ne_zero_of_mul_right_eq_zero (denominator_formal_ne _) e)

theorem numerator_ne_iff (xs : List (K × K[X])) :
    numerator xs ≠ 0 ↔ ∃ f, signedWeight xs f ≠ 0 := by
  constructor
  · intro nz
    by_contra! failure
    exact nz (all_cancel xs failure)
  · rintro ⟨f, h⟩
    exact numerator_ne_of_signedWeight xs f h

#print axioms denominator_formal_ne
#print axioms numerator_ne_of_signedWeight
#print axioms signedWeight_distinct
#print axioms numerator_ne_of_distinct
#print axioms numerator_ne_iff
end NativeSampler.LookupClearing
end
