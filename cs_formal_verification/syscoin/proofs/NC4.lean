import Init

/-!
NC4 round arithmetic. Airbender e39610a689442d72f86576f8684bf3753fe11019.
The source hook in full_statement_verifier/src/native_sidecar/mod.rs:103–129
pairs with verifier/src/generated/common_native140/mod.rs:227–256,580–606.

Assume the same claim and prefactor at both ends, lawful field operations,
exact equality tests and a faithful canonical six-word encoding per Ext6 value.
Assume an inverse is returned whenever requested for a nonzero weight.
One list entry is one whole extension coefficient. The prefix is the projection
of a complete original block before sparse coding. We prove equality of the
coefficient tuples presented for commitment on rounds satisfying the equation.
The suffix is arbitrary. Exporter byte comparisons, field implementation,
sparse coding, transcript derivation, commitments and soundness are out of scope.
-/

set_option autoImplicit false
namespace NC4
open Lean.Grind
variable {K : Type} [Field K]

-- The first coefficient is subtracted twice since it contributes at both endpoints.
def tail₂ (q a b : K) := q - a - a - b

theorem quadratic (q a b c : K) :
    tail₂ q a b = c ↔ a + (a + b + c) = q := by
  rw [tail₂, AddCommGroup.sub_eq_iff, AddCommGroup.sub_eq_iff, AddCommGroup.sub_eq_iff]
  rw [AddCommMonoid.add_comm (c + b + a) a, AddCommMonoid.add_comm (c + b) a,
      AddCommMonoid.add_comm c b, ← AddCommMonoid.add_assoc a b c, eq_comm]

theorem zero_weight (q a b c d : K) :
    (a + (a + b + c + d)) * (0 : K) = q ↔ q = 0 := by
  rw [Semiring.mul_zero, eq_comm]

variable [DecidableEq K]

-- GKR at weight one still takes the cubic path. It skips only the inversion.
def tail₃ (q w a b c : K) :=
  tail₂ (if w = 1 then q else q * w⁻¹) a b - c

theorem normalize (q w x : K) (hw : w ≠ 0) :
    (if w = 1 then q else q * w⁻¹) = x ↔ x * w = q := by
  split
  · next h => rw [h, Semiring.mul_one, eq_comm]
  · constructor
    · rintro rfl
      rw [Semiring.mul_assoc, Field.inv_mul_cancel hw, Semiring.mul_one]
    · rintro h
      rw [← h, Semiring.mul_assoc, Field.mul_inv_cancel hw, Semiring.mul_one]

theorem cubic (q w a b c d : K) (hw : w ≠ 0) :
    tail₃ q w a b c = d ↔ (a + (a + b + c + d)) * w = q := by
  rw [tail₃, AddCommGroup.sub_eq_iff, quadratic, ← normalize q w _ hw]
  rw [AddCommMonoid.add_comm d c, ← AddCommMonoid.add_assoc (a + b) c d, eq_comm]

-- WHIR passes None and retains 12 of the 18 words used for the round check.
def readWhir (q : K) : List K → Option ((K × K × K) × List K)
  | a :: b :: rest => some ((a, b, tail₂ q a b), rest)
  | _ => none

omit [DecidableEq K] in
theorem whir_exact (q a b c : K) (rest : List K) :
    readWhir q (a :: b :: rest) = some ((a, b, c), rest) ↔ a + (a + b + c) = q := by
  simp [readWhir, quadratic]

-- GKR passes Some w and retains 18 of 24 words, or all 24 at zero weight.
def retained (w a b c d : K) (rest : List K) :=
  if w = 0 then a :: b :: c :: d :: rest else a :: b :: c :: rest

-- The hook returns None before consuming any input at weight zero.
-- The ordinary reader therefore starts at the same position in the stream.
def readGkr (q w : K) (input : List K) : Option ((K × K × K × K) × List K) :=
  if w = 0 then
    match input with
    | a :: b :: c :: d :: rest => some ((a, b, c, d), rest)
    | _ => none
  else
    match input with
    | a :: b :: c :: rest => some ((a, b, c, tail₃ q w a b c), rest)
    | _ => none

theorem fallback (q a b c d : K) (rest : List K) :
    readGkr q 0 (retained 0 a b c d rest) = some ((a, b, c, d), rest) := by
  simp [readGkr, retained]

-- The ordinary equality test runs after either branch and before commitment.
def checkedGkr (q w : K) (input : List K) : Option ((K × K × K × K) × List K) := do
  let ((a, b, c, d), rest) ← readGkr q w input
  if (a + (a + b + c + d)) * w = q then some ((a, b, c, d), rest) else none

theorem gkr_exact (q w a b c d : K) (rest : List K) :
    checkedGkr q w (retained w a b c d rest) = some ((a, b, c, d), rest) ↔
    (a + (a + b + c + d)) * w = q := by
  by_cases h : w = 0
  · subst w
    simp [checkedGkr, fallback, zero_weight]
  · have actual := (cubic q w a b c (tail₃ q w a b c) h).mp rfl
    simp [checkedGkr, retained, readGkr, h, actual, cubic q w a b c d h]

theorem gkr_zero_exact (q a b c d : K) (rest : List K) :
    checkedGkr q 0 (retained 0 a b c d rest) = some ((a, b, c, d), rest) ↔ q = 0 := by
  rw [gkr_exact, zero_weight]

#print axioms quadratic
#print axioms normalize
#print axioms cubic
#print axioms zero_weight
#print axioms whir_exact
#print axioms fallback
#print axioms gkr_exact
#print axioms gkr_zero_exact
end NC4
