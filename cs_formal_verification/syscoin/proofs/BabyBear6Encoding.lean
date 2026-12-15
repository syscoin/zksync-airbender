import BabyBear6
import Round

/-!
Airbender e39610a689442d72f86576f8684bf3753fe11019.
Uses the abstract tower proved in BabyBear6.lean and the six-word contract
in Round.lean. Only the word-to-field and inverse maps are modeled here.
-/

set_option autoImplicit false

namespace Syscoin.BabyBear6.E39610A6.Native
noncomputable section

attribute [local instance] pPrime quadFact cubicFact
open Polynomial

/-- R = 2^32 mod p, the factor multiplying an ordinary field value in storage. -/
def R : F := (NativeSampler.limit : F)

theorem radix : R = 268435454 := by decide
theorem radix_ne_zero : R ≠ 0 := by decide

theorem radix_inverse : R⁻¹ = 943718400 := by
  exact inv_eq_of_mul_eq_one_right (by decide : R * (943718400 : F) = 1)

/-- Raw storage is a canonical Montgomery residue. The input of fromRaw is a
transcript word. Casting into F reduces it modulo p before decoding. -/
def raw (a : F) : ℕ := (a * R).val
def fromRaw (x : ℕ) : F := (x : F) * R⁻¹

theorem raw_fromRaw (x : ℕ) (hx : x < NativeSampler.limit) :
    raw (fromRaw x) = NativeSampler.reduce x := by
  unfold raw fromRaw
  rw [inv_mul_cancel_right₀ radix_ne_zero, ZMod.val_natCast]
  exact (NativeSampler.reduction x hx).1.symm

theorem fromRaw_raw (a : F) : fromRaw (raw a) = a := by
  unfold fromRaw raw
  rw [ZMod.natCast_zmod_val, mul_inv_cancel_right₀ radix_ne_zero]

theorem raw_bound (a : F) : raw a < NativeSampler.p := (a * R).val_lt

/-- Constructing a field element from a standard natural first multiplies
by R in storage. This differs from reading that same integer as a raw word. -/
theorem raw_standard (n : ℕ) :
    raw (n : F) = n * NativeSampler.limit % NativeSampler.p := by
  unfold raw R
  rw [← Nat.cast_mul, ZMod.val_natCast]
  rfl

/-- Use AdjoinRoot's power basis reindexed by the proved degree, in increasing order. -/
def powers {k : Type} [Field k] {f : k[X]} (h : f ≠ 0) {d : ℕ} (hd : f.natDegree = d) :
    Module.Basis (Fin d) k (AdjoinRoot f) :=
  (AdjoinRoot.powerBasis h).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim h).trans hd))

theorem powers_apply {k : Type} [Field k] {f : k[X]} (h : f ≠ 0) {d : ℕ}
    (hd : f.natDegree = d) (i : Fin d) :
    powers h hd i = AdjoinRoot.root f ^ i.val := by
  rw [powers, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis_gen]
  rfl

def b2 : Module.Basis (Fin 2) F K :=
  powers quad_irreducible.ne_zero (show quad.natDegree = 2 from natDegree_X_pow_sub_C)
def b3 : Module.Basis (Fin 3) K L :=
  powers cubic_irreducible.ne_zero (show cubic.natDegree = 3 from natDegree_X_pow_sub_C)

theorem b2_apply (i : Fin 2) : b2 i = u ^ i.val := powers_apply _ _ i
theorem b3_apply (i : Fin 3) : b3 i = v ^ i.val := powers_apply _ _ i

def pair (a b : F) : K := b2.equivFun.symm ![a,b]
def triple (a b c : K) : L := b3.equivFun.symm ![a,b,c]

theorem pair_eq (a b : F) :
    pair a b = algebraMap F K a + algebraMap F K b * u := by
  rw [pair, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
  simp only [b2_apply, Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]

theorem triple_eq (a b c : K) :
    triple a b c = algebraMap K L a + algebraMap K L b * v + algebraMap K L c * v ^ 2 := by
  rw [triple, Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
  simp only [b3_apply, Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  rfl

/-- Nested triples of pairs give the order 1, u, v, uv, v², uv².
The zero default has no role under NativeSampler.Encoding's width premise. -/
def point : List ℕ → L
  | [a,b,c,d,e,f] => triple (pair (fromRaw a) (fromRaw b))
      (pair (fromRaw c) (fromRaw d)) (pair (fromRaw e) (fromRaw f))
  | _ => 0

def liftWord (x : ℕ) : L := algebraMap K L (algebraMap F K (fromRaw x))

/-- The Rust ordering, with the abstract Montgomery decoder applied to each input. -/
theorem point_formula (a b c d e f : ℕ) :
    point [a,b,c,d,e,f] =
      (liftWord a + liftWord b * algebraMap K L u) +
      (liftWord c + liftWord d * algebraMap K L u) * v +
      (liftWord e + liftWord f * algebraMap K L u) * v ^ 2 := by
  simp only [point, triple_eq, pair_eq, map_add, map_mul, liftWord]

def coeff (x : L) (j : Fin 3) (i : Fin 2) : F :=
  b2.equivFun (b3.equivFun x j) i

def coeffs (x : L) : List ℕ :=
  [raw (coeff x 0 0), raw (coeff x 0 1), raw (coeff x 1 0),
    raw (coeff x 1 1), raw (coeff x 2 0), raw (coeff x 2 1)]

theorem six_coeffs (a b c d e f : F) :
    coeffs (triple (pair a b) (pair c d) (pair e f)) =
    [raw a, raw b, raw c, raw d, raw e, raw f] := by
  have last : ∀ a b c : K, ![a,b,c] 2 = c := fun _ _ _ => rfl
  simp only [coeffs, coeff, triple, pair, LinearEquiv.apply_symm_apply, last,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem six_inputs (xs : List ℕ) (hw : xs.length = 6) :
    ∃ a b c d e f, xs = [a,b,c,d,e,f] := by
  obtain ⟨a, t1, rfl, h1⟩ := List.length_eq_succ_iff.mp hw
  obtain ⟨b, t2, rfl, h2⟩ := List.length_eq_succ_iff.mp h1
  obtain ⟨c, t3, rfl, h3⟩ := List.length_eq_succ_iff.mp h2
  obtain ⟨d, t4, rfl, h4⟩ := List.length_eq_succ_iff.mp h3
  obtain ⟨e, t5, rfl, h5⟩ := List.length_eq_succ_iff.mp h4
  obtain ⟨f, t6, rfl, h6⟩ := List.length_eq_succ_iff.mp h5
  exact ⟨a,b,c,d,e,f, by rw [List.eq_nil_of_length_eq_zero h6]⟩

theorem exactPoint (xs : List ℕ) (hw : xs.length = 6)
    (dom : ∀ x ∈ xs, x < NativeSampler.limit) :
    coeffs (point xs) = xs.map NativeSampler.reduce := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := six_inputs xs hw
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true] at dom
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := dom
  rw [point, six_coeffs, raw_fromRaw a ha, raw_fromRaw b hb, raw_fromRaw c hc,
    raw_fromRaw d hd, raw_fromRaw e he, raw_fromRaw f hf]
  rfl

def encoding : NativeSampler.Encoding L where
  coeffs := coeffs
  point := point
  width := fun _ => rfl
  exactPoint := exactPoint

theorem pair_left (a : K) :
    pair (b2.equivFun a 0) (b2.equivFun a 1) = a := by
  apply b2.equivFun.injective
  rw [pair, LinearEquiv.apply_symm_apply]
  funext i
  revert i
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
  exact ⟨rfl, rfl, fun i => Fin.elim0 i⟩

theorem triple_left (x : L) :
    triple (b3.equivFun x 0) (b3.equivFun x 1) (b3.equivFun x 2) = x := by
  apply b3.equivFun.injective
  rw [triple, LinearEquiv.apply_symm_apply]
  funext i
  revert i
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  exact ⟨rfl, rfl, rfl, fun i => Fin.elim0 i⟩

theorem point_coeffs (x : L) : point (coeffs x) = x := by
  simp only [coeffs, point, fromRaw_raw, coeff, pair_left, triple_left]

theorem encoding_left_inverse : Function.LeftInverse encoding.point encoding.coeffs :=
  point_coeffs

theorem coeffs_range (x : L) : ∀ w ∈ coeffs x, w < NativeSampler.p := by
  simp only [coeffs, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true]
  exact ⟨raw_bound _, raw_bound _, raw_bound _, raw_bound _, raw_bound _, raw_bound _⟩

/-- For an already reduced raw tuple the other composition is literally the identity. -/
theorem normalized_left (xs : List ℕ) (hw : xs.length = 6)
    (dom : ∀ w ∈ xs, w < NativeSampler.p) :
    encoding.coeffs (encoding.point xs) = xs := by
  have hr : ∀ w ∈ xs, w < NativeSampler.limit :=
    fun w hw' => Nat.lt_trans (dom w hw') (by decide : NativeSampler.p < NativeSampler.limit)
  rw [encoding.exactPoint xs hw hr]
  exact (List.map_congr_left (g := id) (fun w hw' =>
    (NativeSampler.reduction w (hr w hw')).1.trans
      (Nat.mod_eq_of_lt (dom w hw')))).trans (List.map_id xs)

/-- Concrete instantiation of the fixed nonzero polynomial count from Round.lean. -/
theorem fixedPolynomial (f : L[X]) (nonzero : f ≠ 0)
    (inputs : List (List Nat)) (unique : inputs.Nodup)
    (width : ∀ xs ∈ inputs, xs.length = 6)
    (domain : ∀ xs ∈ inputs, ∀ x ∈ xs, x < NativeSampler.limit)
    (hit : ∀ xs ∈ inputs, f.eval (point xs) = 0) :
    inputs.length ≤ 729 * f.natDegree :=
  NativeSampler.one_polynomial encoding f nonzero inputs unique width domain hit

/-- Inputs count distinct six-word strings. No distribution assumption is discharged here. -/
theorem fixedRound (f g : L[X]) (d : Nat)
    (df : f.natDegree ≤ d) (dg : g.natDegree ≤ d)
    (different : f.eval 0 + f.eval 1 ≠ g.eval 0 + g.eval 1)
    (inputs : List (List Nat)) (unique : inputs.Nodup)
    (width : ∀ xs ∈ inputs, xs.length = 6)
    (domain : ∀ xs ∈ inputs, ∀ x ∈ xs, x < NativeSampler.limit)
    (hit : ∀ xs ∈ inputs, f.eval (point xs) = g.eval (point xs)) :
    inputs.length ≤ 729 * d :=
  NativeSampler.one_round encoding f g d df dg different inputs unique width domain hit

#print axioms radix_inverse
#print axioms raw_standard
#print axioms raw_fromRaw
#print axioms pair_eq
#print axioms triple_eq
#print axioms point_formula
#print axioms encoding
#print axioms exactPoint
#print axioms encoding_left_inverse
#print axioms normalized_left
#print axioms fixedPolynomial
#print axioms fixedRound

end
end Syscoin.BabyBear6.E39610A6.Native
