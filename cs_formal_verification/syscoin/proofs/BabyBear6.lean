import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
Airbender e39610a689442d72f86576f8684bf3753fe11019, field/src/baby_bear.
The declared tower has u² = 11 and v³ = 1 + u. This file checks the abstract
fields and their orders independently of their machine representation.
-/

open Polynomial

namespace Syscoin.BabyBear6.E39610A6
noncomputable section

def p : ℕ := 2013265921

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem prime_p : p.Prime := by
  unfold p
  norm_num

local instance pPrime : Fact p.Prime := ⟨prime_p⟩
abbrev F := ZMod p

/-- The fuel bounds the number of consumed exponent bits. -/
def binaryPow (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k =>
    let x := binaryPow a n (k / 2)
    (x * x * a ^ (k % 2)) % p

theorem binaryPow_correct (a n k : ℕ) (hk : k < 2 ^ n) :
    (binaryPow a n k : F) = (a : F) ^ k := by
  induction n generalizing k with
  | zero =>
    have hz : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    rw [hz, binaryPow, pow_zero, Nat.cast_one]
  | succ n ih =>
    rw [pow_succ, Nat.mul_comm] at hk
    have hlt : k / 2 < 2 ^ n := Nat.div_lt_of_lt_mul hk
    rw [binaryPow]
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, ih _ hlt,
      ← pow_add, ← pow_add, show k / 2 + k / 2 + k % 2 = k by omega]

/-- Euler exponent for the quadratic step. -/
theorem pow11 : (11 : F) ^ 1006632960 = -1 := by
  have h := binaryPow_correct 11 30 1006632960 (by decide)
  have hv : binaryPow 11 30 1006632960 = 2013265920 := by decide
  rw [hv] at h
  norm_num at h
  rw [← h]
  apply eq_neg_iff_add_eq_zero.mpr
  have hn := ZMod.natCast_self p
  unfold p at hn
  norm_num at hn ⊢
  exact hn

/-- The norm of the cubic parameter is −10. Its cubic character is nontrivial. -/
theorem powMinusTen : (-10 : F) ^ 671088640 = 698542797 := by
  have h := binaryPow_correct 10 30 671088640 (by decide)
  have hv : binaryPow 10 30 671088640 = 698542797 := by decide
  rw [hv] at h
  norm_num at h
  rw [Even.neg_pow (by decide : Even 671088640)]
  exact h.symm

theorem noSquare (a : F) : a ^ 2 ≠ 11 := by
  intro ha
  have h0 : a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at ha
    exact (by decide : (0 : F) ≠ 11) ha
  have h := ZMod.pow_card_sub_one_eq_one h0
  rw [show p - 1 = 2 * 1006632960 by decide, pow_mul, ha, pow11] at h
  exact (by decide : (-1 : F) ≠ 1) h

def quad : F[X] := X ^ 2 - C (11 : F)
theorem quad_irreducible : Irreducible quad :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two noSquare

local instance quadFact : Fact (Irreducible quad) := ⟨quad_irreducible⟩
abbrev K := AdjoinRoot quad
def u : K := AdjoinRoot.root quad

theorem u_sq : u ^ 2 = 11 := by
  have h := AdjoinRoot.mk_self (f := quad)
  change AdjoinRoot.mk quad (X ^ 2 - C (11 : F)) = 0 at h
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_ofNat] at h
  exact sub_eq_zero.mp h

theorem rank_two : Module.finrank F K = 2 := by
  rw [(AdjoinRoot.powerBasis quad_irreducible.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  exact natDegree_X_pow_sub_C

local instance finiteK : Module.Finite F K := (AdjoinRoot.powerBasis quad_irreducible.ne_zero).finite

private theorem baseCard (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem card_two : Nat.card K = p ^ 2 := by
  exact (Module.natCard_eq_pow_finrank (K := F) (V := K)).trans
    (congrArg₂ Nat.pow (baseCard p) rank_two)

theorem u_frobenius : u ^ p = -u := by
  have h := congrArg (algebraMap F K) pow11
  rw [map_pow, map_neg, map_one, map_ofNat] at h
  change u ^ (2 * 1006632960 + 1) = -u
  rw [pow_succ, pow_mul, u_sq, h, neg_one_mul]

theorem norm_one_add_u : (1 + u) ^ (p+1) = -10 := by
  have : CharP K p := charP_of_injective_ringHom (algebraMap F K).injective p
  rw [pow_succ, add_pow_char, one_pow, u_frobenius]
  calc
    (1 + -u) * (1 + u) = 1 - u^2 := by ring
    _ = -10 := by rw [u_sq]; ring

/-- A cube root would have (p²−1)st power equal to the nontrivial character above. -/
theorem noCube (a : K) : a ^ 3 ≠ 1 + u := by
  intro ha
  have he := norm_one_add_u
  rw [← ha] at he
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 3 ≠ 0), zero_pow (Nat.succ_ne_zero _)] at he
    apply (by decide : (0 : F) ≠ -10)
    apply (algebraMap F K).injective
    rw [map_zero, map_neg, map_ofNat]
    exact he
  have : Finite K := Module.finite_of_finite F
  let : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ 2 := Nat.card_eq_fintype_card.symm.trans card_two
  have h := FiniteField.pow_card_sub_one_eq_one a ha0
  rw [hcard, show p ^ 2 - 1 = 3 * (p + 1) * 671088640 by decide,
    pow_mul, pow_mul, he] at h
  apply (by decide : (698542797 : F) ≠ 1)
  rw [← powMinusTen]
  apply (algebraMap F K).injective
  rw [map_pow, map_neg, map_ofNat, map_one]
  exact h

def cubic : K[X] := X ^ 3 - C (1 + u)
theorem cubic_irreducible : Irreducible cubic :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_three noCube

local instance cubicFact : Fact (Irreducible cubic) := ⟨cubic_irreducible⟩
abbrev L := AdjoinRoot cubic

theorem isFieldL : IsField L := Field.toIsField L

def v : L := AdjoinRoot.root cubic

theorem v_cube : v ^ 3 = 1 + algebraMap K L u := by
  have h := AdjoinRoot.mk_self (f := cubic)
  change AdjoinRoot.mk cubic (X ^ 3 - C (1 + u)) = 0 at h
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_add, map_one] at h
  exact sub_eq_zero.mp h

theorem v_relation : (v ^ 3 - 1) ^ 2 = 11 := by
  rw [v_cube, add_sub_cancel_left, ← map_pow, u_sq, map_ofNat]

theorem rank_three : Module.finrank K L = 3 := by
  rw [(AdjoinRoot.powerBasis cubic_irreducible.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  exact natDegree_X_pow_sub_C

theorem rank_six : Module.finrank F L = 6 := by
  rw [← Module.finrank_mul_finrank F K L, rank_two, rank_three]

theorem card_six : Nat.card L = p ^ 6 := by
  have : Module.Finite K L := (AdjoinRoot.powerBasis cubic_irreducible.ne_zero).finite
  rw [Module.natCard_eq_pow_finrank (K := K) (V := L), rank_three, card_two, ← pow_mul]

#print axioms prime_p
#print axioms quad_irreducible
#print axioms cubic_irreducible
#print axioms isFieldL
#print axioms v_relation
#print axioms rank_six
#print axioms card_six

end
end Syscoin.BabyBear6.E39610A6
