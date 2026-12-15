import Std

/-!
SHA-256 CSR 0x7d2, Airbender e39610a689442d72f86576f8684bf3753fe11019.
Source equations in cs/src/gkr_circuits/delegation/sha256_group4/mod.rs,
lines 196–224 and 294–306. Arithmetic is over canonical naturals modulo p.
The active row has two u16 group limbs and sixteen Boolean selector columns.
-/

namespace Syscoin.SHA256Group4.E39610A6

def p : Nat := 2013265921

/-- Each column contributes its coefficient times a Boolean. Only indices < n matter. -/
def weighted (s : Nat → Bool) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => weighted s f n + if s n then f n else 0

def ones (_ : Nat) : Nat := 1

private theorem countLE (s : Nat → Bool) (n : Nat) : weighted s ones n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [weighted]
    cases h : s n with
    | false => exact Nat.le_succ_of_le ih
    | true => exact Nat.succ_le_succ ih

private theorem zeroWeighted (s : Nat → Bool) (n : Nat)
    (h : weighted s ones n = 0) (f : Nat → Nat) : weighted s f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weighted] at h ⊢
    cases hbit : s n with
    | false =>
      rw [hbit] at h
      exact ih h
    | true =>
      rw [hbit] at h
      exact False.elim (Nat.succ_ne_zero _ h)

private theorem oneWeighted (s : Nat → Bool) (n : Nat)
    (h : weighted s ones n = 1) :
    ∃ g, g < n ∧ ∀ f, weighted s f n = f g := by
  induction n with
  | zero => exact False.elim (Nat.zero_ne_one h)
  | succ n ih =>
    rw [weighted] at h
    cases hb : s n with
    | false =>
      rw [hb] at h
      obtain ⟨g, hg, hw⟩ := ih h
      refine ⟨g, Nat.lt_succ_of_lt hg, ?_⟩
      intro f
      rw [weighted, hb, hw]
      rfl
    | true =>
      rw [hb] at h
      have h0 : weighted s ones n = 0 := Nat.succ.inj h
      refine ⟨n, Nat.lt_succ_self _, ?_⟩
      intro f
      rw [weighted, hb, zeroWeighted s n h0 f, Nat.zero_add]
      rfl

/-- The two selector equations and limb constraints, without the witness generator.
Including index zero in the second sum contributes zero. -/
structure Row (s : Nat → Bool) (lo hi : Nat) : Prop where
  lowRange : lo < 65536
  highRange : hi < 65536
  highZero : hi % p = 0
  count : weighted s ones 16 % p = 1
  index : weighted s id 16 % p = lo % p

theorem selectedGroup {s : Nat → Bool} {lo hi : Nat} (h : Row s lo hi) :
    hi = 0 ∧ lo < 16 ∧ ∀ f, weighted s f 16 = f lo := by
  have hp : 65536 < p := by decide
  have h0 := h.highZero
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h.highRange hp)] at h0
  have hc := h.count
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (countLE s 16) (by decide : 16 < p))] at hc
  obtain ⟨g, hg, hw⟩ := oneWeighted s 16 hc
  have hx := h.index
  rw [hw id, Nat.mod_eq_of_lt (Nat.lt_trans h.lowRange hp)] at hx
  change g % p = lo at hx
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hg (by decide : 16 < p))] at hx
  subst lo
  exact ⟨h0, hg, hw⟩

/-- The masks assigned by the witness generator exist for every legal x12. -/
def canonical (g : Fin 16) (i : Nat) : Bool := decide (g.val = i)

theorem attainable (g : Fin 16) : Row (canonical g) g.val 0 := by
  have witnesses : ∀ k : Fin 16,
      weighted (canonical k) ones 16 % p = 1 ∧
      weighted (canonical k) id 16 % p = k.val % p := by decide
  exact ⟨Nat.lt_trans g.isLt (by decide : 16 < 65536), by decide, rfl,
    (witnesses g).1, (witnesses g).2⟩

/-- Literal table transcribed from common_constants/src/delegation_types/sha256_group4.rs.
SHA-256 of that source is 47f9ffc58df6ef0e72a9567f944eb5acbc85f244e1279c80b2553457e487d18a. -/
def roundK : List Nat :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- Supplied FIPS 180-4 §4.2.2 prime list. Primality and enumeration are external. -/
def primeTable : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]

def word (g j : Nat) : Nat := roundK[g * 4 + j]?.getD 0

/-- Integer certificate. If a³ ≤ n < (a+1)³ and q = a*2³²+k, the second
pair bounds q by the exact floor of 2³² times the cube root of n. -/
abbrev cubeSpec (n k : Nat) : Prop :=
  let a := if n < 8 then 1 else if n < 27 then 2 else if n < 64 then 3
    else if n < 125 then 4 else if n < 216 then 5 else 6
  let q := a * 4294967296 + k
  0 < n ∧ a^3 ≤ n ∧ n < (a+1)^3 ∧ k < 4294967296 ∧
    q^3 ≤ n * 2^96 ∧ n * 2^96 < (q+1)^3

def limb (g j b : Nat) : Nat := (word g j >>> (16 * b)) &&& 0xffff

/-- In the Rust expression the field sum runs over all sixteen possible groups. -/
def rowLimb (s : Nat → Bool) (j b : Nat) : Nat :=
  weighted s (fun g => limb g j b) 16 % p

set_option maxHeartbeats 1500000 in
theorem table :
    ∀ g : Fin 16, ∀ j : Fin 4,
      limb g.val j.val 0 < 65536 ∧ limb g.val j.val 1 < 65536 ∧
      limb g.val j.val 0 + 65536 * limb g.val j.val 1 = word g.val j.val ∧
      cubeSpec (primeTable[g.val * 4 + j.val]?.getD 0) (word g.val j.val) := by
  decide

theorem indexedConstant {s : Nat → Bool} {lo hi : Nat} (h : Row s lo hi) :
    hi = 0 ∧ lo < 16 ∧ ∀ j : Fin 4,
      rowLimb s j.val 0 = limb lo j.val 0 ∧
      rowLimb s j.val 1 = limb lo j.val 1 ∧
      rowLimb s j.val 0 + 65536 * rowLimb s j.val 1 = word lo j.val ∧
      cubeSpec (primeTable[lo * 4 + j.val]?.getD 0)
        (rowLimb s j.val 0 + 65536 * rowLimb s j.val 1) := by
  obtain ⟨hz, hg, hw⟩ := selectedGroup h
  refine ⟨hz, hg, ?_⟩
  intro j
  obtain ⟨hl, hh, hpack, hcube⟩ := table ⟨lo, hg⟩ j
  have hp : 65536 < p := by decide
  have low : rowLimb s j.val 0 = limb lo j.val 0 := by
    unfold rowLimb
    rw [hw]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hl hp)
  have high : rowLimb s j.val 1 = limb lo j.val 1 := by
    unfold rowLimb
    rw [hw]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hh hp)
  refine ⟨low, high, ?_, ?_⟩
  · rw [low, high]
    exact hpack
  · rw [low, high]
    change limb lo j.val 0 + 65536 * limb lo j.val 1 = word lo j.val at hpack
    rw [hpack]
    exact hcube

#print axioms selectedGroup
#print axioms attainable
#print axioms table
#print axioms indexedConstant

end Syscoin.SHA256Group4.E39610A6
