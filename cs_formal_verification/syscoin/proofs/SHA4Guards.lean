import SHA4Execution

/-!
SYSCOIN. The active pointer equations in the SHA-256 group4 layout.
Decode the register words canonically before applying this module. The
fixed range tables are represented by membership, with the timestamp
table also checking shifted low limbs. The VM supplies the upper RAM bound.
-/
set_option autoImplicit false

namespace V33.Group4.Guards

open Syscoin.BabyBear6.E39610A6
open SHA4.Caller
local instance bbPrime : Fact p.Prime := ⟨prime_p⟩

def Range (n : Nat) (x : F) : Prop := ∃ k : Nat, k < 2^n ∧ x = (k : F)

def low (a : Nat) : F := ((a % 65536 : Nat) : F)
def high (a : Nat) : F := ((a / 65536 : Nat) : F)

/-- Little-endian sum of n columns starting at witness column j. -/
def pack (w : Nat → F) (j : Nat) : Nat → F
  | 0 => 0
  | n+1 => pack w j n + 2^n * w (j+n)

def Bits (w : Nat → F) (j n : Nat) : Prop :=
  ∀ i < n, w (j+i) * w (j+i) - w (j+i) = 0

def block (w : Nat → F) (j a : Nat) : F := 1024 * high a + pack w (j+6) 10

/-- Zero-based W offsets. The execution flag M156 has been set to one.
Only the subset needed for this implication is used. -/
structure Equations (l : Layout) (w : Nat → F) : Prop where
  diff10 : high l.x10 - 64 - w 16 = 0
  diff11 : high l.x11 - 64 - w 17 = 0
  range10 : Range 16 (w 16)
  range11 : Range 16 (w 17)
  shift10 : Range 19 ((32 : F)⁻¹ * low l.x10)
  shift11 : Range 19 ((64 : F)⁻¹ * low l.x11)
  bits10 : Bits w 18 16
  bits11 : Bits w 34 16
  word10 : pack w 18 16 - low l.x10 = 0
  word11 : pack w 34 16 - low l.x11 = 0
  delta : block w 34 l.x11 - block w 18 l.x10 - w 50 = 0
  inverse : w 50 * w 51 + w 52 - 1 = 0
  separate : w 52 = 0

private theorem cast_inj {a b : Nat} (ha : a < p) (hb : b < p) :
    (a : F) = (b : F) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem pack_split (w : Nat → F) (j m n : Nat) :
    pack w j (m+n) = pack w j m + 2^m * pack w (j+m) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [Nat.add_succ, pack, ih, pack, Nat.add_assoc, pow_add]
    ring

theorem pack_range {w : Nat → F} {j n : Nat} (bits : Bits w j n) :
    Range n (pack w j n) := by
  induction n with
  | zero => exact ⟨0, by decide, by simp [pack]⟩
  | succ n ih =>
    obtain ⟨k,hk,eq⟩ := ih (fun i hi => bits i (Nat.lt_succ_of_lt hi))
    have b : w (j+n) * (w (j+n) - 1) = 0 := by
      rw [mul_sub, mul_one]
      exact bits n (Nat.lt_succ_self n)
    rcases mul_eq_zero.mp b with zero | one
    · exact ⟨k, by rw [pow_succ]; omega, by rw [pack, zero, mul_zero, add_zero, eq]⟩
    · refine ⟨k + 2^n, by rw [pow_succ]; omega, ?_⟩
      rw [pack, sub_eq_zero.mp one, mul_one, eq, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]

/-- The high ten bits of a valid low-limb decomposition are its quotient by 64.
The field cannot wrap either of the two partial sums or their recombination. -/
theorem block_eq {w : Nat → F} {j a : Nat} (bits : Bits w j 16)
    (word : pack w j 16 - low a = 0) : block w j a = ((a / 64 : Nat) : F) := by
  obtain ⟨x,hx,ex⟩ := pack_range (n := 6) (j := j) (w := w) (fun i hi => bits i (by omega))
  have upper : Bits w (j+6) 10 := by
    intro i hi
    rw [Nat.add_assoc]
    exact bits (6+i) (by omega)
  obtain ⟨y,hy,ey⟩ := pack_range upper
  have eq := sub_eq_zero.mp word
  rw [show 16 = 6 + 10 by decide, pack_split, ex, ey, low] at eq
  have rep : x + 64*y = a % 65536 := by
    apply (cast_inj (by unfold p; omega) (by unfold p; omega)).mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (2 : F)^6 = 64 by norm_num] using eq
  have div : a / 64 = 1024 * (a / 65536) + y := by omega
  rw [block, high, ey, div, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

theorem ram_floor {d : F} {a : Nat} (bound : a < 2^32)
    (diff : high a - 64 - d = 0) (range : Range 16 d) : RV.ROM_END ≤ a := by
  obtain ⟨k,hk,rfl⟩ := range
  have eq : a / 65536 = k + 64 := by
    apply (cast_inj (by unfold p; omega) (by unfold p; omega)).mp
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp diff)
  unfold RV.ROM_END
  omega

theorem shift_exact {a m : Nat} (pos : 0 < m) (max : m ≤ 64)
    (shift : Range 19 ((m : F)⁻¹ * low a)) : ∃ k : Nat, a % 65536 = m*k := by
  obtain ⟨k,hk,eq⟩ := shift
  have nz : (m : F) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt pos) ((cast_inj (by unfold p; omega) (by decide : 0 < p)).mp
      (by simpa only [Nat.cast_zero] using h))
  have bound : m*k < p :=
    lt_of_le_of_lt (Nat.mul_le_mul max (Nat.le_of_lt hk)) (by decide)
  refine ⟨k, (cast_inj (by unfold p; omega) bound).mp ?_⟩
  rw [Nat.cast_mul]
  rw [← eq, ← mul_assoc, mul_inv_cancel₀ nz, one_mul]
  rfl

variable {l : Layout} {w : Nat → F} {limit : Nat}

theorem alignment (g : Equations l w) : l.x10 % 32 = 0 ∧ l.x11 % 64 = 0 := by
  obtain ⟨k,hk⟩ := shift_exact (m := 32) (by decide) (by decide) g.shift10
  obtain ⟨n,hn⟩ := shift_exact (m := 64) (by decide) (by decide) g.shift11
  omega

theorem separate_blocks (g : Equations l w) : l.x10 / 64 ≠ l.x11 / 64 := by
  have d := sub_eq_zero.mp g.delta
  rw [block_eq g.bits10 g.word10, block_eq g.bits11 g.word11] at d
  intro same
  rw [same, sub_self] at d
  have h := sub_eq_zero.mp g.inverse
  rw [← d, zero_mul, g.separate, zero_add] at h
  exact zero_ne_one h

theorem disjoint (g : Equations l w) :
    l.x10 + 32 ≤ l.x11 ∨ l.x11 + 64 ≤ l.x10 :=
  (block_disjoint (alignment g).1 (alignment g).2).mpr (separate_blocks g)

/-- The only caller-side span conditions left in this implication are the VM
upper bounds. The high-limb differences force the regular 4 MiB ROM floor. -/
theorem valid (g : Equations l w)
    (h10 : l.x10 + 32 ≤ min limit (2^30)) (h11 : l.x11 + 64 ≤ min limit (2^30)) :
    Valid l RV.ROM_END limit := by
  obtain ⟨a,b⟩ := alignment g
  exact ⟨a, b, ram_floor (by omega) g.diff10 g.range10, ram_floor (by omega) g.diff11 g.range11,
    h10, h11, disjoint g⟩

/-- For a 64-byte aligned address ceiling it suffices to bound the two
base addresses strictly. Their entire spans then fit by alignment. -/
theorem valid_bases (g : Equations l w) (cap : min limit (2^30) % 64 = 0)
    (h10 : l.x10 < min limit (2^30)) (h11 : l.x11 < min limit (2^30)) :
    Valid l RV.ROM_END limit := by
  obtain ⟨a,b⟩ := alignment g
  exact valid g (by omega) (by omega)

/-- A full 1 GiB backing only requires an additional 14-bit upper bound on
each canonical high limb. These two checks are machine assumptions here. -/
theorem valid_1GiB (g : Equations l w) (cap : 2^30 ≤ limit)
    (h10 : l.x10 / 65536 < 2^14) (h11 : l.x11 / 65536 < 2^14) :
    Valid l RV.ROM_END limit :=
  valid_bases g (by rw [min_eq_right cap]; decide) (by omega) (by omega)

#print axioms pack_split
#print axioms pack_range
#print axioms block_eq
#print axioms ram_floor
#print axioms shift_exact
#print axioms alignment
#print axioms separate_blocks
#print axioms disjoint
#print axioms valid
#print axioms valid_bases
#print axioms valid_1GiB
end V33.Group4.Guards
