import NativeUnifiedExt

/-! SYSCOIN. Scalar leaf of the non-riscv32 path at e39610a6.
Host multiplication follows field/src/baby_bear/ops/basic.rs:27–42.
Every cast, wrapping operation and the high-word extraction is typed at
its source width. The reduction and add/subtract proofs reuse the existing
raw transcript and NC4 tail models. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace RetainedEpilogue.Unified.Host
open NC4.Sidecar (Word)
open NC4.Sidecar.Coef (addWord subWord add_word sub_word)

abbrev Wide := BitVec 64
abbrev valid (x : Word) := x.toNat < prime
def order : Word := 0x78000001
def k : Word := 0x77ffffff

def reduceOnce (x : Word) : Word := if order ≤ x then x - order else x
def reduce (x : Word) := reduceOnce (reduceOnce x)
def pair (x y : Word) : Wide := x.setWidth 64 * y.setWidth 64
def factor (xy : Wide) : Word := xy.setWidth 32 * k
def corrected (xy : Wide) := xy + pair (factor xy) order
def high (xy : Wide) : Word := (xy >>> 32).setWidth 32
def mul (x y : Word) : Word := reduceOnce (high (corrected (pair x y)))
def fma (x y z : Word) : Word := addWord (mul x y) z

theorem constants :
    order.toNat = prime ∧ k.toNat = 2013265919 ∧
    (1 + k.toNat*prime) % 2^32 = 0 ∧
    (2^32 * Ext.Rinv) % prime = 1 ∧ 2*prime < 2^32 := by decide +kernel

theorem once (x : Word) : (reduceOnce x).toNat = subOnce x.toNat := by
  have h := x.isLt
  unfold reduceOnce subOnce
  simp only [BitVec.le_def,constants.1]
  split
  · rw [BitVec.toNat_sub,constants.1]; omega
  · rfl

theorem raw (x : Word) : reduce x = reduceRaw x := by
  apply BitVec.eq_of_toNat_eq
  rw [reduce,once,once,reduceRaw,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have := x.isLt
  unfold subOnce
  split <;> try split
  all_goals omega

theorem reduction (x : Word) : (reduce x).toNat = x.toNat % prime ∧ valid (reduce x) := by
  rw [raw,valid,(reduce_raw x).1]
  exact ⟨rfl,Nat.mod_lt _ (by decide +kernel)⟩

theorem added {x y : Word} (hx : valid x) (hy : valid y) :
    x.toNat + y.toNat < 2^32 ∧ addWord x y = Ext.limb (x.toNat+y.toNat) := by
  exact ⟨by unfold valid prime at *; omega,
    BitVec.eq_of_toNat_eq ((add_word hx hy).trans (Ext.limb_val _).symm)⟩

theorem subtracted {x y : Word} (hx : valid x) (hy : valid y) :
    subWord x y = Ext.limb (x.toNat+prime-y.toNat) :=
  BitVec.eq_of_toNat_eq ((sub_word hx hy).trans (Ext.limb_val _).symm)

theorem wide_mul (x y : Word) : x.toNat*y.toNat < 2^64 ∧ (pair x y).toNat = x.toNat*y.toNat := by
  have a := x.isLt
  have b := y.isLt
  have bound : x.toNat*y.toNat < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ a) (Nat.le_of_lt_succ b)) (by decide +kernel)
  refine ⟨bound,?_⟩
  rw [pair,BitVec.toNat_mul,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show x.toNat < 2^64 by omega),
    Nat.mod_eq_of_lt (show y.toNat < 2^64 by omega),Nat.mod_eq_of_lt bound]

theorem truncated (xy : Wide) : (factor xy).toNat = (xy.toNat*k.toNat) % 2^32 := by
  rw [factor,BitVec.toNat_mul,BitVec.toNat_setWidth,Nat.mod_mul_mod]

theorem cancellation (n : Nat) :
    (n + (n*k.toNat % 2^32)*prime) % 2^32 = 0 := by
  rw [Nat.add_mod,Nat.mod_mul_mod,← Nat.add_mod,Nat.mul_assoc,
    show n + n * (k.toNat * prime) = n * (1+k.toNat*prime) by rw [Nat.mul_add,Nat.mul_one],
    Nat.mul_mod,constants.2.2.1,Nat.mul_zero,Nat.zero_mod]

theorem widths {x y : Word} (hx : valid x) (hy : valid y) :
    let xy := pair x y
    let z := x.toNat*y.toNat + (factor xy).toNat*prime
    z < 2^64 ∧ (corrected xy).toNat = z ∧ z < 2*prime*2^32 ∧ z % 2^32 = 0 := by
  have a : x.toNat*y.toNat ≤ 2013265920*2013265920 :=
    Nat.mul_le_mul (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ hy)
  have b := (factor (pair x y)).isLt
  dsimp only
  have top : x.toNat*y.toNat + (factor (pair x y)).toNat*prime < 2^64 := by
    unfold prime
    omega
  refine ⟨top,?_,by unfold prime; omega,?_⟩
  · rw [corrected,BitVec.toNat_add,(wide_mul _ _).2,(wide_mul _ _).2,constants.1,
      Nat.mod_eq_of_lt top]
  · rw [truncated,(wide_mul _ _).2,cancellation]

theorem low_zero {x y : Word} (hx : valid x) (hy : valid y) :
    ((corrected (pair x y)).setWidth 32) = 0 := by
  have h := widths hx hy
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,h.2.1,h.2.2.2]
  rfl

theorem high_val (xy : Wide) : (high xy).toNat = xy.toNat / 2^32 := by
  rw [high,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt]
  exact (Nat.div_lt_iff_lt_mul (by decide +kernel)).mpr xy.isLt

theorem quotient {x y : Word} (hx : valid x) (hy : valid y) :
    let q := (high (corrected (pair x y))).toNat
    q < 2*prime ∧ 2^32*q = x.toNat*y.toNat + (factor (pair x y)).toNat*prime := by
  have h := widths hx hy
  dsimp only
  rw [high_val,h.2.1]
  refine ⟨(Nat.div_lt_iff_lt_mul (by decide +kernel)).mpr h.2.2.1,?_⟩
  have split := Nat.mod_add_div (x.toNat*y.toNat + (factor (pair x y)).toNat*prime) (2^32)
  rwa [h.2.2.2,Nat.zero_add] at split

theorem undo (q n m : Nat) (eq : 2^32*q = n + m*prime) :
    q % prime = (n * Ext.Rinv) % prime := by
  have h : (2^32 * q) % prime = n % prime := by rw [eq,Nat.add_mul_mod_self_right]
  calc
    q % prime = q * ((2^32 * Ext.Rinv) % prime) % prime := by
      rw [constants.2.2.2.1,Nat.mul_one]
    _ = (2^32 * q)*Ext.Rinv % prime := by
      rw [Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_comm q]
    _ = _ := by rw [← Nat.mod_mul_mod,h,Nat.mod_mul_mod]

theorem product {x y : Word} (hx : valid x) (hy : valid y) :
    mul x y = Ext.limb (x.toNat*y.toNat*Ext.Rinv) := by
  obtain ⟨small,eq⟩ := quotient hx hy
  apply BitVec.eq_of_toNat_eq
  rw [mul,once,Ext.limb_val,← undo _ _ _ eq]
  unfold subOnce
  unfold prime at *
  split <;> omega

theorem stable {x y : Word} (hx : valid x) (hy : valid y) : valid (mul x y) := by
  rw [product hx hy]
  exact Ext.limb_lt _

theorem fused {x y z : Word} (hx : valid x) (hy : valid y) (hz : valid z) :
    fma x y z = Ext.limb (x.toNat*y.toNat*Ext.Rinv+z.toNat) := by
  rw [fma,(added (stable hx hy) hz).2,product hx hy,Ext.limb_val]
  apply BitVec.eq_of_toNat_eq
  rw [Ext.limb_val,Ext.limb_val,Nat.mod_add_mod]

#print axioms constants
#print axioms raw
#print axioms reduction
#print axioms added
#print axioms subtracted
#print axioms wide_mul
#print axioms truncated
#print axioms cancellation
#print axioms widths
#print axioms low_zero
#print axioms high_val
#print axioms quotient
#print axioms product
#print axioms stable
#print axioms fused
end RetainedEpilogue.Unified.Host
