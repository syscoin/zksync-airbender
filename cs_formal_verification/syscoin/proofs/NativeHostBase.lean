import NativeHostWords
import NativeInitialProducts

/-! SYSCOIN. Exact native scalar conversions and the Ext6 routines used
for the challenged register and PC contributions. A numeric u32 uses
R² after reduction. A raw transcript u32 uses reduction alone. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Host
open NC4.Sidecar (Word)
open NC4.Sidecar.Coef (addWord subWord)
open Ext (Elem packed packed_raw limb limb_val)
open Statement (numeral timestampLimb)

def r2 : Word := 1172168163
def toWord (x : Word) := mul x 1
def fromWord (x : Word) := mul x r2
def fromReduced (x : Word) := fromWord (reduce x)

theorem const_r2 : (2^32 % prime)^2 < 2^64 ∧
    r2.toNat = (2^32 % prime)^2 % prime ∧
    r2.toNat * Ext.Rinv % prime = Ext.R ∧ valid r2 := by decide +kernel

theorem from_std {x : Word} (hx : valid x) : fromWord x = limb (x.toNat * Ext.R) := by
  rw [fromWord,product hx const_r2.2.2.2]
  apply BitVec.eq_of_toNat_eq
  rw [limb_val,limb_val,Nat.mul_assoc,← Nat.mul_mod_mod,const_r2.2.2.1]

theorem from_any (x : Word) : fromReduced x = limb (x.toNat * Ext.R) := by
  rw [fromReduced,from_std (reduction _).2,(reduction _).1]
  apply BitVec.eq_of_toNat_eq
  rw [limb_val,limb_val,Nat.mod_mul_mod]

theorem to_std {x : Word} (hx : valid x) :
    toWord x = limb (x.toNat * Ext.Rinv) := by
  rw [toWord,product hx (show valid 1 by decide +kernel),show (1 : Word).toNat = 1 by rfl,Nat.mul_one]

theorem round_trip {x : Word} (hx : valid x) : toWord (fromWord x) = x := by
  have fx : valid (fromWord x) := stable hx const_r2.2.2.2
  apply BitVec.eq_of_toNat_eq
  rw [to_std fx,limb_val,from_std hx,limb_val,Nat.mod_mul_mod,Nat.mul_assoc,
    ←Nat.mul_mod_mod,Ext.radix.2,Nat.mul_one,Nat.mod_eq_of_lt hx]

def inject (x : Word) := packed fun i => if i.val = 0 then x else 0
def add (x y : Elem) := packed fun i => addWord (x i) (y i)
def sub (x y : Elem) := packed fun i => subWord (x i) (y i)
def scale (x : Elem) (d : Word) := packed fun i => mul (x i) d
abbrev good (x : Elem) := NC4.Sidecar.Coef.valid x

theorem plus {x y : Elem} (hx : good x) (hy : good y) : add x y = Ext.add x y := by
  rw [add,Ext.add]
  exact congrArg packed (funext fun i => (added (hx i) (hy i)).2)

theorem minus {x y : Elem} (hx : good x) (hy : good y) : sub x y = Ext.sub x y := by
  rw [sub,Ext.sub]
  refine congrArg packed (funext fun i => ?_)
  rw [Nat.mod_eq_of_lt (show (y i).toNat < prime from hy i),subtracted (hx i) (hy i)]

theorem scalar_product {x : Elem} {d : Word} (hx : good x) (hd : valid d) :
    scale x d = Ext.mul x (inject d) := by
  unfold scale Ext.mul Ext.mk
  dsimp only
  refine congrArg packed (funext fun i => ?_)
  rw [product (hx i) hd]
  revert i
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  simp [Ext.fst2,Ext.snd2,Ext.trd2,Ext.plus,Ext.qmul,Ext.nr,Ext.scale,inject,
    packed_raw,limb,show (3 : Fin 6).val = 3 by rfl,
    show (4 : Fin 6).val = 4 by rfl,show (5 : Fin 6).val = 5 by rfl]

#print axioms const_r2
#print axioms from_std
#print axioms from_any
#print axioms round_trip
#print axioms plus
#print axioms minus
#print axioms scalar_product
end RetainedEpilogue.Unified.Host
