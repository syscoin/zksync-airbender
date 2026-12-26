import NativeTowerPair

/-! SYSCOIN. Ext.qmul and Ext.nr delay Montgomery correction. A raw
input coefficient is interpreted with R⁻¹ and a wide intermediate uses
R⁻² until the final scaling step. These maps work for every Nat pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Host.Tower
open Syscoin.BabyBear6.E39610A6
open NC4.Raw (base store)
open NC4.Sidecar (Word)
open Ext (Elem Q limb limb_val)
noncomputable section
attribute [local instance] pPrime quadFact cubicFact

def interp (r : F) (x : Q) := Native.pair ((x.1 : F)*r) ((x.2 : F)*r)
def norm (x : Q) := interp Native.R⁻¹ x
def wide (x : Q) := interp (Native.R⁻¹*Native.R⁻¹) x

theorem wide_add (x y : Q) : wide (Ext.plus x y) = wide x + wide y := by
  simp only [wide,interp,Ext.plus,Nat.cast_add,add_mul,pair_add]

theorem wide_mult (x y : Q) : wide (Ext.qmul x y) = norm x * norm y := by
  rw [wide,norm,norm,interp,interp,interp,← pair_product]
  simp only [Ext.qmul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1 <;> ring

theorem wide_twist (x : Q) : wide (Ext.nr x) = (1+u) * wide x := by
  rw [wide,wide,interp,interp,← pair_twist]
  simp only [Ext.nr,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1 <;> ring

theorem cast_limb (n : Nat) : ((n % prime : Nat) : F) = (n : F) :=
  ZMod.natCast_mod n Syscoin.BabyBear6.E39610A6.p

theorem norm_mult (x : Q) : norm (Ext.scale Ext.Rinv x) = wide x := by
  have h : (Ext.Rinv : F) = Native.R⁻¹ := by rw [← inv_residue,ZMod.natCast_zmod_val]
  simp only [norm,wide,interp,Ext.scale,cast_limb,Nat.cast_mul,h,mul_assoc]

theorem base_limb (n : Nat) : base (limb n) = (n : F) * Native.R⁻¹ := by
  rw [base,Native.fromRaw,limb_val,cast_limb]

theorem from_pair (x y : Word) (hx : valid x) (hy : valid y) :
    Rep (x,y) (norm (x.toNat,y.toNat)) :=
  ⟨base x,base y,by rw [stored hx,stored hy],rfl⟩

theorem first (x : Elem) (hx : good x) : Rep (a x) (norm (Ext.fst2 x)) :=
  from_pair _ _ (hx 0) (hx 1)
theorem second (x : Elem) (hx : good x) : Rep (b x) (norm (Ext.snd2 x)) :=
  from_pair _ _ (hx 2) (hx 3)
theorem third (x : Elem) (hx : good x) : Rep (c x) (norm (Ext.trd2 x)) :=
  from_pair _ _ (hx 4) (hx 5)

def output (x : Q) : Pair := (limb x.1,limb x.2)

theorem represented (x : Q) : Rep (output x) (norm x) := by
  refine ⟨base (limb x.1),base (limb x.2),?_,?_⟩
  · rw [stored (Ext.limb_lt _),stored (Ext.limb_lt _)]
    rfl
  · rw [base_limb,base_limb]
    rfl

theorem reduced (x : Q) : Rep (output (Ext.scale Ext.Rinv x)) (wide x) := by
  rw [← norm_mult]
  exact represented _

#print axioms wide_add
#print axioms wide_mult
#print axioms wide_twist
#print axioms norm_mult
#print axioms base_limb
#print axioms from_pair
#print axioms represented
#print axioms reduced
end
end RetainedEpilogue.Unified.Host.Tower
