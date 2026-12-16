import NativeTowerWords
import NativeHostField
import Mathlib.Tactic.Ring

/-! SYSCOIN. Each canonical pair represents one element of F[u]/(u²−11).
Prove the exact per-word implementation of the pair and twist routines.
All higher-level operations below consume the outputs of those routines. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Host.Tower
open Syscoin.BabyBear6.E39610A6
open NC4.Raw (base store)
open NC4.Sidecar.Coef (store_val store_add)
attribute [local instance] pPrime quadFact cubicFact

def Rep (w : Pair) (x : K) : Prop :=
  ∃ a b : F, w = (store a,store b) ∧ x = Native.pair a b

theorem pair_inj {a b c d : F} (eq : Native.pair a b = Native.pair c d) :
    a = c ∧ b = d := by
  have p := Native.b2.equivFun.symm.injective eq
  exact ⟨congrFun p 0, congrFun p 1⟩

theorem Rep.unique {x y : Pair} {z : K} (ha : Rep x z) (hb : Rep y z) : x = y := by
  obtain ⟨a,b,rfl,rfl⟩ := ha
  obtain ⟨c,d,rfl,eq⟩ := hb
  obtain ⟨rfl,rfl⟩ := pair_inj eq
  rfl

theorem stored_eleven : fromWord 11 = store 11 := by
  rw [from_std (show valid 11 by decide +kernel)]
  apply BitVec.eq_of_toNat_eq
  rw [Ext.limb_val,store_val,show (11 : NC4.Sidecar.Word).toNat = 11 by rfl]
  have h := Native.raw_standard 11
  rw [show ((11 : Nat) : F) = 11 by simp] at h
  rw [h]
  decide +kernel

theorem pair_add (a b c d : F) :
    Native.pair (a+c) (b+d) = Native.pair a b + Native.pair c d := by
  simp only [Native.pair_eq,map_add]
  ring

theorem pair_sub (a b c d : F) :
    Native.pair (a-c) (b-d) = Native.pair a b - Native.pair c d := by
  simp only [Native.pair_eq,map_sub]
  ring

theorem pair_product (a b c d : F) :
    Native.pair (a*c+11*b*d) (a*d+b*c) = Native.pair a b * Native.pair c d := by
  simp only [Native.pair_eq,map_add,map_mul,map_ofNat]
  rw [← u_sq]
  ring

theorem pair_twist (a b : F) :
    Native.pair (a+11*b) (a+b) = (1+u) * Native.pair a b := by
  simp only [Native.pair_eq,map_add,map_mul,map_ofNat]
  rw [← u_sq]
  ring

variable {w t : Pair} {x y : K}

theorem Rep.plus (hx : Rep w x) (hy : Rep t y) : Rep (Tower.plus w t) (x+y) := by
  obtain ⟨a,b,rfl,rfl⟩ := hx
  obtain ⟨c,d,rfl,rfl⟩ := hy
  exact ⟨a+c,b+d,by simp only [Tower.plus,store_add],(pair_add ..).symm⟩

theorem Rep.minus (hx : Rep w x) (hy : Rep t y) : Rep (Tower.minus w t) (x-y) := by
  obtain ⟨a,b,rfl,rfl⟩ := hx
  obtain ⟨c,d,rfl,rfl⟩ := hy
  exact ⟨a-c,b-d,by simp only [Tower.minus,stored_sub],(pair_sub ..).symm⟩

theorem Rep.product (hx : Rep w x) (hy : Rep t y) : Rep (Tower.product w t) (x*y) := by
  obtain ⟨a,b,rfl,rfl⟩ := hx
  obtain ⟨c,d,rfl,rfl⟩ := hy
  refine ⟨a*c+11*b*d,a*d+b*c,?_,(pair_product ..).symm⟩
  simp only [Tower.product,times11,stored_eleven,stored_mul,store_add,stored_sub]
  rw [show a*c+(b*d)*11 = a*c+11*b*d by ring,
    show (b+a)*(c+d)-a*c-b*d = a*d+b*c by ring]

theorem Rep.twist (hx : Rep w x) : Rep (Tower.twist w) ((1+u)*x) := by
  obtain ⟨a,b,rfl,rfl⟩ := hx
  refine ⟨a+11*b,a+b,?_,(pair_twist ..).symm⟩
  simp only [Tower.twist,times11,stored_eleven,stored_mul,store_add]
  rw [mul_comm b (11 : F),add_comm b a]

#print axioms Rep.unique
#print axioms stored_eleven
#print axioms pair_product
#print axioms pair_twist
#print axioms Rep.plus
#print axioms Rep.minus
#print axioms Rep.product
#print axioms Rep.twist
end RetainedEpilogue.Unified.Host.Tower
