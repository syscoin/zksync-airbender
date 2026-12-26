import NativeHostWords
import NC4TailField

/-! SYSCOIN. Identify the non-riscv32 word operators with the existing
Montgomery storage map into the proved BabyBear base field. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6144
namespace RetainedEpilogue.Unified.Host
open NC4.Sidecar (Word)
open NC4.Sidecar.Coef (addWord subWord store_val store_bound store_add)
open NC4.Raw (base store base_store)
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime

theorem stored {w : Word} (h : valid w) : store (base w) = w := by
  have ok := (NC4.Raw.checked w).mpr h
  exact of_decide_eq_true ok

theorem drawn (w : Word) : reduce w = store (base w) := by
  apply BitVec.eq_of_toNat_eq
  rw [(reduction w).1,NC4.Raw.reduced,(NativeSampler.reduction _ w.isLt).1]
  rfl

theorem stored_sub (x y : F) : subWord (store x) (store y) = store (x-y) := by
  let f (v : F) : NC4.Sidecar.Tail := fun _ => store v
  have ok (v : F) : NC4.Sidecar.Coef.valid (f v) := fun _ => store_bound _
  have eq := (NC4.Sidecar.Coef.sub_eq (ok x) (ok y) (ok (x-y))).mpr
    (by funext i; exact (store_add y (x-y)).trans (by rw [add_comm,sub_add_cancel]))
  exact congrFun eq 0

theorem inv_residue : (Native.R⁻¹).val = Ext.Rinv := by
  rw [Native.radix_inverse]
  decide +kernel

theorem stored_mul (x y : F) : mul (store x) (store y) = store (x*y) := by
  apply BitVec.eq_of_toNat_eq
  rw [product (store_bound _) (store_bound _),Ext.limb_val,store_val,store_val,store_val,
    ← inv_residue,← Nat.mod_mul_mod]
  unfold Native.raw
  unfold prime
  change ((x*Native.R).val * (y*Native.R).val % Syscoin.BabyBear6.E39610A6.p *
    Native.R⁻¹.val) % Syscoin.BabyBear6.E39610A6.p = _
  rw [← ZMod.val_mul,← ZMod.val_mul]
  have eq : x*Native.R*(y*Native.R)*Native.R⁻¹ = x*y*Native.R := by
    rw [mul_assoc, mul_assoc y,mul_inv_cancel₀ Native.radix_ne_zero,mul_one,mul_right_comm]
  rw [eq]

theorem stored_fma (x y z : F) :
    fma (store x) (store y) (store z) = store (x*y+z) := by
  rw [fma,stored_mul,store_add]

theorem decoded {x y : Word} (hx : valid x) (hy : valid y) :
    base (addWord x y) = base x + base y ∧
    base (subWord x y) = base x - base y ∧ base (mul x y) = base x * base y := by
  have a := store_add (base x) (base y)
  have b := stored_sub (base x) (base y)
  have c := stored_mul (base x) (base y)
  rw [stored hx,stored hy] at a b c
  rw [a,b,c,base_store,base_store,base_store]
  exact ⟨rfl,rfl,rfl⟩

#print axioms stored
#print axioms drawn
#print axioms stored_sub
#print axioms inv_residue
#print axioms stored_mul
#print axioms stored_fma
#print axioms decoded
end RetainedEpilogue.Unified.Host
