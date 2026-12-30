import NativeWorkAppDenseCausal
import NativeWorkAppDenseStandard

/-!
Compute both component columns from the standalone job, top address
words and the seven supplied challenges. Use the physical stripe reader
for every window, including inactive locations. Keep the time and value
limbs in the order used by the generated teardown gate.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWindow
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open MemoryCells (num raw)
open Native (liftWord)
open DenseDispatch (Oracle)
local notation "dec6" => Host.Tower.decode

def scalar (n : Nat) := Poly.raw (num n).val

def factorAt (a : Masks.Job) (tops e : Words) (x k : Nat) (wr : Bool) : Elem :=
  let c := fun i => Ext.get e i
  let f := fun j => Poly.raw (raw (a.read (4*k+j) x).toNat).val
  let lo := scalar (4*x % 65536)
  let hi := Ext.add (scalar (x / 16384)) (scalar ((tops[k]?.getD 0) <<< 10).toNat)
  let init := Ext.add (Ext.add (Ext.add (c 6) Ext.one) (Ext.mul (c 0) lo)) (Ext.mul (c 1) hi)
  if wr then init else
    Ext.add (Ext.add (Ext.add (Ext.add init (Ext.mul (c 2) (f 2)))
      (Ext.mul (c 3) (f 3))) (Ext.mul (c 4) (f 0))) (Ext.mul (c 5) (f 1))

def product8 (f : Nat → Elem) : Elem :=
  let pair := fun i => Ext.mul (f i) (f (i+1))
  Ext.mul (Ext.mul (pair 0) (pair 2)) (Ext.mul (pair 4) (pair 6))

def column (a : Masks.Job) (tops e : Words) (wr : Bool) (x : Nat) : Elem :=
  if x < 2^24 then product8 fun k => factorAt a tops e x k wr else Ext.one

def registered (a : Masks.Job) (v : View) (e : Words) :=
  DenseCausal.run (column a v.tops e false) (column a v.tops e true) 19 v e

noncomputable section

variable (d : Masks.Jobs) (tops e : Words)

theorem raw_value (n : Nat) : dec6 (Poly.raw n) = liftWord n := by
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Poly.raw
  rw [Ext.packed_raw]
  simp [Host.Tower.norm,Host.Tower.interp,Native.triple_eq,Native.pair_eq,Ext.limb_val,
    Host.Tower.cast_limb,
    liftWord,Native.fromRaw]

theorem factor_value (wr : Bool) (x k : Nat) :
    dec6 (factorAt (d 6) tops e x k wr) = Products.inlineWord d tops e x k wr := by
  cases wr <;> simp only [factorAt,Products.inlineWord,Bool.false_eq_true,↓reduceIte,
    model_add,model_mul,model_one,scalar,raw_value,MemoryCells.lift_num]

theorem eight (f : Nat → Elem) :
    dec6 (product8 f) = ∏ k : Fin 8, dec6 (f k.val) := by
  simp only [product8,model_mul,Fin.prod_univ_succ,Fin.val_zero,Fin.val_succ,
    Fin.prod_univ_zero,mul_one,mul_assoc]

theorem output (wr : Bool) (r : Fin (Cells.rows 6)) :
    dec6 (column (d 6) tops e wr r.val) = Products.result d tops e wr 6 r := by
  have len : Cells.rows 6 = 2^24 := by decide +kernel
  have h : r.val < 2^24 := len ▸ r.isLt
  simp only [column,h,↓reduceIte,eight,factor_value,Products.result,Products.inline_factor]

theorem compiler {ws : Words} (ok : Masks.capture ws tops d = true)
    (wr : Bool) (r : Fin (Cells.rows 6)) :
    Compiled.evaluate (Products.input d tops e 6 r) 6 wr =
      some (dec6 (column (d 6) tops e wr r.val)) := by
  rw [Compiled.row ok,output]

theorem values (wr : Bool) :
    dec6 ∘ column (d 6) tops e wr = Weighted.leaf d tops e 6 wr := by
  funext x
  have len : Cells.rows 6 = 2^24 := by decide +kernel
  by_cases h : x < Cells.rows 6
  · simp only [Function.comp_apply,Weighted.leaf,Reduction.extend,dite_eq_left h]
    exact output d tops e wr ⟨x,h⟩
  · simp only [Weighted.leaf,Reduction.extend,dite_eq_right h,Function.comp_apply,
      column,ite_eq_right (show ¬x < 2^24 by omega),model_one]

theorem standard (v : View) (H : Oracle) (hlen : (DenseCausal.lead v).length = 138) :
    let r := registered (d 6) v e H
    match r.value.status with
    | .ready z => DenseStandard.Refers (DenseStandard.two ⟨d,v.tops,e⟩) z ∧
        z.point.length = 24 ∧ r.log.length = 27 ∧ r.value.sent.length = 7290
    | .stopped rem _ => 0 < rem ∧ r.log.length+rem = 27 ∧ r.value.sent.length < 7290 := by
  have cert := DenseCausal.release (column (d 6) v.tops e false)
    (column (d 6) v.tops e true) v e H hlen
  simp only [DenseStages.Ready,values] at cert
  unfold registered
  dsimp only
  cases he : (DenseCausal.run (column (d 6) v.tops e false)
      (column (d 6) v.tops e true) 19 v e H).value.status with
  | stopped => rw [he] at cert; exact cert
  | ready z =>
    rw [he] at cert
    exact ⟨(DenseStandard.bridge _ _ cert.2.1).mp cert.1,cert.2⟩

#print axioms raw_value
#print axioms factor_value
#print axioms eight
#print axioms output
#print axioms compiler
#print axioms values
#print axioms standard

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWindow
