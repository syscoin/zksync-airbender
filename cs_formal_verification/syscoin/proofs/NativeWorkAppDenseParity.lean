import NativeWorkAppDenseAbscissa

/-!
A pair of evaluations at opposite points determines the folded
evaluation. No cancellation by a sampled challenge occurs. Each
column can be combined at the point before applying this identity.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseParity
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseAbscissa (point inverse other)
open DenseBoundary (base)
open DenseWhir (power)
open DenseQuadratic (Table powers bindRow)
open NativeSampler.Layer (interp)
attribute [local irreducible] Host.Tower.decode DenseWhir.power DenseAbscissa.point
attribute [local irreducible] DenseAbscissa.inverse DenseAbscissa.other
local notation "dec6" => Host.Tower.decode
noncomputable section

theorem equal (x y : Elem) (n : Nat) (h : dec6 x = dec6 y) : powers x n = powers y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [powers,powers,h,ih (Ext.mul x x) (Ext.mul y y) (by rw [model_mul,model_mul,h])]

theorem recover (a b z w r h : L) (op : z*w=1) (half : 2*h=1) :
    let p := (1-z)*a+z*b
    let q := (1- -z)*a+ -z*b
    (p+q+(p-q)*(r*w))*h = (1-r)*a+r*b := by
  dsimp only
  calc
    _ = (a + (b-a)*r*(z*w))*(2*h) := by ring
    _ = _ := by rw [op,half]; ring

theorem correction (t : DenseQuadratic.Table) (i : Nat) (lt : i < 2^24) (r : Elem) :
    let a := interp t (powers (point i) 24)
    let b := interp t (powers (other i) 24)
    (a+b+(a-b)*(dec6 r * dec6 (DenseAbscissa.inverse i)))*dec6 Whir.half =
      interp (bindRow t (dec6 r)) (powers (power base i) 23) := by
  let x := point i
  let y := other i
  let z := power base i
  have hp : powers (Ext.mul x x) 23 = powers z 23 := by
    apply equal
    rw [model_mul,DenseAbscissa.square lt]
  have hq : powers (Ext.mul y y) 23 = powers z 23 := by
    apply equal
    rw [model_mul,DenseAbscissa.square lt,DenseAbscissa.opposite lt,neg_mul_neg]
  dsimp only
  rw [DenseQuadratic.bind_value,powers,DenseQuadratic.powers.eq_2 (other i) 23,hp,hq,interp,interp,interp,
    DenseAbscissa.opposite lt]
  exact recover _ _ _ _ _ _ (DenseAbscissa.product lt) DenseAbscissa.half

#print axioms equal
#print axioms recover
#print axioms correction

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseParity
