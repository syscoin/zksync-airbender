import NativeWorkAppDenseParabola

/-!
The midpoint is the native Montgomery encoding. A quadratic is
determined by the three samples checked against the CPU kernel, even
if a slope, scale or equality factor vanishes.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMidpoint
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseParabola (Coeff poly packet)
open DenseQuadratic (proposed)
open Polynomial
local notation "dec6" => Host.Tower.decode

noncomputable section

theorem half : 2 * dec6 Whir.half = 1 := by
  have raw : Ext.equal (Ext.add Whir.half Whir.half) Ext.one = true := by decide +kernel
  have h : Host.good Ext.one := by
    intro i
    fin_cases i <;> decide +kernel
  rw [DenseCubic.eq_iff (Ext.add_valid _ _) h,model_add,model_one] at raw
  rw [two_mul,raw]

def interpolate (a b m : L) := (a,4*m-3*a-b,2*(a+b)-4*m)

theorem sample (x y z m : L) (hm : 2*m = 1) :
    let q := fun t : L => x+(y+z*t)*t
    interpolate (q 0) (q 1) (q m) = (x,y,z) := by
  have h : 4*(x+(y+z*m)*m) = 4*x+2*y+z := by
    calc
      _ = 4*x+(2*m)*(2*y)+(2*m)^2*z := by ring
      _ = _ := by rw [hm]; ring
  dsimp only [interpolate]
  rw [h]
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring))

theorem recover (u : Coeff) :
    let q := proposed (packet u)
    interpolate (q.eval 0) (q.eval 1) (q.eval (dec6 Whir.half)) =
    (dec6 u.a,dec6 u.b,dec6 u.c) := by
  simp only [DenseParabola.packet_value,poly,eval_add,eval_C,eval_mul,eval_X]
  exact sample _ _ _ _ half

theorem determined {u v : Coeff}
    (zero : (poly u).eval 0 = (poly v).eval 0)
    (one : (poly u).eval 1 = (poly v).eval 1)
    (mid : (poly u).eval (dec6 Whir.half) = (poly v).eval (dec6 Whir.half)) :
    poly u = poly v := by
  have h := recover u
  have k := recover v
  simp only [DenseParabola.packet_value,zero,one,mid] at h k
  obtain ⟨a,b,c⟩ := (show dec6 u.a = dec6 v.a ∧ dec6 u.b = dec6 v.b ∧ dec6 u.c = dec6 v.c by
    simpa only [Prod.mk.injEq] using h.symm.trans k)
  rw [poly,poly,a,b,c]

#print axioms half
#print axioms sample
#print axioms recover
#print axioms determined

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMidpoint
