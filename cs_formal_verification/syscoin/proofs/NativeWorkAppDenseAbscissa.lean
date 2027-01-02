import NativeWorkAppDenseRegion

/-!
The two base offsets are opposite domain points. Their common
square supplies the next correction coordinate, and the verifier's
ratio uses the inverse of the first point.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAbscissa
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseBoundary (base)
open DenseWhir (power)
open WhirLocal.ShiftLists (pow_value)
open Whir (generator generatorInv powBase ofNat)
attribute [local irreducible] Host.Tower.decode generator generatorInv powBase
local notation "dec6" => Host.Tower.decode
def point (i : Nat) := ofNat (powBase generator (2*i))
def inverse (i : Nat) := ofNat (powBase generatorInv (2*i))
def other (i : Nat) := ofNat (powBase generator (2*i+2^25))

noncomputable section

theorem cast (x : Nat) : algebraMap F L (x:F) = (x:L) := map_natCast _ _

theorem pow (x e : Nat) (h : e < 2^27) :
    dec6 (ofNat (powBase x e)) = (x:L)^e := by
  rw [DenseAddress.numeral,← cast,pow_value _ _ h,map_pow,cast]

theorem radix : (generator : L) * (generatorInv : L) = 1 := by
  have h : (generator : F) * (generatorInv : F) = 1 := by
    rw [← Nat.cast_mul,← Host.Tower.cast_limb,Whir.roots.1,Nat.cast_one]
  rw [← cast,← cast,← map_mul,h,map_one]

theorem half : (2:L) * dec6 Whir.half = 1 := by
  have h : (2:F) * (((prime+1)/2 : Nat) : F) = 1 := by decide +kernel
  rw [Whir.half,DenseAddress.numeral,← cast]
  simpa only [map_mul,map_one,map_ofNat] using congrArg (algebraMap F L) h

theorem negative : (generator : L)^(2^25) = -1 := by
  have h : (generator : F)^(2^25) = -1 := by
    rw [← pow_value generator (2^25) (by decide),Whir.roots.2.2.1]
    decide +kernel
  rw [← cast,← map_pow,h,map_neg,map_one]

variable {i : Nat}

theorem opposite (lt : i < 2^24) : dec6 (other i) = -dec6 (point i) := by
  rw [other,point,pow _ _ (by omega),pow _ _ (by omega),pow_add,negative,mul_neg_one]

theorem product (lt : i < 2^24) : dec6 (point i) * dec6 (inverse i) = 1 := by
  rw [point,inverse,pow _ _ (by omega),pow _ _ (by omega),← mul_pow,radix,one_pow]

theorem square (lt : i < 2^24) :
    dec6 (power base i) = dec6 (point i) * dec6 (point i) := by
  change dec6 (ofNat (powBase generator (4*i))) = _
  rw [point,pow _ _ (by omega),pow _ _ (by omega),← pow_add,show 4*i=2*i+2*i by omega]

#print axioms cast
#print axioms pow
#print axioms radix
#print axioms half
#print axioms negative
#print axioms opposite
#print axioms product
#print axioms square

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAbscissa
