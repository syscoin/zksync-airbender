import NativeWorkAppDenseScaling

/-!
Specialize to the BabyBear generator, the height-24 transform and its
two height-25 cosets. The exponent normalizations agree with the
generator used by the verifier.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOffsets
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open WhirLocal.ShiftLists (pow_value)
attribute [local irreducible] Whir.generator Whir.powBase DenseScaling.chain
local notation "dec6" => Host.Tower.decode
noncomputable section

def domain (n : Nat) := (440564289 : F)^(2^(27-n))
def offset (a : Nat) := DenseScaling.chain (domain 25) a

theorem generator : domain 26 = (Whir.generator : F) := by
  have v : Whir.generator = 440564289 * 440564289 % prime := by decide +kernel
  rw [domain,v,Host.Tower.cast_limb,Nat.cast_mul,Nat.cast_ofNat]
  exact pow_two _

theorem root : DenseButterfly.Root 24 (domain 24) := by
  intro m eq
  have d : domain 24 = (Whir.generator : F)^4 := by
    rw [← generator,domain,domain,← pow_mul]; rfl
  rw [show m=23 by omega,d,← pow_mul,show 4*2^23=2^25 by decide,
    ← pow_value _ _ (by decide),Whir.roots.2.2.1]
  decide +kernel

theorem point (a x : Nat) :
    offset a * (domain 24)^x = DenseReference.root a x := by
  rw [offset,DenseScaling.powers,DenseReference.root,← generator]
  unfold domain
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  apply congrArg (fun n : Nat => (440564289 : F)^n)
  norm_num
  ring

#print axioms generator
#print axioms root
#print axioms point

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOffsets
