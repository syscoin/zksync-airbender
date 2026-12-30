import NativeWorkAppDensePrefixQuery

/-!
Read boundaries for the three verifier challenges. Restricting
the proof before the corresponding nonce preserves every input
on which that challenge's comparison polynomial will depend.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixCuts
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Fold)
open DenseBatch (gamma)
open DenseReceived (Verified Session)
open DensePrefixOnly (recover)
attribute [local irreducible] DenseWhir.commit DenseWhir.gate DenseWhir.front DenseWhir.replay
attribute [local irreducible] DenseWhir.foldOne DenseWhir.quadratic Statement.workSeed Gkr.draw
attribute [local irreducible] DensePrefixOnly.recover DenseWhir.field DenseBatch.gamma
attribute [local irreducible] Host.Tower.decode DenseWhir.ordered DenseWhir.update
open DensePrefixRead (AtCut chunk work absorb)
attribute [local irreducible] DensePrefixRead.work DensePrefixRead.absorb DensePrefixRead.chunk
open DensePrefixFold (batch preFold foldKey)
attribute [local irreducible] DensePrefixFold.batch DensePrefixFold.preFold DensePrefixFold.foldKey
open DensePrefixQuery (outside querySeed)
attribute [local irreducible] DensePrefixQuery.outside DensePrefixQuery.querySeed
local notation "dec6" => Host.Tower.decode
variable {n : Nat} (v : View) (e xs : Words)

theorem layer (h : 9294 ≤ n) : recover v e (xs.take n) = recover v e xs :=
  DensePrefixProject.local_to_prefix v e (by rw [List.take_take,Nat.min_eq_left h])

theorem previous (h : 9296 ≤ n) : DensePrefixFold.batch v e (xs.take n) = DensePrefixFold.batch v e xs := by
  rw [DensePrefixFold.batch,DensePrefixFold.batch,layer v e xs (by omega),DensePrefixRead.restrict_work xs _ h]

theorem coefficients (h : 9314 ≤ n) : preFold v e (xs.take n) = preFold v e xs := by
  rw [preFold,preFold,previous v e xs (by omega),DensePrefixRead.restrict_absorb xs _ h]

theorem alpha (h : 9316 ≤ n) : foldKey v e (xs.take n) = foldKey v e xs := by
  rw [foldKey,foldKey,coefficients v e xs (by omega),DensePrefixRead.restrict_work xs _ h]

theorem cap (h : 9444 ≤ n) :
    absorb (foldKey v e (xs.take n)) (xs.take n) 9316 128 =
    absorb (foldKey v e xs) xs 9316 128 := by
  rw [alpha v e xs (by omega),DensePrefixRead.restrict_absorb xs _ h]

theorem point (h : 9446 ≤ n) : outside v e (xs.take n) = outside v e xs := by
  rw [outside,outside,cap v e xs (by omega),DensePrefixRead.restrict_work xs _ h]

theorem seed (h : 9452 ≤ n) : querySeed v e (xs.take n) = querySeed v e xs := by
  rw [querySeed,querySeed,point v e xs (by omega),DensePrefixRead.restrict_absorb xs _ h]
#print axioms layer
#print axioms previous
#print axioms coefficients
#print axioms alpha
#print axioms cap
#print axioms point
#print axioms seed

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixCuts
