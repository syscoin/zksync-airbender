import NativeWorkAppDensePrefixCommon

/-!
The batch and fold samples skip the work word. The correction uses
the first six words of the ordinary digest after all query blocks.
Link each lane to its own proof slice, in the accepted replay.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixSamples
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
open Polynomial
open scoped Classical
attribute [local irreducible] DenseBatch.mix DenseBaseEval.table DenseQuadratic.line
attribute [local irreducible] DenseWhir.begin? DenseWhir.fresh DenseAffineBase.discrepancy
open DensePrefixForms (initial quadratic affine)
open NativeSampler.Residue.PolynomialMass (hits mass_le)
open DenseBaseError (capOf conflict agree)
open DenseFirstRound (targetTable)
open DenseAffineBase (gap)
attribute [local irreducible] DensePrefixForms.initial DensePrefixForms.quadratic DensePrefixForms.affine
attribute [local irreducible] NativeSampler.support DenseShift.sample DenseWireBase.actual
attribute [local irreducible] DenseFirstRound.targetTable DenseBaseError.conflict DenseBaseError.capOf
open DensePrefixSets (exceptional atBatch atFold atQuery)
attribute [local irreducible] DensePrefixSets.exceptional DenseBaseLoss.line
attribute [local irreducible] DenseFirstRound.atFold DenseFirstRound.outside
open Blocks.Concrete
open CPU.Bridge.Sequence
attribute [local irreducible] DenseWhir.schedule DenseWhir.registered
attribute [local irreducible] DenseBatch.Earlier DenseGkr.begin? DenseProduct.products
attribute [local irreducible] DenseWhir.checkedLayer DenseGkr.runLayer DenseProduct.standards
attribute [local irreducible] DenseWhir.round DenseBatch.rawLane
local notation "dec6" => Host.Tower.decode
def first (v : View) (e xs : Words) :=
  NativeSampler.words (DenseBatch.rawLane (DensePrefixFold.batch v e (xs.take 9296)))

def second (v : View) (e xs : Words) :=
  NativeSampler.words (DenseBatch.rawLane (foldKey v e (xs.take 9316)))

def response (v : View) (e xs : Words) :=
  let key := work (querySeed v e (xs.take 9452)) (xs.take 9454) 9452
  Gkr.draw Blake.hashes key 31

def third (v : View) (e xs : Words) :=
  let digest := Blake.hashes.hash (List.ofFn (response v e xs).2)
  NativeSampler.words (Gkr.Local.firstSix digest)

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem lanes (h : Verified v e ref tape calls reads actions u s) :
    first v e tape = NativeSampler.words (DenseBatch.rawLane s.batchSeed) ∧
    second v e tape = NativeSampler.words (DenseBatch.rawLane s.foldSeed) ∧
    response v e tape = (s.opening.raw,s.opening.x.seed) ∧
    third v e tape = DenseShift.sample s.opening.x := by
  have gate : response v e tape = (s.opening.raw,s.opening.x.seed) := by
    unfold response
    rw [DensePrefixCuts.seed v e tape (le_refl 9452),
      DensePrefixRead.restrict_work tape _ (le_refl 9454)]
    exact (DensePrefixQuery.checked h).2.2.2.symm
  refine ⟨?_,?_,gate,?_⟩
  · rw [first,DensePrefixCuts.previous v e tape (le_refl _),← (DensePrefixFold.batch_at h).1]
  · rw [second,DensePrefixCuts.alpha v e tape (le_refl _),← (DensePrefixFold.folded h).2.1]
  · rw [third,gate,DenseShift.sample]
    rfl
#print axioms lanes

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixSamples
