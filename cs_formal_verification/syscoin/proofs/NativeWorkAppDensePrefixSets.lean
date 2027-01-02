import NativeWorkAppDensePrefixForms

/-!
Finite sets of raw challenge words, computed without using a winning
nonce or filtering by acceptance. An absent discrepancy needs no set
of roots. Bounds refer to one fixed polynomial, not to a distribution
of winning nonces.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixSets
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
local notation "dec6" => Host.Tower.decode
noncomputable section

def exceptional (n : Nat) (p : L[X]) : Finset (List Nat) :=
  if p ≠ 0 ∧ p.natDegree ≤ n then hits p else ∅

theorem card (n : Nat) (p : L[X]) : (exceptional n p).card ≤ 729 * n := by
  unfold exceptional
  split
  · rename_i ok
    exact (mass_le p ok.1).trans (Nat.mul_le_mul_left 729 ok.2)
  · simp

theorem member {p : L[X]} {n : Nat} {d : Seed} (h : DenseBatch.RootHit p n d) :
    NativeSampler.words (DenseBatch.rawLane d) ∈ exceptional n p := by
  rw [exceptional,ite_eq_left ⟨h.1,h.2.1⟩]
  exact h.2.2.1

def atBatch (jobs : Masks.Jobs) (v : View) (e xs : Words) :=
  exceptional 31 (initial jobs v e (xs.take 9294))

def atFold (jobs : Masks.Jobs) (v : View) (e xs : Words) :=
  exceptional 2 (DensePrefixForms.quadratic jobs v e (xs.take 9314))

def atQuery (jobs : Masks.Jobs) (v : View) (e xs : Words) :=
  exceptional 1 (DensePrefixForms.affine jobs v e (xs.take 9452))

theorem sizes (jobs : Masks.Jobs) (v : View) (e xs : Words) :
    (atBatch jobs v e xs).card ≤ 22599 ∧ (atFold jobs v e xs).card ≤ 1458 ∧
      (atQuery jobs v e xs).card ≤ 729 :=
  ⟨card 31 _,card 2 _,card 1 _⟩

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}
variable {jobs : Masks.Jobs}

theorem at_batch (h : Verified v e ref tape calls reads actions u s)
    (hit : DenseBatch.RootHit (DenseBatch.gap jobs s.gkr) 31 s.batchSeed) :
    NativeSampler.words (DenseBatch.rawLane s.batchSeed) ∈ atBatch jobs v e tape := by
  rw [atBatch,DensePrefixForms.first h]
  exact member hit

theorem at_fold (h : Verified v e ref tape calls reads actions u s)
    (hit : DenseBatch.RootHit (DenseFirstRound.quadratic s jobs) 2 s.foldSeed) :
    NativeSampler.words (DenseBatch.rawLane s.foldSeed) ∈ atFold jobs v e tape := by
  rw [atFold,DensePrefixForms.second h jobs (le_refl _)]
  exact member hit

theorem at_query (h : Verified v e ref tape calls reads actions u s)
    (hit : DenseBaseLoss.hit s jobs) :
    DenseShift.sample s.opening.x ∈ atQuery jobs v e tape := by
  rw [atQuery,DensePrefixForms.third h,exceptional,ite_eq_left ⟨hit.1,hit.2.1⟩]
  exact hit.2.2.1
#print axioms card
#print axioms member
#print axioms sizes
#print axioms at_batch
#print axioms at_fold
#print axioms at_query

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixSets
