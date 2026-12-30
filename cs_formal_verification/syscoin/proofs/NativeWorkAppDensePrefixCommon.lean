import NativeWorkAppDensePrefixSets

/-!
A single six-word exceptional set works for every admitted suffix,
including different nonces, openings and auxiliary records. The two
authentication alternatives are kept outside the affine conclusion.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixCommon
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
local notation "dec6" => Host.Tower.decode
noncomputable section

def Aligned (s : Session) (jobs : Masks.Jobs) (p : L[X]) (bad : Finset (List Nat)) :=
  agree jobs s.opening ∧ DenseWireBase.actual s jobs = p ∧
    gap (targetTable s jobs) s.post = p.eval (dec6 s.opening.d) ∧
    (DenseKeptTransfer.clears s jobs → DenseShift.sample s.opening.x ∈ bad)

def Result (s : Session) (v : View) (jobs : Masks.Jobs) (p : L[X]) (bad : Finset (List Nat)) :=
  v.init ≠ capOf jobs ∨ conflict jobs s.next (gamma s.foldSeed) s.opening ∨
    Aligned s jobs p bad

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem transfer (h : Verified v e ref tape calls reads actions u s) (jobs : Masks.Jobs) :
    Result s v jobs (DensePrefixForms.affine jobs v e (tape.take 9452))
      (atQuery jobs v e tape) := by
  rcases DenseFirstRound.compare h jobs with cap | clash | ⟨same,eq⟩
  · exact .inl cap
  · exact .inr (.inl clash)
  have poly := (DenseWireBase.aligned h jobs same).trans (DensePrefixForms.third h jobs).symm
  refine .inr (.inr ⟨same,poly,?_,?_⟩)
  · rw [← poly,DenseWireBase.actual]
    exact (DenseWireShift.evaluate (DenseWireShift.base h.receipt) _).symm
  · rintro ⟨early,late⟩
    rw [← DenseFirstRound.balance h] at early
    rcases DenseBaseLoss.loss h jobs early eq with hit | wrong
    · exact DensePrefixSets.at_query h hit
    · exact (wrong (sub_eq_zero.mp late)).elim

theorem common (jobs : Masks.Jobs) (v : View) (e pre : Words) (len : pre.length = 9452) :
    ∃ bad : Finset (List Nat), bad.card ≤ 729 ∧
      ∀ ref suffix calls reads actions u s,
        Verified v e ref (pre ++ suffix) calls reads actions u s →
        s.opening.s.seed = querySeed v e pre ∧
        Result s v jobs (DensePrefixForms.affine jobs v e pre) bad := by
  refine ⟨exceptional 1 (DensePrefixForms.affine jobs v e pre),DensePrefixSets.card 1 _,?_⟩
  intro ref suffix calls reads actions u s h
  have preEq : (pre ++ suffix).take 9452 = pre := by
    rw [← len,List.take_left]
  have key := (DensePrefixQuery.before h).2.2.2.1
  rw [← DensePrefixCuts.seed v e (pre ++ suffix) (le_refl 9452),preEq] at key
  have r := transfer h jobs
  rw [atQuery,preEq] at r
  exact ⟨key,r⟩
#print axioms transfer
#print axioms common

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixCommon
