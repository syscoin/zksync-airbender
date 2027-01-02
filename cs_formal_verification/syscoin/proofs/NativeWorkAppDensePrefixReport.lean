import NativeWorkAppDensePrefixEvents

/-!
The registered standalone reader supplies the owner, challenge words,
trace checks and a single successful session. No premise ties any
received word or auxiliary log to the modeled producer.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixReport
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
attribute [local irreducible] DensePrefixSamples.first DensePrefixSamples.second DensePrefixSamples.third
attribute [local irreducible] DensePrefixSets.atBatch DensePrefixSets.atFold DensePrefixSets.atQuery
open DensePrefixEvents (selected residual)
local notation "dec6" => Host.Tower.decode
noncomputable section

theorem fixed (jobs : Masks.Jobs) (v : View) (e tape : Words) :
    selected jobs v e (tape.take 9454) ↔ selected jobs v e tape := by
  simp only [selected,DensePrefixSamples.first,DensePrefixSamples.second,
    DensePrefixSamples.third,DensePrefixSamples.response,atBatch,atFold,atQuery,
    List.take_take,Nat.min_eq_left (show 9294 ≤ 9454 by decide),
    Nat.min_eq_left (show 9296 ≤ 9454 by decide),Nat.min_eq_left (show 9314 ≤ 9454 by decide),
    Nat.min_eq_left (show 9316 ≤ 9454 by decide),Nat.min_eq_left (show 9452 ≤ 9454 by decide),
    Nat.min_self]

theorem registered {owner e ref tape calls reads actions : Words}
    {startMem eventMem st ev : List NC4.Sparse.Byte}
    (ok : DenseWhir.registered owner e ref tape calls reads actions startMem eventMem st ev = true) :
    ∃ v run u s, owner = image v ∧ Masks.TopOK v.tops = true ∧
      readRun startMem eventMem = some run ∧ checkedDraw (seed v) run startMem eventMem e = true ∧
      e.length = 42 ∧ 9454 ≤ tape.length ∧
      Verified v e ref tape calls reads actions u s ∧
      s.opening.s.seed = querySeed v e (tape.take 9452) ∧
      (s.opening.raw,s.opening.x.seed) = DensePrefixSamples.response v e tape ∧
      DenseShift.sample s.opening.x = DensePrefixSamples.third v e tape ∧
      ∀ jobs, DensePrefixCommon.Result s v jobs (DensePrefixForms.affine jobs v e (tape.take 9452))
          (atQuery jobs v e tape) ∧
        (¬ Weighted.Matches jobs v.tops e 6 ref →
          ∃ a b, DenseGkr.begin? v e ref ⟨0,tape,calls,0,reads,actions⟩ = some a ∧
            DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b ∧
            DenseProduct.standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some s.gkr ∧
            (selected jobs v e (tape.take 9454) ∨ residual jobs v e ref s a b u)) := by
  obtain ⟨v,run,u,s,_,_,img,top,mem,draw,h,_⟩ := DenseWireReport.registered ok
  obtain ⟨_,_,raw,last⟩ := DensePrefixSamples.lanes h
  have key := (DensePrefixQuery.before h).2.2.2.1
  rw [← DensePrefixCuts.seed v e tape (le_refl 9452)] at key
  refine ⟨v,run,u,s,img,top,mem,draw,(tower_words draw).1,(DensePrefixQuery.checked h).1,
    h,key,raw.symm,last.symm,?_⟩
  intro jobs
  refine ⟨DensePrefixCommon.transfer h jobs,?_⟩
  intro diff
  obtain ⟨a,b,front,prod,steps,alt⟩ := DensePrefixEvents.mismatch h top jobs diff
  exact ⟨a,b,front,prod,steps,alt.imp_left (fixed jobs v e tape).mpr⟩
#print axioms fixed
#print axioms registered

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixReport
