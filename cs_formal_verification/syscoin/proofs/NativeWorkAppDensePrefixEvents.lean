import NativeWorkAppDensePrefixSamples

/-!
An event expressed solely on the submitted words and comparison
arguments. Preserve the earlier GKR cases and the later recursive
event on the same replay. The alternatives need not be disjoint.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixEvents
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
local notation "dec6" => Host.Tower.decode
noncomputable section

def selected (jobs : Masks.Jobs) (v : View) (e tape : Words) :=
  DensePrefixSamples.first v e tape ∈ atBatch jobs v e tape ∨
  DensePrefixSamples.second v e tape ∈ atFold jobs v e tape ∨
  DensePrefixSamples.third v e tape ∈ atQuery jobs v e tape

def residual (jobs : Masks.Jobs) (v : View) (e ref : Words)
    (s : Session) (a b : DenseGkr.State) (u : Fold) :=
  DenseBatch.Earlier ⟨jobs,v.tops,e⟩ ref a b s.gkr ∨ v.init ≠ capOf jobs ∨
    conflict jobs s.next (gamma s.foldSeed) s.opening ∨
    (agree jobs s.opening ∧ DenseQuadratic.Wrong (targetTable s jobs) s.post ∧
      DenseWireFlow.Event (targetTable s jobs) s.post DenseWhir.schedule.tail u)

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem split {jobs : Masks.Jobs} {a b : DenseGkr.State}
    (h : Verified v e ref tape calls reads actions u s)
    (ev : DenseWireReport.events v e ref s a b jobs u) :
    selected jobs v e tape ∨ residual jobs v e ref s a b u := by
  obtain ⟨one,two,_,three⟩ := DensePrefixSamples.lanes h
  rw [selected,one,two,three]
  rcases ev with earlier | hit | ⟨_,rem,_⟩
  · exact .inr (.inl earlier)
  · exact .inl (.inl (DensePrefixSets.at_batch h hit))
  rcases rem with loss | cap | clash | ⟨same,stop⟩
  · exact .inl (.inr (.inl (DensePrefixSets.at_fold h loss)))
  · exact .inr (.inr (.inl cap))
  · exact .inr (.inr (.inr (.inl clash)))
  rcases stop with root | wrong
  · exact .inl (.inr (.inr (DensePrefixSets.at_query h root)))
  · exact .inr (.inr (.inr (.inr ⟨same,wrong,DenseWireFlow.later h.tail wrong⟩)))

theorem mismatch (h : Verified v e ref tape calls reads actions u s)
    (top : Masks.TopOK v.tops = true) (jobs : Masks.Jobs)
    (diff : ¬ Weighted.Matches jobs v.tops e 6 ref) :
    ∃ a b, DenseGkr.begin? v e ref ⟨0,tape,calls,0,reads,actions⟩ = some a ∧
      DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b ∧
      DenseProduct.standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some s.gkr ∧
      (selected jobs v e tape ∨ residual jobs v e ref s a b u) := by
  obtain ⟨a,b,start,prod,steps,ev⟩ := DenseWireReport.discrepancy h top jobs diff
  exact ⟨a,b,start,prod,steps,split h ev⟩
#print axioms split
#print axioms mismatch

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixEvents
