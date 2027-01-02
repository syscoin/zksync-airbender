import NativeWorkAppDenseFrameJoined

/-!
Condition on the recorded worker controls and one submitted request.
Counterfactual tables run the worker controller anew and follow their
own links. The log combines constraints from both computations.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameJournal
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
open Blocks.Concrete
open CPU.Bridge.Sequence
open DenseWhir (Work)
attribute [local irreducible] DenseWhir.recordOK DenseWhir.registered DenseShift.finish
attribute [local irreducible] DenseWhir.begin? DenseWhir.fresh DenseWhir.schedule
attribute [local irreducible] DenseWhir.round DenseWhir.checkedLayer
open DenseFrameSlot (item)
open DenseDispatch (Oracle concrete)
open DenseLinks (rootInput block path)
open Observed (Observation)
open DenseWorkers (Job)
attribute [local irreducible] DenseLinks.path DenseLinks.block DenseFrameSlot.item
attribute [local irreducible] DensePrefixSamples.response DenseShift.sample Statement.advance
open DenseFramePath (request)
open DenseDriver (Fits)
attribute [local irreducible] DenseFramePath.request DenseLinks.reads DenseDriver.Fits
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done DenseWorkers.advance
attribute [local irreducible] DenseSixCells.value DenseOccurrence.Bound DenseWhir.finished
open DenseControl (expose)
attribute [local irreducible] DenseControl.expose DenseControl.bill DenseFrameFits.Same
attribute [local irreducible] DenseDriver.drive ObservationWire.decode DenseWinners.IsWinner
attribute [local irreducible] DensePrefixEvents.selected DensePrefixEvents.residual
open DenseExposure (seen Cell)
open DenseDomain (oracle domain)
open DenseControl (controls)
open DenseFrameJoined (Reproduces required)
open scoped Classical
open Finset
attribute [local irreducible] Fintype.card DenseExposure.seen DenseDomain.domain
attribute [local irreducible] DenseFrameJoined.required DenseFrameJoined.Reproduces
local notation "dec6" => Host.Tower.decode
def run (js : List Job) (os : List Observation) (k : Words) (n : Nat) :
    DenseJournal.Call DenseDriver.Result := fun H =>
  let worker := expose js os H
  ⟨worker,worker.reads ++ DenseLinks.reads H k n⟩

theorem bounded {k : Words} {m n : Nat} (len : k.length = 10) (H : Oracle)
    {c : Cell} (mem : c ∈ seen (DenseLinks.reads H k n)) : c ∈ domain m := by
  rw [DenseExposure.seen] at mem
  obtain ⟨a,ha,hit⟩ := mem_biUnion.mp mem
  rw [List.mem_toFinset,DenseLinks.reads,List.mem_map] at ha
  obtain ⟨i,_,rfl⟩ := ha
  rw [DenseExposure.slots] at hit
  obtain ⟨j,_,rfl⟩ := mem_image.mp hit
  apply DenseDomain.mem_iff.mpr
  cases i with
  | zero => rw [path,len]; omega
  | succ i => rw [path,List.length_ofFn]; omega

theorem checked (js : List Job) (os : List Observation) {k : Words} (len : k.length = 10)
    (m n : Nat) : DenseJournal.Checked m (run js os k n) := by
  constructor
  · intro H
    apply (DenseDriver.appended ..).mpr
    refine ⟨?_,DenseLinks.sound H k n⟩
    rw [expose,DenseDriver.drive]
    exact DenseDriver.faithful ..
  · intro H G ok
    obtain ⟨w,chain⟩ := (DenseDriver.appended ..).mp ok
    have eq : expose js os G = expose js os H := by
      rw [expose] at w
      rw [expose,expose]
      exact (DenseDriver.cells _ _ H G).mp w
    simp only [run,eq,DenseLinks.preserve.mpr chain]
  · intro H c mem
    simp only [run,DenseExposure.append,mem_union] at mem
    rcases mem with key | branch
    · rw [expose] at key
      have len := DenseDomain.bounded _ _ _ c key
      rcases c with ⟨x,i⟩
      apply DenseDomain.mem_iff.mpr
      change x.length = 10 at len
      omega
    · exact bounded len H branch

theorem width (v : View) (e tape : Words) : (DenseFramePath.request v e tape).length = 10 := by
  simp [DenseFramePath.request,rootInput]
#print axioms bounded
#print axioms checked
#print axioms width

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameJournal
