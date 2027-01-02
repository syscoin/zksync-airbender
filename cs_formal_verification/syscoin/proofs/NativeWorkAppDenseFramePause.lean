import NativeWorkAppDenseFrameJournal

/-!
The worker queries are all ten words wide. Within the worker
constraints and the 31-block query draw, the only possible earlier
visits to the correction input are its 30 eight-word continuations.
Other caller constraints are outside this particular count.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFramePause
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
open DenseSixCells (cells extra)
attribute [local irreducible] DenseFrameJournal.run DenseLinks.links DenseJournal.tables
attribute [local irreducible] DenseSixCells.cells DenseSixCells.extra DensePrefixSets.atQuery
local notation "dec6" => Host.Tower.decode
noncomputable section

theorem length (k : Words) (H : Oracle) : (path H k 31).length = 8 := by
  rw [path,List.length_ofFn]

theorem prior {k : Words} (H : Oracle) (len : k.length = 10)
    {c : Cell} (mem : c ∈ seen (DenseLinks.reads H k 31)) (width : c.1.length = 8) :
    c.1 ∈ DenseLinks.links H k 30 := by
  rw [DenseExposure.seen] at mem
  obtain ⟨a,ha,slot⟩ := mem_biUnion.mp mem
  rw [List.mem_toFinset,DenseLinks.itinerary,List.mem_cons] at ha
  rcases ha with rfl | rest
  · rw [DenseExposure.slots] at slot
    obtain ⟨_,_,rfl⟩ := mem_image.mp slot
    change k.length = 8 at width
    omega
  · obtain ⟨key,hit,rfl⟩ := List.mem_map.mp rest
    rw [DenseExposure.slots] at slot
    obtain ⟨_,_,rfl⟩ := mem_image.mp slot
    exact hit

theorem fresh (js : List Job) (os : List Observation) {k : Words} (H : Oracle)
    (len : k.length = 10) (new : path H k 31 ∉ DenseLinks.links H k 30) :
    extra (path H k 31) (seen (DenseFrameJournal.run js os k 31 H).log) = 6 := by
  apply DenseSixCells.new_count
  apply Finset.disjoint_left.mpr
  intro c here old
  rw [cells] at here
  obtain ⟨i,_,rfl⟩ := mem_image.mp here
  simp only [DenseFrameJournal.run,DenseExposure.append,mem_union] at old
  rcases old with worker | draw
  · rw [expose] at worker
    have ten := DenseDomain.bounded _ _ _ _ worker
    change (path H k 31).length = 10 at ten
    rw [length] at ten
    contradiction
  · exact new (prior H len draw (length k H))

theorem equivalence (js : List Job) (os : List Observation) (k : Words) (n : Nat)
    (G H : Oracle) :
    DenseFrameJournal.run js os k n G = DenseFrameJournal.run js os k n H ↔
      expose js os G = expose js os H ∧ Fits G (DenseLinks.reads H k n) := by
  rw [← DenseLinks.preserve]
  simp only [DenseFrameJournal.run,DenseJournal.Entry.mk.injEq]
  exact and_congr_right fun workers => by rw [workers,List.append_cancel_left_eq]
#print axioms length
#print axioms prior
#print axioms fresh
#print axioms equivalence

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFramePause
