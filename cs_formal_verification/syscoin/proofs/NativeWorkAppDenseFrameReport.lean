import NativeWorkAppDenseFrameWitness

/-!
Start from the standalone replay and the segmented worker reader.
The same decoded stream supplies the absolute issue index, all discarded
tickets, and the worker constraints in the table count.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameReport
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
open DenseFrameRate (matching counted samples)
open DensePrefixSets (atQuery)
open DenseBaseError (capOf conflict)
attribute [local irreducible] DenseFrameRate.matching DenseFrameRate.counted DenseFrameRate.samples
attribute [local irreducible] DenseBaseError.capOf DenseBaseError.conflict DenseDomain.restrict
attribute [local irreducible] DenseWorkers.tickets DenseFrameWitness.Account
attribute [local irreducible] DenseFrameRecord.Report
local notation "dec6" => Host.Tower.decode
noncomputable section

theorem complete {v : View} {e ref tape calls reads actions : Words} {f : Fold}
    {js : List Job} {st ev bs : List NC4.Sparse.Byte}
    {r : ObservationWire.Stream} {q : DenseWorkers.State}
    (success : DenseWhir.replay v e ref tape calls reads actions = some f)
    (plan : DenseWorkers.inputs f.s st ev = some js)
    (stream : DenseWorkers.Segments js bs r q)
    (eof : ObservationWire.finish r = true) (done : DenseWorkers.done q r.count = true) :
    let k := DenseFramePath.request v e tape
    ∃ s os rs es j skipped, Verified v e ref tape calls reads actions f s ∧
      ObservationWire.decode bs = some os ∧ EventWire.checkPair st ev = some (rs,es) ∧
      js[4]? = some j ∧ j.key = item v e tape ∧ DenseFrameRecord.Report v e tape rs es j ∧
      DenseOccurrence.Bound js os 4 (DenseFramePath.pre v e tape)
        (tape[9452]?.getD 0) (tape[9453]?.getD 0) 21 ∧
      (expose js os concrete).records = os ∧ 36 ≤ q.issued ∧
      (skipped : Finset Nat).card = q.issued - 36 ∧
      (∀ i, i ∈ skipped ↔ i ∈ ((DenseWorkers.tickets 0 os).map Prod.fst).toFinset ∧
        ¬ DenseWinners.IsWinner js os i) ∧
      (∀ G, Reproduces js os k s G ↔ Fits G (required js os k)) ∧
      (∀ i < 31, ∀ l : Fin 8, s.opening.raw[8*i+l.val]? = some (block concrete k i l)) ∧
      DenseShift.key s.opening.x = path concrete k 31 ∧
      DenseShift.sample s.opening.x = samples concrete k ∧
      ∀ m jobs, DenseFrameWitness.Account m js os k (atQuery jobs v e tape) ∧
        (DenseKeptTransfer.clears s jobs →
          v.init ≠ capOf jobs ∨ conflict jobs s.next (gamma s.foldSeed) s.opening ∨
          DenseDomain.restrict m concrete ∈ counted m js os k concrete (atQuery jobs v e tape)) := by
  obtain ⟨s,h⟩ := DenseReceived.extract success
  obtain ⟨os,decode,steps,_⟩ := DenseWorkers.exact_stream stream eof done
  obtain ⟨rs,es,j,check,slot,key,report⟩ := DenseFrameRecord.fifth h plan
  obtain ⟨enough,sid,_,skipped,card,mem⟩ := DenseWinners.discarded plan steps done
  rw [sid] at card
  refine ⟨s,os,rs,es,j,skipped,h,decode,check,slot,key,report,
    DenseFrameJoined.winner h plan steps done,(DenseControl.recovery plan steps done).1,
    enough,card,mem,DenseFrameJoined.combined h plan steps done,DenseFramePath.words h,
    DenseFramePath.key h,?_,?_⟩
  · rw [samples,DenseFramePath.sample h]
  · exact fun m jobs => ⟨DenseFrameWitness.account m js os jobs v e tape,
      DenseFrameWitness.actual h m js os jobs⟩
#print axioms complete

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameReport
