import NativeWorkAppDenseFrameRate

/-!
Place the actual ordinary hash restriction in the same finite
population. Membership provides no probability law for that fixed
function. Keep a previous input visit as an explicit alternative.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameWitness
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
local notation "dec6" => Host.Tower.decode
noncomputable section

theorem included (m : Nat) (js : List Job) (os : List Observation) {k : Words}
    (len : k.length = 10) (H : Oracle) :
    DenseDomain.restrict m H ∈ matching m js os k H := by
  have ok := DenseFrameJournal.checked js os len m 31
  rw [matching,DenseJournal.tables,mem_filter,DenseJournal.agrees ok]
  refine ⟨mem_univ _,?_⟩
  rintro ⟨key,i⟩ mem
  have size := DenseDomain.mem_iff.mp (ok.bound H mem)
  change H key i = oracle (DenseDomain.restrict m H) key i
  rw [DenseDomain.restrict_read H size]

theorem iff_hit (m : Nat) (js : List Job) (os : List Observation) {k : Words}
    (len : k.length = 10) (H : Oracle) (bad : Finset (List Nat)) :
    DenseDomain.restrict m H ∈ counted m js os k H bad ↔ samples H k ∈ bad := by
  have yes := included m js os len H
  rw [counted,mem_filter,and_iff_right yes,samples,samples,DenseFrameRate.path_eq yes,
    DenseSixCells.value,DenseSixCells.value,
    DenseDomain.restrict_read H (show (path H k 31).length ≤ m+10 by
      rw [DenseFramePause.length]; omega)]

def Account (m : Nat) (js : List Job) (os : List Observation) (k : Words)
    (bad : Finset (List Nat)) :=
  let den := matching m js os k concrete
  let num := counted m js os k concrete bad
  0 < den.card ∧ (path concrete k 31 ∈ DenseLinks.links concrete k 30 ∨
    num.card * 2^192 ≤ 729 * den.card)

theorem account (m : Nat) (js : List Job) (os : List Observation) (jobs : Masks.Jobs)
    (v : View) (e tape : Words) :
    Account m js os (DenseFramePath.request v e tape) (atQuery jobs v e tape) := by
  have len := DenseFrameJournal.width v e tape
  refine ⟨DenseFrameRate.live m js os concrete len,?_⟩
  apply or_iff_not_imp_left.mpr
  intro new
  exact (DenseFrameRate.price m js os concrete len new _).trans
    (Nat.mul_le_mul_right _ (DensePrefixSets.sizes jobs v e tape).2.2)

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem actual (h : Verified v e ref tape calls reads actions u s)
    (m : Nat) (js : List Job) (os : List Observation) (jobs : Masks.Jobs)
    (loss : DenseKeptTransfer.clears s jobs) :
    v.init ≠ capOf jobs ∨ conflict jobs s.next (gamma s.foldSeed) s.opening ∨
      DenseDomain.restrict m concrete ∈ counted m js os (DenseFramePath.request v e tape)
        concrete (atQuery jobs v e tape) := by
  rcases DensePrefixCommon.transfer h jobs with cap | clash | link
  · exact .inl cap
  · exact .inr (.inl clash)
  refine .inr (.inr ?_)
  rw [iff_hit m js os (DenseFrameJournal.width v e tape),samples,← DenseFramePath.sample h]
  exact link.2.2.2 loss
#print axioms included
#print axioms iff_hit
#print axioms account
#print axioms actual

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameWitness
