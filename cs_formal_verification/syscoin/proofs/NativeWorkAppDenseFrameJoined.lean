import NativeWorkAppDenseFrameFits

/-!
Compare the worker replay and the verifier's first query on the
same ordinary table. The worker bill includes partial reads of
discarded candidates. The verifier adds its 31 draw blocks and the
full next digest. List concatenation here specifies simultaneous
agreement, not a proposed interleaving of the two logs.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameJoined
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
local notation "dec6" => Host.Tower.decode
def required (js : List Job) (os : List Observation) (k : Words) :=
  os.flatMap (DenseControl.bill js) ++ DenseLinks.reads concrete k 32

def Reproduces (js : List Job) (os : List Observation) (k : Words) (s : Session) (G : Oracle) :=
  expose js os G = expose js os concrete ∧ DenseFrameFits.Same G k s

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}
variable {js : List Job} {st ev : List NC4.Sparse.Byte} {os : List Observation}
    {q : DenseWorkers.State} {n : Nat}

theorem combined (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some q)
    (finish : DenseWorkers.done q n = true) (G : Oracle) :
    Reproduces js os (DenseFramePath.request v e tape) s G ↔
      Fits G (required js os (DenseFramePath.request v e tape)) := by
  rw [Reproduces,DenseControl.precisely plan steps finish G,DenseFrameFits.matches_iff h G,
    required,Fits,Fits,Fits]
  simp only [List.mem_append,or_imp,forall_and]

theorem winner (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some q)
    (finish : DenseWorkers.done q n = true) :
    DenseOccurrence.Bound js os 4 (DenseFramePath.pre v e tape)
      (tape[9452]?.getD 0) (tape[9453]?.getD 0) 21 := by
  apply DenseOccurrence.bind_at plan steps finish
  have slot := DenseFrameSlot.fifth h
  rw [item] at slot
  exact slot
#print axioms combined
#print axioms winner

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameJoined
