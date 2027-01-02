import NativeWorkAppDenseSameAligned

/-!
Bind the first received polynomial to the selector fixed before
the last ordinary reply. No agreement premise on the three logs
or the intermediate states is needed.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSameResult
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open Blocks.Concrete
open DenseDispatch (Oracle concrete)
open DenseJournal (search nextCall)
open DenseContest (Policy)
open DenseHarvest (answer)
open DenseBeforeFresh (Stage pause)
open DenseProposal (produce blank packet)
open DenseOpening (resume)
open DenseWhir (Fold)
open DenseBatch (gamma)
open DenseHandoff (task dest out)
open DenseBoundary (base)
open DenseAffineBase (leaves)
open DenseSerialFFT (columns)
open DenseBaseComplete (view)
open DenseJobCut (prior bytes)
open DenseVectors (Col)
open scoped Classical
attribute [local irreducible] DenseLaunch.gkr DenseConnection.next DenseDepot.build
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseOutside.value
attribute [local irreducible] DenseWhir.update DenseWhir.ordered DenseBaseCall.run
attribute [local irreducible] DenseContest.search DenseBranches.make Gkr.draw
attribute [local irreducible] DenseSerialFFT.columns DenseOpening.resume DenseMixing.mix
attribute [local irreducible] DenseWireShift.fromWire DenseWhir.gate DenseWhir.commit DenseWhir.fresh
open DenseSavedCall (Success mix start spec)
open DenseJobCut (Comparison)
open DenseFreshMass (Selector)
open DenseBaseError (Recorded Receipt)
open DenseReadGate (entry)
open Polynomial
attribute [local irreducible] Host.Tower.decode DenseSignal.get DenseBeforeFresh.pause
attribute [local irreducible] DenseBeforeFresh.before
attribute [local irreducible] DenseSqueeze.packet DenseBaseEval.table
open DenseEarlyPoly (old)
open DenseSavedCall (work)
open DenseIssuedRun (run)
open DenseGkr (Cursor)
open DenseContinuation (relay)
open DenseLanding (loadTail)
open DenseSplice (enter)
open DenseIssuedStep (call)
attribute [local irreducible] DenseShift.context DenseWhir.opens DenseWhir.digest DensePaths.node
attribute [local irreducible] DenseGather.leafAt DenseSupply.branch DenseShipment.assemble
open DenseKeptUpdate (input)
open DenseReceived (Verified Session)
attribute [local irreducible] DenseAffineBase.gap
open DenseKeptPort (port)
open DensePrefixOnly (recover)
attribute [local irreducible] DenseWhir.front DensePrefixOnly.recover DenseAbsorbs.prefixRun
attribute [local irreducible] DenseKeptUpdate.input DenseEarlyPoly.select DenseEarlyPoly.old
open DenseKeptWire (wire body frame)
attribute [local irreducible] DenseKeptWire.body DenseKeptWire.wire
open DenseKeptStreams (matchesBody streams)
open DenseFirstRound (targetTable)
open DenseAffineBase (gap)
open DenseEarlyPoly (select)
attribute [local irreducible] DenseOrdinaryEvent.after DenseEarlyPoly.poly DenseIssuedRun.run
open DenseSameRead (Same Alike)
attribute [local irreducible] DenseWhir.begin? DenseWhir.foldOne DenseWireShift.cut
attribute [local irreducible] DenseKeptWire.frame DenseKeptPort.stage
local notation "dec6" => Host.Tower.decode
noncomputable section

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e data : Words}
    {r : DenseSignal.Result} {w : Nat} {u : Seed} {z : Fold} {p : Receipt}
variable {ref tape calls reads actions : Words} {s : Session} {y : Fold} {c : Cursor}

theorem transfer (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data)
    (read : Verified (view (columns jobs) v) e ref tape calls reads actions y s)
    (pre : tape = wire jobs a v e ++ c.tape) :
    DenseEarlyPoly.select jobs v e (prior jobs a v e concrete) = DenseWireBase.actual s jobs ∧
      s.opening.d = (DenseSqueeze.packet concrete w u).delta ∧
      s.opening.x.c.tape = data ++ c.tape ∧ s.post.s.c.tape = c.tape ∧
      (DenseKeptTransfer.clears s jobs → DenseOrdinaryEvent.event jobs a v e concrete) := by
  obtain ⟨link,draw,bytes,tail⟩ := DenseSameAligned.aligned (c := c) top eight h sent read pre
  have sel := (DenseKeptReceived.chosen h).trans
    (DenseJobCut.selection (q := prior jobs a v e concrete) link)
  refine ⟨sel,draw,bytes,tail,?_⟩
  rintro ⟨bad,hit⟩
  refine ⟨r,w,u,h,?_,?_⟩
  · have early := (DenseOrdinaryEvent.relation (v := v) h).1
    rw [sel,DenseWireBase.actual,
      DenseWireShift.round_trip (DenseWireShift.base read.receipt),
      (DenseQueryError.endpoints ..).1] at early
    exact fun eq => bad (early.trans eq)
  · have late := (DenseOrdinaryEvent.relation (v := v) h).2
    rw [sel,← draw,DenseWireBase.actual,
      DenseWireShift.evaluate (DenseWireShift.base read.receipt)] at late
    exact late.symm.trans hit
#print axioms transfer

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSameResult
