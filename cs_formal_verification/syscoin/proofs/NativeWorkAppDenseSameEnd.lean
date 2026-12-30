import NativeWorkAppDenseSameResult

/-!
For an issued packet and any matching proof prefix, recover the
actual first correction from any successful six-round replay.
The auxiliary lists are universally quantified, and their checks
remain part of the successful replay premise.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSameEnd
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

theorem received {pkt : DenseSqueeze.Packet}
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (issued : DenseAnswerCut.issued (DenseIssuedRun.run jobs a v e concrete).value = some pkt) :
    ∃ r w u data, Success jobs a (view (columns jobs) v) e concrete r w u ∧
      pkt = DenseSqueeze.packet concrete w u ∧
      (DenseIssuedRun.run jobs a v e concrete).value.payload = some data ∧
      ∀ ref suffix calls reads actions y,
      let t := wire jobs a v e ++ suffix
      DenseWhir.replay (view (columns jobs) v) e ref t calls reads actions = some y →
      ∃ s, Verified (view (columns jobs) v) e ref t calls reads actions y s ∧
        s.gkr.layer = r.l ∧ s.lo = 0 ∧ s.hi = 0 ∧
        DenseEarlyPoly.select jobs v e (prior jobs a v e concrete) = DenseWireBase.actual s jobs ∧
        s.opening.d = pkt.delta ∧ s.opening.x.c.tape = data ++ suffix ∧
        s.post.s.c.tape = suffix ∧
        (DenseKeptTransfer.clears s jobs → DenseOrdinaryEvent.event jobs a v e concrete) := by
  obtain ⟨r,w,u,ok,rfl⟩ := DenseIssuedRun.iff_issued.mp issued
  have h : Success jobs a (view (columns jobs) v) e concrete r w u := ok
  obtain ⟨data,z,sent,_⟩ := DenseIssuedStep.verified top eight h
  refine ⟨r,w,u,data,h,rfl,sent,?_⟩
  intro ref suffix calls reads actions y t read
  obtain ⟨s,checked⟩ := DenseReceived.extract read
  let c : Cursor := {blank with tape := suffix}
  obtain ⟨layer,lo,hi,_⟩ := DenseGenResult.projected (c := c) top eight h sent checked rfl
  exact ⟨s,checked,layer,lo,hi,DenseSameResult.transfer (c := c) top eight h sent checked rfl⟩
#print axioms received

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSameEnd
