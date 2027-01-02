import NativeWorkAppDenseGenReturn
import NativeWorkAppDenseKeptTransfer

/-!
Discharge the body and header check on the generated path. The
precondition on the received streams remains explicit.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenResult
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
local notation "dec6" => Host.Tower.decode
noncomputable section

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e data : Words}
    {r : DenseSignal.Result} {w : Nat} {u : Seed} {z : Fold} {p : Receipt}
variable {ref tape calls reads actions : Words} {s : Session} {y : Fold} {c : Cursor}

theorem body_ok (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u) :
    matchesBody jobs v e r := by
  obtain ⟨lo,hi,eq⟩ := DenseGenReturn.complete (jobs := jobs) (v := view (columns jobs) v)
    top (DenseBaseComplete.length _ eight) h.ready
  unfold matchesBody DenseKeptWire.body
  simp only [lo,hi,eq,and_self]

theorem projected (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data)
    (read : Verified (view (columns jobs) v) e ref tape calls reads actions y s)
    (same : tape = wire jobs a v e ++ c.tape) :
    s.gkr.layer = r.l ∧ s.lo = 0 ∧ s.hi = 0 ∧
      s.gkr.rest.tape = (DenseKeptWire.frame jobs v e r w u data c).rest.tape := by
  obtain ⟨pre,post⟩ := DenseKeptStreams.cuts (DenseKeptWire.size top eight h)
    (same.trans (DenseKeptWire.whole top eight h sent c))
  obtain ⟨l,b,eq⟩ := DenseGenReturn.complete (jobs := jobs) (v := view (columns jobs) v)
    top (DenseBaseComplete.length _ eight) h.ready
  obtain ⟨lo,hi⟩ := DenseKeptStreams.header pre
    (by unfold DenseKeptWire.body; exact l) (by unfold DenseKeptWire.body; exact b) read
  have prefixEq : tape.take 9294 = (body jobs v e).take 9294 := by
    rw [← pre,List.take_take,Nat.min_self]
  have state := (DensePrefixProject.reconstruct read.front).symm.trans
    (DensePrefixProject.local_to_prefix _ _ prefixEq)
  unfold DenseKeptWire.body at state
  exact ⟨state.trans eq,lo,hi,
    (DenseGkr.checked_prefix (DenseWhir.from_prefix read.front)).2.2.1.trans post⟩

theorem received (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data)
    (read : Verified (view (columns jobs) v) e ref tape calls reads actions y s)
    (same : streams jobs a v e r w u data c tape calls reads actions) :
    s.gkr.layer = r.l ∧
    DenseEarlyPoly.select jobs v e (prior jobs a v e concrete) = DenseWireBase.actual s jobs ∧
    s.opening.d = (DenseSqueeze.packet concrete w u).delta ∧
    s.opening.x.c.tape = data ++ c.tape ∧
    (DenseKeptTransfer.clears s jobs →
      DenseOrdinaryEvent.event jobs a v e concrete) := by
  have link := body_ok top eight h
  obtain ⟨_,delta,tail⟩ := DenseKeptReceived.aligned top eight h sent read link same
  exact ⟨(projected (c := c) top eight h sent read same.1).1,
    (DenseKeptReceived.selector top eight h sent read link same).1,delta,tail,
    DenseKeptTransfer.counted top eight h sent read link same⟩
#print axioms body_ok
#print axioms projected
#print axioms received

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenResult
