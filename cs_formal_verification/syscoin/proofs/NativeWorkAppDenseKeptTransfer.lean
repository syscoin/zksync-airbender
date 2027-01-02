import NativeWorkAppDenseKeptReceived

/-!
Transfer from a generated body with a real trailing schedule to the
previously defined event. This is a pointwise result for the concrete
oracle. It does not compare the fixed oracle to a table distribution.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptTransfer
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

def clears (s : Session) (jobs : Masks.Jobs) :=
  gap (targetTable s jobs) s.next ≠ 0 ∧ gap (targetTable s jobs) s.post = 0

theorem equivalent (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data)
    (read : Verified (view (columns jobs) v) e ref tape calls reads actions y s)
    (link : matchesBody jobs v e r)
    (same : streams jobs a v e r w u data c tape calls reads actions) :
    clears s jobs ↔
      DenseOrdinaryEvent.incoming jobs (view (columns jobs) v) e r ≠ 0 ∧
      DenseOrdinaryEvent.after jobs a v e concrete r (DenseSqueeze.packet concrete w u) = 0 := by
  obtain ⟨_,start,finish⟩ := DenseKeptReceived.selector top eight h sent read link same
  obtain ⟨left,right⟩ := DenseOrdinaryEvent.relation (v := v) h
  rw [clears,← start,← finish,left,right]
  rfl

theorem counted (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data)
    (read : Verified (view (columns jobs) v) e ref tape calls reads actions y s)
    (link : matchesBody jobs v e r)
    (same : streams jobs a v e r w u data c tape calls reads actions)
    (bad : clears s jobs) : DenseOrdinaryEvent.event jobs a v e concrete := by
  exact ⟨r,w,u,h,(equivalent top eight h sent read link same).mp bad⟩

theorem replay (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data)
    (read : DenseWhir.replay (view (columns jobs) v) e ref tape calls reads actions = some y)
    (link : matchesBody jobs v e r)
    (same : streams jobs a v e r w u data c tape calls reads actions) :
    ∃ t, Verified (view (columns jobs) v) e ref tape calls reads actions y t ∧
      (clears t jobs → DenseOrdinaryEvent.event jobs a v e concrete) ∧
      DenseEarlyPoly.select jobs v e (prior jobs a v e concrete) = DenseWireBase.actual t jobs ∧
      t.opening.d = (DenseSqueeze.packet concrete w u).delta ∧
      t.opening.x.c.tape = data ++ c.tape := by
  obtain ⟨t,verified⟩ := DenseReceived.extract read
  exact ⟨t,verified,counted top eight h sent verified link same,
    (DenseKeptReceived.selector top eight h sent verified link same).1,
    (DenseKeptReceived.aligned top eight h sent verified link same).2⟩
#print axioms equivalent
#print axioms counted
#print axioms replay

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptTransfer
