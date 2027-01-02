import NativeWorkAppDenseKeptStreams
import NativeWorkAppDenseKeptAlignment

/-!
Connect pre-answer selection to the first received correction from
explicit checks on the generated body and input streams. The next
fold, worker draws and intermediate verifier fields are derived.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptReceived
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

theorem retained (f : Fold) (t : Col) (i : Nat) (b : Seed) (q : DenseSqueeze.Packet)
    (u : Seed) (data : Words) (c : Cursor) :
    relay f (enter f t i b q u data c).s.c = enter f t i b q u data c := by
  rfl

theorem aligned (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data)
    (read : Verified (view (columns jobs) v) e ref tape calls reads actions y s)
    (link : matchesBody jobs v e r)
    (same : streams jobs a v e r w u data c tape calls reads actions) :
    let x := view (columns jobs) v
    let before := prior jobs a v e concrete
    DenseJobCut.aligned jobs (fun _ => DenseEarlyPoly.args jobs x e r) before.value s ∧
      s.opening.d = (DenseSqueeze.packet concrete w u).delta ∧
      s.opening.x.c.tape = data ++ c.tape := by
  obtain ⟨lo,hi,ok⟩ := DenseKeptStreams.lifted top eight h sent read link same
  obtain ⟨batch,draw,state⟩ := DenseKeptFold.agree top eight h read lo hi
    (c := (input jobs v e r w u data c).s.c) ok
  have sameFold : s.next = input jobs v e r w u data c := by
    rw [state]
    unfold DenseKeptUpdate.input
    exact retained ..
  exact DenseKeptAlignment.align top eight h sent read batch draw sameFold

theorem pick {q : DenseJournal.Entry Stage} (hit : DenseSignal.get (jobs 6) v e q = some r) :
    DenseEarlyPoly.select jobs v e q =
      DenseJobCut.pick jobs (fun _ => DenseEarlyPoly.args jobs
        (DenseBaseCall.input v q.value.image) e r) q := by
  unfold DenseEarlyPoly.select
  rw [hit]

theorem chosen (h : Success jobs a (view (columns jobs) v) e concrete r w u) :
    let q := prior jobs a v e concrete
    DenseEarlyPoly.select jobs v e q =
      DenseJobCut.pick jobs (fun _ => DenseEarlyPoly.args jobs (view (columns jobs) v) e r) q := by
  have eq := pick (jobs := jobs) (DenseSavedCall.recovered (v := v) h).2
  rw [DenseEarlyPoly.image] at eq
  exact eq

theorem selector (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data)
    (read : Verified (view (columns jobs) v) e ref tape calls reads actions y s)
    (link : matchesBody jobs v e r)
    (same : streams jobs a v e r w u data c tape calls reads actions) :
    let sel := DenseEarlyPoly.select jobs v e (prior jobs a v e concrete)
    sel = DenseWireBase.actual s jobs ∧
    sel.eval 0 = gap (targetTable s jobs) s.next ∧
    sel.eval (dec6 (DenseSqueeze.packet concrete w u).delta) = gap (targetTable s jobs) s.post := by
  obtain ⟨link',draw,_⟩ := aligned top eight h sent read link same
  have sel := (chosen h).trans (DenseJobCut.selection (q := prior jobs a v e concrete) link')
  dsimp only
  refine ⟨sel,?_,?_⟩
  · rw [sel,DenseWireBase.actual,DenseWireShift.round_trip (DenseWireShift.base read.receipt)]
    exact (DenseQueryError.endpoints ..).1
  · rw [sel,← draw]
    exact DenseWireShift.evaluate (DenseWireShift.base read.receipt) _
#print axioms retained
#print axioms aligned
#print axioms pick
#print axioms chosen
#print axioms selector

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptReceived
