import NativeWorkAppDenseKeptUpdate

/-!
Recover the received selector premises from the generated pre-update
state, even with trailing work on all four input streams.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptAlignment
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
local notation "dec6" => Host.Tower.decode
noncomputable section

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e data : Words}
    {r : DenseSignal.Result} {w : Nat} {u : Seed} {z : Fold} {p : Receipt}
variable {ref tape calls reads actions : Words} {s : Session} {y : Fold} {c : Cursor}

theorem align (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data)
    (read : Verified (view (columns jobs) v) e ref tape calls reads actions y s)
    (batch : s.batchSeed = r.d) (fold : gamma s.foldSeed = gamma r.s)
    (next : s.next = input jobs v e r w u data c) :
    let x := view (columns jobs) v
    let before := prior jobs a v e concrete
    DenseJobCut.aligned jobs (fun _ => DenseEarlyPoly.args jobs x e r) before.value s ∧
      s.opening.d = (DenseSqueeze.packet concrete w u).delta ∧
      s.opening.x.c.tape = data ++ c.tape := by
  obtain ⟨ys,o,other,step,_⟩ := DenseIssuedStep.verified top eight h
  have same := Option.some.inj (other.symm.trans sent)
  subst ys
  have withTail := DenseKeptUpdate.splice top eight h sent step c
  have upd := read.update
  have recvd := read.receipt
  rw [next,fold] at upd recvd
  have ending := Option.some.inj (upd.symm.trans withTail)
  rw [ending] at recvd
  obtain ⟨win,qu⟩ := DenseIssuedStep.paid h
  obtain ⟨outside,value,raw,last,delta,rest,cut⟩ := DenseKeptTail.fields
    (f := old jobs (view (columns jobs) v) e r) (z := o) (c := c) (data := data) win qu recvd
  rw [DenseIssuedStep.first h] at value
  have known := (DenseIssuedRun.returned (v := v) h).2.2.symm.trans sent
  refine ⟨⟨?_,?_,fold.symm,outside.symm,value.symm,?_,?_⟩,delta,rest⟩
  · rw [DenseFirstRound.targetTable,batch,fold]
    rfl
  · rw [next]; rfl
  · rw [raw,last]
    exact ⟨_,_,_,(DenseSavedCall.recovered (v := v) h).1⟩
  · rw [cut]
    exact known
#print axioms align

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptAlignment
