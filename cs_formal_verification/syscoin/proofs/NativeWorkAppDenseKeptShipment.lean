import NativeWorkAppDenseKeptTail

/-!
Recover the shipment for the exact generated payload. This supplies
the input needed to replay the first update under a new suffix.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptShipment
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
local notation "dec6" => Host.Tower.decode
noncomputable section

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e data : Words}
    {r : DenseSignal.Result} {w : Nat} {u : Seed} {z : Fold} {p : Receipt}

theorem empty (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result) :
    let c := (old jobs v e r).s.c
    c.tape = [] ∧ c.calls = [] ∧ c.reads = [] ∧ c.actions = [] := by
  unfold old DenseConnection.next DenseSavedCall.start DenseOpening.resume
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem shipped (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data) :
    let q := DenseSqueeze.packet concrete w u
    let f := old jobs (view (columns jobs) v) e r
    DenseShipment.assemble f.cap q.order (q.order.map (DenseSupply.branch (leaves jobs))) {} =
      some data := by
  let c := columns jobs
  let src := view c v
  have cap := DenseBaseComplete.initial c v
  have top' : Masks.TopOK src.tops = true := top
  have len := DenseBaseComplete.length c eight
  have bound : DensePaths.Bound (DenseGather.leafAt c) 20 src.init := by
    change DensePaths.Bound _ _ (view c v).init
    rw [cap]
    exact DenseDepot.bound _
  obtain ⟨other,ok⟩ := DenseTotal.generated bound (DenseGather.valid (DenseSerialFFT.canonical jobs))
    (DenseSqueeze.packet concrete w u)
  have fs := h.fold
  have win := h.outside
  have qu := h.query
  unfold work DenseSavedCall.start mix at fs
  unfold mix at win
  unfold spec mix at qu
  have returns := DenseBaseReturn.complete (v := src) jobs top' len h.ready h.batch fs win qu
  have payload := (DenseBaseTransfer.shipped (v := src) (f := DenseGather.leafAt c)
    cap returns ok).1
  have eq : other = data := Option.some.inj (payload.symm.trans sent)
  subst other
  unfold old DenseConnection.next DenseSavedCall.start DenseOpening.resume
  exact ok
#print axioms empty
#print axioms shipped

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptShipment
