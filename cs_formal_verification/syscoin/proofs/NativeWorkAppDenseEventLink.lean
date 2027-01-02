import NativeWorkAppDenseReplaySet

/-!
On the modeled concrete call, the transition counted by the
ordinary-table experiment is exactly a nonzero incoming discrepancy
followed by zero after a generated, recorded base update. This is a
pointwise identity. It gives no distribution for the fixed hash.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEventLink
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
open DenseIssuedStep (call)
open DenseOrdinaryEvent (event)
attribute [local irreducible] DenseAffineBase.gap DenseEarlyPoly.select DenseIssuedRun.run
attribute [local irreducible] DenseIssuedStep.call DenseEarlyPoly.old DenseOrdinaryEvent.after
local notation "dec6" => Host.Tower.decode
noncomputable section

def transition (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) :=
  ∃ r w u data z p,
    Success jobs a (view (columns jobs) v) e concrete r w u ∧
    (DenseIssuedRun.run jobs a v e concrete).value.payload = some data ∧
    (let f := call jobs v e r w u data
     let t := DenseLinkedStep.rows jobs r
     DenseWhir.update base f [gamma r.s] = some z ∧ Recorded f z (gamma r.s) p ∧
     z.s.c.tape = [] ∧ DenseAffineBase.gap t f ≠ 0 ∧ DenseAffineBase.gap t z = 0)

theorem initial (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result)
    (w : Nat) (u : Seed) (data : Words) :
    let t := DenseLinkedStep.rows jobs r
    DenseAffineBase.gap t (call jobs v e r w u data) =
      DenseOrdinaryEvent.incoming jobs (DenseSavedCall.source jobs v concrete) e r := by
  unfold DenseOrdinaryEvent.incoming DenseIssuedStep.call DenseReadGate.entry DenseAffineBase.gap
  rfl

variable {v : View} {jobs : Masks.Jobs} {a : Policy} {e : Words} {r : DenseSignal.Result}
    {w : Nat} {u : Seed} {data : Words} {z : Fold} {p : Receipt}

theorem final_gap (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (payload : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data)
    (recorded : Recorded (call jobs v e r w u data) z (gamma r.s) p)
    (done : z.s.c.tape = []) :
    DenseAffineBase.gap (DenseLinkedStep.rows jobs r) z =
      DenseOrdinaryEvent.after jobs a v e concrete r (DenseSqueeze.packet concrete w u) := by
  have eq := (DenseLinkedStep.linked h payload recorded done).2.2.2.2.2
  exact eq.symm.trans (DenseOrdinaryEvent.relation (v := v) h).2

theorem counted (h : transition jobs a v e) :
    event jobs a v e concrete := by
  obtain ⟨r,w,u,data,z,p,ok,payload,_,recorded,done,bad,hit⟩ := h
  rw [initial] at bad
  rw [final_gap ok payload recorded done] at hit
  exact ⟨r,w,u,ok,bad,hit⟩

theorem actual (jobs : Masks.Jobs) (a : Policy) (e : Words)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8) :
    event jobs a v e concrete ↔ transition jobs a v e := by
  refine ⟨?_,counted⟩
  rintro ⟨r,w,u,ok,bad,hit⟩
  have h : Success jobs a (view (columns jobs) v) e concrete r w u := ok
  obtain ⟨data,z,payload,step,done,_⟩ := DenseIssuedStep.verified top eight h
  obtain ⟨p,recorded⟩ := DenseBaseError.recorded step
  refine ⟨r,w,u,data,z,p,h,payload,step,recorded,done,?_,?_⟩
  · rw [initial]
    exact bad
  · rw [final_gap h payload recorded done]
    exact hit
#print axioms initial
#print axioms final_gap
#print axioms counted
#print axioms actual

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEventLink
