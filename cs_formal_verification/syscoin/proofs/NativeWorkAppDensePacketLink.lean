import NativeWorkAppDenseLinkedStep

/-!
End-to-end link for the first correction of a returned base packet
in the modeled serial job. There are no worker success, preselection,
opening alignment or verifier success premises. The input is still
the modeled caller and the scope ends at the first update.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePacketLink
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
open DenseLinkedStep (rows)
open DenseWireShift (received)
attribute [local irreducible] DenseShift.context DenseAffineBase.gap DenseEarlyPoly.select
attribute [local irreducible] DenseIssuedRun.run DenseIssuedStep.call DenseEarlyPoly.old
local notation "dec6" => Host.Tower.decode
noncomputable section

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e : Words}
    {pkt : DenseSqueeze.Packet}

theorem base (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (issued : DenseAnswerCut.issued (DenseIssuedRun.run jobs a v e concrete).value = some pkt) :
    let ret := DenseIssuedRun.run jobs a v e concrete
    let q := prior jobs a v e concrete
    let sel := DenseEarlyPoly.select jobs v e q
    ∃ r w u data z p,
      Success jobs a (view (columns jobs) v) e concrete r w u ∧
      pkt = DenseSqueeze.packet concrete w u ∧
      DenseSignal.get (jobs 6) v e q = some r ∧
      ret.log = q.log ++ [.full (List.ofFn pkt.last) (concrete (List.ofFn pkt.last))] ∧
      ret.value.payload = some data ∧
      (let f := call jobs v e r w u data
       DenseWhir.update DenseBoundary.base f [gamma r.s] = some z ∧
       Recorded f z (gamma r.s) p ∧
       z.s.c.tape = [] ∧ z.s.c.pos = (DenseBaseCall.transmitted ret.value).length ∧
       z.entries.length = 329 ∧
       p.raw = pkt.raw ∧ p.x.seed = pkt.last ∧ p.d = pkt.delta ∧
       DenseWireShift.cut DenseBoundary.base p = data ∧
       sel = received (DenseLinkedStep.rows jobs r) DenseBoundary.base f [gamma r.s] p ∧
       sel.eval (dec6 pkt.delta) = DenseAffineBase.gap (DenseLinkedStep.rows jobs r) z) := by
  obtain ⟨r,w,u,h,rfl⟩ := DenseIssuedRun.iff_issued.mp issued
  have sig := (DenseSavedCall.recovered h).2
  have log := (DenseIssuedRun.returned h).2.1
  have success : Success jobs a (view (columns jobs) v) e concrete r w u := h
  obtain ⟨data,z,payload,step,done,pos,num,_,_⟩ := DenseIssuedStep.verified top eight success
  obtain ⟨p,recorded⟩ := DenseBaseError.recorded step
  exact ⟨r,w,u,data,z,p,h,rfl,sig,log,payload,step,recorded,done,pos,num,
    DenseLinkedStep.linked success payload recorded done⟩

theorem log (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (issued : DenseAnswerCut.issued (DenseIssuedRun.run jobs a v e concrete).value = some pkt) :
    let q := prior jobs a v e concrete
    let f := DenseEarlyPoly.select jobs v e
    let ret := DenseIssuedRun.run jobs a v e concrete
    ∃ p : Receipt, ret.log = q.log ++ [.full (DenseShift.key p.x)
      (concrete (DenseShift.key p.x))] ∧
      ret.value.payload = some (DenseWireShift.cut DenseBoundary.base p) ∧
      f q = f (prior jobs a v e (DenseFill.restore q.log)) ∧
      p.d = pkt.delta := by
  obtain ⟨_,_,_,_,_,p,_,_,_,log,payload,_,_,_,_,_,_,last,delta,cut,_⟩ :=
    base top eight issued
  refine ⟨p,?_,?_,?_,delta⟩
  · rw [DenseShift.key,last]
    exact log
  · rw [cut]
    exact payload
  · apply DenseEarlyPoly.stable
    apply DenseFill.fits
    have check : DenseJournal.Checked (v.tops.length + e.length + 192) (prior jobs a v e) := by
      apply DenseBeforeFresh.checked
      · exact DenseGather.width _
      · change v.tops.length + e.length + 128 ≤ _
        omega
      · omega
    exact check.fits _
#print axioms base
#print axioms log

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePacketLink
