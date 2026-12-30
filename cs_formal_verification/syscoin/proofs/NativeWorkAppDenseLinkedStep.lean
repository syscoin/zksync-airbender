import NativeWorkAppDenseIssuedStep

/-!
Match the verifier's received polynomial to the selector reconstructed
from the earlier entry. The hypothesis is a successful modeled call
and the step it produced. No equality of the two polynomials or of
the pre-answer and verifier data is assumed.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLinkedStep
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
open DenseEarlyPoly (poly)
open DenseWireShift (received)
attribute [local irreducible] DenseShift.context DenseAffineBase.gap
local notation "dec6" => Host.Tower.decode
noncomputable section

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e : Words}
    {r : DenseSignal.Result} {w : Nat} {u : Seed} {p : Receipt} {z : Fold}
    {data : Words}

def rows (jobs : Masks.Jobs) (r : DenseSignal.Result) :=
  DenseBaseEval.table jobs (gamma r.d) (gamma r.s)

theorem change_cursor (t : DenseQuadratic.Table) (f : Fold) (s : DenseWhir.State)
    (as : List Elem) (outside data raw wire : Words) :
    DenseWireShift.fromWire t base {f with s} as outside data raw wire =
      DenseWireShift.fromWire t base f as outside data raw wire := by
  unfold DenseWireShift.fromWire DenseAffineBase.gap
  rfl

theorem consume (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (recvd : Recorded (call jobs v e r w u data) z (gamma r.s) p)
    (done : z.s.c.tape = []) :
    let pkt := DenseSqueeze.packet concrete w u
    p.raw = pkt.raw ∧ p.x.seed = pkt.last ∧ p.d = pkt.delta ∧
    DenseWireShift.cut base p = data ∧
    received (rows jobs r) base (call jobs v e r w u data) [gamma r.s] p =
      DenseEarlyPoly.poly jobs (view (columns jobs) v) e r pkt.raw data := by
  obtain ⟨win,qu⟩ := DenseIssuedStep.paid h
  obtain ⟨outside,value,raw,last,delta,cut⟩ := DenseReadGate.exact_inputs
    (f := old jobs (view (columns jobs) v) e r) win qu recvd
    (DenseIssuedStep.empty ..) done
  rw [DenseIssuedStep.first h] at value
  refine ⟨raw,last,delta,cut,?_⟩
  rw [received,outside,value,raw,cut,call,DenseReadGate.entry,change_cursor]
  rfl

theorem earlier (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (payload : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data) :
    DenseEarlyPoly.select jobs v e (prior jobs a v e concrete) =
      DenseEarlyPoly.poly jobs (view (columns jobs) v) e r
        (DenseSqueeze.packet concrete w u).raw data := by
  have issued := DenseIssuedRun.returned (v := v) h
  have known := issued.2.2.symm.trans payload
  rw [DenseEarlyPoly.on_success (v := v) h,known,Option.getD_some]
  rfl

theorem linked (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (payload : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data)
    (recvd : Recorded (call jobs v e r w u data) z (gamma r.s) p)
    (done : z.s.c.tape = []) :
    let pkt := DenseSqueeze.packet concrete w u
    let sel := DenseEarlyPoly.select jobs v e (prior jobs a v e concrete)
    p.raw = pkt.raw ∧ p.x.seed = pkt.last ∧ p.d = pkt.delta ∧
      DenseWireShift.cut base p = data ∧
      sel = received (rows jobs r) base (call jobs v e r w u data) [gamma r.s] p ∧
      sel.eval (dec6 pkt.delta) = DenseAffineBase.gap (rows jobs r) z := by
  obtain ⟨raw,last,delta,cut,polynomial⟩ := consume h recvd done
  have eq := (earlier h payload).trans polynomial.symm
  refine ⟨raw,last,delta,cut,eq,?_⟩
  rw [eq,← delta]
  exact DenseWireShift.evaluate (DenseWireShift.base recvd) _
#print axioms change_cursor
#print axioms consume
#print axioms earlier
#print axioms linked

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLinkedStep
