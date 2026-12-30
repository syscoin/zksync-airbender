import NativeWorkAppDenseIssuedRun

/-!
Instantiate the generated verifier transition with the serial columns.
The sequential outside search and the parallel query contest both use
the actual state computed by the preceding gate.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseIssuedStep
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
local notation "dec6" => Host.Tower.decode
noncomputable section

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e : Words}
    {r : DenseSignal.Result} {w : Nat} {u : Seed}

def call (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result)
    (w : Nat) (u : Seed) (data : Words) : Fold :=
  DenseReadGate.entry (old jobs (view (columns jobs) v) e r) (mix jobs r)
    r.i r.b (DenseSqueeze.packet concrete w u) u data

theorem first (h : Success jobs a v e concrete r w u) :
    (old jobs v e r).s.seed = r.s := by
  exact (DenseConnection.from_worker (f := DenseSavedCall.start v e r)
    (xs := packet (mix jobs r) (DenseSavedCall.start v e r)) h.fold).1

theorem empty (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result) :
    (old jobs v e r).s.c.tape = [] := by
  unfold old DenseConnection.next DenseSavedCall.start DenseOpening.resume
  rfl

theorem paid (h : Success jobs a v e concrete r w u) :
    let g := old jobs v e r
    answer (task (mix jobs r) g.s.seed).value = some (r.i,r.b) ∧
      answer (DenseContest.search (DenseRace.spec (dest (mix jobs r) g.s r.i r.b).seed)
        a concrete).value = some (w,u) := by
  have win : answer (task (mix jobs r) (old jobs v e r).s.seed).value = some (r.i,r.b) := by
    rw [first h]
    exact h.outside
  refine ⟨win,?_⟩
  rw [DenseBaseReturn.origin (f := old jobs v e r) win,first h]
  exact h.query

theorem verified (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u) :
    let ret := (DenseIssuedRun.run jobs a v e concrete).value
    let pkt := DenseSqueeze.packet concrete w u
    ∃ data z, ret.payload = some data ∧
      DenseWhir.update base (call jobs v e r w u data) [gamma r.s] = some z ∧
      z.s.c.tape = [] ∧ z.s.c.pos = (DenseBaseCall.transmitted ret).length ∧
      z.entries.length = 329 ∧ z.cap = DenseHandoff.cap (mix jobs r) r.s ∧
      data.length = DenseBaseReady.size pkt := by
  have fs := h.fold
  have win := h.outside
  have query := h.query
  unfold work DenseSavedCall.start mix at fs
  unfold mix at win
  unfold spec mix at query
  obtain ⟨_,_,data,z,payload,len,_,ok,cur,num,cap⟩ :=
    DenseBaseComplete.complete (v := v) (DenseSerialFFT.canonical jobs) jobs top eight
      h.ready h.batch fs win query
  refine ⟨data,z,payload,ok,?_,?_,num,cap,len⟩
  · rw [cur]; rfl
  · rw [cur]; rfl
#print axioms first
#print axioms empty
#print axioms paid
#print axioms verified

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseIssuedStep
