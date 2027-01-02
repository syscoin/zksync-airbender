import NativeWorkAppDenseBacktrack
import NativeWorkAppDenseEarlyPoly

/-!
Characterize packet issuance by actual search returns on each
ordinary table. Derive the returns from the caller, including the
query contest. The converse provides the exact packet and journal.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseIssuedRun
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
open DenseSavedCall (Success source mix start spec)
open DenseJobCut (Comparison)
open DenseFreshMass (Selector)
open DenseBaseError (Recorded Receipt)
open DenseReadGate (entry)
open Polynomial
attribute [local irreducible] Host.Tower.decode DenseSignal.get DenseBeforeFresh.pause
attribute [local irreducible] DenseBeforeFresh.before DenseAffineBase.leaves
attribute [local irreducible] DenseSqueeze.packet DenseBaseComplete.view DenseBaseEval.table
local notation "dec6" => Host.Tower.decode
def run (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) :=
  DenseBaseCall.run (leaves jobs) a (jobs 6) (view (columns jobs) v) e

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e : Words} {H : Oracle}
    {r : DenseSignal.Result} {w : Nat} {u : Seed} {pkt : DenseSqueeze.Packet}

theorem trigger (hit : DenseStrata.pending (DenseCheckpoint.query a (jobs 6) v e H).value) :
    ∃ r w u, Success jobs a v e H r w u := by
  obtain ⟨o,f,n,raw,last,ok⟩ := hit
  simp only [DenseCheckpoint.query,nextCall,DenseCheckpoint.prepare] at ok
  cases fired : DenseQueryCall.launch (jobs 6) (DenseOutside.run (jobs 6) v e H).value with
  | none => rw [fired] at ok; cases ok
  | some seed =>
    simp only [fired,nextCall,DenseCheckpoint.stop] at ok
    cases qu : answer (DenseContest.search (DenseRace.spec seed) a H).value with
    | none => rw [qu] at ok; cases ok
    | some pair =>
      obtain ⟨w,u⟩ := pair
      obtain ⟨l,n,d,k,s,i,b,ready,batch,fold,ow,eq⟩ := DenseBacktrack.launch fired
      subst seed
      exact ⟨⟨l,n,d,k,s,i,b⟩,w,u,ready,batch,fold,ow,qu⟩

theorem necessary (issued : DenseAnswerCut.issued (run jobs a v e H).value = some pkt) :
    ∃ r w u, Success jobs a (DenseSavedCall.source jobs v H) e H r w u := by
  have h := (DenseStrata.reached_iff (leaves jobs) a (jobs 6) (view (columns jobs) v) e H).mpr
    ⟨pkt,issued⟩
  rw [DenseSignal.paused] at h
  unfold view at h
  exact trigger (jobs := jobs) h

theorem returned (h : Success jobs a (DenseSavedCall.source jobs v H) e H r w u) :
    let p := DenseSqueeze.packet H w u
    let q := prior jobs a v e H
    let z := run jobs a v e H
    DenseAnswerCut.issued z.value = some p ∧
      z.log = q.log ++ [.full (List.ofFn p.last) (H (List.ofFn p.last))] ∧
      z.value.payload = bytes jobs q.value := by
  have hit := (DenseSavedCall.recovered h).1
  unfold prior at hit
  obtain ⟨out,log,_,_⟩ := DenseAnswerCut.sent hit
  have project := (DenseBeforeFresh.cut (leaves jobs) a (jobs 6) (view (columns jobs) v) e H).2
  refine ⟨?_,log,congrArg DenseBeforeFresh.Wire.payload project⟩
  unfold run
  rw [out]
  unfold DenseSqueeze.packet
  rfl

theorem iff_issued :
    DenseAnswerCut.issued (run jobs a v e H).value = some pkt ↔
    ∃ r w u, Success jobs a (DenseSavedCall.source jobs v H) e H r w u ∧
      pkt = DenseSqueeze.packet H w u := by
  constructor
  · intro hit
    obtain ⟨r,w,u,h⟩ := necessary hit
    exact ⟨r,w,u,h,Option.some.inj (hit.symm.trans (returned h).1)⟩
  · rintro ⟨r,w,u,h,rfl⟩
    exact (returned h).1
#print axioms trigger
#print axioms necessary
#print axioms returned
#print axioms iff_issued

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseIssuedRun
