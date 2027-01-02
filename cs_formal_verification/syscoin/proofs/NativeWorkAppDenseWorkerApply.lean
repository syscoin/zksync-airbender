import NativeWorkAppDenseWorkerCall

/-!
The earlier caller supplies a plan and a prefix without the nonce.
The chosen nonce and request follow from a verified replay, including
the exact four earlier worker digest reads. The earlier caller still
has to include all other reads and match the actual plan.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerApply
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
open CPU.Bridge.Sequence
open Observed (Observation Op)
open DenseWorkers (Job State)
open DenseDispatch (Oracle concrete input)
open DenseControl (expose)
attribute [local irreducible] DenseWorkers.advance DenseWorkers.move DenseWorkers.done
attribute [local irreducible] DenseWorkers.inputs DenseControl.expose DenseControl.erase
open DenseJournal (Call Checked)
open DenseDomain (oracle)
open DensePrior (Log)
open DenseExposure (seen Cell)
open DenseCountReply (visit ask)
open DenseCharges (longKey)
open DenseEightKeys (keys)
open Finset
open scoped Classical
attribute [local irreducible] DenseExposure.seen DenseDomain.domain Fintype.card
attribute [local irreducible] DenseCountReply.ask DenseCountReply.visit DenseEightKeys.keys
open DenseVisitLabels (Offer)
open DenseVisitChain (pause)
open DenseLinks (path block)
open DenseWorkerSeven (prior)
attribute [local irreducible] DenseVisitChain.root DenseVisitChain.pause DenseVisitFresh.key
attribute [local irreducible] DenseLinks.path DenseLinks.reads DenseLinks.block
attribute [local irreducible] DenseWorkerSeven.prior DenseDriver.Fits
open DenseWorkerReturn (returns already)
attribute [local irreducible] DenseWorkerReturn.returns DenseWorkerReturn.already
open DenseWorkerBucket (addresses crossed volume)
open DenseVisitReceipt (compatible Matches)
attribute [local irreducible] DenseWorkerBucket.addresses DenseWorkerBucket.volume
attribute [local irreducible] DenseVisitReceipt.compatible DenseVisitReceipt.Matches
attribute [local irreducible] DenseVisitFresh.later DenseVisitFresh.success
open DenseWorkerCharge (losses residual)
open DenseDriver (Controller Result)
attribute [local irreducible] DenseDriver.drive DenseWorkerCharge.losses DenseWorkerCharge.residual

open DenseReceived (Verified Session)
open DenseWhir (Fold)
open DenseWorkerFront (Front)
open DenseBatch (gamma)
open DenseBaseError (capOf conflict)
open DenseControl (controls)
attribute [local irreducible] DenseWorkerOffer.propose DenseWorkerCall.work DenseWorkerCall.follow
attribute [local irreducible] DenseControl.controls DenseControl.bill DenseCharges.chosen
attribute [local irreducible] DenseKeptTransfer.clears DenseDomain.restrict
attribute [local irreducible] DenseFramePath.request DensePrefixQuery.querySeed

local notation "dec6" => Host.Tower.decode

noncomputable section
structure Plan where
  jobs : Masks.Jobs
  view : View
  external : Words
  pre : Words
  controller : Controller
  fuel : Nat

def resume (a : Plan) : Result → Offer :=
  DenseWorkerOffer.propose a.jobs a.view a.external a.pre

def submit (q : Call Plan) := DenseWorkerCall.follow q Plan.controller Plan.fuel resume

def target (jobs : Masks.Jobs) (v : View) (e tape : Words) (js : List Job) (xs : List Observation) :
    Plan := ⟨jobs,v,e,tape.take 9452,controls ((js.take 5).map input) xs,xs.length⟩

variable {m : Nat} {q : Call Plan} {v : View} {e ref tape calls reads actions : Words}
variable {u : Fold} {s : Session} {st ev : List NC4.Sparse.Byte} {js : List Job}
variable {j : Job} {xs : List Observation} {jobs : Masks.Jobs}

theorem checked (ok : Checked m q) : Checked m (submit q) :=
  DenseWorkerCall.faithful _ _ _ ok

theorem count (ok : Checked m q) :
    (losses m (submit q)).card * 2^224 ≤ 22599 * Fintype.card (Blocks.Table m) * 2^32 +
      31 * (∑ f : Blocks.Table m, (keys (q (oracle f)).log).toFinset.card) +
      (residual m (submit q)).card * 2^224 :=
  DenseWorkerCall.count Plan.controller Plan.fuel resume ok

theorem align (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (cut : Front js xs j)
    (start : (q concrete).value = target jobs v e tape js xs) :
    Matches (submit q concrete).value jobs v e tape ∧
    DenseVisitChain.root (submit q concrete).value = DenseCharges.chosen j ∧
    (submit q concrete).log = (q concrete).log ++ xs.flatMap (DenseControl.bill js) := by
  obtain ⟨agree,root⟩ := DenseWorkerOffer.matches_offer h plan cut jobs
  have reads := cut.reads
  rw [expose] at agree root reads
  simp only [submit,DenseWorkerCall.follow,DenseJournal.nextCall,DenseWorkerCall.work,
    start,target,resume,reads]
  exact ⟨agree,root,trivial⟩

theorem recorded (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (cut : Front js xs j)
    (start : (q concrete).value = target jobs v e tape js xs) :
    prior (submit q concrete).log (DenseVisitChain.root (submit q concrete).value) ↔
      prior (q concrete).log (DenseCharges.chosen j) ∨
        DenseCharges.chosen j ∈ (js.take 4).map DenseCharges.chosen := by
  obtain ⟨_,root,reads⟩ := align h plan cut start
  rw [root,reads,prior,prior,List.filterMap_append,cut.full,List.mem_append]


theorem recovered (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) {os : List Observation}
    {w : DenseWorkers.State} {n : Nat}
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some w)
    (done : DenseWorkers.done w n = true) (jobs : Masks.Jobs)
    (clear : DenseKeptTransfer.clears s jobs) :
    ∃ xs j ys, os = xs ++ .digest 8 j.digest :: .event 9 :: ys ∧ Front js xs j ∧
      ∀ m (q : Call Plan), Checked m q →
        (q concrete).value = target jobs v e tape js xs →
        v.init ≠ capOf jobs ∨ conflict jobs s.next (gamma s.foldSeed) s.opening ∨
          DenseDomain.restrict m concrete ∈ losses m (submit q) := by
  obtain ⟨xs,j,ys,eq,cut⟩ := DenseWorkerFront.extract plan steps done
  refine ⟨xs,j,ys,eq,cut,?_⟩
  intro m q ok start
  rcases DenseVisitReceipt.actual h (checked ok) (align h plan cut start).1 clear with
    cap | clash | compatible
  · exact .inl cap
  · exact .inr (.inl clash)
  · rw [losses]
    exact .inr (.inr (mem_filter.mpr ⟨mem_univ _,compatible⟩))

theorem cached_root (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (cut : Front js xs j)
    (ok : Checked m q) (start : (q concrete).value = target jobs v e tape js xs)
    (old : DenseDomain.restrict m concrete ∈ residual m (submit q)) :
    prior (q concrete).log (DenseCharges.chosen j) ∨
      DenseCharges.chosen j ∈ (js.take 4).map DenseCharges.chosen := by
  rw [DenseWorkerCharge.residual] at old
  have first := DenseWorkerReturn.root (mem_filter.mp old).2.1
  rw [DenseVisitReceipt.retained (checked ok) concrete] at first
  exact (recorded h plan cut start).mp first

#print axioms checked
#print axioms count
#print axioms align
#print axioms recorded
#print axioms recovered
#print axioms cached_root

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerApply
