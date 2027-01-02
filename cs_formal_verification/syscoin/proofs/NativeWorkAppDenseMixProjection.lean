import NativeWorkAppDenseMix

/-!
The log before any chronological cut preserves every occurrence
of every eight-word address from ordinary calls, even if a worker
has outstanding probes. No disjointness premise on addresses is used.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixProjection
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

open DenseDriver (Cursor Signal Choice)
open DenseWorkers (Holds)
attribute [local irreducible] DenseDriver.run DenseControl.view DenseDriver.next
attribute [local irreducible] DenseControl.report DenseDriver.prepend

open DenseJournal (nextCall fixed)
attribute [local irreducible] DenseSegment.step DenseJournal.nextCall DenseJournal.fixed
attribute [local irreducible] DenseJournal.read

open DenseMix (Notice Instruction Frame Policy)
attribute [local irreducible] DenseMix.advance DenseMix.run DenseMix.boot

local notation "dec6" => Host.Tower.decode

variable {m : Nat}


theorem split_once (s : Frame) (a : Instruction m) (H : Oracle) :
    let x := DenseMix.advance s a H
    DenseEightLog.keep x.value.other = DenseEightLog.keep s.other ++ DenseEightLog.keep x.log := by
  cases a with
  | regular k len =>
    have lane : (DenseJournal.read k H).value.get = H k := DenseCascade.lanes ..
    simp only [DenseMix.advance,nextCall,DenseJournal.fixed,DenseMix.regular,lane,List.append_nil]
    rw [DenseJournal.read]
    simp only [DenseEightLog.keep,List.filter_append]
  | worker cmd =>
    simp only [DenseMix.advance,nextCall,DenseJournal.fixed,DenseMix.worker,List.append_nil,
      DenseSegment.project]
  | stop =>
    simp only [DenseMix.advance,DenseJournal.fixed,DenseEightLog.keep,List.filter_nil,List.append_nil]

theorem cumulative (p : Policy m) (n : Nat) (s : Frame) (H : Oracle) :
    let x := DenseMix.run p n s H
    DenseEightLog.keep x.value.other = DenseEightLog.keep s.other ++ DenseEightLog.keep x.log := by
  induction n generalizing s with
  | zero =>
    simp only [DenseMix.run,DenseJournal.fixed,DenseEightLog.keep,List.filter_nil,List.append_nil]
  | succ n ih =>
    rw [DenseMix.run]
    split
    · let a := p s.history
      let y := DenseMix.advance s a H
      have tail := ih y.value
      have pre := split_once s a H
      have cat : ∀ xs ys : Log, DenseEightLog.keep (xs ++ ys) = DenseEightLog.keep xs ++ DenseEightLog.keep ys := by
        intro xs ys
        rw [DenseEightLog.keep,DenseEightLog.keep,DenseEightLog.keep,List.filter_append]
      simp only [nextCall,cat]
      exact tail.trans (by rw [← List.append_assoc]; exact congrArg (· ++ _) pre)
    · simp only [DenseJournal.fixed,DenseEightLog.keep,List.filter_nil,List.append_nil]

theorem exact_keys (p : Policy m) (n : Nat) (H : Oracle) :
    let x := DenseMix.run p n DenseMix.boot H
    keys x.log = keys x.value.other := by
  have eq := cumulative p n DenseMix.boot H
  have empty : DenseEightLog.keep DenseMix.boot.other = [] := by rw [DenseMix.boot]; rfl
  simp only [empty,List.nil_append] at eq
  simp only [keys,eq]

#print axioms split_once
#print axioms cumulative
#print axioms exact_keys

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixProjection
