import NativeWorkAppDenseMixReceipt

/-!
Upper bound the aggregate distinct-address term by the same fuel
limit on every table. There is no multiplication by the number of
possible stopping times. The cached event is still charged in full.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixBound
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
attribute [local irreducible] DenseDriver.run DenseControl.view
attribute [local irreducible] DenseControl.report DenseDriver.prepend

open DenseJournal (nextCall fixed)
attribute [local irreducible] DenseSegment.step DenseJournal.nextCall DenseJournal.fixed
attribute [local irreducible] DenseJournal.read

open DenseMix (Notice Instruction Frame Policy)
attribute [local irreducible] DenseMix.advance DenseMix.run DenseMix.boot

open DenseMix (atJoin proceed)
attribute [local irreducible] DenseMix.atJoin DenseMix.proceed

open DenseMixTrace (Row nonwork posted)
attribute [local irreducible] DenseMixTrace.posted DenseMixTrace.bill DenseMixTrace.events

open DenseMixCut (Fifth)
open DenseWorkerReveal (Replace)
attribute [local irreducible] DenseWorkerOffer.nonce

open DenseMixChoice (Select submit others matchesPre proposed)
attribute [local irreducible] DenseMixChoice.submit DenseMixChoice.proposed DenseMixChoice.others
attribute [local irreducible] DenseMixChoice.matchesPre

local notation "dec6" => Host.Tower.decode

noncomputable section
variable {m : Nat}

theorem increase (a : Instruction m) (s : Frame) (H : Oracle) :
    (DenseMix.advance s a H).value.other.length ≤ s.other.length + 1 := by
  cases a <;> simp only [DenseMix.advance,nextCall,DenseJournal.fixed,DenseMix.regular,
    DenseMix.worker,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem length (p : Policy m) (n : Nat) (s : Frame) (H : Oracle) :
    (DenseMix.run p n s H).value.other.length ≤ s.other.length + n := by
  induction n generalizing s with
  | zero => simp only [DenseMix.run,DenseJournal.fixed,Nat.add_zero,le_refl]
  | succ n ih =>
    rw [DenseMix.run]
    split
    · rw [nextCall]
      refine (ih _).trans ?_
      have le := increase (p s.history) s H
      omega
    · rw [DenseJournal.fixed]
      exact Nat.le_add_right _ _

theorem distinct (p : Policy m) (n : Nat) (H : Oracle) :
    (keys (DenseMixChoice.others p n H)).toFinset.card ≤ n := by
  refine (List.toFinset_card_le _).trans ?_
  rw [keys,List.length_map,DenseEightLog.keep]
  refine (List.length_filter_le _ _).trans ?_
  rw [DenseMixChoice.others]
  have le := length p n DenseMix.boot H
  simpa only [show DenseMix.boot.other = [] by rw [DenseMix.boot],List.length_nil,Nat.zero_add]
    using le

theorem aggregate (p : Policy m) (n : Nat) :
    (∑ f : Blocks.Table m, (keys (DenseMixChoice.others p n (oracle f))).toFinset.card) ≤
      n * Fintype.card (Blocks.Table m) := by
  refine (sum_le_sum (s := univ) (fun f _ => distinct p n (oracle f))).trans ?_
  rw [sum_const,card_univ,smul_eq_mul,Nat.mul_comm]

theorem capped (p : Policy m) (b : Select) (n : Nat) :
    (losses m (submit p b n)).card * 2^224 ≤
      (22599 * 2^32 + 31*n) * Fintype.card (Blocks.Table m) +
        (residual m (submit p b n)).card * 2^224 := by
  refine (DenseMixChoice.count p b n).trans ?_
  have step := Nat.mul_le_mul_left 31 (aggregate p n)
  rw [Nat.add_mul,Nat.mul_right_comm 22599,Nat.mul_assoc 31 n]
  exact Nat.add_le_add_right (Nat.add_le_add_left step _) _

theorem room (p : Policy m) (b : Select) (n a : Nat)
    (paid : 22599 * 2^32 + 31*n ≤ a * 2^15) :
    (losses m (submit p b n)).card * 2^209 ≤
      a * Fintype.card (Blocks.Table m) + (residual m (submit p b n)).card * 2^209 := by
  have h := (capped p b n).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ paid) _)
  rw [show 224 = 209 + 15 by rfl,pow_add,← Nat.mul_assoc,Nat.mul_right_comm a,
    ← Nat.mul_assoc,← Nat.add_mul] at h
  exact Nat.le_of_mul_le_mul_right h (by decide)

#print axioms increase
#print axioms length
#print axioms distinct
#print axioms aggregate
#print axioms capped
#print axioms room

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixBound
