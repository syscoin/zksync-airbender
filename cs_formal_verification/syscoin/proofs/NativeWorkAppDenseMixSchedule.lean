import NativeWorkAppDenseMixFork

/-!
External scheduling choices use a weighted sum over the original
tables. A different schedule may have a different policy, fuel and
offer. If scheduler weights vary with the table, positive excess is
charged explicitly. Equal total mass is necessary to compare rates.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixSchedule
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
variable {m : Nat} {ι : Type} [Fintype ι]
variable (p : ι → Policy m) (b : ι → Select) (n : ι → Nat)

def failed (i : ι) := losses m (submit (p i) (b i) (n i))
def old (i : ι) := DenseWorkerCharge.residual m (submit (p i) (b i) (n i))

def cost (w : ι → Nat) (event : ι → Finset (Blocks.Table m)) :=
  ∑ i, w i * (event i).card

def mass (w : ι → Nat) (m : Nat) := (∑ i, w i) * Fintype.card (Blocks.Table m)

theorem independent (w : ι → Nat) {a : Nat}
    (paid : ∀ i, 22599 * 2^32 + 31*n i ≤ a * 2^15) :
    cost w (failed p b n) * 2^209 ≤
      a * mass w m + cost w (old p b n) * 2^209 := by
  simp only [mass,cost,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := Nat.mul_le_mul_left (w i) (DenseMixBound.room (p i) (b i) _ a (paid i))
  rw [Nat.mul_add,Nat.mul_left_comm (w i) a] at h
  simp only [failed,old,Nat.mul_assoc] at h ⊢
  exact h

def actual (joint : ι → Blocks.Table m → Nat) (event : ι → Finset (Blocks.Table m)) :=
  ∑ i, ∑ t ∈ event i, joint i t

def excess (w : ι → Nat) (joint : ι → Blocks.Table m → Nat) :=
  ∑ i, ∑ t, (joint i t - w i)

theorem transfer (w : ι → Nat) (joint : ι → Blocks.Table m → Nat)
    (event : ι → Finset (Blocks.Table m)) :
    actual joint event ≤ cost w event + excess w joint := by
  rw [actual,cost,excess,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have bound : (∑ t ∈ event i, joint i t) ≤ ∑ t ∈ event i, (w i + (joint i t - w i)) :=
    sum_le_sum fun _ _ => by omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm] at bound
  exact bound.trans (Nat.add_le_add_left (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) _)

theorem charged (w : ι → Nat) (joint : ι → Blocks.Table m → Nat) {a : Nat}
    (same : (∑ i, ∑ t, joint i t) = mass w m)
    (paid : ∀ i, 22599 * 2^32 + 31*n i ≤ a * 2^15) :
    actual joint (failed p b n) * 2^209 ≤
      a * (∑ i, ∑ t, joint i t) + (cost w (old p b n) + excess w joint) * 2^209 := by
  rw [same,Nat.add_mul,← Nat.add_assoc]
  have h := Nat.mul_le_mul_right (2^209) (transfer w joint (failed p b n))
  rw [Nat.add_mul] at h
  exact h.trans (Nat.add_le_add_right (independent p b n w paid) _)

#print axioms independent
#print axioms transfer
#print axioms charged

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixSchedule
