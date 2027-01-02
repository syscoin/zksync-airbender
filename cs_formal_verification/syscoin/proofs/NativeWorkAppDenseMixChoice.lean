import NativeWorkAppDenseMixCross

/-!
A single policy and a single public offer function are fixed across
all tables. The controller stops itself at the fifth join, so table
histories can have different lengths. Count every table including
early stops, invalid runs and those exhausting the shared fuel cap.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixChoice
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

local notation "dec6" => Host.Tower.decode

noncomputable section
abbrev Select := List Notice → Offer
variable {m : Nat}

def choose (b : Select) (s : Frame) : Offer :=
  let a := b s.history
  DenseWorkerOffer.propose a.jobs a.view a.external a.words {state := s.cursor,reason := .fuel}

def submit (p : Policy m) (b : Select) (n : Nat) : Call Offer :=
  fun H =>
    let y := DenseMix.run p n DenseMix.boot H
    ⟨choose b y.value,y.log⟩

def others (p : Policy m) (n : Nat) (H : Oracle) :=
  (DenseMix.run p n DenseMix.boot H).value.other

def matchesPre (a : Offer) (jobs : Masks.Jobs) (v : View) (e xs : Words) : Prop :=
  a.jobs = jobs ∧ a.view = v ∧ a.external = e ∧ a.words.take 9452 = xs.take 9452

def proposed (p : Policy m) (b : Select) (n : Nat) :=
  b (DenseMix.run p n DenseMix.boot concrete).value.history

variable (p : Policy m) (b : Select) (n : Nat)

theorem checked : Checked m (submit p b n) := by
  have ok := DenseMix.checked p n DenseMix.boot
  refine ⟨ok.fits,?_,ok.bound⟩
  intro H G fit
  simp only [submit,ok.replay H G fit]

theorem projection (H : Oracle) :
    keys (submit p b n H).log = keys (others p n H) :=
  DenseMixProjection.exact_keys p n H

theorem count :
    (losses m (submit p b n)).card * 2^224 ≤ 22599 * Fintype.card (Blocks.Table m) * 2^32 +
      31 * (∑ f : Blocks.Table m, (keys (others p n (oracle f))).toFinset.card) +
      (residual m (submit p b n)).card * 2^224 := by
  have le := DenseWorkerCharge.total (checked p b n)
  simp only [volume,addresses,projection] at le
  exact le

theorem units {a : Nat} (room :
    22599 * Fintype.card (Blocks.Table m) * 2^32 +
      31 * (∑ f : Blocks.Table m, (keys (others p n (oracle f))).toFinset.card) +
      (residual m (submit p b n)).card * 2^224 ≤ a * Fintype.card (Blocks.Table m) * 2^15) :
    (losses m (submit p b n)).card * 2^209 ≤ a * Fintype.card (Blocks.Table m) := by
  apply DenseWorkerCharge.units (checked p b n)
  simpa only [volume,addresses,projection] using room

#print axioms checked
#print axioms projection
#print axioms count
#print axioms units

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixChoice
