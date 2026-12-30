import NativeWorkAppDenseWorkerOffer
import NativeWorkAppDenseEightLog

/-!
A total controller can branch on partial replies. Its reads are
ten-word inputs, so appending it to any checked history preserves the
exact earlier list of eight-word addresses, including repetitions.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerCall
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

local notation "dec6" => Host.Tower.decode

noncomputable section
variable {m : Nat} {α : Type} {q : Call α}

def work (ctl : Controller) (fuel : Nat) (choose : Result → Offer) : Call Offer :=
  fun H => let z := DenseDriver.drive H ctl fuel; ⟨choose z,z.reads⟩

theorem checked (ctl : Controller) (fuel : Nat) (choose : Result → Offer) :
    Checked m (work ctl fuel choose) := by
  constructor
  · intro H
    rw [work,DenseDriver.drive]
    exact DenseDriver.faithful _ _ _ _ _
  · intro H G fit
    rw [work] at fit ⊢
    rw [work,(DenseDriver.cells ctl fuel H G).mp fit]
  · rintro H ⟨k,i⟩ mem
    have len : k.length = 10 := DenseDomain.bounded H ctl fuel (k,i) mem
    exact DenseDomain.mem_iff.mpr (by rw [len]; omega)

theorem empty (ctl : Controller) (fuel : Nat) (choose : Result → Offer) (H : Oracle) :
    DenseEightLog.keep (work ctl fuel choose H).log = [] := by
  have only : DenseDomain.RootsOnly (work ctl fuel choose H).log := by
    rw [work,DenseDriver.drive]
    exact DenseDomain.roots_only H ctl fuel _ _
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (DenseEightLog.roots only).2)

def follow (q : Call α) (ctl : α → Controller) (fuel : α → Nat) (choose : α → Result → Offer) :=
  DenseJournal.nextCall q fun a => work (ctl a) (fuel a) (choose a)

variable (ctl : α → Controller) (fuel : α → Nat) (choose : α → Result → Offer)

theorem faithful (ok : Checked m q) : Checked m (follow q ctl fuel choose) :=
  DenseJournal.compose ok fun _ => checked _ _ _

theorem kept (q : Call α) (H : Oracle) :
    keys (follow q ctl fuel choose H).log = keys (q H).log := by
  simp only [follow,DenseJournal.nextCall,keys,DenseEightLog.keep,List.filter_append]
  have none := empty (ctl (q H).value) (fuel (q H).value) (choose (q H).value) H
  rw [DenseEightLog.keep] at none
  rw [none,List.append_nil]

theorem count (ok : Checked m q) :
    let p := follow q ctl fuel choose
    (losses m p).card * 2^224 ≤ 22599 * Fintype.card (Blocks.Table m) * 2^32 +
      31 * (∑ f : Blocks.Table m, (keys (q (oracle f)).log).toFinset.card) +
      (residual m p).card * 2^224 := by
  have le := DenseWorkerCharge.total (faithful ctl fuel choose ok)
  simp only [volume,addresses,kept] at le
  exact le

#print axioms checked
#print axioms empty
#print axioms faithful
#print axioms kept
#print axioms count

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerCall
