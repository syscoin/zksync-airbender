import NativeWorkAppDenseWorkerBucket

/-!
The submission may depend on the entire earlier history. Only chains whose
31 predecessors were all read in full and whose correction address was
already queried remain in the separate cancellation term. Every table
stays in the denominator.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerCharge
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
local notation "dec6" => Host.Tower.decode

noncomputable section
variable {m : Nat} {p : Call Offer}

def back (m : Nat) (p : Call Offer) := univ.filter fun f : Blocks.Table m =>
  ¬ already p (oracle f) ∧ DenseVisitFresh.key p (oracle f) ∈ keys (p (oracle f)).log

theorem crossing (ok : Checked m p) : (back m p).card * 2^224 ≤ 31 * volume m p := by
  have incl : back m p ⊆ (range 31).biUnion (crossed m p) := by
    intro f hf
    obtain ⟨_,fresh,old⟩ := mem_filter.mp hf
    obtain ⟨i,lt,hit⟩ := DenseWorkerReturn.cover fresh old
    exact mem_biUnion.mpr ⟨i,mem_range.mpr lt,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card incl).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (s := range 31) (fun i _ => DenseWorkerBucket.position ok i)).trans ?_
  rw [sum_const,card_range,smul_eq_mul]

def losses (m : Nat) (p : Call Offer) :=
  univ.filter fun f : Blocks.Table m => compatible p (oracle f)

def residual (m : Nat) (p : Call Offer) :=
  (losses m p).filter fun f =>
    already p (oracle f) ∧ DenseVisitFresh.key p (oracle f) ∈ keys (p (oracle f)).log

theorem cover (m : Nat) (p : Call Offer) :
    losses m p ⊆ (DenseVisitFresh.later m p ∪ back m p) ∪ residual m p := by
  intro f hf
  by_cases old : DenseVisitFresh.key p (oracle f) ∈ keys (p (oracle f)).log
  · by_cases full : already p (oracle f)
    · exact mem_union_right _ (mem_filter.mpr ⟨hf,full,old⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,full,old⟩))
  · apply mem_union_left
    apply mem_union_left
    rw [DenseVisitFresh.later,mem_filter]
    exact ⟨mem_univ _,old,DenseVisitReceipt.loss (mem_filter.mp hf).2⟩

theorem total (ok : Checked m p) :
    (losses m p).card * 2^224 ≤
      22599 * Fintype.card (Blocks.Table m) * 2^32 +
      31 * volume m p + (residual m p).card * 2^224 := by
  have sub := (card_le_card (cover m p)).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  refine (Nat.mul_le_mul_right _ sub).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  refine Nat.add_le_add (Nat.add_le_add ?_ (crossing ok)) (le_refl _)
  rw [show 224 = 192 + 32 by rfl,pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (DenseVisitFresh.later_bound ok)

theorem units (ok : Checked m p) {u : Nat}
    (room : 22599 * Fintype.card (Blocks.Table m) * 2^32 +
      31 * volume m p + (residual m p).card * 2^224 ≤ u * Fintype.card (Blocks.Table m) * 2^15) :
    (losses m p).card * 2^209 ≤ u * Fintype.card (Blocks.Table m) := by
  have le := (total ok).trans room
  rw [show 224 = 209 + 15 by rfl,pow_add,← Nat.mul_assoc] at le
  exact Nat.le_of_mul_le_mul_right le (by decide)

#print axioms crossing
#print axioms cover
#print axioms total
#print axioms units

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerCharge
