import NativeWorkAppDenseVisit

/-!
Partition by an earlier call, with a different price on each history.
The event being counted may use later answers. Its price must already
be determined on every fiber.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitSplit
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDispatch (Oracle concrete)
open DenseJournal (Call Entry Checked)
open DenseDriver (Exposure Fits partialKey)
open DenseDomain (oracle)
open DenseExposure (seen)
open DensePrior (Log)
open DenseEightKeys (keys)
open scoped Classical
open Finset
attribute [local irreducible] Fintype.card
attribute [local irreducible] DenseSixCells.value DenseSixCells.extra DenseExposure.seen
attribute [local irreducible] DenseDomain.domain DenseEightKeys.keys
open DenseVisit (Ask Policy issue before)
open DenseVisit renaming history → past
attribute [local irreducible] DenseVisit.history DenseVisit.issue
local notation "dec6" => Host.Tower.decode

noncomputable section

theorem partition {α : Type} {m : Nat} (p : Call α) (cost : DenseJournal.Entry α → Nat)
    (event : Oracle → Prop)
    (localBound : ∀ H, ((DenseJournal.tables m p H).filter fun f => event (oracle f)).card *
        2^192 ≤ cost (p H) * (DenseJournal.tables m p H).card) :
    (univ.filter fun f : Blocks.Table m => event (oracle f)).card * 2^192 ≤
      ∑ f : Blocks.Table m, cost (p (oracle f)) := by
  let label := fun f : Blocks.Table m => p (oracle f)
  let S := DenseJournal.paths m p
  let E := univ.filter fun f : Blocks.Table m => event (oracle f)
  have all : ∀ f ∈ univ, label f ∈ S := fun f _ => mem_image_of_mem label (mem_univ f)
  have keep : E.filter (fun t => label t ∈ S) = E :=
    filter_true_of_mem (fun f _ => all f (mem_univ f))
  have sum := sum_fiberwise_of_maps_to' all cost
  change E.card * _ ≤ ∑ f : Blocks.Table m, cost (label f)
  rw [← sum,← keep,← sum_card_fiberwise_eq_card_filter,sum_mul]
  apply sum_le_sum
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  have eq : (E.filter fun f => label f = p (oracle u)) =
      (DenseJournal.tables m p (oracle u)).filter fun f => event (oracle f) := by
    ext f
    simp only [DenseJournal.tables,E,mem_filter,mem_univ,true_and,label]
    exact and_comm
  rw [eq,sum_const,smul_eq_mul,mul_comm _ (cost _)]
  exact localBound (oracle u)

#print axioms partition

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitSplit
