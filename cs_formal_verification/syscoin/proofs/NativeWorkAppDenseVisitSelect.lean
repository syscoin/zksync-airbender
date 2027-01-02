import NativeWorkAppDenseVisitFresh
import NativeWorkAppDenseVisitTotal

/-!
Choose a submission after observing the entire caller log. The
earliest read of its correction address either precedes submission
or is in the subsequent verifier chain. For prior reads only, check
that the earlier forecast included the final exceptional set.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitSelect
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
open DenseVisitLabels (Offer Board values forecast)
open DenseLinks (path block)
attribute [local irreducible] DenseLinks.path DenseLinks.block DenseLinks.reads
attribute [local irreducible] DenseVisitLabels.values DenseFramePath.request
attribute [local irreducible] DensePrefixSets.atQuery DenseFrameFits.Same
open DenseVisitChain (pause)
attribute [local irreducible] DenseVisitChain.root DenseVisitChain.pause
open DenseVisitPrice (Forecast hit)
open DenseVisitFirst (visited)
open DenseVisitTotal (bill)
open DenseVisitFresh (success later)
attribute [local irreducible] DenseVisitFresh.key DenseVisitFresh.success
attribute [local irreducible] DenseVisitTotal.bill DenseVisitPrice.price DenseVisitFirst.first
local notation "dec6" => Host.Tower.decode

variable {m : Nat}

def submit (a : Policy m) (n : Nat) (choose : Log → Offer) : Call Offer := fun H =>
  let xs := past a H n
  ⟨choose xs,xs⟩

theorem checked (a : Policy m) (n : Nat) (choose : Log → Offer) :
    Checked m (submit a n choose) := by
  have ok := DenseVisit.checked a n
  refine ⟨ok.fits,?_,ok.bound⟩
  intro H G fits
  have eq : past a H n = past a G n := congrArg Entry.log (ok.replay H G fits)
  simp only [submit,eq]

noncomputable section

def covered (a : Policy m) (b : Forecast) (n : Nat) (choose : Log → Offer) (H : Oracle) :=
  let p := submit a n choose
  let k := DenseVisitFresh.key p H
  k ∈ keys (p H).log → ∃ i < n, DenseVisitFirst.first a (past a H i) = some k ∧
    values (p H).value ⊆ b (past a H i) k

def protectedSet (a : Policy m) (b : Forecast) (n : Nat) (choose : Log → Offer) :=
  univ.filter fun f : Blocks.Table m =>
    covered a b n choose (oracle f) ∧ success (submit a n choose) (oracle f)

theorem split (a : Policy m) (b : Forecast) (n : Nat) (choose : Log → Offer) :
    protectedSet a b n choose ⊆
      (range n).biUnion (DenseVisitPrice.events a b) ∪ later m (submit a n choose) := by
  intro f mem
  obtain ⟨_,cover,good⟩ := mem_filter.mp mem
  let p := submit a n choose
  let H := oracle f
  by_cases old : DenseVisitFresh.key p H ∈ keys (p H).log
  · obtain ⟨i,lt,eq,sub⟩ := cover old
    apply mem_union_left
    apply mem_biUnion.mpr
    refine ⟨i,mem_range.mpr lt,?_⟩
    rw [DenseVisitPrice.events,mem_filter]
    refine ⟨mem_univ _,_,eq,sub ?_⟩
    rw [success] at good
    exact good
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,old,good⟩)

theorem total (a : Policy m) (b : Forecast) (n : Nat) (choose : Log → Offer) :
    (protectedSet a b n choose).card * 2^192 ≤
      (∑ f : Blocks.Table m, bill a b (oracle f) n) + 22599 * Fintype.card (Blocks.Table m) := by
  have sub := (card_le_card (split a b n choose)).trans (card_union_le ..)
  refine (Nat.mul_le_mul_right _ sub).trans ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add (DenseVisitTotal.finite a b n)
    (DenseVisitFresh.later_bound (checked a n choose))

def missed (a : Policy m) (b : Forecast) (n : Nat) (choose : Log → Offer) :=
  univ.filter fun f : Blocks.Table m =>
    ¬ covered a b n choose (oracle f) ∧ success (submit a n choose) (oracle f)

def selected (a : Policy m) (n : Nat) (choose : Log → Offer) :=
  univ.filter fun f : Blocks.Table m => success (submit a n choose) (oracle f)

theorem exact_split (a : Policy m) (b : Forecast) (n : Nat) (choose : Log → Offer) :
    (selected a n choose).card =
      (protectedSet a b n choose).card + (missed a b n choose).card := by
  let P := fun f : Blocks.Table m => covered a b n choose (oracle f)
  have cut := card_filter_add_card_filter_not (s := selected a n choose) P
  rw [← cut]
  congr 1 <;> apply congrArg Finset.card <;> ext f <;>
    simp only [selected,protectedSet,missed,mem_filter,mem_univ,true_and,P] <;> exact and_comm

#print axioms checked
#print axioms split
#print axioms total
#print axioms exact_split

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitSelect
