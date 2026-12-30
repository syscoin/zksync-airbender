import NativeWorkAppDenseVisitReceipt

/-!
Count compatible cancellations once per original table, regardless
of how many suffixes, submissions or records witness them. Retain the
uncovered part separately. Scaling to the existing ledger is exact,
with no rounding per path and no change to the release allowances.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitReport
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
open DenseVisitSelect (submit covered protectedSet missed selected)
open DenseVisitLabels (combine)
attribute [local irreducible] DenseVisitSelect.submit DenseVisitSelect.covered
attribute [local irreducible] DenseVisitLabels.combine DenseVisitLabels.forecast
open DenseWhir (Fold)
open DenseReceived (Verified Session)
open DenseBatch (gamma)
open DenseBaseError (capOf conflict)
attribute [local irreducible] DenseWhir.front DenseWhir.replay DenseWhir.ordered
attribute [local irreducible] DenseKeptTransfer.clears DenseShift.sample DenseShift.key
attribute [local irreducible] DenseBaseError.capOf DenseBaseError.conflict DenseBatch.gamma
attribute [local irreducible] DenseDomain.restrict DenseFramePath.pre DensePrefixQuery.querySeed
open DenseVisitReceipt (compatible Matches)
attribute [local irreducible] DenseVisitReceipt.compatible DenseVisitSelect.selected
attribute [local irreducible] DenseVisitSelect.protectedSet DenseVisitSelect.missed
local notation "dec6" => Host.Tower.decode

noncomputable section
variable {m : Nat}

def losses (a : Policy m) (n : Nat) (choose : Log → Offer) :=
  univ.filter fun f : Blocks.Table m => compatible (submit a n choose) (oracle f)

def outside (a : Policy m) (b : Forecast) (n : Nat) (choose : Log → Offer) :=
  (losses a n choose).filter fun f => ¬ covered a b n choose (oracle f)

theorem counted (a : Policy m) (n : Nat) (choose : Log → Offer) :
    losses a n choose ⊆ selected a n choose := by
  intro f hf
  rw [selected,mem_filter]
  exact ⟨mem_univ _,DenseVisitReceipt.loss (mem_filter.mp hf).2⟩

theorem charge (a : Policy m) (b : Forecast) (n : Nat) (choose : Log → Offer) :
    (losses a n choose).card * 2^209 ≤
      ((∑ f : Blocks.Table m, bill a b (oracle f) n) +
        22599 * Fintype.card (Blocks.Table m)) * 2^17 +
      (outside a b n choose).card * 2^209 := by
  let P := fun f : Blocks.Table m => covered a b n choose (oracle f)
  have cover : (losses a n choose).filter P ⊆ protectedSet a b n choose := by
    intro f hf
    obtain ⟨mem,ok⟩ := mem_filter.mp hf
    rw [protectedSet,mem_filter]
    have yes := counted a n choose mem
    rw [selected,mem_filter] at yes
    exact ⟨mem_univ _,ok,yes.2⟩
  have split := card_filter_add_card_filter_not (s := losses a n choose) P
  rw [← split,Nat.add_mul]
  refine Nat.add_le_add ?_ (le_refl _)
  rw [show 209 = 192 + 17 by rfl,pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (card_le_card cover)).trans
    (DenseVisitSelect.total a b n choose))

theorem single (jobs : Masks.Jobs) (v : View) (e pre : Words)
    (suffix : Log → Words) (len : pre.length = 9452) (a : Policy m) (n : Nat) :
    let choose := fun xs => Offer.mk jobs v e (pre ++ suffix xs)
    (losses a n choose).card * 2^192 ≤
      729 * (∑ f : Blocks.Table m, (visited a (oracle f) n).card) +
      22599 * Fintype.card (Blocks.Table m) :=
  (Nat.mul_le_mul_right _ (card_le_card (counted a n _))).trans
    (DenseVisitFixed.single jobs v e pre suffix len a n)

theorem received {v : View} {e ref tape calls reads actions : Words} {u : Fold}
    {jobs : Masks.Jobs} (a : Policy m) (n : Nat) (choose : Log → Offer)
    (ok : DenseWhir.replay v e ref tape calls reads actions = some u)
    (align : Matches (choose (past a concrete n)) jobs v e tape) :
    ∃ s, Verified v e ref tape calls reads actions u s ∧
      (DenseKeptTransfer.clears s jobs →
        v.init ≠ capOf jobs ∨ conflict jobs s.next (gamma s.foldSeed) s.opening ∨
        DenseDomain.restrict m concrete ∈ losses a n choose) := by
  obtain ⟨s,h⟩ := DenseReceived.extract ok
  refine ⟨s,h,fun clear => ?_⟩
  have same : Matches (submit a n choose concrete).value jobs v e tape := by
    rw [submit]
    exact align
  rw [losses,mem_filter,and_iff_right (mem_univ _)]
  exact DenseVisitReceipt.actual h (DenseVisitSelect.checked a n choose) same clear

#print axioms counted
#print axioms charge
#print axioms single
#print axioms received

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitReport
