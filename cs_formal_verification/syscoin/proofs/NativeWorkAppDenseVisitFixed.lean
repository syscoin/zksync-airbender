import NativeWorkAppDenseVisitSelect

/-!
For a family of prefixes announced in advance, a caller may later
choose between their nonces and suffixes using its entire history.
The earlier-address residual is empty. Charge each distinct eight-word
input once against the union of predicted sets, even under retries.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitFixed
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
local notation "dec6" => Host.Tower.decode

noncomputable section
variable {m : Nat}

def constant (os : List Offer) : Forecast := fun _ _ => combine os

theorem exact_bill (a : Policy m) (os : List Offer) (H : Oracle) (n : Nat) :
    bill a (constant os) H n = (combine os).card * (visited a H n).card := by
  induction n with
  | zero => rw [DenseVisitTotal.bill,range_zero,sum_empty,DenseVisitFirst.empty,card_empty,mul_zero]
  | succ n ih =>
    rw [DenseVisitTotal.bill] at ih
    rw [DenseVisitTotal.bill,sum_range_succ,ih,DenseVisitFirst.step,DenseVisitPrice.price]
    cases h : DenseVisitFirst.first a (past a H n) with
    | none => exact Nat.add_zero _
    | some k =>
      have absent : k ∉ visited a H n :=
        fun yes => (DenseVisitFirst.iff_first.mp h).2.2 (List.mem_toFinset.mp yes)
      simp only [constant,card_insert_of_notMem absent,Nat.mul_succ]

def Announced (os : List Offer) (choose : Log → Offer) :=
  ∀ xs, values (choose xs) ⊆ combine os

theorem covers {os : List Offer} {choose : Log → Offer} (ok : Announced os choose)
    (a : Policy m) (n : Nat) (H : Oracle) : covered a (constant os) n choose H := by
  rw [covered]
  let k := DenseVisitFresh.key (submit a n choose) H
  intro old
  have visitedNow : k ∈ visited a H n := by
    rw [visited,List.mem_toFinset]
    have h : k ∈ keys (submit a n choose H).log := old
    rw [submit] at h
    exact h
  obtain ⟨i,lt,eq⟩ := DenseVisitFirst.exists_before.mp visitedNow
  refine ⟨i,lt,eq,?_⟩
  simp only [submit,constant]
  exact ok _

theorem none_missed {os : List Offer} {choose : Log → Offer} (ok : Announced os choose)
    (a : Policy m) (n : Nat) : missed a (constant os) n choose = ∅ := by
  apply eq_empty_of_forall_notMem
  intro f mem
  exact (mem_filter.mp mem).2.1 (covers ok a n _)

theorem total {os : List Offer} {choose : Log → Offer} (ok : Announced os choose)
    (a : Policy m) (n : Nat) :
    (selected a n choose).card * 2^192 ≤
      (combine os).card * (∑ f : Blocks.Table m, (visited a (oracle f) n).card) +
      22599 * Fintype.card (Blocks.Table m) := by
  rw [DenseVisitSelect.exact_split a (constant os),none_missed ok,card_empty,Nat.add_zero]
  have t := DenseVisitSelect.total a (constant os) n choose
  simp only [exact_bill,← Finset.mul_sum] at t
  exact t

theorem single (jobs : Masks.Jobs) (v : View) (e pre : Words)
    (suffix : Log → Words) (len : pre.length = 9452) (a : Policy m) (n : Nat) :
    let choose := fun xs => Offer.mk jobs v e (pre ++ suffix xs)
    (selected a n choose).card * 2^192 ≤
      729 * (∑ f : Blocks.Table m, (visited a (oracle f) n).card) +
      22599 * Fintype.card (Blocks.Table m) := by
  let o := Offer.mk jobs v e pre
  let choose := fun xs => Offer.mk jobs v e (pre ++ suffix xs)
  have ok : Announced [o] choose := by
    intro xs
    have eq : values (choose xs) = values o :=
      DenseVisitLabels.same_prefix (by rw [← len,List.take_left,List.take_length])
    rw [eq]
    intro x hx
    exact DenseVisitLabels.members.mpr ⟨o,List.mem_cons_self,hx⟩
  exact (total ok a n).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (show (combine [o]).card ≤ 729 from DenseVisitLabels.size [o])) _)

#print axioms exact_bill
#print axioms covers
#print axioms none_missed
#print axioms total
#print axioms single

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitFixed
