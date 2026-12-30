import NativeWorkAppDenseVisitChain

/-!
If the final address was absent from the caller log, take its first
occurrence in the verifier chain. Even if the chain revisits this
address, there are only 31 possible first positions after the ten-word
root. No assumption about the absence of cycles is needed.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitFresh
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
local notation "dec6" => Host.Tower.decode

noncomputable section

def fires (x : DenseJournal.Entry (Offer × Words)) (H : Oracle) :=
  x.value.2 ∉ keys x.log ∧ DenseSixCells.value H x.value.2 ∈ values x.value.1

def group (m : Nat) (p : Call Offer) (i : Nat) :=
  univ.filter fun f : Blocks.Table m => fires (pause p (i+1) (oracle f)) (oracle f)

variable {m : Nat} {p : Call Offer}

theorem cost (ok : Checked m p) (i : Nat) (H : Oracle) :
    let q := pause p (i+1)
    ((DenseJournal.tables m q H).filter fun f => fires (q (oracle f)) (oracle f)).card *
      2^192 ≤ 729 * (DenseJournal.tables m q H).card := by
  let q := pause p (i+1)
  let S := DenseJournal.tables m q H
  let d := (q H).value.2
  have len : d.length = 8 := by
    simp only [d,q,pause,DenseVisitChain.key_size]
  have eq : (S.filter fun f => fires (q (oracle f)) (oracle f)) =
      S.filter fun f => fires (q H) (oracle f) := by
    ext f
    simp only [mem_filter]
    apply and_congr_right
    intro hf
    have same : q (oracle f) = q H := (mem_filter.mp hf).2
    rw [same]
  change (S.filter _).card * _ ≤ 729 * S.card
  rw [eq]
  by_cases fresh : d ∉ keys (q H).log
  · have proof := DenseSixCells.multiple (DenseVisitChain.checked ok (i+1)) H
      (k := d) (by omega) (values (q H).value.1)
    rw [DenseEightKeys.new_key len fresh,show (2^32 : Nat)^6 = 2^192 by decide] at proof
    have size : (values (q H).value.1).card ≤ 729 := by
      rw [values]
      exact (DensePrefixSets.sizes ..).2.2
    have clean : (q H).value.2 ∉ keys (q H).log := fresh
    simp only [fires,clean]
    exact proof.trans (Nat.mul_le_mul_right _ size)
  · have old : ¬ (q H).value.2 ∉ keys (q H).log := fresh
    simp [fires,not_not.mp old]

theorem price (ok : Checked m p) (i : Nat) :
    (group m p i).card * 2^192 ≤ 729 * Fintype.card (Blocks.Table m) := by
  have bound := DenseVisitSplit.partition (m := m) (pause p (i+1)) (fun _ => 729)
    (fun H => fires (pause p (i+1) H) H) (cost ok i)
  rw [sum_const,card_univ,smul_eq_mul,mul_comm _ 729] at bound
  exact bound

def key (p : Call Offer) (H : Oracle) := path H (DenseVisitChain.root (p H).value) 31

def success (p : Call Offer) (H : Oracle) :=
  DenseSixCells.value H (key p H) ∈ values (p H).value

def later (m : Nat) (p : Call Offer) :=
  univ.filter fun f : Blocks.Table m =>
    key p (oracle f) ∉ keys (p (oracle f)).log ∧ success p (oracle f)

theorem later_bound (ok : Checked m p) :
    (later m p).card * 2^192 ≤ 22599 * Fintype.card (Blocks.Table m) := by
  have cover : later m p ⊆ (range 31).biUnion (group m p) := by
    intro f hf
    obtain ⟨_,fresh,good⟩ := mem_filter.mp hf
    rw [key] at fresh
    obtain ⟨i,lt,e,new⟩ := DenseVisitChain.start (DenseVisitChain.width _) fresh
    refine mem_biUnion.mpr ⟨i,mem_range.mpr lt,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simp only [fires,pause]
    refine ⟨new,?_⟩
    rw [e]
    exact good
  refine (Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (s := range 31) (fun i _ => price ok i)).trans ?_
  rw [sum_const,card_range,smul_eq_mul,← Nat.mul_assoc]

#print axioms cost
#print axioms price
#print axioms later_bound

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitFresh
