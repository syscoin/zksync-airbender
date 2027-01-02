import NativeWorkAppDenseVisitPrice

/-!
Aggregate on the original table population. The witness depth in the
unbounded statement is derived from the tables with hits. It is never
used as a cost multiplier. In particular an implementation need not
pay for slots after it stopped.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitTotal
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
attribute [local irreducible] DenseJournal.tables DenseJournal.paths Fintype.card
attribute [local irreducible] DenseSixCells.value DenseSixCells.extra DenseExposure.seen
attribute [local irreducible] DenseDomain.domain DenseEightKeys.keys
open DenseVisit (Ask Policy issue before)
open DenseVisit renaming history → past
attribute [local irreducible] DenseVisit.history DenseVisit.issue
open DenseVisitFirst (first visited)
attribute [local irreducible] DenseVisitFirst.first DenseVisitFirst.visited
open DenseVisitPrice (Forecast price hit events)
attribute [local irreducible] DenseVisitPrice.hit DenseVisitPrice.price DenseVisitPrice.events
local notation "dec6" => Host.Tower.decode

noncomputable section
variable {m : Nat}

def bill (a : Policy m) (b : Forecast) (H : Oracle) (n : Nat) :=
  ∑ i ∈ range n, price a b (past a H i)

def found (a : Policy m) (b : Forecast) (H : Oracle) :=
  ∃ i, hit a b (past a H i) H

def caught (a : Policy m) (b : Forecast) :=
  univ.filter fun f : Blocks.Table m => found a b (oracle f)

theorem finite (a : Policy m) (b : Forecast) (n : Nat) :
    ((range n).biUnion (DenseVisitPrice.events a b)).card * 2^192 ≤
      ∑ f : Blocks.Table m, bill a b (oracle f) n := by
  have bound := card_biUnion_le (s := range n) (t := DenseVisitPrice.events a b)
  refine (Nat.mul_le_mul_right (2^192) bound).trans ?_
  rw [sum_mul]
  unfold bill
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun i _ => DenseVisitPrice.position a b i


theorem aggregate (a : Policy m) (b : Forecast) :
    ∃ n, (caught a b).card * 2^192 ≤ ∑ f : Blocks.Table m, bill a b (oracle f) n := by
  let w (f : Blocks.Table m) :=
    if h : found a b (oracle f) then
      Classical.choose (show ∃ i, hit a b (past a (oracle f) i) (oracle f) from h) else 0
  let n := (caught a b).sup w + 1
  have sub : caught a b ⊆ (range n).biUnion (DenseVisitPrice.events a b) := by
    intro f hf
    have yes : found a b (oracle f) := (mem_filter.mp hf).2
    have lt : w f < n := Nat.lt_succ_of_le (le_sup (f := w) hf)
    refine mem_biUnion.mpr ⟨w f,mem_range.mpr lt,?_⟩
    rw [DenseVisitPrice.events,mem_filter]
    refine ⟨mem_univ _,?_⟩
    simp only [w,dite_eq_left yes]
    exact Classical.choose_spec (show ∃ i, hit a b (past a (oracle f) i) (oracle f) from yes)
  exact ⟨n,(Nat.mul_le_mul_right _ (card_le_card sub)).trans (finite a b n)⟩

theorem flat {a : Policy m} {H : Oracle} (b : Forecast) {n : Nat}
    (stop : a (past a H n) = .stop) (d : Nat) :
    bill a b H (n+d) = bill a b H n := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc,bill,sum_range_succ,DenseVisit.stopped a H stop,DenseVisitPrice.price,DenseVisitFirst.first,stop]
    exact (Nat.add_zero _).trans ih

theorem stopped (a : Policy m) (b : Forecast) (endAt : Blocks.Table m → Nat)
    (halts : ∀ f, a (past a (oracle f) (endAt f)) = .stop) :
    (caught a b).card * 2^192 ≤ ∑ f : Blocks.Table m, bill a b (oracle f) (endAt f) := by
  obtain ⟨n,le⟩ := aggregate a b
  apply le.trans
  apply sum_le_sum
  intro f _
  rcases le_total n (endAt f) with short | long
  · exact sum_le_sum_of_subset (range_mono short)
  · obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le long
    rw [ed,flat b (halts f)]

#print axioms finite
#print axioms aggregate
#print axioms flat
#print axioms stopped

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitTotal
