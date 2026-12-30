import NativeWorkAppDenseVisitSplit
import NativeWorkAppDenseVisitFirst

/-!
At a first visit a forecast may use the entire earlier transcript and
the current address. Charge the actual size of its set of six-word
values. Partition the original table space by the earlier transcript
only. This partition never includes the answer being charged.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitPrice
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
open DenseVisitFirst (first visited)
attribute [local irreducible] DenseVisitFirst.first DenseVisitFirst.visited
local notation "dec6" => Host.Tower.decode

abbrev Forecast := Log → Words → Finset (List Nat)
variable {m : Nat}

def price (a : Policy m) (b : Forecast) (xs : Log) :=
  match first a xs with
  | none => 0
  | some k => (b xs k).card

def hit (a : Policy m) (b : Forecast) (xs : Log) (H : Oracle) :=
  ∃ k, first a xs = some k ∧ DenseSixCells.value H k ∈ b xs k

noncomputable section

def part (a : Policy m) (b : Forecast) (n : Nat) (H : Oracle) :=
  (DenseJournal.tables m (before a n) H).filter fun f =>
    hit a b (past a (oracle f) n) (oracle f)

theorem bound (a : Policy m) (b : Forecast) (n : Nat) (H : Oracle) :
    (part a b n H).card * 2^192 ≤
      price a b (past a H n) * (DenseJournal.tables m (before a n) H).card := by
  have eq : part a b n H = (DenseJournal.tables m (before a n) H).filter
      (fun f => hit a b (past a H n) (oracle f)) := by
    ext f
    simp only [part,mem_filter]
    apply and_congr_right
    intro yes
    have same : past a (oracle f) n = past a H n :=
      congrArg Entry.log (mem_filter.mp (show f ∈ univ.filter
        (fun t => before a n (oracle t) = before a n H) from yes)).2
    rw [same]
  rw [eq,price]
  cases h : first a (past a H n) with
  | none => simp [hit,h]
  | some k =>
    obtain ⟨_,len,fresh⟩ := DenseVisitFirst.iff_first.mp h
    have more := DenseSixCells.multiple (DenseVisit.checked a n) H
      (k := k) (by omega) (b (past a H n) k)
    simp only [before] at more
    rw [DenseEightKeys.new_key len fresh,show (2^32 : Nat)^6 = 2^192 by decide] at more
    have replace (G : Oracle) : hit a b (past a H n) G ↔
        DenseSixCells.value G k ∈ b (past a H n) k := by
      constructor
      · rintro ⟨l,hl,hl'⟩
        cases Option.some.inj (hl.symm.trans h)
        exact hl'
      · exact fun hit' => ⟨k,h,hit'⟩
    simp only [replace]
    exact more

def events (a : Policy m) (b : Forecast) (n : Nat) :=
  univ.filter fun f : Blocks.Table m => hit a b (past a (oracle f) n) (oracle f)

theorem position (a : Policy m) (b : Forecast) (n : Nat) :
    (events a b n).card * 2^192 ≤ ∑ f : Blocks.Table m, price a b (past a (oracle f) n) := by
  exact DenseVisitSplit.partition (m := m) (before a n) (fun x => price a b x.log)
    (fun H => hit a b (past a H n) H) (bound a b n)

#print axioms bound
#print axioms position

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitPrice
