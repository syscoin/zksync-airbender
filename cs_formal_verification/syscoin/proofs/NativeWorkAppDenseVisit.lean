import NativeWorkAppDenseFrameReport
import NativeWorkAppDenseEightKeys

/-!
A caller may choose the next address from the entire ordered list of
answers so far. A partial work probe exposes only word zero. Decisions
to stop or retry are made on the same table, with no filtering on how
the caller later uses the result. Fix external coins in the policy.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisit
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
attribute [local irreducible] DenseJournal.tables DenseJournal.paths Fintype.card
attribute [local irreducible] DenseSixCells.value DenseSixCells.extra DenseExposure.seen
attribute [local irreducible] DenseDomain.domain DenseEightKeys.keys
local notation "dec6" => Host.Tower.decode

inductive Ask (m : Nat) where
  | stop
  | probe (k : Words) (width : k.length = 10)
  | read (k : Words) (width : k.length ≤ m+10)

abbrev Policy (m : Nat) := Log → Ask m

variable {m : Nat}

def issue (H : Oracle) : Ask m → Log
  | .stop => []
  | .probe k _ => [.partialWord k (H k 0)]
  | .read k _ => [.full k (H k)]

def history (a : Policy m) (H : Oracle) : Nat → Log
  | 0 => []
  | n+1 =>
    let xs := history a H n
    xs ++ issue H (a xs)

def before (a : Policy m) (n : Nat) : Call Unit := fun H => ⟨(),history a H n⟩

theorem faithful (H : Oracle) (x : Ask m) : Fits H (issue H x) := by
  cases x <;> simp [issue,Fits,DenseDriver.Answers]

theorem equal (H G : Oracle) (x : Ask m) (f : Fits G (issue H x)) :
    issue H x = issue G x := by
  cases x with
  | stop => rfl
  | probe k _ =>
    have eq : G k 0 = H k 0 := f _ List.mem_cons_self
    rw [issue,issue,eq]
  | read k _ =>
    have eq : G k = H k := f _ List.mem_cons_self
    rw [issue,issue,eq]

theorem limited (H : Oracle) (x : Ask m) : seen (issue H x) ⊆ DenseDomain.domain m := by
  cases x with
  | stop => rw [issue,DenseExposure.empty]; exact empty_subset _
  | probe k h =>
    rw [issue,DenseExposure.cons,DenseExposure.empty,union_empty,DenseExposure.slots,
      singleton_subset_iff]
    exact DenseDomain.mem_iff.mpr (by omega)
  | read k h =>
    rw [issue,DenseExposure.cons,DenseExposure.empty,union_empty,DenseExposure.slots]
    intro c mem
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    exact DenseDomain.mem_iff.mpr h

theorem checked (a : Policy m) (n : Nat) : Checked m (before a n) := by
  induction n with
  | zero => exact DenseJournal.constant m ()
  | succ n ih =>
    constructor
    · intro H
      simp only [before,history,DenseDriver.appended]
      exact ⟨ih.fits H,faithful _ _⟩
    · intro H G ok
      simp only [before,history,DenseDriver.appended] at ok
      have e : history a H n = history a G n :=
        congrArg Entry.log (ih.replay H G ok.1)
      simp only [before,history]
      rw [equal H G _ ok.2,e]
    · intro H
      simp only [before,history,DenseExposure.append]
      exact union_subset (ih.bound H) (limited ..)

theorem stopped (a : Policy m) (H : Oracle) {n : Nat} (done : a (history a H n) = .stop)
    (d : Nat) : history a H (n+d) = history a H n := by
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc,history,ih,done,issue,List.append_nil]

#print axioms faithful
#print axioms equal
#print axioms limited
#print axioms checked
#print axioms stopped

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisit
