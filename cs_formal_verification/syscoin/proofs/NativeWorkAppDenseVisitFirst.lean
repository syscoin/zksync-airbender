import NativeWorkAppDenseVisit

/-!
Index the first full read of each eight-word input by its actual
position, even when a caller makes the same request later. Partial
worker reads are ten words wide and remain in the prior history.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitFirst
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
open DenseVisit (Ask Policy issue before)
open DenseVisit renaming history → past
attribute [local irreducible] DenseVisit.history DenseVisit.issue
local notation "dec6" => Host.Tower.decode

variable {m : Nat}

def first (a : Policy m) (xs : Log) : Option Words :=
  match a xs with
  | .read k _ => if k.length = 8 ∧ k ∉ keys xs then some k else none
  | _ => none

theorem iff_first {a : Policy m} {xs : Log} {k : Words} :
    first a xs = some k ↔ (∃ h, a xs = .read k h) ∧ k.length = 8 ∧ k ∉ keys xs := by
  unfold first
  cases a xs with
  | stop | probe => simp
  | read l h =>
    simp only
    split
    · rename_i cond
      constructor
      · intro eq
        cases eq
        exact ⟨⟨h,rfl⟩,cond⟩
      · rintro ⟨⟨_,eq⟩,_⟩
        cases eq
        rfl
    · rename_i no
      constructor
      · intro eq; contradiction
      · rintro ⟨⟨_,eq⟩,ok⟩
        cases eq
        exact (no ok).elim

def visited (a : Policy m) (H : Oracle) (n : Nat) := (keys (past a H n)).toFinset

theorem empty (a : Policy m) (H : Oracle) : visited a H 0 = ∅ := by
  simp [visited,past,keys,DenseEightLog.keep]

theorem step (a : Policy m) (H : Oracle) (n : Nat) :
    visited a H (n+1) =
      match first a (past a H n) with
      | some k => insert k (visited a H n)
      | none => visited a H n := by
  rw [visited,past,first]
  cases a (past a H n) with
  | stop => simp [issue,visited]
  | probe k w =>
    simp [issue,visited,keys,DenseEightLog.keep,List.filter_append,partialKey,w]
  | read k w =>
    by_cases len : k.length = 8
    · have add : keys (past a H n ++ issue H (.read k w)) = keys (past a H n) ++ [k] := by
        simp [issue,keys,DenseEightLog.keep,List.filter_append,partialKey,len]
      rw [add]
      by_cases mem : k ∈ keys (past a H n)
      · have hit : k ∈ visited a H n := List.mem_toFinset.mpr mem
        simp only [List.toFinset_append,List.toFinset_cons,List.toFinset_nil]
        change visited a H n ∪ insert k ∅ = _
        simp [len,mem,union_singleton,insert_eq_of_mem hit]
      · simp [len,mem,visited,union_singleton]
    · simp [len,issue,visited,keys,DenseEightLog.keep,List.filter_append,partialKey]

theorem exists_before {a : Policy m} {H : Oracle} {n : Nat} {k : Words} :
    k ∈ visited a H n ↔ ∃ i < n, first a (past a H i) = some k := by
  induction n with
  | zero => simp [empty]
  | succ n ih =>
    rw [step]
    have endpt : (∃ i < n+1, first a (past a H i) = some k) ↔
        first a (past a H n) = some k ∨ k ∈ visited a H n := by
      rw [ih]
      constructor
      · rintro ⟨i,lt,eq⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | earlier
        · exact .inl eq
        · exact .inr ⟨i,earlier,eq⟩
      · rintro (eq|⟨i,lt,eq⟩)
        · exact ⟨n,by omega,eq⟩
        · exact ⟨i,by omega,eq⟩
    rw [endpt]
    cases first a (past a H n) <;> simp [eq_comm]

theorem once {a : Policy m} {H : Oracle} {i j : Nat} {k : Words}
    (x : first a (past a H i) = some k) (y : first a (past a H j) = some k) : i = j := by
  have left : k ∉ visited a H i := fun h => (iff_first.mp x).2.2 (List.mem_toFinset.mp h)
  have right : k ∉ visited a H j := fun h => (iff_first.mp y).2.2 (List.mem_toFinset.mp h)
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (right (exists_before.mpr ⟨i,lt,x⟩)).elim
  · exact eq
  · exact (left (exists_before.mpr ⟨j,gt,y⟩)).elim

#print axioms iff_first
#print axioms empty
#print axioms step
#print axioms exists_before
#print axioms once

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitFirst
