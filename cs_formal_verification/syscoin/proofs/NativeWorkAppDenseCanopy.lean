import NativeWorkAppDenseStripes

/-!
Flatten the sixteen top digests in natural tree order. The resulting
array satisfies the same binding predicate used by the opening reader.
This is a reference commitment, using the fixed hash in DensePaths.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCanopy
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseVectors (Col)
open DensePaths (Bound Leaves)
open DenseStripes (leaf)
attribute [local irreducible] DensePaths.node DenseWhir.digest
local notation "dec6" => Host.Tower.decode

def list (f : Leaves) (l : Nat) (xs : List Nat) : Words :=
  xs.flatMap (DensePaths.node f l)

def cap (f : Leaves) (l : Nat) := list f l (List.range 16)

theorem size (f : Leaves) (l : Nat) (xs : List Nat) :
    (list f l xs).length = 8*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [list,List.flatMap_cons,List.length_append,DensePaths.size,← list,ih,List.length_cons]
    omega

theorem length (f : Leaves) (l : Nat) : (cap f l).length = 128 := by
  rw [cap,size,List.length_range]

theorem chunk (f : Leaves) (l : Nat) (xs : List Nat) (k : Nat) (lt : k < xs.length) :
    ((list f l xs).drop (8*k)).take 8 = DensePaths.node f l xs[k] := by
  induction xs generalizing k with
  | nil => contradiction
  | cons x xs ih =>
    rw [list,List.flatMap_cons,← list]
    cases k with
    | zero =>
      rw [Nat.mul_zero,List.drop_zero,← DensePaths.size f l x,List.take_left]
      rfl
    | succ k =>
      have sub : k < xs.length := by simpa using lt
      rw [show 8*(k+1) = (DensePaths.node f l x).length + 8*k by rw [DensePaths.size]; omega,
        ← List.drop_drop,List.drop_left,ih k sub]
      rfl

theorem bound (f : Leaves) (l : Nat) : Bound f l (cap f l) := by
  intro k lt
  rw [cap,chunk _ _ _ _ (by simpa),List.getElem_range]

def first (t : Col) (r : Elem) := cap (leaf t r) 16

theorem committed (t : Col) (r : Elem) :
    (first t r).length = 128 ∧
    Bound (leaf t r) (DenseStripes.internal.width - 4) (first t r) :=
  ⟨length _ _,bound _ _⟩

#print axioms size
#print axioms length
#print axioms chunk
#print axioms bound
#print axioms committed

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCanopy
