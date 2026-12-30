import NativeWorkAppDensePacking

/-!
Preserve the original draw number when sorting leaves. Two equal
indices keep two different coefficient slots. The low bit chooses the
base coset and the remaining bits choose its leaf.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseShuffle
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseBoundary (base)
open DenseWhir (Query ordered query tree)
open DensePacking (collect source)
local notation "dec6" => Host.Tower.decode

def leaf (i : Nat) := (i%2)*2^23+i/2
def original (xs : Words) (j : Nat) :=
  let i := collect (DensePacking.source xs) (j*24) 24
  Query.mk (leaf i) i j

def le (a b : Query) := decide (a.tree < b.tree ∨ (a.tree = b.tree ∧ a.input ≤ b.input))

theorem geometry (i : Nat) : tree base i = leaf i := by
  change ((i%2)*2^0 + 0) * (2^23) + i/2 = _
  simp [leaf]

theorem invert {i : Nat} (h : i < 2^24) :
    leaf i < 2^24 ∧ (leaf i)%2^23*2+(leaf i)/2^23 = i := by
  unfold leaf
  omega

theorem sequence_eq (xs : Words) :
    DenseWhir.ordered base xs = ((List.range 328).map (original xs)).mergeSort le := by
  simp only [DenseWhir.ordered,geometry,DensePacking.agreement]
  rfl

theorem permutation (xs : Words) :
    (DenseWhir.ordered base xs).Perm ((List.range 328).map (original xs)) := by
  rw [sequence_eq]
  exact List.mergeSort_perm _ _

theorem slots (xs : Words) :
    ((DenseWhir.ordered base xs).map Query.input).Perm (List.range 328) := by
  simpa [List.map_map,Function.comp_def,original] using (permutation xs).map Query.input

theorem slot_count (xs : Words) : (DenseWhir.ordered base xs).length = 328 := by
  simpa using (slots xs).length_eq

theorem indexed {xs : Words} {q : Query} (mem : q ∈ DenseWhir.ordered base xs) :
    q.input < 328 ∧ q.index = query base xs q.input ∧
    q.tree = leaf q.index ∧ q.tree < 2^24 ∧ q.tree%2^23*2+q.tree/2^23 = q.index := by
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp ((permutation xs).mem_iff.mp mem)
  rw [List.mem_range] at m
  simp only [original,← DensePacking.agreement]
  exact ⟨m,trivial,trivial,invert (DensePacking.indices xs)⟩

theorem sorted (xs : Words) :
    (DenseWhir.ordered base xs).Pairwise fun a b => a.tree < b.tree ∨ (a.tree = b.tree ∧ a.input ≤ b.input) := by
  rw [sequence_eq]
  have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    intros
    omega
  have tot : ∀ a b, (le a b || le b a) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    intros
    omega
  simpa only [le,decide_eq_true_eq] using List.pairwise_mergeSort tr tot
    ((List.range 328).map (original xs))

theorem distinct (xs : Words) :
    (DenseWhir.ordered base xs).Pairwise fun a b => a.input ≠ b.input := by
  have h := (slots xs).nodup_iff.mpr List.nodup_range
  rw [List.Nodup,List.pairwise_map] at h
  exact h

theorem stable (xs : Words) :
    (DenseWhir.ordered base xs).Pairwise fun a b => a.tree = b.tree → a.input < b.input := by
  refine (List.pairwise_and_iff.mpr ⟨sorted xs,distinct xs⟩).imp ?_
  intro a b both eq
  omega

#print axioms geometry
#print axioms invert
#print axioms sequence_eq
#print axioms permutation
#print axioms slots
#print axioms slot_count
#print axioms indexed
#print axioms sorted
#print axioms distinct
#print axioms stable

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseShuffle
