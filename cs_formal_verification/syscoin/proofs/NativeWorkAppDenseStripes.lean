import NativeWorkAppDenseMobius
import NativeWorkAppDensePaths

/-!
Reference coefficient leaves for the first intermediate codeword.
The 32 low masks give the exponents inside the leaf. The remaining
18 bits give the powers of the point at the folded query index.
The CPU FFT and leaf conversion have a separate correspondence obligation.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStripes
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
open DenseChildren (address)
open DenseMobius (coeff foldCoeff order)
open DenseWhir (Round)
open DensePaths (Leaves Bound)
open DensePackets (pack)
local notation "dec6" => Host.Tower.decode

def internal : Round := ⟨5,19,10,18,150,20,2,12,25⟩

theorem scheduled : DenseWhir.schedule[1]? = some internal := by rfl

def inverse (i : Nat) :=
  i % 262144 * 4 + DenseWhir.revBits 2 (i / 262144)

theorem physical (i : Nat) (lt : i < 2^20) :
    DenseWhir.tree internal i < 2^20 ∧ inverse (DenseWhir.tree internal i) = i := by
  have split : i = 4 * (i/4) + i%4 := by omega
  have bound : i / 4 < 262144 := by omega
  have small : i % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize i / 4 = x at split bound
  generalize i % 4 = y at split small
  rw [split]
  interval_cases y <;> simp only [DenseWhir.tree,internal,inverse,DenseWhir.revBits] <;> omega

theorem logical (i : Nat) (lt : i < 2^20) :
    inverse i < 2^20 ∧ DenseWhir.tree internal (inverse i) = i := by
  have f : Function.Injective (fun j : Fin (2^20) =>
      (⟨DenseWhir.tree internal j.val,(physical _ j.isLt).1⟩ : Fin (2^20))) := by
    intro j k h
    have h' : DenseWhir.tree internal j.val = DenseWhir.tree internal k.val :=
      congrArg Fin.val h
    exact Fin.ext ((physical _ j.isLt).2.symm.trans
      ((congrArg inverse h').trans (physical _ k.isLt).2))
  obtain ⟨j,h⟩ := (Finite.injective_iff_surjective.mp f) ⟨i,lt⟩
  have eq : DenseWhir.tree internal j.val = i := congrArg Fin.val h
  rw [← eq,(physical _ j.isLt).2]
  exact ⟨j.isLt,rfl⟩

theorem arity (n : Nat) (bs : List Bool) (h : bs ∈ DenseMobius.order n) : bs.length = n := by
  induction n generalizing bs with
  | zero => simp [DenseMobius.order] at h; subst bs; rfl
  | succ n ih =>
    obtain ⟨q,m,k⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl | rfl <;> rw [List.length_cons,ih q m]

theorem block (lo hi : List Bool) :
    address (lo ++ hi) = address lo + 2^lo.length*address hi := by
  induction lo with
  | nil => simp [address]
  | cons b bs ih =>
    rw [List.cons_append,address,address,ih,List.length_cons,pow_succ]
    ring

theorem index (lo hi : List Bool) (a : lo ∈ DenseMobius.order 5) (b : hi ∈ DenseMobius.order 18) :
    address (lo ++ hi) = address lo + 32 * address hi ∧ (lo ++ hi).length = 23 := by
  rw [block,List.length_append,arity _ _ a,arity _ _ b]
  exact ⟨rfl,rfl⟩

def stripe (t : Col) (r : Elem) (lo : List Bool) :=
  (DenseMobius.order 18).map fun hi => foldCoeff t r (lo ++ hi)

def sample (t : Col) (r : Elem) (i : Nat) (lo : List Bool) :=
  Ext.horner (stripe t r lo) (DenseWhir.power internal i)

def leaf (t : Col) (r : Elem) (i : Nat) :=
  pack ((DenseMobius.order 5).map (sample t r (inverse i)))

theorem width (t : Col) (r : Elem) (i : Nat) :
    (leaf t r i).length = 192 := by
  rw [leaf,DensePackets.length,List.length_map,DenseMobius.size]
  rfl

theorem words (t : Col) (r : Elem) (i : Nat) (h : i < 2^20) :
    leaf t r (DenseWhir.tree internal i) = pack ((DenseMobius.order 5).map (sample t r i)) := by
  rw [leaf,(physical i h).2]

theorem canonical_leaf (t : Col) (r : Elem) (i : Nat) :
    (leaf t r i).all canonical = true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨x,hx,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  exact List.all_eq_true.mp (DenseParabola.limbs _ (Ext.horner_valid _ _)) w hw

#print axioms scheduled
#print axioms physical
#print axioms logical
#print axioms arity
#print axioms block
#print axioms index
#print axioms width
#print axioms words
#print axioms canonical_leaf

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStripes
