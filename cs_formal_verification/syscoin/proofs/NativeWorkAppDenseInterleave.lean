import NativeWorkAppDenseStride

/-!
Evaluate the natural-order coefficients produced by the descending
subtraction sweeps. Splitting the sum at even and odd exponents
recovers exactly the little-endian interpolation used for the job.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseInterleave
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseStride (Buffer transform selectBit)
open DenseReference (coordinates)
open Finset
local notation "dec6" => Host.Tower.decode
noncomputable section

def series (f : Buffer) (z : F) (n : Nat) := ∑ i ∈ range n, f i * z^i

theorem pair (f : Buffer) (z : F) (m : Nat) :
    series f z (2*m) = series (selectBit f 0) (z*z) m + z * series (selectBit f 1) (z*z) m := by
  induction m with
  | zero => simp [series]
  | succ m ih =>
    unfold series at *
    rw [show 2*(m+1) = 2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,sum_range_succ,pow_succ z (2*m),pow_mul z 2 m,pow_two]
    simp only [selectBit,Nat.add_zero]
    ring

theorem subtract (f h : Buffer) (z : F) (n : Nat) :
    series (fun i => f i-h i) z n = series f z n - series h z n := by
  simp only [series,sub_mul,sum_sub_distrib]

def value (n : Nat) (f : Buffer) (z : F) := series (transform n f) z (2^n)

theorem halve (n : Nat) (f : Buffer) (z : F) :
    value (n+1) f z = (1-z)*value n (selectBit f 0) (z*z) +
      z*value n (selectBit f 1) (z*z) := by
  have lo : selectBit (transform (n+1) f) 0 = transform n (selectBit f 0) :=
    funext fun i => (DenseStride.split_low n f i).1
  have hi : selectBit (transform (n+1) f) 1 =
      fun i => transform n (selectBit f 1) i - transform n (selectBit f 0) i :=
    funext fun i => (DenseStride.split_low n f i).2
  unfold value
  rw [pow_succ',pair,lo,hi,subtract]
  ring

theorem exact_value (n : Nat) (f : Buffer) (z : F) :
    value n f z = DenseReference.evaluate (f ∘ Weighted.index) (coordinates z n) := by
  induction n generalizing f z with
  | zero => simp [value,series,transform,DenseReference.evaluate,coordinates,Weighted.index]
  | succ n ih =>
    rw [halve,ih,ih,coordinates,DenseReference.evaluate]
    rfl

def input (jobs : Masks.Jobs) (j : Nat) : Buffer :=
  fun i => Native.fromRaw (MemoryCells.raw ((jobs 6).read j i).toNat).val

theorem address (jobs : Masks.Jobs) (j : Nat) :
    input jobs j ∘ Weighted.index = DenseReference.address jobs j := rfl

theorem column (jobs : Masks.Jobs) (a j x : Nat) :
    value 24 (input jobs j) (DenseReference.root a x) = DenseReference.value jobs a j x := by
  rw [exact_value,address]
  rfl

#print axioms pair
#print axioms subtract
#print axioms halve
#print axioms exact_value
#print axioms address
#print axioms column

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseInterleave
