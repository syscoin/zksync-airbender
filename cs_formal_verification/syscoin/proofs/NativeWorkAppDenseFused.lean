import NativeWorkAppDenseInterleave

/-!
Fuse the two highest remaining strides of the hypercube transform.
The fourth store subtracts the already updated third entry. Both even
and odd dimensions reduce to the same descending scalar transform.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFused
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseStride (Buffer stage transform)
local notation "dec6" => Host.Tower.decode
noncomputable section

def sweep (m : Nat) (f : Buffer) (i : Nat) :=
  let s := 2^m
  match i / s % 4 with
  | 0 => f i
  | 1 => f i - f (i-s)
  | 2 => f i - f (i-2*s)
  | _ => (f i - f (i-2*s)) - (f (i-s) - f (i-3*s))

def convert : Nat → Buffer → Buffer
  | 0,f => f
  | 1,f => stage 0 f
  | m+2,f => convert m (sweep m f)

theorem previous (i s : Nat) (pos : 0 < s) (lt : 0 < i/s) :
    (i-s)/s = i/s-1 := by
  have h : s ≤ i := by
    by_contra! h
    rw [Nat.div_eq_of_lt h] at lt
    contradiction
  have eq := Nat.add_div_right (i-s) pos
  rw [Nat.sub_add_cancel h] at eq
  omega

theorem pair (m : Nat) (f : Buffer) :
    sweep m f = stage m (stage (m+1) f) := by
  funext i
  simp only [DenseStride.stage,pow_succ,← Nat.div_div_eq_div_mul,sweep]
  simp only [Nat.mul_comm (2^m) 2]
  have split : i/2^m%4=0 ∨ i/2^m%4=1 ∨ i/2^m%4=2 ∨ i/2^m%4=3 := by omega
  rcases split with h|h|h|h
  · simp only [h,show i/2^m%2 ≠ 1 by omega,show i/2^m/2%2 ≠ 1 by omega,↓reduceIte]
  · simp only [h,show i/2^m%2 = 1 by omega,previous i (2^m) (by positivity) (by by_contra! h0; have : i/2^m=0 := Nat.eq_zero_of_le_zero h0; rw [this] at h; contradiction),
      show i/2^m/2%2 ≠ 1 by omega,show (i/2^m-1)/2%2 ≠ 1 by omega,↓reduceIte]
  · simp only [h,show i/2^m%2 ≠ 1 by omega,show i/2^m/2%2 = 1 by omega,↓reduceIte]
  · simp only [h,show i/2^m%2 = 1 by omega,previous i (2^m) (by positivity) (by by_contra! h0; have : i/2^m=0 := Nat.eq_zero_of_le_zero h0; rw [this] at h; contradiction),
      show i/2^m/2%2 = 1 by omega,show (i/2^m-1)/2%2 = 1 by have hh := Nat.mod_le (i/2^m) 4; omega,↓reduceIte,
      show i-2^m-2*2^m = i-3*2^m by omega]

theorem equivalent (n : Nat) (f : Buffer) : convert n f = transform n f := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    rw [convert,pair,equivalent n]
    rfl

#print axioms previous
#print axioms pair
#print axioms equivalent

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFused
