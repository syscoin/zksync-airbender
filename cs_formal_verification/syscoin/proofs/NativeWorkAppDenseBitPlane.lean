import NativeWorkAppDenseFused

/-!
Index a bit-reversed copy from its natural-order source. Padding an
index with high zero bits scales the reversed exponent, which permits
one shared twiddle table across stages.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBitPlane
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseStride (Buffer)
local notation "dec6" => Host.Tower.decode
def rev : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,i => (i%2)*2^n + rev n (i/2)

theorem even (n i : Nat) : rev (n+1) (2*i) = rev n i := by
  rw [rev,show 2*i%2=0 by omega,show 2*i/2=i by omega,Nat.zero_mul,Nat.zero_add]

theorem odd (n i : Nat) : rev (n+1) (2*i+1) = 2^n + rev n i := by
  rw [rev,show (2*i+1)%2=1 by omega,show (2*i+1)/2=i by omega,Nat.one_mul]

theorem small (n i : Nat) : rev n i < 2^n := by
  induction n generalizing i with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    have h := ih (i/2)
    rw [rev,pow_succ]
    rcases show i%2=0 ∨ i%2=1 by omega with e|e <;> rw [e] <;> omega

theorem extend {n i : Nat} (h : i < 2^n) : rev (n+1) i = 2*rev n i := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    rw [this]; rfl
  | succ n ih =>
    rw [pow_succ] at h
    have p := ih (i := i/2) (by omega)
    rw [rev,p,rev.eq_2 i n,pow_succ]
    ring

theorem padded {n i : Nat} (h : i < 2^n) (k : Nat) :
    rev (n+k) i = 2^k * rev n i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,extend (show i < 2^(n+k) from h.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))),ih,pow_succ',Nat.mul_assoc]

theorem high {n i : Nat} (h : i < 2^n) : rev (n+1) (2^n+i) = 2*rev n i+1 := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    rw [this]; rfl
  | succ n ih =>
    rw [pow_succ] at h
    have p := ih (i := i/2) (by omega)
    rw [rev,pow_succ,show (2^n*2+i)%2=i%2 by omega,
      show (2^n*2+i)/2=2^n+i/2 by omega,p,rev.eq_2 i n]
    ring

theorem undo {n i : Nat} (h : i < 2^n) : rev n (rev n i) = i := by
  induction n generalizing i with
  | zero => exact (show 0=i by omega)
  | succ n ih =>
    rw [pow_succ] at h
    have p := ih (i := i/2) (by omega)
    rw [rev.eq_2 i n]
    rcases show i%2=0 ∨ i%2=1 by omega with e|e
    · rw [e,Nat.zero_mul,Nat.zero_add,extend (small n _),p]; omega
    · rw [e,Nat.one_mul,high (small n _),p]; omega

#print axioms even
#print axioms odd
#print axioms small
#print axioms extend
#print axioms padded
#print axioms high
#print axioms undo

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBitPlane
