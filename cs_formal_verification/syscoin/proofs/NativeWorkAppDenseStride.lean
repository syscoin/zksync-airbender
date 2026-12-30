import NativeWorkAppDenseCosetChain

/-!
A full subtraction sweep in the serial hypercube transform touches
the upper half of every block. Splitting at the low bit reduces all
higher strides by two, without changing the order of the sweeps.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStride
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseReference (coordinates)

local notation "dec6" => Host.Tower.decode
noncomputable section
abbrev Buffer := Nat → F

def stage (m : Nat) (f : Buffer) (i : Nat) :=
  if i / 2^m % 2 = 1 then f i - f (i-2^m) else f i

def selectBit (f : Buffer) (b : Nat) : Buffer := fun i => f (2*i+b)

def transform : Nat → Buffer → Buffer
  | 0,f => f
  | n+1,f => transform n (stage n f)

theorem smaller (f : Buffer) (b : Nat) (lt : b < 2) (n : Nat) :
    selectBit (stage (n+1) f) b = stage n (selectBit f b) := by
  funext i
  simp only [selectBit,stage,pow_succ',← Nat.div_div_eq_div_mul,show (2*i+b)/2=i by omega]
  split
  · rename_i odd
    have h : 2^n ≤ i := by
      by_contra! h
      rw [Nat.div_eq_of_lt h] at odd
      contradiction
    rw [show 2*i+b-2*2^n = 2*(i-2^n)+b by omega]
  · rfl

theorem split_low (n : Nat) (f : Buffer) (i : Nat) :
    transform (n+1) f (2*i) = transform n (selectBit f 0) i ∧
    transform (n+1) f (2*i+1) =
      transform n (selectBit f 1) i - transform n (selectBit f 0) i := by
  induction n generalizing f with
  | zero =>
    simp only [transform,stage,pow_zero,Nat.div_one,selectBit,
      show (2*i)%2=0 by omega,show (2*i+1)%2=1 by omega,show 2*i+1-1=2*i by omega]
    simp
  | succ n ih =>
    have h := ih (stage (n+1) f)
    rw [smaller _ 0 (by decide),smaller _ 1 (by decide)] at h
    exact h

theorem local_only {f h : Buffer} (n : Nat) (eq : ∀ i, i < 2^n → f i = h i) :
    ∀ i, i < 2^n → transform n f i = transform n h i := by
  induction n generalizing f h with
  | zero => exact eq
  | succ n ih =>
    intro i lt
    rw [pow_succ'] at lt eq
    have lo := ih (f := selectBit f 0) (h := selectBit h 0)
      (fun j l => eq (2*j+0) (by omega)) (i/2) (by omega)
    have hi := ih (f := selectBit f 1) (h := selectBit h 1)
      (fun j l => eq (2*j+1) (by omega)) (i/2) (by omega)
    have hf := split_low n f (i/2)
    have hh := split_low n h (i/2)
    rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with a | a
    · rw [← a] at hf hh
      exact hf.1.trans (lo.trans hh.1.symm)
    · rw [← a] at hf hh
      exact hf.2.trans ((congrArg₂ (·-·) hi lo).trans hh.2.symm)

#print axioms smaller
#print axioms split_low
#print axioms local_only

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStride
