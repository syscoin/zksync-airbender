import NativeWorkAppDenseColumnRun

/-!
The diagnostic reads the original Boolean table and eliminates high
variables first. Both offsets share the high coordinates. The final
two evaluations use the low variable with opposing signs.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDirectPair
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseStride (Buffer selectBit)
open DenseInterleave (value input)
open DenseOffsets (domain)
attribute [local irreducible] DenseInterleave.value DenseOffsets.domain DenseSerialFFT.output
local notation "dec6" => Host.Tower.decode
noncomputable section

def blend (a b t : F) := a+(b-a)*t

def shrink (f : Buffer) (n : Nat) (z : F) : Buffer :=
  fun i => blend (f i) (f (i+2^n)) (z^(2^n))

def direct : Nat → Buffer → F → F
  | 0,f,_ => f 0
  | n+1,f,z => direct n (shrink f n z) z

theorem select (f : Buffer) (n b : Nat) (z : F) :
    selectBit (shrink f (n+1) z) b = shrink (selectBit f b) n (z*z) := by
  funext i
  simp only [shrink,selectBit,show (2:Nat)^(n+1)=2*2^n by rw [pow_succ'],pow_mul,pow_two]
  rw [show 2*i+b+2*2^n=2*(i+2^n)+b by omega]

theorem pair (n : Nat) (f : Buffer) (z : F) :
    direct (n+1) f z =
      blend (direct n (selectBit f 0) (z*z)) (direct n (selectBit f 1) (z*z)) z := by
  induction n generalizing f with
  | zero => simp [direct,shrink,selectBit]
  | succ n ih =>
    rw [direct,ih,select,select]
    rfl

theorem equivalent (n : Nat) (f : Buffer) (z : F) :
    direct n f z = value n f z := by
  induction n generalizing z f with
  | zero =>
    rw [DenseInterleave.exact_value]
    rfl
  | succ n ih =>
    rw [pair,DenseInterleave.halve,ih,ih,blend]
    ring

def both (n : Nat) (f : Buffer) (z : F) :=
  let lo := direct n (selectBit f 0) (z*z)
  let hi := direct n (selectBit f 1) (z*z)
  (blend lo hi z, blend lo hi (-z))

theorem shared (n : Nat) (f : Buffer) (z : F) :
    both n f z = (value (n+1) f z,value (n+1) f (-z)) := by
  rw [← equivalent,← equivalent,pair,pair n f (-z),neg_mul_neg]
  rfl

theorem sign : domain 25 ^ (2^24) = -1 := by
  have sq : domain 25 ^ 2 = domain 24 := by
    rw [DenseOffsets.domain,DenseOffsets.domain,← pow_mul]
    rfl
  rw [show (2^24:Nat)=2*2^23 by decide,pow_mul,sq,DenseOffsets.root 23 rfl]

theorem relative (a x : Nat) :
    DenseReference.root a x = domain 25 ^ (2*x+a) := by
  rw [← DenseOffsets.point,DenseOffsets.offset,DenseScaling.powers]
  have sq : domain 24 = domain 25 ^ 2 := by
    rw [DenseOffsets.domain,DenseOffsets.domain,← pow_mul]
    rfl
  rw [sq,← pow_mul,← pow_add,Nat.add_comm]

theorem actual (f : Buffer) {i : Nat} (h : i < 2^24) :
    let c := i%2
    let r := i/2
    both 23 f (domain 25 ^ i) =
      (DenseSerialFFT.output f c r,DenseSerialFFT.output f c (r+2^23)) := by
  dsimp only
  rw [shared,DenseSerialFFT.value _ _ (by omega),DenseSerialFFT.value _ _ (by omega),
    relative,relative,show 2*(i/2+2^23)+i%2=i+2^24 by omega,show 2*(i/2)+i%2=i by omega,
    pow_add,sign,mul_neg_one]

#print axioms select
#print axioms pair
#print axioms equivalent
#print axioms shared
#print axioms sign
#print axioms relative
#print axioms actual

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDirectPair
