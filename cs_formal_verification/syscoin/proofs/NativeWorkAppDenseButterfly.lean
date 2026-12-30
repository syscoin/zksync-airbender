import NativeWorkAppDenseBitPlane

/-!
The serial forward transform adds the two lanes and multiplies their
difference by a twiddle indexed by group. The even and odd output
indices select the corresponding half-size transforms.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseButterfly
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
open DenseInterleave (series)
open DenseBitPlane (rev)
open Finset
local notation "dec6" => Host.Tower.decode
noncomputable section

def Root (n : Nat) (w : F) := ∀ m : Nat, n = m+1 → w^(2^m) = -1

def lane (a b s : F) (j : Nat) := if j=0 then a+b else (a-b)*s

def part (n : Nat) (w : F) (f : Buffer) (j : Nat) : Buffer :=
  fun i => lane (f i) (f (i+2^n)) (w^i) j

def split (n : Nat) (w : F) (f : Buffer) (j : Nat) : Buffer :=
  fun k => lane (f (2*k)) (f (2*k+1)) (w^rev n k) j

def permute (n : Nat) (f : Buffer) : Buffer := fun k => f (rev n k)

def network : Nat → F → Buffer → Nat → F
  | 0,_,f,_ => f 0
  | n+1,w,f,x => network n (w*w) (split n w f (x%2)) (x/2)

theorem next {w : F} {n : Nat} (root : Root (n+1) w) : Root n (w*w) := by
  rintro m rfl
  rw [← pow_two,← pow_mul,← pow_succ',root _ rfl]

theorem permuted (n : Nat) (w : F) (f : Buffer) (j : Nat) :
    split n w (permute (n+1) f) j = permute n (part n w f j) := by
  funext k
  simp only [split,permute,DenseBitPlane.even,DenseBitPlane.odd,part,Nat.add_comm (2^n)]

theorem sign {w : F} {n : Nat} (root : Root (n+1) w) (x : Nat) :
    (w^x)^(2^n) = if x%2=0 then 1 else -1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,root _ rfl]
  have h : x=2*(x/2)+x%2 := by omega
  conv => lhs; rw [h,pow_add,pow_mul,neg_one_sq,one_pow,one_mul]
  rcases show x%2=0 ∨ x%2=1 by omega with e|e <;> simp [e]

theorem point (w : F) (x : Nat) :
    w^x = ((w*w)^(x/2))*w^(x%2) := by
  rw [← pow_two,← pow_mul,← pow_add,show 2*(x/2)+x%2=x by omega]

theorem halve {w : F} {n : Nat} (root : Root (n+1) w) (f : Buffer) (x : Nat) :
    series f (w^x) (2^(n+1)) =
      series (part n w f (x%2)) ((w*w)^(x/2)) (2^n) := by
  rw [series,pow_succ, Nat.mul_two,sum_range_add,← sum_add_distrib,series]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add,sign root,part,lane,Nat.add_comm i (2^n)]
  have h : (w^x)^i = ((w*w)^(x/2))^i * (w^(x%2))^i := by
    rw [← mul_pow,← point]
  rw [h]
  rcases show x%2=0 ∨ x%2=1 by omega with e|e <;> simp [e,Nat.add_comm (2^n) i] <;> ring

theorem natural (n : Nat) {w : F} (root : Root n w) (f : Buffer) (x : Nat) :
    network n w (permute n f) x = series f (w^x) (2^n) := by
  induction n generalizing w f x with
  | zero => simp [network,permute,rev,series]
  | succ n ih =>
    rw [network,permuted,ih (next root),halve root]

#print axioms next
#print axioms permuted
#print axioms sign
#print axioms point
#print axioms halve
#print axioms natural

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseButterfly
