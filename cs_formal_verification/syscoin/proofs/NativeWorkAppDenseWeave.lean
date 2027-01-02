import NativeWorkAppDenseButterfly

/-!
Model the in-place stage by a fresh read of its disjoint pairs.
The distance doubles while the number of groups halves. The even
and odd rows after the first pass follow independent smaller runs.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWeave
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
open DenseButterfly (lane network)
open DenseBitPlane (rev)
local notation "dec6" => Host.Tower.decode
noncomputable section

def pass (d : Nat) (tw f : Buffer) (i : Nat) : F :=
  let k := i / d / 2
  let r := i % d
  lane (f (2*k*d+r)) (f (2*k*d+r+d)) (tw k) (i/d%2)

def run : Nat → Nat → Buffer → Buffer → Buffer
  | 0,_,_,f => f
  | n+1,d,tw,f => run n (2*d) tw (pass d tw f)

theorem quotient (i d b : Nat) (hb : b < 2) :
    (2*i+b)/(2*d) = i/d := by
  rw [← Nat.div_div_eq_div_mul,show (2*i+b)/2=i by omega]

theorem remainder (i d b : Nat) (hb : b < 2) :
    (2*i+b)%(2*d) = 2*(i%d)+b := by
  have a := Nat.mod_add_div (2*i+b) (2*d)
  rw [quotient i d b hb,Nat.mul_assoc] at a
  have h := Nat.mod_add_div i d
  omega

theorem separate (tw f : Buffer) (d b : Nat) (hb : b < 2) :
    selectBit (pass (2*d) tw f) b = pass d tw (selectBit f b) := by
  funext i
  simp only [pass,selectBit,quotient i d b hb,remainder i d b hb]
  congr 2 <;> ring

theorem slice (n : Nat) (tw f : Buffer) (d b : Nat) (hb : b < 2) :
    selectBit (run n (2*d) tw f) b = run n d tw (selectBit f b) := by
  induction n generalizing d f with
  | zero => rfl
  | succ n ih => rw [run,ih,separate tw f d b hb]; rfl

theorem start (n : Nat) (tw f : Buffer) (x : Nat) :
    run (n+1) 1 tw f x =
      run n 1 tw (selectBit (pass 1 tw f) (x%2)) (x/2) := by
  rw [run,← slice n tw _ 1 _ (by omega),selectBit,show 2*(x/2)+x%2=x by omega]

theorem unit (tw f : Buffer) (k b : Nat) (lt : b < 2) :
    selectBit (pass 1 tw f) b k = lane (f (2*k)) (f (2*k+1)) (tw k) b := by
  simp only [selectBit,pass,Nat.mul_one,Nat.div_one,Nat.mod_one,Nat.add_zero,
    show (2*k+b)/2=k by omega,show (2*k+b)%2=b by omega]

def TableOK (tw : Buffer) (n : Nat) (w : F) :=
  ∀ k : Nat, k < 2^n/2 → tw k = w^rev (n-1) k

theorem smaller {tw : Buffer} {w : F} {n : Nat} (ok : TableOK tw (n+1) w) :
    TableOK tw n (w*w) := by
  intro k hk
  cases n with
  | zero => omega
  | succ m =>
    rw [pow_succ] at hk
    have lo : k < 2^m := by omega
    have h := ok k (by rw [pow_succ,pow_succ]; omega)
    change tw k = w^rev (m+1) k at h
    rw [h,DenseBitPlane.extend lo,pow_mul,pow_two]
    rfl

theorem eq_network {tw : Buffer} {w : F} {n : Nat} {f g : Buffer}
    (ok : TableOK tw n w) (eq : ∀ i, i < 2^n → f i = g i) {x : Nat} (lt : x < 2^n) :
    run n 1 tw f x = network n w g x := by
  induction n generalizing w f g x with
  | zero =>
    have h : x = 0 := by omega
    rw [h]
    exact eq 0 (by decide)
  | succ n ih =>
    rw [pow_succ] at lt eq
    rw [start,network]
    refine ih (smaller ok) ?_ (by omega)
    intro k l
    rw [unit _ _ _ _ (by omega),DenseButterfly.split,
      eq (2*k) (by omega),eq (2*k+1) (by omega),ok k (by rw [pow_succ]; omega)]
    rfl

theorem natural {tw : Buffer} {w : F} {n : Nat} (ok : TableOK tw n w)
    (root : DenseButterfly.Root n w) (f : Buffer) {x : Nat} (lt : x < 2^n) :
    run n 1 tw (DenseButterfly.permute n f) x = DenseInterleave.series f (w^x) (2^n) := by
  rw [eq_network ok (fun _ _ => rfl) lt,DenseButterfly.natural n root]

#print axioms quotient
#print axioms remainder
#print axioms separate
#print axioms slice
#print axioms start
#print axioms unit
#print axioms smaller
#print axioms eq_network
#print axioms natural

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWeave
