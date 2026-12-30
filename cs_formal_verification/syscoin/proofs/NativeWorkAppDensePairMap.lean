import NativeWorkAppDenseSerialFFT

/-!
The group, lane and within-lane index partition one stage. This
establishes the read and write addresses for both the two-lane forward
transform and the four-lane fused coefficient conversion.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePairMap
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
open DenseButterfly (lane)
local notation "dec6" => Host.Tower.decode
def slot (n d k b j : Nat) := (n*k+b)*d+j

variable {n d k b j : Nat}

theorem locate (lo : j < d) (bit : b < n) :
    let i := slot n d k b j
    i/d/n = k ∧ i/d%n = b ∧ i%d = j := by
  have hd : 0 < d := by omega
  have hn : 0 < n := by omega
  have q : slot n d k b j / d = n*k+b := by
    rw [slot,Nat.mul_comm _ d,Nat.add_comm,Nat.add_mul_div_left _ _ hd,
      Nat.div_eq_of_lt lo,Nat.zero_add]
  dsimp only
  rw [q,slot,Nat.add_comm (n*k),Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt bit,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bit,Nat.add_comm,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lo]
  exact ⟨rfl,rfl,rfl⟩

theorem disjoint {l c h : Nat} (lo : j < d) (bit : b < n) (lo' : h < d) (bit' : c < n)
    (eq : slot n d k b j = slot n d l c h) : k = l ∧ b = c ∧ j = h := by
  obtain ⟨g,a,r⟩ := locate (k := k) lo bit
  rw [eq] at g a r
  obtain ⟨g',a',r'⟩ := locate (k := l) lo' bit'
  exact ⟨g.symm.trans g',a.symm.trans a',r.symm.trans r'⟩

theorem covers (n d i : Nat) :
    slot n d (i/d/n) (i/d%n) (i%d) = i := by
  rw [slot,Nat.div_add_mod,Nat.mul_comm,Nat.div_add_mod]

theorem range_bound {count : Nat} (lo : j < d) (bit : b < n) (group : k < count) :
    slot n d k b j < n*count*d := by
  have lt : n*k+b < n*count := by
    calc
      _ < n*(k+1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ group
  calc
    _ < (n*k+b+1)*d := by rw [slot,Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ lt

theorem butterfly (tw f : Buffer) (lo : j < d) (bit : b < 2) :
    let i := 2*k*d+j
    DenseWeave.pass d tw f (slot 2 d k b j) = lane (f i) (f (i+d)) (tw k) b := by
  obtain ⟨g,v,r⟩ := locate (k := k) lo bit
  rw [DenseWeave.pass,g,v,r]

theorem quartet (m k j : Nat) (lo : j < 2^m) (f : Buffer) :
    let s := 2^m
    let i := 4*k*s+j
    let y := DenseFused.sweep m f
    y i = f i ∧ y (i+s) = f (i+s)-f i ∧
      y (i+2*s) = f (i+2*s)-f i ∧
      y (i+3*s) = (f (i+3*s)-f (i+s))-(f (i+2*s)-f i) := by
  let s := 2^m
  let i := 4*k*s+j
  have side (b : Nat) (h : b < 4) : (i+b*s)/s%4 = b := by
    have p := (locate (k := k) lo h).2.1
    have eq : i+b*s = slot 4 s k b j := by unfold i slot; rw [Nat.add_mul]; omega
    rw [eq]
    exact p
  have h0 : i/s%4 = 0 := by simpa using side 0 (by decide)
  have h1 : (i+s)/s%4 = 1 := by simpa using side 1 (by decide)
  have h2 := side 2 (by decide)
  have h3 := side 3 (by decide)
  change DenseFused.sweep m f i = _ ∧ DenseFused.sweep m f (i+s) = _ ∧
    DenseFused.sweep m f (i+2*s) = _ ∧ DenseFused.sweep m f (i+3*s) = _
  dsimp only [s] at h0 h1 h2 h3 ⊢
  simp only [DenseFused.sweep,h0,h1,h2,h3,show i+2^m-2^m=i by omega,
    show i+2*2^m-2*2^m=i by omega,show i+3*2^m-2*2^m=i+2^m by omega,
    show i+3*2^m-2^m=i+2*2^m by omega,show i+3*2^m-3*2^m=i by omega]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms locate
#print axioms disjoint
#print axioms covers
#print axioms range_bound
#print axioms butterfly
#print axioms quartet

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePairMap
