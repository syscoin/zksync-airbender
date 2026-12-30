import NativeWorkAppDenseHandoff

/-!
BitSource and assemble_query_index consume increasing little-endian
bits. The verifier uses one u64 window. For the base round every
semantic bit lies strictly after the work word and before padding.
The last window can still read the unused high word.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePacking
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
open DenseWhir (query)
local notation "dec6" => Host.Tower.decode

def source (raw : Words) (b : Nat) :=
  (atWord raw (1+b/32)).toNat.testBit (b%32)

def collect (bit : Nat → Bool) : Nat → Nat → Nat
  | _,0 => 0
  | j,n+1 => Nat.bit (bit j) (collect bit (j+1) n)

theorem bit_at (bit : Nat → Bool) (j n k : Nat) :
    (collect bit j n).testBit k = (decide (k < n) && bit (j+k)) := by
  induction n generalizing j k with
  | zero => simp [collect]
  | succ n ih =>
    cases k with
    | zero => simp [collect]
    | succ k =>
      simp only [collect,Nat.testBit_bit_succ,ih,Nat.succ_lt_succ_iff,
        show j+1+k = j+(k+1) by omega]

theorem window (raw : Words) (j k : Nat) (inside : k < 24) :
    let lo := (atWord raw (1+j/32)).toNat
    let hi := (atWord raw (2+j/32)).toNat
    (lo + hi*2^32).testBit (k+j%32) = source raw (j+k) := by
  dsimp only
  rw [Nat.add_comm _ (_ * _),Nat.mul_comm _ (2^32),
    Nat.testBit_two_pow_mul_add _ (atWord raw (1+j/32)).isLt,source]
  split
  · rw [show 1+(j+k)/32 = 1+j/32 by omega,show (j+k)%32 = k+j%32 by omega]
  · rw [show 1+(j+k)/32 = 2+j/32 by omega,show (j+k)%32 = k+j%32-32 by omega]

theorem agreement (raw : Words) (i : Nat) :
    query base raw i = collect (source raw) (i*24) 24 := by
  apply Nat.eq_of_testBit_eq
  intro k
  unfold query
  simp only [show base.width = 24 by rfl,Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow,bit_at]
  by_cases h : k < 24
  · rw [window _ _ _ h]
  · simp [h]

theorem available {raw : Words} (length : raw.length = 248) {i k : Nat}
    (valid : i < 328) (inside : k < 24) :
    1 ≤ 1+(i*24+k)/32 ∧ 1+(i*24+k)/32 < 247 ∧ 2+(i*24)/32 < raw.length ∧
      1+(i*24+k)/32 < raw.length := by omega

theorem payload {xs ys : Words}
    (same : ∀ w, 1 ≤ w → w < 247 → atWord xs w = atWord ys w)
    {i : Nat} (valid : i < 328) :
    query base xs i = query base ys i := by
  rw [agreement,agreement]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [bit_at,bit_at]
  by_cases h : k < 24
  · rw [source,source,same _ (by omega) (by omega)]
  · simp [h]

theorem indices (raw : Words) {i : Nat} :
    query base raw i < 2^24 :=
  Nat.mod_lt _ (by decide : 0 < 2^24)

theorem last : 1+(327*24+23)/32 = 246 ∧ (327*24+23)%32 = 31 ∧
    2+(327*24)/32 = 247 ∧ 328*24 = 246*32 := by decide

#print axioms bit_at
#print axioms window
#print axioms agreement
#print axioms available
#print axioms payload
#print axioms indices
#print axioms last

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePacking
