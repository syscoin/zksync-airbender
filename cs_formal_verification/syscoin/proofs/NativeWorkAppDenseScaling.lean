import NativeWorkAppDenseWeave

/-!
At height 24 the sequential coset copy uses two tables of length
4096, or skips multiplication for offset one. Combine scaling and
the forward transform with the two concrete domain generators.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseScaling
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
open WhirLocal.ShiftLists (pow_value)
open Finset
attribute [local irreducible] Whir.generator Whir.powBase
local notation "dec6" => Host.Tower.decode
noncomputable section

def chain (w : F) : Buffer
  | 0 => 1
  | n+1 => chain w n * w

def factorAt (w : F) (s i : Nat) :=
  chain w (i%s) * chain (chain w s) (i/s)

def copy (w : F) (f : Buffer) : Buffer :=
  if w = 1 then f else fun i => f i * factorAt w 4096 i

def twiddles (n : Nat) (w : F) : Buffer := DenseButterfly.permute (n-1) (chain w)

def forward (n : Nat) (w offset : F) (f : Buffer) :=
  DenseWeave.run n 1 (twiddles n w) (DenseButterfly.permute n (copy offset f))

theorem powers (w : F) (i : Nat) : chain w i = w^i := by
  induction i with
  | zero => exact (pow_zero w).symm
  | succ i ih => rw [chain,ih,pow_succ]

attribute [local irreducible] chain DenseWeave.run DenseInterleave.series

theorem indices {i : Nat} (h : i < 2^24) :
    i%4096 < 4096 ∧ i/4096 < 4096 := by omega

theorem scale (w : F) (s i : Nat) : factorAt w s i = w^i := by
  rw [factorAt,powers,powers,powers,← pow_mul,← pow_add,Nat.mod_add_div]

theorem copied (w : F) (f : Buffer) (i : Nat) : copy w f i = f i * w^i := by
  unfold copy
  split
  · subst w; simp
  · exact congrArg (f i * ·) (scale w 4096 i)

theorem scaled (w z : F) (f : Buffer) (n : Nat) :
    series (copy w f) z n = series f (w*z) n := by
  unfold series
  apply sum_congr rfl
  intro i _
  rw [copied,mul_pow,mul_assoc]

theorem table (n : Nat) (w : F) : DenseWeave.TableOK (twiddles n w) n w := by
  intro k _
  exact powers w (rev (n-1) k)

attribute [local irreducible] copy

theorem transform (n : Nat) (w offset : F) (root : DenseButterfly.Root n w) (f : Buffer)
    {i : Nat} (h : i < 2^n) :
    forward n w offset f i = series f (offset*w^i) (2^n) := by
  rw [forward,DenseWeave.natural (table n w) root _ h,scaled]


#print axioms powers
#print axioms indices
#print axioms scale
#print axioms copied
#print axioms scaled
#print axioms table
#print axioms transform

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseScaling
