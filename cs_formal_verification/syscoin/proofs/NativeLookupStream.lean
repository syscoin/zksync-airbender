import NativeLookupTrials
import InitialDigest

/-!
SYSCOIN. Project the two chained digests of a lookup into the native
trial ledger. The projection is pointwise for any hash. It imposes no
law on the unused memory coordinates or on the two digest outputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeLookupStream
open NativeAttempts FreshTrials Finset Polynomial
open NativeSampler (limit reduce)
open NativeSampler.DrawLayout
open NativeSampler.LookupWork NativeSampler.LookupWork.Component
open Syscoin.BabyBear6.E39610A6 Syscoin.BabyBear6.E39610A6.Native
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] limit NativeSampler.support all draws hits

variable {M : Type} {space : Finset M} {k : Kind} {xs : List (L × Tuple k)}
    {H : Hash} {s : Digest} {n : Nonce} {x : Reply M}

/-- Hash the eight-word seed and two nonce limbs, then the first digest alone. -/
def Matches (H : Hash) (s : Digest) (n : Nonce) (x : Reply M) : Prop :=
  let first := H (input s n)
  x.1 = Paired.project (first, H (List.ofFn first))

theorem matches_iff (H : Hash) (s : Digest) (n : Nonce) (x : Reply M) :
    Matches H s n x ↔ x.1 = (work (stream H s n), lookup (stream H s n)) := by
  simp only [Matches,Paired.project,lookup_words,work,Paired.sampled]
  rfl

theorem live (same : Matches H s n x) (pad : x.2 ∈ range limit ×ˢ space) :
    x ∈ draws space := by
  rw [draws,mem_product,(matches_iff _ _ _ _).mp same]
  exact ⟨lookup_trial _,pad⟩

theorem work_iff (same : Matches H s n x) (k : Kind) :
    Lookup.work k x ↔ (H (input s n) 0).val ≤ (limit - 1) >>> (table .ff09 k).work := by
  rw [Lookup.work,(matches_iff _ _ _ _).mp same,Nat.shiftRight_eq_div_pow]
  rfl

/-- Reduced Montgomery words read from the padded draw at offset 1 + 6i. -/
def lanes (d : Stream) (i : Fin 2) :=
  (((buffer d 2).drop (1 + i.val * 6)).take 6).map reduce

theorem points (same : Matches H s n x) :
    let d := stream H s n
    coeffs (point x.1.2.1) = lanes d 0 ∧ coeffs (point x.1.2.2) = lanes d 1 := by
  rw [(matches_iff _ _ _ _).mp same]
  exact ⟨coefficients _ 0,coefficients _ 1⟩

theorem hit_iff (same : Matches H s n x) (pad : x.2 ∈ range limit ×ˢ space)
    (size : xs.length ≤ (lookupLayout k).fractions) :
    x ∈ hits (Action.lookup (space := space) k xs size).choice ↔
      (H (input s n) 0).val ≤ (limit - 1) >>> (table .ff09 k).work ∧
      lookup (stream H s n) ∈ NativeSampler.LookupWork.exceptions xs := by
  rw [Lookup.hit_iff (live same pad),work_iff same,(matches_iff _ _ _ _).mp same]

/-- Evaluate the signed rational identity using the two stored Ext6 values. -/
def identityAt (xs : List (L × Tuple k)) (alpha additive : L) : Prop :=
  ((projectTuples xs).map fun t => t.1 / (eval alpha t.2 + additive)).sum = 0

theorem balanced (same : Matches H s n x) (pad : x.2 ∈ range limit ×ˢ space)
    {size : xs.length ≤ (lookupLayout k).fractions}
    (miss : x ∉ hits (Action.lookup (space := space) k xs size).choice)
    (paid : (H (input s n) 0).val ≤ (limit - 1) >>> (table .ff09 k).work)
    (check : identityAt xs (point (lanes (stream H s n) 0)) (point (lanes (stream H s n) 1))) :
    Lookup.Balanced xs x := by
  have draw := live same pad
  have ok := (work_iff same k).mpr paid
  have regular := Lookup.paid_regular draw ok miss
  apply Lookup.paid_clean draw ok miss
  rw [← (points same).1,← (points same).2,point_coeffs,point_coeffs] at check
  exact (NativeSampler.LookupClearing.numerator_zero_iff _ _ _ regular).mpr check

#print axioms matches_iff
#print axioms live
#print axioms work_iff
#print axioms points
#print axioms hit_iff
#print axioms balanced
end Ledger.NativeLookupStream
end
