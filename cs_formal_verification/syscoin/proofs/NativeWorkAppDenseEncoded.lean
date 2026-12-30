import NativeWorkAppDenseParity

/-!
Relate natural-order coset buffers to physical-column interpolation.
The two offsets use rows r and r+2^23 of the same coset. Dot products
in the verifier reverse the argument order of the batching routine.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEncoded
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseGather (Columns leafAt)
open DenseShuffle (leaf)
open DenseQuadratic (powers)
open NativeSampler.Layer (interp)
open DenseAbscissa (point other)
open Finset
attribute [local irreducible] Host.Tower.decode DenseWhir.ordered Whir.powers
local notation "dec6" => Host.Tower.decode
def entry (a x : Nat) := point (2*x+a)

def lane (ws : Words) (b : Nat) :=
  (List.range 32).map fun k => Whir.embed (atWord ws (2*k+b))

noncomputable section

def Matches (d : Masks.Jobs) (c : Columns) :=
  ∀ a j x, a < 2 → j < 32 → x < 2^24 →
    dec6 (Whir.embed (c a j x)) =
      interp (DenseAddress.physical d j) (powers (entry a x) 24)

theorem reverse (xs ys : List L) : Reduction.dot xs ys = Reduction.dot ys xs := by
  induction xs generalizing ys with
  | nil => simp [Reduction.dot]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Reduction.dot]
    | cons y ys =>
      change x*y + Reduction.dot xs ys = y*x + Reduction.dot ys xs
      rw [mul_comm x,ih]

theorem at_offset {i b k : Nat} (small : i < 2^24) (offset : b < 2) (col : k < 32)
    (c : Columns) :
    DenseBatch.atClaim (lane (leafAt c (leaf i)) b) k =
      dec6 (Whir.embed (c (i%2) k (b*2^23+i/2))) := by
  have lt : 2*k+b < (leafAt c (leaf i)).length := by rw [DenseGather.width]; omega
  simp only [DenseBatch.atClaim,lane,List.getElem?_map,List.getElem?_range col,Option.map_some,
    Option.getD_some,atWord,List.getElem?_eq_getElem lt]
  obtain ⟨coset,row⟩ := DenseGather.address small
  simp only [leafAt,List.getElem_ofFn,coset,row,show (2*k+b)/2=k by omega,
    show (2*k+b)%2=b by omega]

theorem first (i : Nat) : entry (i%2) (0*2^23+i/2) = point i := by
  rw [entry,show 2*(0*2^23+i/2)+i%2 = i by omega]

theorem second (i : Nat) : entry (i%2) (1*2^23+i/2) = other i := by
  unfold entry point other
  rw [show 2*(2*(1*2^23+i/2)+i%2) = 2*i+2^25 by omega]

theorem mixed {c : Columns} {d : Masks.Jobs} (h : Matches d c) {i b : Nat}
    (small : i < 2^24) (offset : b < 2) (g : Elem) :
    dec6 (Ext.dot (Whir.powers g 32) (lane (leafAt c (leaf i)) b)) =
    interp (DenseBatch.mix d (dec6 g)) (powers (entry (i%2) (b*2^23+i/2)) 24) := by
  let xs := lane (leafAt c (leaf i)) b
  have len : xs.length = 32 := by simp [xs,lane]
  have ordered := DenseBatch.ordered xs g 32 len.ge
  rw [List.take_of_length_le len.le] at ordered
  unfold DenseBatch.mix
  rw [Reduction.inner,reverse,← Reduction.inner,ordered,DenseBatch.distribute]
  apply Finset.sum_congr rfl
  intro j mem
  have col := Finset.mem_range.mp mem
  exact congrArg (· * dec6 g ^ j) ((at_offset small offset col c).trans
    (h _ j _ (by omega) col (by omega)))

#print axioms reverse
#print axioms at_offset
#print axioms first
#print axioms second
#print axioms mixed

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEncoded
