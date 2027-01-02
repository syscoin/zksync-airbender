import NativeWorkAppDenseJobCut

/-!
Draw order, sorted order and repeated-address controls for the
actual correction polynomial. A single evaluation can agree even
when the occurrence coefficients differ.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSlotControls
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseQueryError (Item poly)
open DenseTapeCut (Items)
open Polynomial
local notation "dec6" => Host.Tower.decode
noncomputable section

theorem degree {xs : Items} {x : Item} (a b : L) (err : Item → L)
    (unique : (xs.map DenseQueryError.index).Nodup) (hit : x ∈ xs) (ne : err x ≠ 0) :
    x.1.input+2 ≤ (poly a b err xs).natDegree := by
  apply le_natDegree_of_ne_zero
  change (poly a b err xs).coeff (DenseQueryError.index x+2) ≠ 0
  rw [DenseQueryError.slot a b err unique hit]
  exact ne

def first : Items := [(⟨1,2,1⟩,[]),(⟨2,1,0⟩,[])]
def repeated : Items := [(⟨1,2,1⟩,[]),(⟨2,1,0⟩,[]),(⟨2,1,2⟩,[])]

def distinct := poly 2 (-1) (fun x => if x.1.tree = 1 then 5 else 3) first
def swapped := poly 2 (-1) (fun x => if x.1.tree = 1 then 3 else 5) first
def duplicate := poly 0 0 (fun x => if x.1.tree = 1 then -2 else 1) repeated

theorem permutations :
    (first.map DenseQueryError.index).Nodup ∧ (repeated.map DenseQueryError.index).Nodup ∧
    ¬(repeated.map fun x => x.1.tree).Nodup := by decide +kernel

theorem direct :
    distinct = 2 - X + 3*X^2 + 5*X^3 ∧ duplicate = X^2*(1-X)^2 := by
  simp [map_ofNat,distinct,duplicate,poly,DenseQueryError.terms,DenseQueryError.index,first,repeated]
  constructor <;> ring

theorem control :
    distinct.eval 0 = 2 ∧ distinct.eval 1 = 9 ∧ distinct.eval 2 = 52 ∧
    swapped.eval 1 = 9 ∧ swapped.eval 2 = 44 ∧
    duplicate.eval 0 = 0 ∧ duplicate.eval 1 = 0 ∧ duplicate.eval 2 = 4 := by
  simp [direct.1,direct.2,swapped,poly,DenseQueryError.terms,DenseQueryError.index,first]
  repeat' first | constructor | ring

#print axioms degree
#print axioms permutations
#print axioms direct
#print axioms control

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSlotControls
