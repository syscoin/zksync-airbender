import NativeWorkAppDenseOffsets

/-!
Compute both cosets by the descending coefficient conversion and
the iterative transform, without calling interpolation. The equality
covers every addressed row, every leaf and the complete journaled
commitment calculation.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSerialFFT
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
open DenseOffsets (domain offset)
open DenseGather (Columns leafAt)
open DenseDispatch (Oracle)
attribute [local irreducible] DenseWeave.run DenseFused.convert DenseStride.transform
attribute [local irreducible] DenseScaling.forward DenseOffsets.domain DenseOffsets.offset
attribute [local irreducible] DenseReference.value DenseInterleave.series DenseDepot.build
local notation "dec6" => Host.Tower.decode
noncomputable section

def output (f : Buffer) (a : Nat) :=
  DenseScaling.forward 24 (domain 24) (DenseOffsets.offset a) (DenseFused.convert 24 f)

def columns (jobs : Masks.Jobs) : Columns := fun a j x =>
  Ext.limb (Native.raw (output (DenseInterleave.input jobs j) a x))

theorem value (f : Buffer) (a : Nat) {x : Nat} (lt : x < 2^24) :
    output f a x = DenseInterleave.value 24 f (DenseReference.root a x) := by
  rw [output,DenseScaling.transform _ _ _ DenseOffsets.root _ lt,DenseOffsets.point,
    DenseFused.equivalent,DenseInterleave.value]

theorem word (jobs : Masks.Jobs) (a j : Nat) {x : Nat} (lt : x < 2^24) :
    columns jobs a j x = DenseReference.columns jobs a j x := by
  rw [columns,value _ _ lt,DenseInterleave.column,DenseReference.columns]

theorem canonical (jobs : Masks.Jobs) : DenseGather.Canonical (columns jobs) := by
  intro a j x coset col row
  rw [word _ _ _ row]
  exact DenseReference.canonical jobs a j x coset col row

theorem matches_job (jobs : Masks.Jobs) : DenseEncoded.Matches jobs (columns jobs) := by
  intro a j x coset col row
  rw [word _ _ _ row]
  exact DenseReference.matches_job jobs a j x coset col row

theorem leaves (jobs : Masks.Jobs) :
    leafAt (columns jobs) = leafAt (DenseReference.columns jobs) := by
  funext t
  unfold leafAt
  apply congrArg (fun f : Fin 64 → Word => List.ofFn f)
  funext k
  exact word _ _ _ (by omega)

theorem gathered (jobs : Masks.Jobs) {i : Nat} (lt : i < 2^24) :
    DenseGather.raw (columns jobs) i = DenseGather.raw (DenseReference.columns jobs) i := by
  unfold DenseGather.raw
  apply congrArg (fun f : Fin 64 → Word => List.ofFn f)
  funext k
  have h := k.isLt
  exact word _ _ _ (by omega)

theorem depot (jobs : Masks.Jobs) :
    DenseDepot.build (leafAt (columns jobs)) = DenseDepot.build (leafAt (DenseReference.columns jobs)) :=
  congrArg DenseDepot.build (leaves jobs)

theorem view (jobs : Masks.Jobs) (v : View) :
    DenseBaseComplete.view (columns jobs) v =
      DenseBaseComplete.view (DenseReference.columns jobs) v := by
  rw [DenseBaseComplete.view,DenseBaseComplete.view,depot]

#print axioms value
#print axioms word
#print axioms canonical
#print axioms matches_job
#print axioms leaves
#print axioms gathered
#print axioms depot
#print axioms view

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSerialFFT
