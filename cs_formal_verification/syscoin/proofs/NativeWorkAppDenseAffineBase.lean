import NativeWorkAppDenseDirectPair

/-!
Reference side of the first WHIR update, for arbitrary received
words. The 328 opening summands vanish for the job-derived commitment.
No condition on the supplied outside value is imposed here.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAffineBase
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
open DenseWhir (Fold State)
open DenseQuadratic (truth Wrong)
open DenseGather (leafAt)
open DenseBaseEval (table)
open DenseShift (forecast queryPoly err)
open Polynomial
attribute [local irreducible] DenseWhir.ordered Whir.powers DenseGather.leafAt
attribute [local irreducible] DenseSerialFFT.columns DenseReference.columns Host.Tower.decode
local notation "dec6" => Host.Tower.decode
noncomputable section

def leaves (jobs : Masks.Jobs) := leafAt (DenseSerialFFT.columns jobs)

def gap (t : DenseQuadratic.Table) (f : Fold) := dec6 f.claim - truth t f

def discrepancy (t : DenseQuadratic.Table) (outside data : Words) :=
  err t 23 (DenseWhir.field outside) (Ext.get data 0)

variable {f : Fold} {g : Elem}

theorem vanishes (weights : f.gamma = Whir.powers g 32) (arity : f.z.length = 23)
    (jobs : Masks.Jobs) (a : Elem) (raw : Words) :
    queryPoly (DenseBaseEval.table jobs g a) f base [a] (leaves jobs)
      (DenseWhir.ordered base raw) = 0 := by
  have h := DenseBaseEval.correction (DenseSerialFFT.matches_job jobs) raw g a
  dsimp only at h
  rw [DenseManifest.committed,List.map_map] at h
  rw [queryPoly,weights,arity]
  exact h

theorem affine (weights : f.gamma = Whir.powers g 32) (arity : f.z.length = 23)
    (jobs : Masks.Jobs) (a : Elem) (outside data raw : Words) :
    let t := DenseBaseEval.table jobs g a
    forecast t f base [a] (leaves jobs) outside data raw =
      C (gap t f) + C (discrepancy t outside data) * X := by
  dsimp only
  rw [forecast,vanishes weights arity,arity,add_zero]
  rfl

theorem value (weights : f.gamma = Whir.powers g 32) (arity : f.z.length = 23)
    (jobs : Masks.Jobs) (a : Elem) (outside data raw : Words) (d : L) :
    let t := DenseBaseEval.table jobs g a
    (forecast t f base [a] (leaves jobs) outside data raw).eval d =
      gap t f + discrepancy t outside data * d := by
  dsimp only
  rw [affine weights arity,eval_add,eval_C,eval_mul,eval_C,eval_X]

theorem degree (weights : f.gamma = Whir.powers g 32) (arity : f.z.length = 23)
    (jobs : Masks.Jobs) (a : Elem) (outside data raw : Words) :
    (forecast (DenseBaseEval.table jobs g a) f base [a] (leaves jobs) outside data raw).natDegree ≤ 1 := by
  rw [affine weights arity]
  exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)

#print axioms vanishes
#print axioms affine
#print axioms value
#print axioms degree

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAffineBase
