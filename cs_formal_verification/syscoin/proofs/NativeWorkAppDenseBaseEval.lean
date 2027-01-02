import NativeWorkAppDenseReference

/-!
The base verifier computes the evaluation of the bound table for each
original query. Every summand in the correction error vanishes, including
repeated positions and zero challenges.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseEval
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
open DenseWhir (power Query)
open DenseGather (Columns leafAt)
open DenseShuffle (leaf)
open DenseQuadratic (powers bindRow)
open NativeSampler.Layer (interp)
open DenseEncoded (Matches lane)
attribute [local irreducible] Host.Tower.decode DenseWhir.ordered Whir.powers
attribute [local irreducible] DenseWhir.power DenseAbscissa.inverse DenseGather.leafAt
local notation "dec6" => Host.Tower.decode
noncomputable section
def table (d : Masks.Jobs) (g a : Elem) := bindRow (DenseBatch.mix d (dec6 g)) (dec6 a)

variable {d : Masks.Jobs} {c : Columns}

theorem folded (h : Matches d c) {i : Nat} (lt : i < 2^24) (g a : Elem) :
    dec6 (DenseWhir.baseFold (Whir.powers g 32) a i (leafAt c (leaf i))) =
      interp (table d g a) (powers (power base i) 23) := by
  let x := fun b => Ext.dot (Whir.powers g 32) (lane (leafAt c (leaf i)) b)
  have left := DenseEncoded.mixed h lt (b := 0) (by decide) g
  have right := DenseEncoded.mixed h lt (b := 1) (by decide) g
  change dec6 (Ext.mul (Ext.add (Ext.add (x 0) (x 1))
    (Ext.mul (Ext.sub (x 0) (x 1)) (Ext.mul a (Whir.ofNat
      (Whir.powBase Whir.generatorInv (2*i)))))) Whir.half) = _
  simp only [x,model_mul,model_add,DenseChildren.model_sub,left,right,
    DenseEncoded.first,DenseEncoded.second]
  show _ = _
  simpa only [table,DenseAbscissa.inverse] using DenseParity.correction (DenseBatch.mix d (dec6 g)) i lt a

theorem zero (h : Matches d c) {raw : Words} {q : Query}
    (mem : q ∈ DenseWhir.ordered base raw) (g a : Elem) :
    DenseShift.piece (table d g a) 23 base (Whir.powers g 32) [a] q (leafAt c q.tree) = 0 := by
  obtain ⟨_,idx,addr,_⟩ := DenseShuffle.indexed mem
  have lt : q.index < 2^24 := by rw [idx]; exact DensePacking.indices raw
  have first : base.folds = 1 := rfl
  simp only [DenseShift.piece,addr,DenseShift.err,DenseShift.opened,first,ite_true,
    List.headD_cons,folded h lt,sub_self,map_zero,zero_mul]

theorem correction (h : Matches d c) (raw : Words) (g a : Elem) :
    let qs := DenseWhir.ordered base raw
    let rows := DenseManifest.rows qs (qs.map (DenseSupply.branch (leafAt c)))
    (rows.map fun x => DenseShift.piece (table d g a) 23 base (Whir.powers g 32)
      [a] x.1 x.2).sum = 0 := by
  dsimp only
  rw [DenseManifest.committed,List.map_map]
  exact List.sum_eq_zero (fun _ mem => by
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
    exact zero h m g a)

#print axioms folded
#print axioms zero
#print axioms correction

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseEval
