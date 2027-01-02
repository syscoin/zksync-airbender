import NativeWorkAppDenseBaseEval

/-!
Conservation of the verifier claim after an outside value and all
base openings. The prior terms need not be empty. The outside value
is read back from the six words that were committed.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBalance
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
open DenseWhir (State Fold Window)
open DenseGather (Columns leafAt)
open DenseSqueeze (Packet)
open DenseQuadratic (Table powers terms truth)
open NativeSampler.Layer (interp)
open DenseBaseArrival (insert finish)
open DenseSelected (start resume)
open DenseBaseEval (table)
attribute [local irreducible] Host.Tower.decode DenseWhir.ordered Whir.powers
attribute [local irreducible] DenseGather.leafAt DenseSupply.branch DenseShipment.assemble
local notation "dec6" => Host.Tower.decode
noncomputable section

theorem back (x : Elem) : dec6 (Ext.get (Ext.toList x) 0) = dec6 x := by
  have eq : (Ext.get (Ext.toList x) 0).raw = x.raw := by
    rw [Ext.get,Ext.packed_raw]
    funext i
    fin_cases i <;> rfl
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2
  rw [eq]

theorem initial (f : Fold) (t : DenseQuadratic.Table) (s : State) (outside : Words) (x d : Elem)
    (h : dec6 x = interp t (powers (DenseWhir.field outside) f.z.length)) :
    DenseShift.offset t f.z.length (start f outside (Ext.toList x) d s) =
      -terms t f.z.length f.entries := by
  simp only [DenseShift.offset,DenseSelected.start,back,model_mul,h,terms]
  ring

theorem final_value {f : Fold} {t : DenseQuadratic.Table} {w : Window}
    (prev : dec6 f.claim = truth t f)
    (eq : DenseShift.offset t f.z.length w = -terms t f.z.length f.entries)
    (s : State) (cap : Words) :
    let z := finish f s cap w
    Host.good z.claim ∧ dec6 z.claim = truth t z := by
  refine ⟨Ext.add_valid _ _,?_⟩
  simp only [DenseBaseArrival.finish,model_add,prev,truth]
  unfold DenseShift.offset at eq
  linear_combination eq

variable {d : Masks.Jobs} {c : Columns} {g a x : Elem}
    {f : Fold} {p : Packet} {data : Words}

theorem exact_value (h : DenseEncoded.Matches d c)
    (order : f.gamma = Whir.powers g 32) (arity : f.z.length = 23)
    (prev : dec6 f.claim = truth (DenseBaseEval.table d g a) f)
    (ok : DenseShipment.assemble f.cap p.order
      (p.order.map (DenseSupply.branch (leafAt c))) {} = some data)
    (s : State) (cap outside : Words)
    (out : dec6 x = interp (DenseBaseEval.table d g a) (powers (DenseWhir.field outside) 23)) :
    ∃ z, resume f [a] cap outside (Ext.toList x) p.raw p.delta (insert s data) = some z ∧
      z.z = f.z ∧ z.gamma = f.gamma ∧ z.scale = f.scale ∧
      Host.good z.claim ∧ dec6 z.claim = truth (DenseBaseEval.table d g a) z := by
  obtain ⟨w,res,_,_,eq⟩ := DenseBaseArrival.equation (p := p) (f := f)
    ok [a] cap outside (Ext.toList x) s (DenseBaseEval.table d g a)
  refine ⟨_,res,rfl,rfl,rfl,final_value prev ?_ _ _⟩
  rw [eq,initial _ _ _ _ _ _ (by rw [arity]; exact out),order,arity,DenseSqueeze.Packet.order,
    DenseBaseEval.correction h p.raw g a,Polynomial.eval_zero,add_zero]

#print axioms back
#print axioms initial
#print axioms final_value
#print axioms exact_value

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBalance
