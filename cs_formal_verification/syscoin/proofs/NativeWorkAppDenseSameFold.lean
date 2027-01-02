import NativeWorkAppDenseSameRead

/-!
Derive the semantic state after the batch nonce and first fold
from successful readers. Absolute positions and auxiliary records
are checked by each reader independently.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSameFold
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open Blocks.Concrete
open DenseWhir (Fold)
open DenseBaseError (Receipt Recorded)
open DenseBoundary (base)
open DenseBatch (gamma)
attribute [local irreducible] DenseWhir.gate DenseWhir.commit DenseWhir.fresh
attribute [local irreducible] DenseWhir.ordered DenseWhir.update DenseWhir.quadratic
attribute [local irreducible] Gkr.draw DenseWhir.field DenseWhir.record DenseWhir.advance
open DenseSameRead (Same Alike)
attribute [local irreducible] DenseWhir.begin? DenseWhir.foldOne DenseWireShift.cut
local notation "dec6" => Host.Tower.decode
variable {x y : DenseGkr.State} {v : View} {e : Words} {n : Nat}
    {f g u w : Fold} {s t l r : DenseWhir.State} {q d p b a c : Elem}

theorem first {lo hi : Word} (layer : x.layer = y.layer) (tape : x.rest.tape = y.rest.tape)
    (left : DenseWhir.begin? v e lo hi x = some f)
    (right : DenseWhir.begin? v e lo hi y = some g) : Alike f g := by
  simp only [DenseWhir.begin?,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at left right
  obtain ⟨_,_,⟨raw,s⟩,gate,rfl⟩ := left
  obtain ⟨_,_,⟨raw',t⟩,gate',rfl⟩ := right
  obtain ⟨rfl,same⟩ := DenseSameRead.gate ⟨congrArg Gkr.Layer.seed layer,tape⟩ gate gate'
  refine ⟨same,?_⟩
  rw [layer]

theorem quadratic (eq : Same s t)
    (left : DenseWhir.quadratic n s p = some (l,q,a))
    (right : DenseWhir.quadratic n t b = some (r,d,c)) :
    Same l r ∧ q = d ∧ a = c := by
  simp only [DenseWhir.quadratic,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
    Prod.mk.injEq] at left right
  obtain ⟨_,_,⟨xs,j⟩,first,_,_,⟨raw,z⟩,last,rfl,rfl,rfl⟩ := left
  obtain ⟨_,_,⟨ys,k⟩,first',_,_,⟨raw',z'⟩,last',rfl,rfl,rfl⟩ := right
  obtain ⟨rfl,mid⟩ := DenseSameRead.commit eq first first'
  obtain ⟨rfl,done⟩ := DenseSameRead.gate mid last last'
  exact ⟨done,rfl,rfl⟩

theorem fold (eq : Alike f g)
    (left : DenseWhir.foldOne n (f,[]) = some (u,[a]))
    (right : DenseWhir.foldOne n (g,[]) = some (w,[c])) : Alike u w ∧ a = c := by
  have z : f.z = g.z := by rw [eq.2]
  simp only [DenseWhir.foldOne] at left right
  rw [z] at left
  cases shape : g.z with
  | nil => simp only [shape] at right; contradiction
  | cons x xs =>
    simp only [shape,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,
      List.nil_append,List.cons.injEq,and_true] at left right
    obtain ⟨⟨s,q,r⟩,lh,rfl,rfl⟩ := left
    obtain ⟨⟨t,d,p⟩,rh,rfl,rfl⟩ := right
    obtain ⟨state,rfl,rfl⟩ := quadratic eq.1 lh rh
    refine ⟨⟨state,?_⟩,rfl⟩
    rw [eq.2]
#print axioms first
#print axioms quadratic
#print axioms fold

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSameFold
