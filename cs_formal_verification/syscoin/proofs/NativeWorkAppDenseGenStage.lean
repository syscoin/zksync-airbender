import NativeWorkAppDenseGenPoints

/-!
Read one emitted layer and stop exactly at its last claim. Product
layers include the ordinary continuation at the split. Standard
layers append their claims in field order.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenStage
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
open DenseDispatch (concrete)
open DensePrefixOnly (run points width layer recover)
open DenseGkr (Kind)
open DenseStages (advance)
open DenseVectors (Gate)
attribute [local irreducible] Gkr.step Gkr.draw
attribute [local irreducible] DenseCubic.msg DenseStandardSteps.packet DenseChildren.pack
attribute [local irreducible] DensePackets.pack DenseGkr.start
attribute [local irreducible] DensePrefixOnly.points
open DenseGenPoints (product standard)
local notation "dec6" => Host.Tower.decode
theorem projected (k : DenseGkr.Kind) (s t : Seed) (ps : List Elem) (xs ys : Words)
    (len : xs.length = 24*k.size) (size : ys.length = k.count)
    (eq : DensePrefixOnly.points Blake.hashes k.size s xs = (t,ps)) :
    let l := DensePrefixOnly.layer Blake.hashes s k (xs ++ ys)
    (xs ++ ys).length = DensePrefixOnly.width k ∧
    l = match k with
      | .product _ =>
        DenseGkr.splitPair Blake.hashes ⟨t,⟨Ext.zero,Ext.zero⟩,ps,⟨0,[],[],0,[],[]⟩⟩ ys
      | .standard _ n =>
        let seed := Blake.hashes.chain t ys
        ⟨seed,ps,Ext.group n ys,Ext.get ((List.ofFn seed).map reduceRaw) 0⟩ := by
  have first : (xs ++ ys).take (24*k.size) = xs := by rw [← len,List.take_left]
  have rest : (xs ++ ys).drop (24*k.size) = ys := by rw [← len,List.drop_left]
  refine ⟨by rw [List.length_append,len,size,DensePrefixOnly.width],?_⟩
  simp only [DensePrefixOnly.layer,first,rest,eq]
  cases k <;> rfl

theorem paired {a : Layer} {r : DenseSteps.Report} {v : DenseChildren.Quad}
    (tr : DenseSteps.Trace Blake.hashes a.base a.point a.seed a.request r)
    (done : r.result = .done v) :
    let xs := r.sent ++ DenseChildren.pack v
    let k := DenseGkr.Kind.product a.point.length
    xs.length = DensePrefixOnly.width k ∧
    DensePrefixOnly.layer Blake.hashes a.seed k xs = DenseStages.advance concrete r v ∧
    (DenseStages.advance concrete r v).point.length = a.point.length + 1 := by
  obtain ⟨size,count⟩ := DenseSteps.extent tr
  rw [done] at count
  rw [count] at size
  have eq := projected (.product a.point.length) a.seed r.seed r.draws r.sent
    (DenseChildren.pack v) size (DenseChildren.width _) (DenseGenPoints.product tr done)
  unfold DenseStages.advance
  rw [DenseCascade.honest]
  refine ⟨eq.1,?_,?_⟩
  · exact eq.2
  · change r.draws.length+1 = _
    rw [count]

theorem ordinary {a : Layer} {gs : List Gate} {r : DenseStandardSteps.Report}
    (tr : DenseStandardSteps.Trace Blake.hashes gs a.base a.point a.seed a.request [] r)
    (done : r.stop = none) (dim : a.point.length = 24) (i : Nat) (xs : List Elem) :
    let w := r.sent ++ DensePackets.pack xs
    let k := DenseGkr.Kind.standard i xs.length
    w.length = DensePrefixOnly.width k ∧
    DensePrefixOnly.layer Blake.hashes a.seed k w = DenseSeal.next r xs ∧
    (DenseSeal.next r xs).point.length = 24 := by
  obtain ⟨size,count⟩ := DenseStandardSteps.extent tr
  rw [done] at count
  simp only [List.length_nil,Nat.zero_add,dim] at count
  simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,count] at size
  have raw := DenseGenPoints.standard tr done
  simp only [List.nil_append,dim] at raw
  have eq := projected (.standard i xs.length) a.seed r.seed r.point r.sent
    (DensePackets.pack xs) size (DensePackets.length _) (Prod.ext raw.1 raw.2)
  exact ⟨eq.1,eq.2,count⟩
#print axioms projected
#print axioms paired
#print axioms ordinary

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenStage
