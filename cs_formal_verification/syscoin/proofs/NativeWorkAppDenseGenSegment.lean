import NativeWorkAppDenseGenStage

/-!
Read any successful product run before an arbitrary remaining
schedule and arbitrary trailing words. The twenty scheduled sizes
are the dimensions of the respective producer layers.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenSegment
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
attribute [local irreducible] DenseGkr.splitPair Gkr.step Gkr.draw
attribute [local irreducible] DenseCubic.msg DenseStandardSteps.packet DenseChildren.pack
attribute [local irreducible] DensePackets.pack DenseGkr.start
attribute [local irreducible] DenseStages.advance DensePrefixOnly.layer DenseSeal.rounds
attribute [local irreducible] DenseSeal.next DenseStandardSteps.generate DenseStages.produce
open DenseStages (Output Witness)
local notation "dec6" => Host.Tower.decode
def Segment (a : Layer) (ks : List DenseGkr.Kind) (xs : Words) (b : Layer) :=
  ∀ (tail : List DenseGkr.Kind) (ys : Words),
    DensePrefixOnly.run Blake.hashes (ks ++ tail) a (xs ++ ys) =
      DensePrefixOnly.run Blake.hashes tail b ys

def pairs : Nat → Nat → List DenseGkr.Kind
  | 0,_ => []
  | n+1,d => .product d :: pairs n (d+1)

variable {a b c : Layer} {ks ls : List DenseGkr.Kind} {k : DenseGkr.Kind}
  {xs ys : Words} {x y : Nat → Elem} {n count : Nat} {out : DenseStages.Output}

theorem single (len : xs.length = DensePrefixOnly.width k)
    (eq : DensePrefixOnly.layer Blake.hashes a.seed k xs = b) :
    Segment a [k] xs b := by
  intro tail zs
  have start : (xs ++ zs).take (DensePrefixOnly.width k) = xs := by rw [← len,List.take_left]
  have rest : (xs ++ zs).drop (DensePrefixOnly.width k) = zs := by rw [← len,List.drop_left]
  simp only [List.singleton_append,DensePrefixOnly.run,start,rest,eq]

theorem join (fst : Segment a ks xs b) (snd : Segment b ls ys c) :
    Segment a (ks ++ ls) (xs ++ ys) c := by
  intro tail zs
  rw [List.append_assoc,List.append_assoc,fst,snd]

theorem products (h : Witness x y concrete n a out count) (ready : out.status = .ready b) :
    Segment a (pairs n a.point.length) out.sent b := by
  induction h with
  | endAt a =>
    cases ready
    intro tail zs
    rfl
  | abort => cases ready
  | step n a r v out calls tr done _ _ ih =>
    obtain ⟨len,eq,dim⟩ := DenseGenStage.paired (a := a) tr done
    have more := ih ready
    rw [dim] at more
    exact join (single (a := a) len eq) more

theorem plan :
    DenseGkr.plan = pairs 20 4 ++ [.standard 2 4,.standard 4 8,.standard 8 34] := by
  rfl
#print axioms single
#print axioms join
#print axioms products
#print axioms plan

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenSegment
