import NativeWorkAppDenseGenSegment

/-!
Decode the three standard layers of a returned producer body. The
stop branches cannot contribute a successful layer.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenPass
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
open DenseGenSegment (Segment pairs)
open DenseStandard (Context Refers)
open DensePassage (Reaches)
attribute [local irreducible] DenseHierarchy.input DenseHierarchy.first
attribute [local irreducible] DensePackets.terminal
attribute [local irreducible] DenseGenSegment.Segment DenseStandard.two DenseStandard.four
attribute [local irreducible] DenseStandard.eight DenseStandard.Refers
local notation "dec6" => Host.Tower.decode
variable {a b : Layer} {gs : List Gate} {ts : List DenseStandard.Pair} {n : Nat}
    {x : DenseStages.Output} {f : Layer → DenseStages.Output} {ctx : Context}

theorem chain (ready : (DensePassage.chain x f).status = .ready b) :
    ∃ a, x.status = .ready a ∧ (f a).status = .ready b ∧
      (DensePassage.chain x f).sent = x.sent ++ (f a).sent := by
  unfold DensePassage.chain at ready ⊢
  cases st : x.status with
  | stopped => rw [st] at ready; change x.status = _ at ready; rw [st] at ready; cases ready
  | ready a =>
    rw [st] at ready
    exact ⟨a,rfl,ready,rfl⟩

theorem one (send : List Elem → List Elem) (len : a.point.length = 24)
    (eq : gs.map DenseVectors.pair = ts) (ok : Refers ts a)
    (i : Nat) (size : ∀ z, (send z).length = n)
    (ready : (DensePassage.one gs send a).status = .ready b) :
    Segment a [.standard i n] (DensePassage.one gs send a).sent b := by
  simp only [DensePassage.one] at ready ⊢
  cases st : (DenseSeal.rounds gs a).stop with
  | some why => rw [st] at ready; cases ready
  | none =>
    rw [st] at ready
    cases ready
    obtain ⟨count,same,_⟩ := DenseGenStage.ordinary (a := a) (DenseSeal.recorded eq ok)
      st len i (send (DenseSeal.rounds gs a).point)
    rw [size] at count same
    exact DenseGenSegment.single count same

theorem triple (ok : Reaches x 7290 (Refers (DenseStandard.two ctx)))
    (ready : (DensePassage.complete (DenseHierarchy.input ctx) x).status = .ready b) :
    ∃ a tail, x.status = .ready a ∧
      (DensePassage.complete (DenseHierarchy.input ctx) x).sent = x.sent ++ tail ∧
      Segment a [.standard 2 4,.standard 4 8,.standard 8 34] tail b := by
  unfold DensePassage.complete at ready ⊢
  obtain ⟨a8,r8,done,bytes8⟩ := chain ready
  obtain ⟨a4,r4,second,bytes4⟩ := chain r8
  obtain ⟨a2,r2,first,bytes2⟩ := chain r4
  rw [Reaches,r2] at ok
  have four := DensePassage.first ok.2.1 ok.2.2
  rw [Reaches,first] at four
  have eight := DensePassage.second four.2.1 four.2.2
  rw [Reaches,second] at eight
  have s1 := one _ ok.2.1 (DenseHierarchy.two ctx) ok.2.2 2 (n := 4) (fun _ => rfl) first
  have s2 := one _ four.2.1 (DenseHierarchy.four ctx) four.2.2 4 (n := 8) (fun _ => rfl) second
  have s3 := one _ eight.2.1 (DenseHierarchy.eight ctx) eight.2.2 8
    (DensePackets.count _) done
  refine ⟨a2,_,r2,?_,DenseGenSegment.join s1 (DenseGenSegment.join s2 s3)⟩
  simp only [bytes8,bytes4,bytes2,List.append_assoc]
  rfl
#print axioms chain
#print axioms one
#print axioms triple

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenPass
