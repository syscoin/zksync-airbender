import NativeWorkAppDenseGenConnect

/-!
Reconstruct the complete returned layer directly from the 9,294
proof words emitted by the registered concrete producer. This step
does not use any success premise about the verifier.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenReturn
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
attribute [local irreducible] DenseHierarchy.input DenseHierarchy.first DenseHierarchy.second
attribute [local irreducible] DenseHierarchy.third DensePackets.claims DensePackets.terminal
attribute [local irreducible] DenseGenSegment.Segment DenseStandard.two DenseStandard.four
attribute [local irreducible] DenseStandard.eight DenseStandard.Refers
attribute [local irreducible] DenseWindow.column DenseWindow.registered DenseCausal.run
attribute [local irreducible] DenseLaunch.gkr DensePassage.complete DenseCausal.introDraw
attribute [local irreducible] DenseOrigin.frame DenseOrigin.first DensePrefixOnly.run
local notation "dec6" => Host.Tower.decode
variable {v : View} {e xs ys ws : Words} {jobs : Masks.Jobs} {b : Layer}

theorem zeros (len : (DenseCausal.lead v).length = 138)
    (eq : xs = (DenseCausal.lead v ++ ws) ++ ys) :
    xs[136]? = some 0 ∧ xs[137]? = some 0 := by
  have count : (v.tops ++ v.init).length = 136 := by
    unfold DenseCausal.lead at len
    rw [List.length_append] at len
    change _ + 2 = 138 at len
    omega
  rw [eq,DenseCausal.lead,List.append_assoc,List.append_assoc]
  constructor <;> rw [List.getElem?_append_right (by omega),count] <;> rfl

theorem extract (len : (DenseCausal.lead v).length = 138)
    (size : ws.length = 192) (eq : xs = (DenseCausal.lead v ++ ws) ++ ys) :
    (xs.drop 138).take 192 = ws ∧ xs.drop 330 = ys := by
  have total : (DenseCausal.lead v ++ ws).length = 330 := by
    rw [List.length_append,len,size]
  constructor
  · rw [eq,List.append_assoc,← len,List.drop_left,← size,List.take_left]
  · rw [eq,← total,List.drop_left]

theorem complete (top : Masks.TopOK v.tops = true)
    (len : (DenseCausal.lead v).length = 138)
    (ready : (DenseLaunch.gkr (jobs 6) v e concrete).value.status = .ready b) :
    let xs := (DenseLaunch.gkr (jobs 6) v e concrete).value.sent
    xs[136]? = some 0 ∧ xs[137]? = some 0 ∧ DensePrefixOnly.recover v e xs = b := by
  obtain ⟨ws,ys,size,eq,path⟩ := DenseGenConnect.whole len ready
  obtain ⟨lo,hi⟩ := zeros len eq
  obtain ⟨cap,rest⟩ := extract len size eq
  have through := DenseLaunch.through v e jobs concrete top len
  rw [Reaches,ready] at through
  refine ⟨lo,hi,?_⟩
  unfold DenseGenSegment.Segment at path
  have full := path [] []
  rw [List.append_nil,List.append_nil,DensePrefixOnly.run] at full
  have trimmed := List.take_of_length_le through.1.le
  simp only [DensePrefixOnly.recover,trimmed,lo,hi,cap,rest,Option.getD_some]
  exact full
#print axioms zeros
#print axioms extract
#print axioms complete

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenReturn
