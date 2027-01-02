import NativeWorkAppDenseGenPass

/-!
Join the twenty product layers to all three standard layers.
The registered producer determines the entire rest of the body
from the header and the initial 192-word frame.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenConnect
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
attribute [local irreducible] DenseHierarchy.first DenseHierarchy.second
attribute [local irreducible] DenseHierarchy.third DensePackets.claims DensePackets.terminal
attribute [local irreducible] DenseGenSegment.Segment DenseStandard.two DenseStandard.four
attribute [local irreducible] DenseStandard.eight DenseStandard.Refers
attribute [local irreducible] DenseWindow.column DenseWindow.registered DenseCausal.run
attribute [local irreducible] DenseLaunch.gkr DensePassage.complete DenseCausal.introDraw
attribute [local irreducible] DenseOrigin.frame DenseOrigin.first DensePrefixOnly.run
local notation "dec6" => Host.Tower.decode
variable {v : View} {e : Words} {a b : Layer} {x y : Nat → Elem} {jobs : Masks.Jobs}

theorem first (ready : (DenseCausal.run x y 19 v e concrete).value.status = .ready a) :
    let ws := DenseOrigin.frame x y 20
    ∃ tail, (DenseCausal.run x y 19 v e concrete).value.sent =
        (DenseCausal.lead v ++ ws) ++ tail ∧
      Segment (DenseGkr.start v e 0 0 ws) (pairs 20 4) tail a := by
  let ws := DenseOrigin.frame x y 20
  let seed := DenseCausal.introDraw concrete v e ws
  let t := DenseOrigin.first ws seed
  have init := DenseOrigin.initial x y 19 seed
  have start : t = DenseGkr.start v e 0 0 ws := DenseCausal.concrete_draw v e ws
  have dim : t.point.length = 4 := init.1
  have cert := DenseStages.certified x y 20 t init.2 concrete
  have val := (DenseCausal.entered x y 19 v e concrete).1
  rw [val] at ready ⊢
  have path := DenseGenSegment.products cert ready
  rw [dim] at path
  refine ⟨_,rfl,?_⟩
  rw [← start]
  exact path

theorem registered (jobs : Masks.Jobs) (v : View) (e : Words)
    (len : (DenseCausal.lead v).length = 138) :
    Reaches (DenseWindow.registered (jobs 6) v e concrete).value 7290
      (Refers (DenseStandard.two ⟨jobs,v.tops,e⟩)) := by
  have h := DenseWindow.standard jobs e v concrete len
  dsimp only at h
  unfold Reaches
  cases he : (DenseWindow.registered (jobs 6) v e concrete).value.status with
  | ready s =>
    rw [he] at h
    exact ⟨h.2.2.2,h.2.1,h.1⟩
  | stopped =>
    rw [he] at h
    exact h.2.2

theorem whole (len : (DenseCausal.lead v).length = 138)
    (ready : (DenseLaunch.gkr (jobs 6) v e concrete).value.status = .ready b) :
    ∃ ws tail : Words, ws.length = 192 ∧
      (DenseLaunch.gkr (jobs 6) v e concrete).value.sent = (DenseCausal.lead v ++ ws) ++ tail ∧
      Segment (DenseGkr.start v e 0 0 ws) DenseGkr.plan tail b := by
  obtain ⟨a,late,ok,bytes,steps⟩ := DenseGenPass.triple (registered jobs v e len) (b := b)
    (by unfold DenseLaunch.gkr at ready; exact ready)
  unfold DenseWindow.registered at ok bytes
  obtain ⟨early,eq,init⟩ := first ok
  rw [eq,List.append_assoc (DenseCausal.lead v ++ _)] at bytes
  refine ⟨DenseOrigin.frame (DenseWindow.column (jobs 6) v.tops e false)
    (DenseWindow.column (jobs 6) v.tops e true) 20,early ++ late,DenseOrigin.width _ _ 20,?_,?_⟩
  · unfold DenseLaunch.gkr DenseWindow.registered
    exact bytes
  · rw [DenseGenSegment.plan]
    exact DenseGenSegment.join init steps
#print axioms first
#print axioms registered
#print axioms whole

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGenConnect
