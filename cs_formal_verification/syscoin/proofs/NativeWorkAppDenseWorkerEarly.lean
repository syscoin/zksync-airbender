import NativeWorkAppDenseWorkerStop

/-!
Run the captured commands only up to the fifth report. Only the first
five launch inputs are visible to this controller. The full input plan
is used to justify the observations on the recorded execution.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerEarly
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
open CPU.Bridge.Sequence
open Observed (Observation Op)
open DenseWorkers (Job State)
open DenseDispatch (Oracle concrete input)
open DenseControl (expose)
attribute [local irreducible] DenseWorkers.advance DenseWorkers.move DenseWorkers.done
attribute [local irreducible] DenseWorkers.inputs DenseControl.expose DenseControl.erase
attribute [local irreducible] DenseDriver.drive DenseControl.controls
open DenseControl (controls)
local notation "dec6" => Host.Tower.decode

variable {js : List Job} {os : List Observation} {u : DenseWorkers.State}

theorem follows {n : Nat} (early : ∀ k, Observation.start k ∈ os → k < n) :
    DenseControl.Follows (js.map input) (controls ((js.take n).map input) os) [] os := by
  intro pre i o len h
  rw [DenseControl.follows _ os pre i o len h]
  cases o with
  | start k =>
    have lt := early k (List.mem_of_getElem? h)
    simp only [DenseControl.erase,List.getElem?_map,List.getElem?_take,lt,↓reduceIte]
  | work | digest | event => simp only [DenseControl.erase]

theorem fifth {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some u)
    (done : DenseWorkers.done u n = true) :
    ∃ xs ys, os = xs ++ ys ∧
      (DenseWorkers.tickets 0 xs |>.map Prod.fst).Perm (xs.flatMap DenseWorkers.finishedAt) ∧
      (expose (js.take 5) xs concrete).records = xs ∧
      (expose (js.take 5) xs concrete).state = ⟨xs.length,5,.idle⟩ ∧
      (expose (js.take 5) xs concrete).reads = xs.flatMap (DenseControl.bill js) ∧
      ∀ H, expose (js.take 5) xs H = expose (js.take 5) xs concrete ↔
        DenseDriver.Fits H (xs.flatMap (DenseControl.bill js)) := by
  obtain ⟨xs,ys,w,eq,run,sid,mode,tick,earlier,balanced⟩ := DenseWorkerStop.cut steps done
  have valid := DenseControl.admitted plan steps done
  obtain ⟨records,reads,state,_⟩ := DenseControl.generated valid (by rfl) run (follows earlier)
  have see : (expose (js.take 5) xs concrete).reads = xs.flatMap (DenseControl.bill js) := by
    rw [expose,DenseDriver.drive]
    exact reads
  refine ⟨xs,ys,eq,balanced,?_,?_,see,?_⟩
  · rw [expose,DenseDriver.drive]
    exact records
  · rw [expose,DenseDriver.drive]
    exact state.trans (by simp only [DenseControl.view,sid,mode,tick])
  · intro H
    rw [← see,expose,expose]
    exact (DenseDriver.cells _ _ concrete H).symm

#print axioms follows
#print axioms fifth

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerEarly
