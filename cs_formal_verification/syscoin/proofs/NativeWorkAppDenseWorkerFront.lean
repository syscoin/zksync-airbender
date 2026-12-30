import NativeWorkAppDenseWorkerPending
import NativeWorkAppDenseWorkerEarly

/-!
Recover the exact cut before reading the fifth winner's digest. The
controller uses no post-join control or later job. Its concrete projection
retains all issued probes, every passing completion and the earlier full
digests. This is a property of admitted worker observations.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerFront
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
open DenseWorkers (Pool)
open DenseControl (controls)
open DenseCharges (longKey shortKey chosen)
attribute [local irreducible] DenseDriver.drive DenseControl.controls DenseControl.bill
attribute [local irreducible] DenseCharges.chosen DenseCharges.queue DenseWorkers.tickets
local notation "dec6" => Host.Tower.decode

variable {js : List Job} {os : List Observation} {u : DenseWorkers.State}

structure Front (js : List Job) (xs : List Observation) (j : Job) : Prop where
  pos : js[4]? = some j
  last : ∃ pre, xs = pre ++ [.event 8]
  records : (expose (js.take 5) xs concrete).records = xs
  mode : (expose (js.take 5) xs concrete).state = ⟨xs.length,4,.verify (DenseControl.report j)⟩
  reads : (expose (js.take 5) xs concrete).reads = xs.flatMap (DenseControl.bill js)
  short : ((xs.flatMap (DenseControl.bill js)).filterMap shortKey).length =
      (DenseWorkers.tickets 0 xs).length
  full : (xs.flatMap (DenseControl.bill js)).filterMap longKey =
      (js.take 4).map DenseCharges.chosen
  paid : (DenseWorkers.tickets 0 xs |>.map Prod.fst).Perm (xs.flatMap DenseWorkers.finishedAt)
  passed : ∀ k < 5, ∀ a, js[k]? = some a → DenseWinners.Hits xs k a
  unique : ∃! i, DenseWinners.Occurs xs 4 j i

theorem extract {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some u)
    (done : DenseWorkers.done u n = true) :
    ∃ xs j ys, os = xs ++ .digest 8 j.digest :: .event 9 :: ys ∧ Front js xs j := by
  have enough : 4 < u.sid := by rw [(DenseWorkers.closed done).2.2.1]; decide
  obtain ⟨pre,tail,q,eq,run,wait,sid,rest⟩ := DenseWorkerJoin.cut
    (k := 4) (s := {rest := js}) (.inl (Nat.zero_lt_succ 3)) enough steps
  obtain ⟨j,more,ys,jobs,next⟩ := DenseWorkerJoin.following wait (by omega) rest
  rw [sid] at next
  have stats := DenseWorkers.run run
  have splitJobs : q.rest = js.drop q.sid := stats.jobs js rfl
  rw [jobs,sid] at splitJobs
  have pos : js[4]? = some j := by
    have hd := congrArg (fun t : List Job => t[0]?) splitJobs
    simp only [List.getElem?_cons_zero,List.getElem?_drop,Nat.add_zero] at hd
    exact hd.symm
  have starts : ∀ k, Observation.start k ∈ pre ++ [.event (2*4)] → k < 5 := by
    intro k mem
    have le := (DenseWorkerStop.bounded run).2 mem
    omega
  obtain ⟨records,reads,state,_⟩ := DenseControl.generated
    (DenseControl.admitted plan steps done) (by rfl) run (DenseWorkerEarly.follows starts)
  obtain ⟨short,full,paid⟩ := DenseWorkerPending.paid run wait sid
  refine ⟨pre ++ [.event (2*4)],j,ys,eq.trans (by rw [next]),pos,⟨pre,rfl⟩,
    ?_,?_,?_,short,full,paid,DenseWorkerPending.winners run wait sid,
    DenseWorkerPending.unique plan run wait sid pos⟩
  · rw [expose,DenseDriver.drive]
    exact records
  · rw [expose,DenseDriver.drive]
    exact state.trans (by simp [DenseControl.view,wait,sid,jobs,stats.tick])
  · rw [expose,DenseDriver.drive]
    exact reads

#print axioms extract

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerFront
