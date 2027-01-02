import NativeWorkAppDenseWorkerJoin

/-!
At the digest boundary retain every issued ticket, including unused
successes. All five searches have joined but only the previous four
winner inputs have been read in full.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerPending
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

variable {js : List Job} {os : List Observation} {s u : DenseWorkers.State}

theorem queue (hold : DenseWorkers.Holds js s)
    (run : os.foldlM DenseWorkers.advance s = some u) :
    ((os.flatMap (DenseControl.bill js)).filterMap shortKey).length =
      (DenseWorkers.tickets s.tick os).length ∧
    DenseCharges.queue s =
      (os.flatMap (DenseControl.bill js)).filterMap longKey ++ DenseCharges.queue u := by
  induction os generalizing s with
  | nil =>
    cases Option.some.inj run
    rw [DenseWorkers.tickets]
    exact ⟨rfl,rfl⟩
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
    obtain ⟨x,one,rest⟩ := run
    obtain ⟨a,b⟩ := DenseCharges.step hold one
    obtain ⟨c,d⟩ := ih ((DenseWorkers.advances one).jobs js hold) rest
    simp only [List.flatMap_cons,List.filterMap_append,List.length_append,a,c,b,d,
      DenseWorkers.tickets,(DenseWorkers.advances one).tick,List.append_assoc,and_self]

theorem paid (run : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some u)
    (state : u.status = .waitDigest) (id : u.sid = 4) :
    ((os.flatMap (DenseControl.bill js)).filterMap shortKey).length =
      (DenseWorkers.tickets 0 os).length ∧
    (os.flatMap (DenseControl.bill js)).filterMap longKey = (js.take 4).map DenseCharges.chosen ∧
    (DenseWorkers.tickets 0 os |>.map Prod.fst).Perm (os.flatMap DenseWorkers.finishedAt) := by
  obtain ⟨count,left⟩ := queue (js := js) (by rfl) run
  have stats := DenseWorkers.run run
  have rest : u.rest = js.drop 4 := by rw [← id]; exact stats.jobs js rfl
  refine ⟨count,?_,?_⟩
  · have eq : js.map DenseCharges.chosen = (js.take 4).map DenseCharges.chosen ++ (js.drop 4).map DenseCharges.chosen := by
      rw [← List.map_append,List.take_append_drop]
    rw [DenseCharges.queue,DenseCharges.queue,state,rest] at left
    exact List.append_cancel_right (left.symm.trans eq)
  · obtain ⟨out,b,c⟩ := stats.balance
    simp only [DenseWorkers.live,state,List.append_nil] at c
    rw [← b]
    exact c.map Prod.fst

theorem winners (run : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) =
      some u) (state : u.status = .waitDigest) (id : u.sid = 4) :
    ∀ k < 5, ∀ j, js[k]? = some j → DenseWinners.Hits os k j := by
  have start : DenseWinners.Tracks os js ({rest := js} : DenseWorkers.State) :=
    ⟨rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim,trivial⟩
  have track := DenseWinners.tracks_run start (List.Subset.refl _) run
  intro k small
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with lt | eq
  · exact track.2.1 k (by omega)
  · have cur := track.2.2
    rw [state,id] at cur
    rw [eq]
    exact cur

theorem unique {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte}
    (plan : DenseWorkers.inputs f st ev = some js)
    (run : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some u)
    (state : u.status = .waitDigest) (id : u.sid = 4)
    {j : Job} (pos : js[4]? = some j) : ∃! i, DenseWinners.Occurs os 4 j i := by
  obtain ⟨p,mem,eq,_⟩ := winners run state id 4 (by decide) j pos _
    (DenseWinners.passing plan pos).1
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨i,⟨p,hit,eq⟩,?_⟩
  rintro m ⟨q,hq,key⟩
  rcases Nat.lt_trichotomy m i with lt | same | gt
  · exact (DenseWorkers.same_search_distinct run hq hit lt (key.trans eq.symm)).elim
  · exact same
  · exact (DenseWorkers.same_search_distinct run hit hq gt (eq.trans key.symm)).elim

#print axioms queue
#print axioms paid
#print axioms winners
#print axioms unique

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerPending
