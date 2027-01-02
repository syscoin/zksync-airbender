import NativeWorkAppDenseVisitReport

/-!
Cut a worker execution precisely at the report completing the requested
number of jobs. No launch or reply from the following job is consumed.
The first five reports include all outstanding worker tickets.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerStop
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
local notation "dec6" => Host.Tower.decode

variable {s u : DenseWorkers.State} {o : Observation} {os : List Observation}

theorem increment (h : DenseWorkers.advance s o = some u) :
    u.sid = s.sid ∨ u.sid = s.sid + 1 ∧ u.status = .beginJob ∧ o = .event (2*s.sid+1) := by
  unfold DenseWorkers.advance at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,e⟩ := h
    cases e
    exact .inl rfl
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,e⟩ := h
    cases op <;> cases e <;> exact .inl rfl
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,e⟩ := h
    cases e
    exact .inl rfl
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,e⟩ := h
    cases e
    exact .inl rfl
  · simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at h
    obtain ⟨_,eq,e⟩ := h
    split at eq <;> try contradiction
    rename_i check
    cases e
    exact .inr ⟨rfl,rfl,congrArg _ (beq_iff_eq.mp check)⟩

theorem boundary {k : Nat} (h : os.foldlM DenseWorkers.advance s = some u)
    (prior : s.sid ≤ k) (enough : k < u.sid) :
    ∃ xs ys v w, os = xs ++ .event (2*k+1) :: ys ∧
      xs.foldlM DenseWorkers.advance s = some v ∧ v.sid = k ∧
      DenseWorkers.advance v (.event (2*k+1)) = some w ∧
      w.sid = k+1 ∧ w.status = .beginJob ∧ ys.foldlM DenseWorkers.advance w = some u := by
  induction os generalizing s with
  | nil =>
    cases Option.some.inj h
    omega
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨q,one,rest⟩ := h
    by_cases before : q.sid ≤ k
    · obtain ⟨xs,ys,v,w,e,pre,vs,jump,ws,status,tail⟩ := ih rest before
      refine ⟨o::xs,ys,v,w,by rw [e]; rfl,?_,vs,jump,ws,status,tail⟩
      simp only [List.foldlM_cons,Bind.bind,one,Option.bind_some,pre]
    · rcases increment one with eq | ⟨step,mode,tag⟩
      · omega
      have eq : s.sid = k := by omega
      rw [eq] at tag step
      subst o
      exact ⟨[],os,s,q,rfl,rfl,eq,one,step,mode,rest⟩


theorem bounded {k : Nat} (h : os.foldlM DenseWorkers.advance s = some u) :
    s.sid ≤ u.sid ∧ (Observation.start k ∈ os → k ≤ u.sid) := by
  induction os generalizing s with
  | nil =>
    cases Option.some.inj h
    exact ⟨le_rfl,by simp⟩
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨q,one,rest⟩ := h
    obtain ⟨endLe,prior⟩ := ih rest
    have le : s.sid ≤ u.sid := by
      rcases increment one with eq | ⟨step,_⟩ <;> omega
    refine ⟨le,?_⟩
    intro mem
    rcases List.mem_cons.mp mem with rfl | tail
    · unfold DenseWorkers.advance at one
      split at one <;> try contradiction
      split at one <;> try contradiction
      simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at one
      obtain ⟨_,eq,_⟩ := one
      split at eq <;> try contradiction
      rename_i check
      have word := beq_iff_eq.mp check
      grind
    · exact prior tail

theorem cut {js : List Job} {n : Nat}
    (ok : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some u)
    (done : DenseWorkers.done u n = true) :
    ∃ xs ys w, os = xs ++ ys ∧
      xs.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some w ∧
      w.sid = 5 ∧ w.status = .beginJob ∧ w.tick = xs.length ∧
      (∀ k, Observation.start k ∈ xs → k < 5) ∧
      (DenseWorkers.tickets 0 xs |>.map Prod.fst).Perm (xs.flatMap DenseWorkers.finishedAt) := by
  have sid := (DenseWorkers.closed done).2.2.1
  obtain ⟨xs,ys,v,w,e,pre,vs,jump,ws,status,_⟩ := boundary (k := 4) ok (by exact Nat.zero_le 4) (by omega)
  let chunk := xs ++ [Observation.event 9]
  have run : chunk.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some w := by
    simp only [chunk,List.foldlM_append,Bind.bind,pre,List.foldlM_cons,List.foldlM_nil]
    change (DenseWorkers.advance v (.event (2*4+1))).bind (fun t => some t) = some w
    rw [jump]
    rfl
  have stats := DenseWorkers.run run
  refine ⟨chunk,ys,w,by rw [e]; simp [chunk],run,ws,status,?_,?_,?_⟩
  · simpa only [Nat.zero_add] using stats.tick
  · intro k mem
    have h : Observation.start k ∈ xs := by simpa [chunk] using mem
    have le := (bounded pre).2 h
    omega
  · obtain ⟨out,b,c⟩ := stats.balance
    simp only [DenseWorkers.live,status,List.append_nil] at c
    rw [← b]
    exact c.map Prod.fst

#print axioms increment
#print axioms boundary
#print axioms bounded
#print axioms cut

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerStop
