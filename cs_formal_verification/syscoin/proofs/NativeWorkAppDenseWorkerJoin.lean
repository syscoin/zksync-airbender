import NativeWorkAppDenseWorkerEarly

/-!
Stop immediately after a particular join, before its digest is read.
Use the search ordinal and state transition. A first passing probe
does not establish that other workers have completed.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerJoin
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

variable {k : Nat} {s u : DenseWorkers.State} {o : Observation} {os : List Observation}

def early (k : Nat) (s : DenseWorkers.State) :=
  s.sid < k ∨ s.sid = k ∧ (s.status = .beginJob ∨ ∃ p, s.status = .active p)

theorem advance (e : early k s) (ok : DenseWorkers.advance s o = some u) :
    early k u ∨ o = .event (2*k) ∧ u.status = .waitDigest ∧ u.sid = k := by
  by_cases small : s.sid < k
  · left
    rcases DenseWorkerStop.increment ok with eq | ⟨step,mode,_⟩
    · exact .inl (by omega)
    · by_cases lt : u.sid < k
      · exact .inl lt
      · exact .inr ⟨by omega,.inl mode⟩
  obtain ⟨id,phase⟩ := e.resolve_left small
  unfold DenseWorkers.advance at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    exact .inl (.inr ⟨id,.inr ⟨_,rfl⟩⟩)
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases op <;> cases eq <;> exact .inl (.inr ⟨id,.inr ⟨_,rfl⟩⟩)
  · simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,h,eq⟩ := ok
    split at h <;> try contradiction
    rename_i pass
    simp only [Bool.and_eq_true,beq_iff_eq] at pass
    have tag := pass.1
    cases eq
    exact .inr ⟨by rw [tag,id],rfl,id⟩
  · rcases phase with beginAt | ⟨p,active⟩ <;> grind
  · rcases phase with beginAt | ⟨p,active⟩ <;> grind

theorem cut (pre : early k s) (endAt : k < u.sid)
    (run : os.foldlM DenseWorkers.advance s = some u) :
    ∃ xs ys q, os = (xs ++ [.event (2*k)]) ++ ys ∧
      (xs ++ [.event (2*k)]).foldlM DenseWorkers.advance s = some q ∧
      q.status = .waitDigest ∧ q.sid = k ∧
      ys.foldlM DenseWorkers.advance q = some u := by
  induction os generalizing s with
  | nil =>
    cases Option.some.inj run
    unfold early at pre
    omega
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
    obtain ⟨x,h,rest⟩ := run
    rcases advance pre h with next | ⟨rfl,mode,sid⟩
    · obtain ⟨xs,ys,q,body,first,wait,num,tail⟩ := ih next rest
      refine ⟨o::xs,ys,q,by rw [body]; rfl,?_,wait,num,tail⟩
      simp only [List.cons_append,List.foldlM_cons,Bind.bind,h,Option.bind_some,first]
    · refine ⟨[],os,x,rfl,?_,mode,sid,rest⟩
      simp only [List.nil_append,List.foldlM_cons,List.foldlM_nil,Bind.bind,h,Option.bind_some]
      rfl

theorem following (waiting : s.status = .waitDigest) (endAt : s.sid < u.sid)
    (run : os.foldlM DenseWorkers.advance s = some u) :
    ∃ j js ys, s.rest = j::js ∧ os = .digest (2*s.sid) j.digest :: .event (2*s.sid+1) :: ys := by
  cases os with
  | nil => cases Option.some.inj run; omega
  | cons o os =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
    obtain ⟨x,h,rest⟩ := run
    unfold DenseWorkers.advance at h
    split at h <;> try contradiction
    rename_i j js eq
    rw [waiting] at h
    cases o <;> simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at h <;> try contradiction
    obtain ⟨_,test,eqx⟩ := h
    split at test <;> try contradiction
    rename_i flag
    simp only [Bool.and_eq_true,beq_iff_eq] at flag
    cases eqx
    cases os with
    | nil => cases Option.some.inj rest; exact (lt_irrefl _ endAt).elim
    | cons a tail =>
      simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at rest
      obtain ⟨_,step,_⟩ := rest
      cases a <;> simp only [DenseWorkers.advance,eq,Bind.bind,pure,guard,
        Option.bind_eq_some_iff] at step <;> try contradiction
      obtain ⟨_,g,_⟩ := step
      split at g <;> try contradiction
      rename_i tag
      exact ⟨j,js,tail,eq,by rw [flag.1,flag.2,beq_iff_eq.mp tag]⟩

#print axioms advance
#print axioms cut
#print axioms following

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerJoin
