import NativeWorkAppCommitment

/-!
One isolated Unrolled application search, from the first observation
through the host draw. The raw candidate words are inputs to this
scheduler replay. Their hash computation is checked independently in
check_app_work.py. No other schedule or table is inferred.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open CPU.Bridge.Sequence.Observed
open CPU.Bridge.Sequence.Observed renaming packets → probes, passing → workerPasses
open CPU.Bridge.Worker (encode)
open CPU.Bridge.Worker.RecordedRun (Input)
open RetainedEpilogue.Unified
open NC4.Sidecar (Words)
open NC4.Sparse (Byte)
open Blocks.Concrete
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

def config (s : Seed) : CPU.Bridge.Worker.Config Blocks.Request :=
  ⟨⟨.memory,11,fun i => (Statement.digest s,encode i)⟩,Statement.digest s,2,true,fun _ => 0⟩

def epilogue (s : Seed) (r : Run) : List Observation :=
  let words := List.ofFn (Statement.workSeed s r.lo r.hi)
  [.event 0,.digest 0 words,.event 1,.event 2,.digest 2 words]

private theorem split_work (os : List Observation) :
    os = (body os).map Observation.work ++ os.drop (body os).length := by
  induction os with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | work op =>
      simp only [body,List.map_cons,List.length_cons,List.drop_succ_cons,List.cons_append]
      exact congrArg (List.cons (.work op)) ih
    | _ => rfl

open CPU.Bridge.Worker.RecordedRun
open CPU.Bridge.Worker.Events (initial demand)

def workers (s : Seed) (r : Run) (ops : List Op) : Bool :=
  match scan 0 0 1 [] ops with
  | none => false
  | some xs =>
    match run (config s) 1 (initial (config s)) xs with
    | none => false
    | some q => decide (q.counts = r.lengths ∧
        workerPasses 2 (probes ops) = r.passing ∧
        demand (config s) (fun _ => .join) q = .check r.winner.toNat)

def audit (s : Seed) (r : Run) : List Observation → Bool
  | .start 0 :: os =>
    let ops := body os
    decide (os.drop ops.length = epilogue s r) && workers s r ops
  | _ => false

variable {s : Seed} {r : Run} {ops : List Op} {obs : List Observation}
  {st ev : List Byte} {out : Words}

theorem exact_workers (h : workers s r ops = true) :
    (completions ops).Nodup ∧ (completions ops).Perm (issues 1 ops) ∧
    workerPasses 2 (probes ops) = r.passing ∧
    ∃ xs q, scan 0 0 1 [] ops = some xs ∧
      run (config s) 1 (initial (config s)) xs = some q ∧ q.counts = r.lengths ∧
      accept (config s) xs r.winner.toNat = true := by
  unfold workers at h
  split at h
  · contradiction
  next xs sc =>
    split at h
    · contradiction
    next q ran =>
      obtain ⟨cs,ps,win⟩ := of_decide_eq_true h
      have tickets := (CPU.Bridge.Sequence.Observed.projection sc).tickets
      refine ⟨tickets.1,tickets.2,ps,xs,q,sc,ran,cs,?_⟩
      rw [accept,ran,decide_eq_true_eq]
      exact win

theorem exact_observations (h : audit s r obs = true) :
    ∃ os, obs = .start 0 :: (os.map Observation.work ++ epilogue s r) ∧
      workers s r os = true := by
  unfold audit at h
  split at h
  · next os =>
      dsimp only at h
      obtain ⟨endAt,w⟩ := Bool.and_eq_true_iff.mp h
      have eq := split_work os
      rw [of_decide_eq_true endAt] at eq
      exact ⟨body os,congrArg (List.cons (.start 0)) eq,w⟩
  · contradiction

theorem final_requests (h : audit s r obs = true) (d : checkedDraw s r st ev out = true) :
    let key := (Statement.digest s,encode r.winner.toNat)
    let value := (Statement.workSeed s r.lo r.hi 0).toNat
    ∃ os xs, obs = .start 0 :: (os.map Observation.work ++ epilogue s r) ∧
      scan 0 0 1 [] os = some xs ∧
      let caller := CPU.Bridge.Worker.Events.next (config s) (scheduler xs)
      let prior := feed (config s) [] xs
      caller prior = some (key,.probe) ∧ caller ((key,.word value) :: prior) = some (key,.full) := by
  obtain ⟨os,eq,w⟩ := exact_observations h
  obtain ⟨_,_,_,xs,_,sc,_,_,ok⟩ := exact_workers w
  have good : (config s).pass (Statement.workSeed s r.lo r.hi 0).toNat = true :=
    decide_eq_true (launch_words d).2.2.2.2.2.2
  have last := final_reads (config s) ok (Statement.workSeed s r.lo r.hi 0).toNat
  dsimp only at last
  rw [ite_eq_left good] at last
  exact ⟨os,xs,eq,sc,last⟩

#print axioms exact_workers
#print axioms exact_observations
#print axioms final_requests
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
