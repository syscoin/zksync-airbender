import NativeWorkAdmission

/-!
CommitMemoryResult groups machine and delegation sequences by family.
A sequence contains one or more coset caps. The outer sequence index
selects the proof request. Standalone initialization has a separate
sequence list. Inline initialization belongs to its Unified sequence.
-/
set_option autoImplicit false
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU
open NativeChain

structure Caps (α : Type) where
  machine : List (Kind × List (List α))
  standalone : List (List α)
  delegation : List (Kind × List (List α))

variable {α : Type}

def Caps.count (c : Caps α) : Nat :=
  (c.machine ++ c.delegation).foldl (fun n pair => n + pair.2.length) c.standalone.length

def Caps.bins (c : Caps α) : List (Kind × Nat) :=
  (.inits_and_teardowns,c.standalone.length) ::
    (c.machine ++ c.delegation).map (fun pair => (pair.1,pair.2.length))

def indices (bins : List (Kind × Nat)) : List (Kind × Nat) :=
  bins.flatMap fun pair => (List.range pair.2).map (Prod.mk pair.1)

theorem index_count (bins : List (Kind × Nat)) :
    (indices bins).length = (expand bins).length := by
  rw [expand_length]
  induction bins with
  | nil => rfl
  | cons b bs ih => simp [indices] at ih ⊢

theorem cap_count (c : Caps α) : c.count = (indices c.bins).length := by
  rw [index_count,expand_length]
  have aux (xs : List (Kind × List (List α))) (n : Nat) :
      xs.foldl (fun k pair => k + pair.2.length) n =
        n + (xs.map fun pair => pair.2.length).sum := by
    induction xs generalizing n with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,Nat.add_assoc]
  simp [Caps.bins,Caps.count,aux,Function.comp_def]

/-- One completed CPU proof job has one multi-chunk lookup. The queue
has two sources. Cached traces are dispatched directly and the replay
path skips those keys. The result map rejects duplicate insertions. -/
structure Dispatch (α : Type) where
  caps : Caps α
  cached : List (Kind × Nat)
  replay : List (Kind × Nat)

/-- Join every request. Bind each response to its request and each
per-sequence slot to a distinct result. Family order may change, and
empty bins contribute no indices. -/
def Dispatch.Linked (d : Dispatch α) (l : Layer) : Prop :=
  ∃ completed : List (Kind × Nat),
    (d.cached ++ d.replay).Perm completed ∧ completed.Nodup ∧
    completed.Perm (indices d.caps.bins) ∧ completed.Perm (indices l.bins)

def Dispatch.starts (d : Dispatch α) :=
  Start.memory d.caps.count :: (d.cached ++ d.replay).map (fun _ => Start.lookup)

theorem dispatch_count {d : Dispatch α} {l : Layer} (link : d.Linked l) :
    d.caps.count = (expand l.bins).length ∧
    (d.cached ++ d.replay).length = (expand l.bins).length ∧
    (d.cached ++ d.replay).Nodup := by
  obtain ⟨_,joined,distinct,caps,proofs⟩ := link
  have count := proofs.length_eq.trans (index_count l.bins)
  exact ⟨(cap_count d.caps).trans (caps.length_eq.symm.trans count),
    joined.length_eq.trans count,joined.nodup_iff.mpr distinct⟩

def pipeline (ds : List (Dispatch α)) := ds.flatMap Dispatch.starts

/-- Each occurrence consumes a new memory start, even if two rounds
of recursion have exactly the same program identity. -/
theorem pipeline_count {ds : List (Dispatch α)} {ls : List Layer}
    (linked : List.Forall₂ Dispatch.Linked ds ls) :
    ((pipeline ds).map Start.lookupCount).sum = (components ls).length ∧
    ((pipeline ds).map Start.size).sum = (components ls).length ∧
    ((pipeline ds).map Start.memoryCount).sum = ls.length := by
  induction linked with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons d l ds ls link _ ih =>
    obtain ⟨cap,len,_⟩ := dispatch_count link
    have localCounts (xs : List (Kind × Nat)) :
        let jobs := xs.map (fun _ => Start.lookup)
        (jobs.map Start.lookupCount).sum = xs.length ∧
        (jobs.map Start.size).sum = 0 ∧ (jobs.map Start.memoryCount).sum = 0 := by
      induction xs with
      | nil => exact ⟨rfl,rfl,rfl⟩
      | cons x xs tail =>
        simp only [List.map_cons,List.sum_cons,Start.lookupCount,Start.size,Start.memoryCount,
          List.length_cons,Nat.zero_add,tail.1,tail.2.1,tail.2.2,Nat.add_comm]
        simp
    obtain ⟨a,b,c⟩ := localCounts (d.cached ++ d.replay)
    change (((d.starts ++ pipeline ds).map Start.lookupCount).sum = _ ∧
      ((d.starts ++ pipeline ds).map Start.size).sum = _ ∧
      ((d.starts ++ pipeline ds).map Start.memoryCount).sum = _)
    simp only [List.map_append,List.sum_append]
    simp only [Dispatch.starts,List.map_cons,List.sum_cons,
      Start.lookupCount,Start.size,Start.memoryCount,a,b,c,cap,len,ih.1,ih.2.1,ih.2.2,
      components,List.flatMap_cons,List.length_append,List.length_cons]
    omega

def stageCount : Stage → Nat
  | .app => 1
  | .unrolled => 2
  | .bridge => 3
  | .loop n => n + 4

theorem stages {c : Checks} {s : Stage} {ls : List Layer} {out : Receipt} {seen : List Image}
    (a : Accepted c s ls out seen) : ls.length = stageCount s := by
  have step (s : Stage) : stageCount s.next = stageCount s + 1 := by cases s <;> rfl
  induction a with
  | app => rfl
  | step _ _ _ _ _ _ _ _ _ _ _ ih => rw [List.length_cons,ih,step]

/-- Partition starts by occurrence, including calls outside the chain.
Extra memory jobs charge their own committed sizes. This equivalence
also works when an aborted attempt issued only its memory search. -/
theorem full_inventory {c : Checks} {s : Stage} {ls : List Layer} {out : Receipt}
    {seen : List Image} {n : Nat} {ds : List (Dispatch α)} {actual other : List Start}
    (a : Accepted c s ls out seen) (decoded : NC1.decode out.wire = some (s.state,n))
    (linked : List.Forall₂ Dispatch.Linked ds ls)
    (partitioned : actual.Perm (pipeline ds ++ other)) (b : Quota) :
    check b actual = true ↔
      n + (other.map Start.lookupCount).sum ≤ b.lookups ∧
      n + (other.map Start.size).sum ≤ b.components ∧
      stageCount s + (other.map Start.memoryCount).sum ≤ b.programs := by
  rw [a.decoded,Option.some.injEq,Prod.mk.injEq] at decoded
  obtain ⟨x,y,z⟩ := pipeline_count linked
  rw [check_perm b partitioned,check_spec,Quota.fits]
  simp only [List.map_append,List.sum_append,x,y,z,decoded.2,stages a]

/-- The 320-transfer dimensions leave no spare launch. Equal seeds,
counts or program identities cannot justify dropping a restart. -/
theorem fixture_exact {c : Checks} {ls : List Layer} {out : Receipt} {seen : List Image}
    {ds : List (Dispatch α)} {actual other : List Start} (a : Accepted c (.loop 1) ls out seen)
    (decoded : NC1.decode out.wire = some ((Stage.loop 1).state,54))
    (linked : List.Forall₂ Dispatch.Linked ds ls)
    (partitioned : actual.Perm (pipeline ds ++ other)) :
    check ⟨54,54,5⟩ actual = true ↔ other = [] := by
  rw [full_inventory a decoded linked partitioned]
  cases other with
  | nil => decide
  | cons x xs =>
    cases x <;> simp [stageCount,Start.lookupCount,Start.memoryCount]

#print axioms index_count
#print axioms cap_count
#print axioms dispatch_count
#print axioms pipeline_count
#print axioms stages
#print axioms full_inventory
#print axioms fixture_exact
end Ledger.NativeAdaptiveOracle.WorkStops.CPU
