import NativeWorkSchedule

/-!
A CPU worker exits at its first pass, even if publication loses a race.
Its report consists of an issued prefix length and an optional passing
nonce. The publication policy never enters the reconstruction.
-/
set_option autoImplicit false
namespace Ledger.NativeWorkSchedule

def lastPass (wins : Nat → Bool) (path : List Nat) := path.getLast?.filter wins

theorem scan_report (stop wins : Nat → Bool) (xs : List Nat) :
    (scan stop wins xs).filter wins = (lastPass wins (scan stop wins xs)).toList := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scan]
    split
    · rfl
    split
    · next yes => simp [lastPass,Option.filter,yes]
    · next no =>
      rw [List.filter_cons_of_neg no,ih]
      cases scan stop wins xs with
      | nil => simp [lastPass,no]
      | cons => rw [lastPass,lastPass,List.getLast?_cons_cons]

def reports (wins : Nat → Bool) (paths : List (List Nat)) :=
  paths.map (lastPass wins)

/-- Prefixes and answers in worker order, including unstarted workers. -/
def Recorded (wins : Nat → Bool) (ns : List Nat) (found : List (Option Nat)) : Prop :=
  ∃ paths : List (List Nat), paths.map List.length = ns ∧
    paths.flatten = candidates ns ∧ found = reports wins paths ∧
    ∀ path ∈ paths, ∃ stop xs, path = scan stop wins xs

private theorem report_all (wins : Nat → Bool) (paths : List (List Nat))
    (exits : ∀ path ∈ paths, ∃ stop xs, path = scan stop wins xs) :
    (reports wins paths).filterMap id = paths.flatten.filter wins := by
  induction paths with
  | nil => rfl
  | cons path paths ih =>
    have rest := ih (fun p h => exits p (List.mem_cons_of_mem _ h))
    obtain ⟨stop,xs,rfl⟩ := exits path (List.mem_cons_self ..)
    unfold reports at rest ⊢
    rw [List.map_cons,List.filterMap_cons,List.flatten_cons,List.filter_append,
      scan_report,rest]
    cases lastPass wins (scan stop wins xs) <;> rfl

theorem recorded_exact {wins : Nat → Bool} {ns : List Nat} {found : List (Option Nat)}
    (ok : Recorded wins ns found) :
    found.length = ns.length ∧ found.filterMap id = (candidates ns).filter wins := by
  obtain ⟨paths,size,allKeys,rfl,exits⟩ := ok
  exact ⟨by rw [← size,reports,List.length_map,List.length_map],
    (report_all wins paths exits).trans (by rw [allKeys])⟩

theorem recorded_limit {wins : Nat → Bool} {ns : List Nat} {found : List (Option Nat)}
    (ok : Recorded wins ns found) :
    ((candidates ns).filter wins).length ≤ ns.length := by
  rw [← (recorded_exact ok).2,← (recorded_exact ok).1]
  exact List.length_filterMap_le _ _

private theorem worker_exits (workers w count : Nat) (stop wins : Nat → Bool) :
    ∀ path ∈ workersLog workers w stop wins count, ∃ s xs, path = scan s wins xs := by
  induction count generalizing w with
  | zero => simp [workersLog]
  | succ count ih =>
    intro path h
    rw [workersLog,List.mem_cons] at h
    exact h.elim (fun e => ⟨stop,_,e⟩) (ih _ _)

theorem parallel_report (workers : Nat) (stop wins : Nat → Bool) :
    let paths := workersLog workers 0 stop wins workers
    Recorded wins (paths.map List.length) (reports wins paths) :=
  ⟨_,rfl,(parallel workers stop wins).1,rfl,worker_exits workers 0 workers stop wins⟩

theorem serial_report (wins : Nat → Bool) (n : Nat) :
    let path := scan (fun _ => false) wins (List.range n)
    Recorded wins [path.length] [lastPass wins path] := by
  let path := scan (fun _ => false) wins (List.range n)
  refine ⟨[path],rfl,?_,rfl,?_⟩
  · rw [List.flatten_cons,List.flatten_nil,List.append_nil,serial]
    simpa only [List.map_id_fun,id_eq,path] using (scanned (fun _ => false) wins id n).2
  · intro p h
    exact ⟨_,_,List.mem_singleton.mp h⟩

/-- Two workers in transcript/tests/pow_audit.rs. The first worker
publishes the smaller nonce after the second worker has already passed. -/
theorem two_workers :
    nonce 2 0 (325057 - 1) = 587200 ∧ nonce 2 1 (291296 - 1) = 618975 ∧
    325057 + 291296 = 616353 := by decide +kernel

#print axioms scan_report
#print axioms recorded_exact
#print axioms recorded_limit
#print axioms parallel_report
#print axioms serial_report
#print axioms two_workers
end Ledger.NativeWorkSchedule
