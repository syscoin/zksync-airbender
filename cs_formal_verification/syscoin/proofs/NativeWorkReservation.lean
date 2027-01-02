import NativeWorkMatches

/-!
Replay one externally fixed CPU work scope in the order of atomic
reservation decisions. A claim survives a failed sync, an early exit,
a panic, a crash and a successful return. An interrupted run can have
any observed prefix, including no job or lookup at all.

This assumes all callers use the same durable, linearizable marker
without deletion, rollback or bypass, including across restarts. The
history must cover every attempt, CPU entry, job and chronological
event in that scope. As in NativeWorkMatches, the captures and decoded
layers must be faithful. An accepted receipt cannot supply this history.
-/
set_option autoImplicit false
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Reservation
open NativeChain

deriving instance DecidableEq for Matches.Event

structure Output (α : Type) where
  runs : List (Matches.Capture α)
  layers : List Layer
  final : Totals

structure Attempt (α : Type) where
  claimed : Bool
  entered : Bool
  jobs : Nat
  events : List Matches.Event
  output : Option (Output α)

variable {α : Type}

/-- A claim may fail before CPU entry. Even then it consumes the scope. -/
def valid (b : Quota) (a : Attempt α) : Bool :=
  if a.entered then
    a.claimed && match a.output with
    | none => true
    | some r =>
      decide (a.jobs = r.final.2 ∧ a.events = r.runs.flatMap Matches.Capture.events) &&
        Matches.matchesRun r.runs r.layers r.final &&
        check b (a.events.filterMap Matches.charge)
  else decide (a.jobs = 0 ∧ a.events = []) && a.output.isNone

/-- A previous claim, including an inherited marker, precludes a new
claim. Only the atomic decision updates this bit. -/
def replay (b : Quota) : Bool → List (Attempt α) → Bool
  | _, [] => true
  | used, a :: xs => !(used && a.claimed) && valid b a && replay b (used || a.claimed) xs

def claims (xs : List (Attempt α)) := xs.filter Attempt.claimed
def observed (xs : List (Attempt α)) := xs.flatMap Attempt.events
def jobs (xs : List (Attempt α)) := (xs.map Attempt.jobs).sum
def returned (xs : List (Attempt α)) := xs.filterMap Attempt.output
def launches (xs : List (Attempt α)) := (observed xs).filterMap Matches.charge

theorem replay_spec (b : Quota) (used : Bool) (xs : List (Attempt α)) :
    replay b used xs = true ↔
      (∀ a ∈ xs, valid b a = true) ∧ (claims xs).length ≤ (if used then 0 else 1) := by
  induction xs generalizing used with
  | nil => simp [replay, claims]
  | cons a xs ih =>
    cases used <;> cases h : a.claimed <;>
      simp [replay, h, ih, claims, and_assoc]

variable {b : Quota} {used : Bool} {xs : List (Attempt α)} {a : Attempt α} {r : Output α}

theorem refused (ok : replay b used xs = true) (mem : a ∈ xs) (h : a.claimed = false) :
    a.entered = false ∧ a.jobs = 0 ∧ a.events = [] ∧ a.output = none := by
  have v := ((replay_spec _ _ _).mp ok).1 a mem
  cases e : a.entered <;> simp [valid, h, e, and_assoc] at v ⊢
  exact v

theorem through_claims (ok : replay b used xs = true) :
    observed xs = observed (claims xs) ∧ jobs xs = jobs (claims xs) ∧
      returned xs = returned (claims xs) := by
  induction xs generalizing used with
  | nil => simp [claims]
  | cons a xs ih =>
    obtain ⟨events, count, outputs⟩ := ih (Bool.and_eq_true_iff.mp ok).2
    simp only [observed, jobs, returned, claims] at events count outputs
    cases h : a.claimed
    · obtain ⟨_,zero,empty,no⟩ := refused ok (by simp) h
      simp [observed, jobs, returned, claims, h, zero, empty, no,
        events, count, outputs]
    · cases ret : a.output <;>
        simp [observed, jobs, returned, claims, h, ret, events, count, outputs]

theorem exclusive (ok : replay b used xs = true) (mem : a ∈ xs) (h : a.claimed = true) :
    used = false ∧ claims xs = [a] ∧ observed xs = a.events ∧ jobs xs = a.jobs ∧
      returned xs = a.output.toList := by
  have bound := ((replay_spec _ _ _).mp ok).2
  have hit : a ∈ claims xs := List.mem_filter.mpr ⟨mem,h⟩
  obtain ⟨events,count,outputs⟩ := through_claims ok
  cases eq : claims xs with
  | nil => simp [eq] at hit
  | cons x tail =>
    rw [eq,List.length_cons] at bound
    cases used
    · have empty : tail = [] := by simpa using bound
      simp [eq,empty] at hit
      subst x
      simp [eq,empty,observed,jobs,returned] at events count outputs ⊢
      exact ⟨events,count,outputs⟩
    · simp at bound

/-- An interrupted owner prevents a return anywhere in this scope,
including after a restart with an empty event list. -/
theorem interrupted (ok : replay b used xs = true) (mem : a ∈ xs)
    (h : a.claimed = true) (no : a.output = none) :
    claims xs = [a] ∧ returned xs = [] := by
  obtain ⟨_,only,_,_,outputs⟩ := exclusive ok mem h
  exact ⟨only, by simp [outputs,no]⟩

theorem sole_output (ok : replay b used xs = true) (hit : r ∈ returned xs) :
    used = false ∧ (claims xs).length = 1 ∧ returned xs = [r] ∧ jobs xs = r.final.2 ∧
      observed xs = r.runs.flatMap Matches.Capture.events ∧
      Matches.matchesRun r.runs r.layers r.final = true ∧ check b (launches xs) = true := by
  obtain ⟨a,mem,out⟩ := List.mem_filterMap.mp hit
  have v := ((replay_spec _ _ _).mp ok).1 a mem
  have entered : a.entered = true := by
    cases h : a.entered <;> simp [valid,h,out] at v ⊢
  simp only [valid,entered,ite_true,out,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨claim,⟨⟨count,events⟩,matched⟩,paid⟩ := v
  obtain ⟨fresh,only,allEvents,allJobs,outputs⟩ := exclusive ok mem claim
  exact ⟨fresh,by simp [only],by simp [outputs,out],allJobs.trans count,
    allEvents.trans events,matched,by rwa [launches,allEvents]⟩

/-- This also rules out entries which started no work. Every contender
on either side of a returned run was refused before CPU entry. -/
theorem no_other_entry (ok : replay b used xs = true) (hit : r ∈ returned xs) :
    ∃ pre a post, xs = pre ++ a :: post ∧ a.entered = true ∧ a.output = some r ∧
      ∀ t ∈ pre ++ post, t.claimed = false ∧ t.entered = false ∧ t.jobs = 0 ∧
        t.events = [] ∧ t.output = none := by
  obtain ⟨a,mem,out⟩ := List.mem_filterMap.mp hit
  have claim : a.claimed = true := by
    cases h : a.claimed
    · have no := (refused ok mem h).2.2.2
      simp [out] at no
    · rfl
  have entered : a.entered = true := by
    have v := ((replay_spec _ _ _).mp ok).1 a mem
    cases h : a.entered <;> simp [valid,h,out] at v ⊢
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp mem
  refine ⟨pre,a,post,eq,entered,out,?_⟩
  have count := (sole_output ok hit).2.1
  rw [eq,claims,List.filter_append,List.filter_cons_of_pos claim,
    List.length_append,List.length_cons] at count
  have empty : (pre ++ post).filter Attempt.claimed = [] := by
    rw [← List.length_eq_zero_iff,List.filter_append,List.length_append]
    omega
  intro t m
  have denied : t.claimed = false := by
    cases h : t.claimed
    · rfl
    · have bad := List.mem_filter (p := Attempt.claimed) |>.mpr ⟨m,h⟩
      simp [empty] at bad
  have here : t ∈ xs := by
    rw [eq]
    exact List.mem_append.mpr ((List.mem_append.mp m).imp_right (List.mem_cons_of_mem a))
  exact ⟨denied,refused ok here denied⟩

theorem chronological (ok : replay b used xs = true) (hit : r ∈ returned xs) :
    launches xs = Matches.actual r.runs := by
  rw [launches,(sole_output ok hit).2.2.2.2.1]
  generalize r.runs = rs
  induction rs with
  | nil => rfl
  | cons x xs ih => simp [Matches.actual, List.filterMap_append] at ih ⊢; exact ih

theorem quota (ok : replay b used xs = true) (hit : r ∈ returned xs) (q : Quota) :
    check q (launches xs) = true ↔
      r.final.2 ≤ q.lookups ∧ r.final.2 ≤ q.components ∧ r.final.1 ≤ q.programs := by
  rw [chronological ok hit]
  exact Matches.quota (sole_output ok hit).2.2.2.2.2.1 q

theorem fixture {c : Checks} {out : Receipt} {seen : List Image}
    (ok : replay b used xs = true) (hit : r ∈ returned xs)
    (accepted : Accepted c (.loop 1) r.layers out seen)
    (decoded : NC1.decode out.wire = some ((Stage.loop 1).state,54)) (other : List Start) :
    jobs xs = 54 ∧ check ⟨54,54,5⟩ (launches xs) = true ∧
      (check ⟨54,54,5⟩ (launches xs ++ other) = true ↔ other = []) := by
  obtain ⟨_,_,_,count,_,matched,_⟩ := sole_output ok hit
  have total : r.final = (5,54) :=
    (accepted_run accepted decoded (Bool.and_eq_true_iff.mp matched).2).2.2.1
  rw [total] at matched count
  rw [chronological ok hit]
  exact ⟨count,Matches.fixture accepted decoded matched other⟩

theorem reservation_examples :
    let q : Quota := ⟨54,54,5⟩
    let denied : Attempt Unit := ⟨false,false,0,[],none⟩
    let failedSync := { denied with claimed := true }
    let aborted := { failedSync with entered := true }
    let started := { aborted with jobs := 1, events := [.memory 1 0] }
    replay q false [denied,started,denied] = true ∧
    replay q true [denied] = true ∧
    replay q true [aborted] = false ∧
    replay q false [failedSync,aborted] = false ∧
    replay q false [aborted,started] = false ∧
    replay q false [started,started] = false ∧
    replay q false [{ denied with entered := true }] = false ∧
    replay q false [{ denied with jobs := 1 }] = false ∧
    replay q false [{ denied with events := [.whir (.unified_reduced_machine,0)] }] = false := by
  decide +kernel

#print axioms replay_spec
#print axioms refused
#print axioms through_claims
#print axioms exclusive
#print axioms interrupted
#print axioms sole_output
#print axioms no_other_entry
#print axioms chronological
#print axioms quota
#print axioms fixture
#print axioms reservation_examples

end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Reservation
