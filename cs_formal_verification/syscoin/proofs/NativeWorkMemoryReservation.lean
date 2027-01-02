import NativeWorkMemoryStops
import NativeWorkSourceReads
import NativeWorkAppWitness
import NativeWorkFixedExecution
import NativeWorkReservation
import NativeWorkReleaseDebits
import NativeWorkWorkerEvents
import NativeWorkLaunchSequence

/-!
FF09 v33, Lean 4.35.0. Source 41ea51f40e3505fc4486d860fb40a7aec4a5c8bc
with the checked inbox88 MemoryStops and SourceReads imports.

The replay has three orders. Commands use the original registration ordinal.
Starts inside one scope use chronological event positions (including WHIR).
Read positions are chronological even though the selector consumes Seen in
reverse. No equal-value lookup selects an occurrence. An unfinished worker
can already occupy a paid place. There is no second invoice on completion.

A capture is evidence only under the external durability, completeness,
dispatcher, book and same-execution obligations of the imported readers.
The fixed-vector extension below concerns the selected mathematical caller.
It does not assert that the process ran the extension.

Evidence boundary at this pin
* SourceReadback.Log supplies scopes and atomic claim decisions. It has
  no read or launch offsets. Reservation.Attempt has jobs and events.
  Its no-output branch has neither a run vector nor a post-run quota test.
* Each Chronology.Record must carry the original starts, argument words,
  depth, reading and discard status. A trailing event batch has no record
  yet. Retain it on the attempts. Only its CPU projection is priced here.
* The selected engine, schedule and memory book must have been fixed
  independently of future answers. Supply the local issue, completion,
  poll and publication history through the selected normalized boundary.
  A lane report cannot supply an interleaving or a pending private word.
* Label attribution additionally needs the decoded wire, absolute start
  indices, provider snapshots and original owner vector. Absent evidence
  leaves the charge intact. App.Witness is a separate diagnostic run.
* No raw storage response, returned ticket or submission is synthesized
  for a crash. CutInput.withoutHistory can carry just the surviving
  reservation log. It leaves the release review's original Evidence intact.
  With neither log, the recorded invoice has only the journal. It is not
  an upper bound on unobserved execution.
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24576

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryReservation

open Blocks.Concrete
open Blocks (Request cpuOverlap)
open Blocks.WorkView (Caller Read Visible Seen play atHash)
open CPU
open CPU.Bridge
open CPU.Bridge.Sequence
open CPU.Bridge.Worker (Config)
open CPU.Bridge.Worker.Events (Event Machine Schedule boundary)
open BudgetProjection (Evidence Journal Result)
open FixedExecution (App Engine Driver Past)
open GuestPublication (Command)
open ReleaseDebits (starts cpu journalCost startCost cpuLimit)
open MemoryStops (Window busy ended passed place)
open MemoryAttachment (Record)
open NativeChain (Digest)
open NC4.Sidecar (Words)

attribute [local irreducible] RetainedEpilogue.Unified.Blake.hashes
  RetainedEpilogue.Unified.Statement.hash NativeMemoryTrials.space
  NativeSampler.limit Fintype.card V33.Guest.keccak
  V33.NativeRoute.Release.output ReleaseReadback.model

variable {A B C D T U Z : Type}

/-! ## A pre-answer check with an open end -/

def route (next : Caller Request) (p : Plan Request) : Seen Request → Journal → Bool
  | _, [] => true
  | h, r :: rs =>
    decide (next h = some (r.read.key,r.read.reading.depth)) &&
    decide (r.starts.filterMap Matches.charge = p h) &&
    route next p (r.read.pair :: h) rs

theorem route_step {next : Caller Request} {p : Plan Request} {h : Seen Request}
    {x : Record} {xs : Journal} :
    route next p h (x :: xs) = true ↔
      (next h = some (x.read.key,x.read.reading.depth) ∧
        x.starts.filterMap Matches.charge = p h) ∧ route next p (x.read.pair :: h) xs = true := by
  simp only [route,Bool.and_eq_true,decide_eq_true_eq]

theorem seen_cons (r : Record) (rs : Journal) :
    Chronology.seen (r :: rs) = Chronology.seen rs ++ [r.read.pair] := by
  simp only [Chronology.seen,HashRead.history,List.map_cons,List.reverse_cons]

theorem seen_append (u v : Journal) :
    Chronology.seen (u ++ v) = Chronology.seen v ++ Chronology.seen u := by
  simp only [Chronology.seen,HashRead.history,List.map_append,List.reverse_append]

theorem seen_length (rs : Journal) : (Chronology.seen rs).length = rs.length := by
  simp only [Chronology.seen,HashRead.history,List.length_reverse,List.length_map]

theorem starts_append (u v : Journal) : starts (u ++ v) = starts u ++ starts v := by
  simp only [starts,Chronology.events,List.flatMap_append,List.filterMap_append]

theorem cpu_append (xs ys : List Start) : cpu (xs ++ ys) = cpu xs + cpu ys := by
  simp only [cpu,List.map_append,List.sum_append]

/-- Exact order within and between batches. No permutation is used to locate a job. -/
theorem route_order (next : Caller Request) (p : Plan Request) (rs : Journal)
    (h : Seen Request) (ok : route next p h rs = true) :
    chronological p (Chronology.seen rs ++ h) = chronological p h ++ starts rs := by
  induction rs generalizing h with
  | nil => exact (List.append_nil _).symm
  | cons r rs ih =>
    obtain ⟨⟨_,batch⟩,rest⟩ := route_step.mp ok
    rw [seen_cons,List.append_assoc,List.singleton_append,ih _ rest,chronological]
    simp only [starts,Chronology.events,List.flatMap_cons,List.filterMap_append,batch,
      List.append_assoc]

theorem route_starts {next : Caller Request} {p : Plan Request} {rs : Journal}
    (ok : route next p [] rs = true) :
    chronological p (Chronology.seen rs) = starts rs := by
  have eq := route_order next p rs [] ok
  rw [List.append_nil] at eq
  exact eq

theorem route_native (s : Scenario Request Z) (p : Plan Request) (rs : Journal)
    (h : Seen Request) (prior : authentic s h)
    (ok : route s.next p h rs = true)
    (checked : ∀ r ∈ rs, HashRead.Matches s r.read) :
    authentic s (Chronology.seen rs ++ h) := by
  induction rs generalizing h with
  | nil => exact prior
  | cons r rs ih =>
    obtain ⟨⟨step,_⟩,rest⟩ := route_step.mp ok
    rw [seen_cons,List.append_assoc,List.singleton_append]
    have key := HashRead.read_at_key (checked r List.mem_cons_self)
    refine ih _ ?_ rest (fun x hx => checked x (List.mem_cons_of_mem _ hx))
    exact ⟨prior,r.read.reading.depth,step,key⟩

/-- A crash can leave starts in the reservation log since the last reply.
Only an initial part of the actual next authorized batch may be present.
There must still be fuel for its read. Empty CPU batches require no new call. -/
def leading (next : Caller Request) (p : Plan Request) (fuel : Nat)
    (h : Seen Request) (xs : List Start) : Bool :=
  if xs.isEmpty then true else
    decide (h.length < fuel) && (next h).isSome && decide (xs = (p h).take xs.length)

def audit (d : Driver B Z A) (rs : Journal) (xs : List Start) : Bool :=
  let p := FixedExecution.bill d
  let askAt := FixedExecution.askNext d
  let fuel := d.count * 2^64
  decide (rs.length ≤ fuel) &&
    ReadCheck.recordsAt id (fun j => some (d.book j.1).slot) rs &&
    route askAt p [] rs && leading askAt p fuel (Chronology.seen rs) xs

theorem audit_sound (b : FixedExecution.Bound U) {m : Engine B Z A}
    {rs : Journal} {xs : List Start}
    (ok : audit (FixedExecution.driver b.app m) rs xs = true) :
    let p := OuterSource.program b m
    let s := FixedInputs.stopped (FixedExecution.selection b) p
    let v := Chronology.seen rs
    authentic s v ∧ v.length ≤ s.fuel ∧
    chronological (FixedInputs.plan p) v = starts rs ∧
    leading s.next (FixedInputs.plan p) s.fuel v xs = true := by
  intro p s v
  let d := FixedExecution.driver b.app m
  have askAt : FixedExecution.askNext d = s.next := funext (FixedExecution.ask_eq b d)
  have charges : FixedExecution.bill d = FixedInputs.plan p := FixedExecution.bill_eq d
  have tag : (fun j : Request => (s.test j).slot) = fun j => some (d.book j.1).slot := by
    funext j
    change ((d.book j.1).test ((d.book j.1).rows (d.rows j) j.2) j.2).slot = _
    cases d.book j.1 <;> rfl
  change audit d rs xs = true at ok
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq,askAt,charges] at ok
  obtain ⟨⟨⟨fuel,checked⟩,scan⟩,last⟩ := ok
  have valid : ReadCheck.records s rs = true := by
    rw [ReadCheck.records,tag]
    exact checked
  have nat := route_native s (FixedInputs.plan p) rs [] trivial scan
    ((ReadCheck.records_iff s rs).mp valid)
  rw [List.append_nil] at nat
  exact ⟨nat,(seen_length rs).le.trans fuel,route_starts scan,last⟩

theorem play_starts (next : Caller Request) (answer : Request → Read → Visible)
    (p : Plan Request) (n : Nat) (h : Seen Request) :
    ∃ ys, chronological p (play next answer n h) = chronological p h ++ ys := by
  induction n generalizing h with
  | zero => exact ⟨[],(List.append_nil _).symm⟩
  | succ n ih =>
    rw [play]
    cases askAt : next h with
    | none => exact ⟨[],(List.append_nil _).symm⟩
    | some pair =>
      obtain ⟨j,k⟩ := pair
      obtain ⟨ys,eq⟩ := ih ((j,answer j k) :: h)
      exact ⟨p h ++ ys,eq.trans (List.append_assoc _ _ _)⟩

theorem extension (s : Scenario Request Z) (p : Plan Request) (h : Seen Request)
    (xs : List Start) (valid : authentic s h) (fuel : h.length ≤ s.fuel)
    (last : leading s.next p s.fuel h xs = true) :
    ∃ future, chronological p (fixed s) = (chronological p h ++ xs) ++ future := by
  rw [prefix_play s h valid fuel]
  let answer := atHash s.req (mode s) RetainedEpilogue.Unified.Statement.hash
  cases xs with
  | nil =>
    rw [List.append_nil]
    exact play_starts s.next answer p _ h
  | cons x xs =>
    simp only [leading,List.isEmpty_cons,Bool.false_eq_true,ite_false,Bool.and_eq_true,
      decide_eq_true_eq] at last
    obtain ⟨⟨lt,askAt⟩,part⟩ := last
    obtain ⟨⟨j,k⟩,call⟩ := Option.isSome_iff_exists.mp askAt
    rw [show s.fuel - h.length = (s.fuel - h.length - 1) + 1 by omega,play,call]
    let n := (x :: xs).length
    obtain ⟨ys,eq⟩ := play_starts s.next answer p (s.fuel - h.length - 1)
      ((j,answer j k) :: h)
    have splitAt : (x :: xs) ++ (p h).drop n = p h := by
      exact (congrArg (fun a => a ++ (p h).drop n) part).trans (List.take_append_drop n _)
    refine ⟨(p h).drop n ++ ys,?_⟩
    change chronological p (play s.next answer (s.fuel - h.length - 1)
      ((j,answer j k) :: h)) = _
    rw [eq,chronological]
    simp only [List.append_assoc]
    rw [← List.append_assoc (x :: xs),splitAt]

theorem check_left {xs ys : List Start} (paid : CPU.check Integrated.quota (xs ++ ys) = true) :
    CPU.check Integrated.quota xs = true := by
  rw [check_spec,Quota.fits] at paid ⊢
  simp only [List.map_append,List.sum_append] at paid
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) paid.1, Nat.le_trans (Nat.le_add_right _ _) paid.2.1,
    Nat.le_trans (Nat.le_add_right _ _) paid.2.2⟩

/-- The inputs available before any files or history frames are produced.
This is just a projection of the original marker and attempts. -/
structure ScopeLog (D : Type) where
  used : Bool
  attempts : List (Reservation.Attempt D)

def extract (o : HistoryRead.Observation D) : ScopeLog D := ⟨o.used,o.attempts⟩

section Selected
variable {b : FixedExecution.Bound U} {m : Engine B Z A} {rs : Journal}
  {xs : List Start} {o : ScopeLog D} {ev : Evidence D}
  {log : SourceReadback.Log} {qs : List (Command U)}

local notation "prog" => OuterSource.program b m
local notation "drv" => FixedExecution.driver b.app m
local notation "sc" => FixedInputs.stopped (FixedExecution.selection b) prog

/-- The missing end of the journal is a suffix of starts, fixed by the
selected caller. The proof accounts for it even when a read was in flight.
The key permutation is the original execution theorem's projection. -/
theorem launched (ok : audit drv rs xs = true) (e : Nat) (pad : Request → Blocks.Raw) :
    let s := sc
    let g := FixedInputs.fixedVector (FixedExecution.selection b) prog e pad
    let v := visible s (trace s g)
    ∃ future : List Start,
      chronological (FixedInputs.plan prog) v = (starts rs ++ xs) ++ future ∧
      CPU.check Integrated.quota ((starts rs ++ xs) ++ future) = true ∧
      cpu (starts rs ++ xs) + cpu future ≤ cpuLimit ∧
      ∃ ls : List (CPU.Launch Request),
        ((trace s g).map Prod.fst).Perm (ls.flatMap fun l => l.job.keys) ∧
        (ls.map CPU.Launch.start).Perm ((starts rs ++ xs) ++ future) ∧
        ((ls.map CPU.Launch.run).map WorkStops.Run.total).sum ≤
          cpu (starts rs ++ xs) + cpu future := by
  intro s g v
  obtain ⟨valid,len,order,last⟩ := audit_sound b (m := m) ok
  obtain ⟨ys,more⟩ := extension s (FixedInputs.plan prog) (Chronology.seen rs)
    xs valid len last
  have same : v = fixed s := Blocks.WorkView.blake s.next s.req s.fuel s.test (e := e) pad
  rw [order,← same] at more
  have perm := chronological_perm (FixedInputs.plan prog) v
  rw [more] at perm
  have paid : CPU.check Integrated.quota ((starts rs ++ xs) ++ ys) = true :=
    (check_perm _ perm).mpr (every_table Integrated.quota (FixedInputs.plan prog)
      (FixedInputs.game (FixedExecution.selection b) prog) g)
  have bound := ReleaseDebits.cpu_le paid
  rw [cpu_append] at bound
  obtain ⟨run,_⟩ := ReleaseDebits.stopped_jobs (FixedExecution.selection b) prog g
  obtain ⟨ls,_,keys,jobs,_,charges⟩ := run
  rw [ReleaseDebits.settled,MemoryStops.no_tail,List.nil_append] at charges
  have stack := charges.trans perm.symm
  refine ⟨ys,more,paid,bound,ls,keys,stack,?_⟩
  rw [← cpu_append]
  exact ReleaseDebits.runs_le s g ls _ stack jobs

/-- No assumption on the aggregate inventory, terminal demand, result or marker. -/
theorem paid_prefix (b : FixedExecution.Bound U) {m : Engine B Z A}
    (ok : audit (FixedExecution.driver b.app m) rs xs = true) :
    CPU.check Integrated.quota (starts rs ++ xs) = true := by
  obtain ⟨_,_,paid,_⟩ := launched (b := b) (m := m) ok 0 (fun j => (fun _ => j.1,j.1,j.1))
  exact check_left paid

def pendingEvents (rs : Journal) (o : ScopeLog D) :=
  (Reservation.observed o.attempts).drop (Chronology.events rs).length

def waiting (rs : Journal) (o : ScopeLog D) :=
  (pendingEvents rs o).filterMap Matches.charge

/-- The full event comparison precedes projection. This retains positions
of WHIR starts even though their charge is in another column. -/
def registered (log : SourceReadback.Log) (qs : List (Command U))
    (b : FixedExecution.Bound U) (m : Engine B Z A) (rs : Journal)
    (o : ScopeLog D) : Bool :=
  SourceReadback.aligned log qs b.app.scope o.attempts &&
  Reservation.replay Integrated.quota o.used o.attempts &&
  decide (Reservation.observed o.attempts = Chronology.events rs ++ pendingEvents rs o) &&
  audit (FixedExecution.driver b.app m) rs (waiting rs o)

theorem registration (ok : registered log qs b m rs o = true) :
    SourceReadback.aligned log qs b.app.scope o.attempts = true ∧
    Reservation.replay Integrated.quota o.used o.attempts = true ∧
    Reservation.observed o.attempts = Chronology.events rs ++ pendingEvents rs o ∧
    audit drv rs (waiting rs o) = true ∧
    Reservation.launches o.attempts = starts rs ++ waiting rs o ∧
    CPU.check Integrated.quota (Reservation.launches o.attempts) = true ∧
    (o.attempts.map ReleaseDebits.attemptCost).sum = journalCost rs + cpu (waiting rs o) ∧
    journalCost rs + cpu (waiting rs o) ≤ cpuLimit := by
  simp only [registered,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨link,scope⟩,full⟩,test⟩ := ok
  have eq : Reservation.launches o.attempts = starts rs ++ waiting rs o := by
    rw [Reservation.launches,full,List.filterMap_append]
    rfl
  have yes := paid_prefix b (m := m) test
  have le := ReleaseDebits.cpu_le yes
  rw [cpu_append] at le
  exact ⟨link,scope,full,test,eq,by rw [eq]; exact yes,
    (ReleaseDebits.attempts_eq _).trans ((congrArg cpu eq).trans (cpu_append _ _)),le⟩

theorem synchronized {saved : HistoryRead.Observation D}
    (ok : registered log qs b m ev.journal (extract saved) = true)
    (capture : ev.capture = some saved) (done : pendingEvents ev.journal (extract saved) = []) (w : Window) :
    journalCost (w.rows ev.journal) + MemoryStops.residualWork w ev ≤ cpuLimit ∧
    MemoryStops.residualWork w ev ≤
      555431909403850702848 - journalCost (w.rows ev.journal) := by
  obtain ⟨_,_,eq,_,_,paid,_⟩ := registration ok
  rw [done,List.append_nil] at eq
  exact MemoryStops.quota_window w capture eq.symm paid

/-- On a strict prefix, the original independent ledger conservatively
invoices the whole attempt again. Isolate exactly its common part.
Even a trailing WHIR with zero CPU cost can cause this branch. -/
def overlap (rs : Journal) (o : ScopeLog D) :=
  if Chronology.events rs = Reservation.observed o.attempts then 0 else journalCost rs

def scopeSupplement (rs : Journal) (o : ScopeLog D) :=
  if Chronology.events rs = Reservation.observed o.attempts then 0
  else (o.attempts.map ReleaseDebits.attemptCost).sum

theorem supplement_split (ok : registered log qs b m rs o = true) :
    scopeSupplement rs o = cpu (waiting rs o) + overlap rs o := by
  obtain ⟨_,_,_,_,_,_,price,_⟩ := registration ok
  unfold scopeSupplement overlap
  by_cases same : Chronology.events rs = Reservation.observed o.attempts
  · rw [ite_eq_left same,ite_eq_left same,waiting,pendingEvents,← same,
      List.drop_eq_nil_of_le le_rfl]
    rfl
  · rw [ite_eq_right same,ite_eq_right same]
    exact price.trans (Nat.add_comm _ _)

end Selected

/-! ## Find the last entered stage at any recorded read offset

Use the actual caller rule even if it would immediately move past a
completed segment. The terminal stage of interest owns the last reply
of the cut. Its worker can still be requesting another read.
-/

theorem cut_parts (a : Segment Request) (h : Seen Request) :
    match cut a h with
    | .left u => h = u
    | .right u v => h = v ++ u ∧ a.call u = none ∧ v ≠ [] := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    rw [cut]
    cases pos : cut a h with
    | left u =>
      rw [pos] at ih
      change h = u at ih
      dsimp only
      cases turn : a.call u with
      | none => exact ⟨congrArg (x :: ·) ih,turn,List.cons_ne_nil _ _⟩
      | some => exact congrArg (x :: ·) ih
    | right u v =>
      rw [pos] at ih
      exact ⟨congrArg (x :: ·) ih.1,ih.2.1,List.cons_ne_nil _ _⟩

theorem cut_journal {rs : Journal} {u v : Seen Request}
    (eq : Chronology.seen rs = v ++ u) :
    Chronology.seen (rs.take u.length) = u ∧
    Chronology.seen (rs.drop u.length) = v := by
  have size := congrArg List.length eq
  rw [seen_length,List.length_append] at size
  have both : Chronology.seen (rs.drop u.length) ++ Chronology.seen (rs.take u.length) =
      v ++ u := by rw [← seen_append,List.take_append_drop,eq]
  have len : (Chronology.seen (rs.drop u.length)).length = v.length := by
    rw [seen_length,List.length_drop]; omega
  have later := List.append_inj_left both len
  rw [later] at both
  exact ⟨List.append_cancel_left both,later⟩

structure Slice where
  past : Past
  rows : Journal

def locate (d : Driver B Z A) : Nat → Past → Journal → Option Slice
  | 0, _, _ => none
  | k+1, pre, log =>
    match FixedExecution.nextStage d pre with
    | none => none
    | some st =>
      match cut st.part (Chronology.seen log) with
      | .left _ => some ⟨pre,log⟩
      | .right u _ => locate d k (st.close u :: pre) (log.drop u.length)

theorem located (d : Driver B Z A) (k : Nat) (pre : Past) (rs : Journal)
    {z : Slice} (reach : FixedExecution.Reached d pre) (ok : locate d k pre rs = some z) :
    FixedExecution.Reached d z.past ∧
    ∃ old : Journal, rs = old ++ z.rows ∧
      pastKeys z.past = (Chronology.seen old).map Prod.fst ++ pastKeys pre ∧
      ∃ st, FixedExecution.nextStage d z.past = some st ∧
        cut st.part (Chronology.seen z.rows) = .left (Chronology.seen z.rows) := by
  induction k generalizing pre rs with
  | zero => contradiction
  | succ k ih =>
    rw [locate] at ok
    cases pick : FixedExecution.nextStage d pre with
    | none => rw [pick] at ok; contradiction
    | some st =>
      simp only [pick] at ok
      have shape := cut_parts st.part (Chronology.seen rs)
      cases pos : cut st.part (Chronology.seen rs) with
      | left u =>
        rw [pos] at shape ok
        change Chronology.seen rs = u at shape
        subst u
        cases Option.some.inj ok
        exact ⟨reach,[],rfl,rfl,st,pick,pos⟩
      | right u v =>
        rw [pos] at shape ok
        obtain ⟨both,stop,_⟩ := shape
        obtain ⟨early,_⟩ := cut_journal both
        obtain ⟨valid,old,eq,keys,last⟩ := ih _ _ (.next reach pick stop) ok
        refine ⟨valid,rs.take u.length ++ old,?_,?_,last⟩
        · rw [List.append_assoc,← eq,List.take_append_drop]
        · rw [keys,seen_append,early,List.map_append,List.append_assoc]
          rfl

/-- All fields come from replay. The schedule and worker width come
from the selected command at the recomputed Past. -/
structure Active where
  part : Slice
  seed : Seed
  width : Fin CPU.workers
  det : Bool
  sched : Schedule
  state : Machine

def Active.cfg (x : Active) (m : Engine B Z A) :=
  Physical.config m.book x.seed x.width x.det

def Active.n (x : Active) (m : Engine B Z A) := (m.book x.seed).size
def Active.done (x : Active) := x.state.history.countP passed
def Active.pending (x : Active) := x.state.rows.countP busy
def Active.cores (x : Active) := x.width.val + 1

def Active.window (x : Active) (endAt : Nat) : Window :=
  ⟨endAt - x.part.rows.length,x.part.rows.length⟩

def Active.places (x : Active) (m : Engine B Z A) :=
  let unitCost := place (x.n m)
  x.done * unitCost + x.pending * unitCost +
    (x.cores - (x.done + x.pending)) * unitCost + (192 - x.cores) * unitCost

/-- No legalEnd, winner, completed digest, profile, or owner test. A
physical capture at a live demand can stop before the next instruction.
A malformed scheduler demand is never classified as an explicit abort. -/
def workerAt (b : FixedExecution.Bound U) (m : Engine B Z A) (events : List Event)
    (z : Slice) : Option Active :=
  match (OuterSource.program b m).select z.past with
  | some (.search seed w det sched) =>
    let c := Physical.config m.book seed w det
    if z.rows.isEmpty = false ∧ MemoryStops.memorySlot (m.book seed).slot = true ∧
        route (Worker.Events.next c sched) (Worker.Events.plan c sched) [] z.rows = true ∧
        events.filterMap Worker.Events.operation = z.rows.map Worker.Events.expected then
      (boundary c sched (Chronology.seen z.rows)).bind fun q =>
        if events = q.history.reverse ∧ Worker.Events.demand c sched q ≠ .invalid then
          some ⟨z,seed,w,det,sched,q⟩ else none
    else none
  | _ => none

def active (b : FixedExecution.Bound U) (m : Engine B Z A) (rs : Journal)
    (endAt : Nat) (events : List Event) : Option Active :=
  let d := FixedExecution.driver b.app m
  if endAt ≤ rs.length then
    (locate d d.count [] (rs.take endAt)).bind (workerAt b m events)
  else none

section ActiveSearch
variable {b : FixedExecution.Bound U} {m : Engine B Z A} {rs : Journal}
  {endAt : Nat} {events : List Event} {x : Active}
local notation "prog" => OuterSource.program b m
local notation "drv" => FixedExecution.driver b.app m

theorem workerAt_spec {z : Slice} (ok : workerAt b m events z = some x) :
    x.part = z ∧ x.part.rows ≠ [] ∧
    (prog).select x.part.past = some (.search x.seed x.width x.det x.sched) ∧
    (m.book x.seed).slot = .memory ∧
    route (Worker.Events.next (x.cfg m) x.sched) (Worker.Events.plan (x.cfg m) x.sched)
      [] x.part.rows = true ∧
    boundary (x.cfg m) x.sched (Chronology.seen x.part.rows) = some x.state ∧
    events = x.state.history.reverse ∧
    events.filterMap Worker.Events.operation = x.part.rows.map Worker.Events.expected ∧
    Worker.Events.demand (x.cfg m) x.sched x.state ≠ .invalid := by
  unfold workerAt at ok
  cases pick : (prog).select z.past with
  | none => rw [pick] at ok; contradiction
  | some choice =>
    rw [pick] at ok
    cases choice with
    | check | reuse => contradiction
    | search seed w det sched =>
      dsimp only at ok
      split at ok
      · rename_i checked
        obtain ⟨nonempty,kind,scan,ops⟩ := checked
        obtain ⟨q,state,order⟩ := Option.bind_eq_some_iff.mp ok
        split at order
        · rename_i yes
          cases Option.some.inj order
          have mem : (m.book seed).slot = .memory := by
            cases h : (m.book seed).slot <;> rw [h] at kind
            · contradiction
          have ne : z.rows ≠ [] := by intro nil; rw [nil] at nonempty; contradiction
          exact ⟨rfl,ne,pick,mem,scan,state,yes.1,ops,yes.2⟩
        · contradiction
      · contradiction

theorem selected (hit : active b m rs endAt events = some x) :
    FixedExecution.Reached drv x.part.past ∧
    (prog).select x.part.past = some (.search x.seed x.width x.det x.sched) ∧
    (m.book x.seed).slot = .memory ∧
    boundary (x.cfg m) x.sched (Chronology.seen x.part.rows) = some x.state ∧
    Worker.Events.demand (x.cfg m) x.sched x.state ≠ .invalid ∧
    events = x.state.history.reverse ∧
    events.filterMap Worker.Events.operation = x.part.rows.map Worker.Events.expected ∧
    x.part.rows ≠ [] ∧
    route (Worker.Events.next (x.cfg m) x.sched) (Worker.Events.plan (x.cfg m) x.sched)
      [] x.part.rows = true ∧
    ∃ prior, rs = (prior ++ x.part.rows) ++ rs.drop endAt ∧
      endAt = prior.length + x.part.rows.length ∧
      pastKeys x.part.past = (Chronology.seen prior).map Prod.fst := by
  unfold active at hit
  dsimp only at hit
  split at hit
  · rename_i enough
    obtain ⟨z,atZ,found⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨rfl,ne,pick,mem,scan,state,order,ops,legal⟩ := workerAt_spec found
    obtain ⟨reach,prior,splitAt,keys,_⟩ := located drv (drv).count [] _ .start atZ
    refine ⟨reach,pick,mem,state,legal,order,ops,ne,scan,prior,?_,?_,?_⟩
    · rw [← splitAt,List.take_append_drop]
    · have size := congrArg List.length splitAt
      rw [List.length_take,Nat.min_eq_left enough,List.length_append] at size
      exact size
    · exact keys.trans (List.append_nil _)
  · contradiction

/-- The earlier keys come from the original occurrence prefix. A positive
offset forces a non-initial stage, even for identical earlier requests. -/
theorem window_at (hit : active b m rs endAt events = some x) :
    let w := x.window endAt
    w.rows rs = x.part.rows ∧
    rs = (rs.take w.offset ++ x.part.rows) ++ rs.drop endAt ∧
    w.rest rs = journalCost (rs.take w.offset) + journalCost (rs.drop endAt) ∧
    (0 < w.offset → x.part.past ≠ []) := by
  intro w
  obtain ⟨_,_,_,_,_,_,_,_,_,prior,eq,len,keys⟩ := selected hit
  have off : w.offset = prior.length := by
    change endAt - x.part.rows.length = _
    omega
  have splitAt : rs = prior ++ (x.part.rows ++ rs.drop endAt) := eq.trans (List.append_assoc ..)
  have first : rs.take w.offset = prior := by
    rw [off,splitAt,List.take_left]
  have second : rs.drop w.offset = x.part.rows ++ rs.drop endAt := by
    exact (congrArg (List.drop w.offset) splitAt).trans (by rw [off,List.drop_left])
  refine ⟨?_,by rw [first]; exact eq,?_,?_⟩
  · rw [Window.rows,second]
    change (x.part.rows ++ rs.drop endAt).take x.part.rows.length = _
    rw [List.take_left]
  · rw [Window.rest,second]
    change _ + journalCost ((x.part.rows ++ rs.drop endAt).drop x.part.rows.length) = _
    rw [List.drop_left]
  · intro pos empty
    have length := congrArg List.length keys
    rw [empty,List.length_map,seen_length] at length
    change 0 = prior.length at length
    omega

private theorem single_cost (s : Start) : cpu [s] = startCost s := by simp [cpu]

theorem one_start (hit : active b m rs endAt events = some x) :
    starts x.part.rows = [.memory (x.n m)] ∧
    ReleaseDebits.fullRows x.part.rows = [] ∧
    x.state.history.countP ended + x.pending = x.part.rows.length ∧
    x.done + x.pending ≤ x.cores ∧ x.cores ≤ 192 ∧
    x.places m = startCost (.memory (x.n m)) ∧
    journalCost x.part.rows = x.places m := by
  obtain ⟨_,_,mem,state,_,_,_,ne,scan,_⟩ := selected hit
  have size : (x.cfg m).size = x.cores := by
    rw [Worker.Config.size,show (x.cfg m).header.slot = .memory from mem]; rfl
  have tag : (x.cfg m).header.charge = .memory (x.n m) := by
    rw [Header.charge,show (x.cfg m).header.slot = .memory from mem]; rfl
  have cutAt := MemoryStops.worker_cut (x.cfg m) x.sched state
  have heldAt := MemoryStops.held (x.cfg m) x.sched state
  have live : x.done + x.pending ≤ x.cores := heldAt.2.trans_eq size
  have cores : x.cores ≤ 192 := x.width.isLt
  have yes : (Chronology.seen x.part.rows).isEmpty = false := by
    cases h : Chronology.seen x.part.rows with
    | nil =>
      have len := seen_length x.part.rows
      rw [h,List.length_nil] at len
      exact False.elim (ne (List.length_eq_zero_iff.mp len.symm))
    | cons => rfl
  have bill := cutAt.2.2.2
  rw [yes,ite_eq_right Bool.false_ne_true,List.nil_append,tag] at bill
  have paid := chronological_perm (Worker.Events.plan (x.cfg m) x.sched)
    (Chronology.seen x.part.rows)
  rw [route_starts scan,bill,List.perm_singleton] at paid
  have cost : x.places m = startCost (.memory (x.n m)) := by
    unfold Active.places
    dsimp only
    rw [← Nat.add_mul,← Nat.add_mul,Nat.add_sub_of_le live,← Nat.add_mul,
      Nat.add_sub_of_le cores]
    rfl
  refine ⟨paid,cutAt.2.2.1,heldAt.1.trans (seen_length _),live,cores,cost,?_⟩
  rw [journalCost,paid,cost,single_cost]

end ActiveSearch

/-! ## One ledger from the original event stream -/

def earlier (x : Active) (rs : Journal) (endAt : Nat) := rs.take (x.window endAt).offset

def later (rs : Journal) (endAt : Nat) (o : ScopeLog D) :=
  starts (rs.drop endAt) ++ waiting rs o

theorem residual_quota {pre post : List Start} {n : Nat}
    (paid : CPU.check Integrated.quota ((pre ++ [.memory n]) ++ post) = true) :
    n ≤ 54 ∧
    ((pre ++ post).map Start.lookupCount).sum ≤ 54 ∧
    ((pre ++ post).map Start.size).sum ≤ 54 - n ∧
    ((pre ++ post).map Start.memoryCount).sum ≤ 4 ∧
    cpu pre + startCost (.memory n) + cpu post ≤ cpuLimit := by
  have cost := ReleaseDebits.cpu_le paid
  rw [cpu_append,cpu_append,single_cost] at cost
  rw [check_spec,Quota.fits] at paid
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Start.lookupCount,Start.memoryCount,Start.size] at paid
  simp only [List.map_append,List.sum_append]
  omega

section InScope
variable {log : SourceReadback.Log} {qs : List (Command U)} {b : FixedExecution.Bound U}
  {m : Engine B Z A} {rs : Journal} {o : ScopeLog D}
  {endAt : Nat} {events : List Event} {x : Active}

local notation "prog" => OuterSource.program b m

theorem actual_order (hit : active b m rs endAt events = some x) :
    starts rs = (starts (earlier x rs endAt) ++ [.memory (x.n m)]) ++ starts (rs.drop endAt) := by
  have splitAt := (window_at hit).2.1
  have order := congrArg starts splitAt
  rw [starts_append,starts_append,(one_start hit).1] at order
  exact order

theorem observed_order (reg : registered log qs b m rs o = true)
    (hit : active b m rs endAt events = some x) :
    Reservation.launches o.attempts =
      (starts (earlier x rs endAt) ++ [.memory (x.n m)]) ++ later rs endAt o := by
  have eq := (registration reg).2.2.2.2.1
  simp only [eq,actual_order hit,later,List.append_assoc]

/-- This is the amount already invoiced, including queued starts. There
is no requirement on the owner, registration outcome or a submitted proof.
The remainder is a numerical ceiling after all preceding invoices. -/
theorem charged (reg : registered log qs b m rs o = true)
    (hit : active b m rs endAt events = some x) :
    let pre := earlier x rs endAt
    let post := later rs endAt o
    (o.attempts.map ReleaseDebits.attemptCost).sum =
      journalCost pre + x.places m + cpu post ∧
    cpu post = journalCost (rs.drop endAt) + cpu (waiting rs o) ∧
    journalCost pre + x.places m + cpu post ≤ cpuLimit ∧
    x.pending * place (x.n m) + cpu post ≤
      555431909403850702848 - journalCost pre - x.done * place (x.n m) ∧
    x.n m ≤ 54 ∧
    ((starts pre ++ post).map Start.size).sum ≤ 54 - x.n m ∧
    ((starts pre ++ post).map Start.memoryCount).sum ≤ 4 := by
  intro pre post
  obtain ⟨_,_,_,_,_,paid,_⟩ := registration reg
  rw [observed_order reg hit] at paid
  obtain ⟨n,_,components,programs,limit⟩ := residual_quota paid
  have price := (one_start hit).2.2.2.2.2.1
  rw [← price] at limit
  have le : journalCost pre + x.places m + cpu post ≤ cpuLimit := limit
  refine ⟨?_,cpu_append _ _,le,?_,n,components,programs⟩
  · rw [ReleaseDebits.attempts_eq,observed_order reg hit,cpu_append,cpu_append,price]
    change cpu (starts pre) + cpu [.memory (x.n m)] + cpu post =
      cpu (starts pre) + startCost (.memory (x.n m)) + cpu post
    rw [single_cost]
  · unfold cpuLimit Active.places at le
    dsimp only at le
    omega

/-- A single disjoint accounting including an arbitrary selected earlier
cut, the recorded tail, starts awaiting a reply and all further modeled
starts. This quantifies over every padding of the fixed visible execution. -/
theorem continuation (reg : registered log qs b m rs o = true)
    (hit : active b m rs endAt events = some x) (e : Nat) (pad : Request → Blocks.Raw) :
    let s := FixedInputs.stopped (FixedExecution.selection b) prog
    let g := FixedInputs.fixedVector (FixedExecution.selection b) prog e pad
    let pre := starts (earlier x rs endAt)
    let post := later rs endAt o
    ∃ future : List Start,
      chronological (FixedInputs.plan prog) (visible s (trace s g)) =
        (pre ++ [.memory (x.n m)]) ++ (post ++ future) ∧
      ((pre ++ (post ++ future)).map Start.size).sum ≤ 54 - x.n m ∧
      ((pre ++ (post ++ future)).map Start.memoryCount).sum ≤ 4 ∧
      cpu pre + x.places m + (cpu post + cpu future) ≤ cpuLimit ∧
      ∃ ls : List (CPU.Launch Request),
        ((trace s g).map Prod.fst).Perm (ls.flatMap fun l => l.job.keys) ∧
        (ls.map CPU.Launch.start).Perm ((pre ++ [.memory (x.n m)]) ++ (post ++ future)) ∧
        ((ls.map CPU.Launch.run).map WorkStops.Run.total).sum ≤
          cpu pre + x.places m + (cpu post + cpu future) := by
  intro s g pre post
  obtain ⟨_,_,_,test,order,_⟩ := registration reg
  obtain ⟨ys,full,paid,_,ls,keys,stack,work⟩ := launched (b := b) (m := m) test e pad
  have eq : starts rs ++ waiting rs o = (pre ++ [.memory (x.n m)]) ++ post :=
    order.symm.trans (observed_order reg hit)
  have eq' : (starts rs ++ waiting rs o) ++ ys =
      (pre ++ [.memory (x.n m)]) ++ (post ++ ys) :=
    (congrArg (fun as_ => as_ ++ ys) eq).trans (List.append_assoc _ _ _)
  rw [eq'] at full paid stack
  obtain ⟨_,_,sz,count,bound⟩ := residual_quota paid
  have price := (one_start hit).2.2.2.2.2.1
  rw [← price,cpu_append] at bound
  refine ⟨ys,full,sz,count,bound,ls,keys,stack,?_⟩
  rw [eq,cpu_append,cpu_append,show cpu [.memory (x.n m)] = x.places m by
    rw [price,single_cost],Nat.add_assoc (cpu pre + x.places m)] at work
  exact work

end InScope

/-! ## Chronological job identity and optional label evidence -/

def skipWhir : List Matches.Event → Nat
  | .whir _ :: es => skipWhir es + 1
  | _ => 0

theorem memory_event {es : List Matches.Event} {n : Nat}
    (one : es.filterMap Matches.charge = [.memory n]) :
    ∃ nonce, es[skipWhir es]? = some (.memory n nonce) ∧
      (es.take (skipWhir es)).filterMap Matches.charge = [] ∧
      (es.drop (skipWhir es + 1)).filterMap Matches.charge = [] := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    cases e with
    | lookup => simp [Matches.charge] at one
    | memory k u =>
      change Start.memory k :: es.filterMap Matches.charge = [.memory n] at one
      obtain ⟨tag,rest⟩ := List.cons.inj one
      cases tag
      exact ⟨u,rfl,rfl,rest⟩
    | whir a =>
      obtain ⟨u,pos,first,last⟩ := ih one
      exact ⟨u,by rw [skipWhir,List.getElem?_cons_succ]; exact pos,
        by rw [skipWhir,List.take_succ_cons]; exact first,
        by rw [skipWhir,List.drop_succ_cons]; exact last⟩

def jobIndex (x : Active) (rs : Journal) (endAt : Nat) :=
  (Chronology.events (earlier x rs endAt)).length + skipWhir (Chronology.events x.part.rows)

theorem at_event {P : Type} {v : P} {k : Nat} {mid : List P}
    (pre post : List P) (eq : mid[k]? = some v) :
    ((pre ++ mid) ++ post)[pre.length + k]? = some v := by
  have lt := (List.getElem?_eq_some_iff.mp eq).choose
  have bound : pre.length + k < (pre ++ mid).length := by rw [List.length_append]; omega
  rw [List.getElem?_append_left bound,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact eq

section Positions
variable {log : SourceReadback.Log} {qs : List (Command U)} {b : FixedExecution.Bound U}
  {m : Engine B Z A} {rs : Journal} {o : ScopeLog D}
  {endAt : Nat} {events : List Event} {x : Active}

theorem event_index (hit : active b m rs endAt events = some x) :
    ∃ nonce, (Chronology.events rs)[jobIndex x rs endAt]? = some (.memory (x.n m) nonce) := by
  obtain ⟨nonce,pos,_⟩ := memory_event (es := Chronology.events x.part.rows) (one_start hit).1
  have splitAt := congrArg Chronology.events (window_at hit).2.1
  simp only [Chronology.events,List.flatMap_append] at splitAt
  refine ⟨nonce,?_⟩
  change (rs.flatMap Chronology.Record.starts)[jobIndex x rs endAt]? = _
  rw [splitAt]
  exact at_event (Chronology.events (earlier x rs endAt)) (Chronology.events (rs.drop endAt)) pos

theorem reserved_event (reg : registered log qs b m rs o = true)
    (hit : active b m rs endAt events = some x) :
    ∃ nonce, (Reservation.observed o.attempts)[jobIndex x rs endAt]? =
        some (.memory (x.n m) nonce) := by
  obtain ⟨nonce,pos⟩ := event_index hit
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  refine ⟨nonce,?_⟩
  rw [(registration reg).2.2.1,List.getElem?_append_left lt]
  exact pos

/-- Compare *ordinals* in the independently decoded issue subsequence.
A missing index or a missing probe fails this additional attribution
test. It has no role in granting or reducing the CPU reservation. -/
def ticketRows (x : Active) (rs : Journal) (endAt : Nat) (out : MemoryLabels.Output) : Bool :=
  let early := earlier x rs endAt
  let slots := MemoryLabels.slots (Chronology.events rs) out.capture.obs
  x.part.rows.all (fun r => (MemoryLabels.probe r).isSome) &&
    (List.range x.part.rows.length).all fun k =>
      decide (slots[MemoryLabels.observed (early ++ x.part.rows.take k)]?.map Prod.fst =
        some (jobIndex x rs endAt))

/-- Every issue of this slice, including outstanding probes, has a
different original row position. A non-pair is outside the two-component
book. A pair may also lack an owner. Equal nonce values are irrelevant. -/
theorem unowned {d : MemoryLabels.Export} {out : MemoryLabels.Output}
    (hit : active b m rs endAt events = some x)
    (decoded : MemoryLabels.run d rs = some out)
    (ticks : ticketRows x rs endAt out = true)
    (other : x.n m ≠ 2 ∨ MemoryLabels.owned out.entries (jobIndex x rs endAt) = false)
    {l u : Journal} {r : Record} (atRead : x.part.rows = l ++ r :: u) :
    let i := jobIndex x rs endAt
    let pre := earlier x rs endAt ++ l
    pre.length ∈ MemoryAttachment.outside out.rows ∧
    (¬ ∃ k, d.owners[i]? = some (some k)) ∧
    ∃ pkt tick, ObservationWire.At d.wire tick (.work (.probe i pkt)) ∧
      (MemoryLabels.slots (Chronology.events rs) (out.capture.obs.take tick)).length =
        MemoryLabels.observed pre ∧ out.rows[pre.length]? = some (none,r) := by
  intro i pre
  obtain ⟨nonce,job⟩ := event_index hit
  have h := MemoryLabels.decoded decoded
  have legal := (MemoryLabels.recovered h.labels).2.1
  have eq : rs = pre ++ r :: (u ++ rs.drop endAt) := by
    have splitAt : rs = (earlier x rs endAt ++ x.part.rows) ++ rs.drop endAt := (window_at hit).2.1
    exact splitAt.trans (by rw [atRead,← List.append_assoc,List.append_assoc,List.cons_append])
  have raw := decoded
  rw [eq] at raw
  obtain ⟨allRows,atSlots⟩ := Bool.and_eq_true_iff.mp ticks
  have member : r ∈ x.part.rows := by rw [atRead]; exact List.mem_append_right _ List.mem_cons_self
  have probe := List.all_eq_true.mp allRows r member
  obtain ⟨⟨sid,pkt⟩,pos,row,_,⟨tick,wire,num⟩,owner⟩ :=
    MemoryLabels.journal_slot raw probe
  rw [← eq] at pos num
  have lt : l.length < x.part.rows.length := by rw [atRead,List.length_append]; simp
  have required :
      ((MemoryLabels.slots (Chronology.events rs) out.capture.obs)[MemoryLabels.observed
        (earlier x rs endAt ++ x.part.rows.take l.length)]?).map Prod.fst = some i :=
    of_decide_eq_true (List.all_eq_true.mp atSlots _ (List.mem_range.mpr lt))
  rw [atRead,List.take_left] at required
  change ((MemoryLabels.slots (Chronology.events rs) out.capture.obs)[MemoryLabels.observed pre]?).map Prod.fst = some i at required
  rw [pos,Option.map_some] at required
  have same : sid = i := Option.some.inj required
  subst sid
  have absent : MemoryLabels.owned out.entries i = false := by
    rcases other with ne | no
    · cases val : MemoryLabels.owned out.entries i with
      | false => rfl
      | true =>
        have two := MemoryLabels.role
          (List.all_eq_true.mp legal _ (MemoryLabels.issue_mem (List.mem_of_getElem? pos))) val
        change MemoryLabels.components (Chronology.events rs) (jobIndex x rs endAt) = some 2 at two
        rw [MemoryLabels.components,job] at two
        exact False.elim (ne (Option.some.inj two))
    · exact no
  have miss : ¬ ∃ k, d.owners[i]? = some (some k) := by
    intro someOwner
    have yes := (MemoryLabels.owner_iff h.reg h.book i).mpr someOwner
    rw [absent] at yes
    contradiction
  have outside : pre.length ∈ MemoryAttachment.outside out.rows := by
    by_contra no
    exact miss (owner.mp no)
  have noneAt : MemoryLabels.label out.entries (i,pkt) = none := ite_eq_right
    (show MemoryLabels.owned out.entries i ≠ true by rw [absent]; decide)
  rw [noneAt] at row
  exact ⟨outside,miss,pkt,tick,wire,num,row⟩

def issueRange (x : Active) (rs : Journal) (endAt : Nat) :=
  (Finset.range x.part.rows.length).image (fun k => (earlier x rs endAt).length + k)

/-- Split the actual outside count by absolute read positions. Completions
and pending issues partition this slice. Neither subset needs another
launch debit. The final term keeps all owner-backed probe occurrences. -/
theorem unowned_count {d : MemoryLabels.Export} {out : MemoryLabels.Output}
    (reg : registered log qs b m rs o = true)
    (hit : active b m rs endAt events = some x)
    (decoded : MemoryLabels.run d rs = some out)
    (ticks : ticketRows x rs endAt out = true)
    (other : x.n m ≠ 2 ∨ MemoryLabels.owned out.entries (jobIndex x rs endAt) = false) :
    let outside := (MemoryAttachment.outside out.rows).toFinset
    let here := issueRange x rs endAt
    here ⊆ outside ∧
    (outside \ here).card + (x.state.history.countP ended + x.pending) +
      MemoryLabels.total out.capture out.entries = rs.countP MemoryLabels.memory ∧
    (o.attempts.map ReleaseDebits.attemptCost).sum =
      journalCost (earlier x rs endAt) + x.places m + cpu (later rs endAt o) := by
  intro outside here
  have part : here ⊆ outside := by
    intro i mem
    obtain ⟨k,bound,rfl⟩ := Finset.mem_image.mp mem
    have lt : k < x.part.rows.length := Finset.mem_range.mp bound
    have splitAt : x.part.rows = x.part.rows.take k ++ x.part.rows[k] ::
        x.part.rows.drop (k+1) := by
      rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
    have lost : (earlier x rs endAt ++ x.part.rows.take k).length ∈
        MemoryAttachment.outside out.rows := (unowned hit decoded ticks other splitAt).1
    rw [List.length_append,List.length_take,Nat.min_eq_left lt.le] at lost
    exact List.mem_toFinset.mpr lost
  have count : here.card = x.state.history.countP ended + x.pending := by
    have inj : Function.Injective (fun k : Nat => (earlier x rs endAt).length + k) :=
      fun _ _ eq => Nat.add_left_cancel eq
    change (issueRange x rs endAt).card = _
    rw [issueRange,Finset.card_image_of_injective _ inj,Finset.card_range]
    exact (one_start hit).2.2.1.symm
  have distinct : (MemoryAttachment.outside out.rows).Nodup := by
    unfold MemoryAttachment.outside
    exact List.nodup_range.filter _
  have origin := MemoryLabels.decoded decoded
  have exactRows := MemoryLabels.exact_count origin.book origin.labels
  have size : outside.card = (MemoryAttachment.outside out.rows).length :=
    List.toFinset_card_of_nodup distinct
  refine ⟨part,?_,(charged reg hit).1⟩
  rw [← count,Finset.card_sdiff_add_card_eq_card part,size,exactRows]

end Positions

/-! ## The eleven concrete application slots

CPU.indices on Caps.bins places standalone initialization first. The witness uses
tree order with initialization at position six. Check the actual ordered
family/sequence projection of the selected book, independently of the
owner, the recorded winner, and the number of successful workers. The
diagnostic witness is separate evidence for the preimage. It cannot
establish occurrence identity or equality of the private tables.
-/

def appSlots : List (Ledger.Kind × Nat) :=
  ([6,0,1,2,3,4,5,7,8,9,10] : List (Fin 11)).map
    fun i => ((CommitmentBook.App.layout i).kind,0)

def appBook : Physical.Work A → Bool
  | .memory caps .. => decide (CPU.indices caps.bins = appSlots)
  | .lookup .. => false

theorem app_components {work : Physical.Work A} (ok : appBook work = true) :
    work.slot = .memory ∧ work.size = 11 := by
  cases work with
  | lookup => contradiction
  | memory caps leading tables small =>
    refine ⟨rfl,?_⟩
    change caps.count = 11
    rw [CPU.cap_count,of_decide_eq_true (show decide (CPU.indices caps.bins = appSlots) = true
      from ok)]
    rfl

def witness (x : Active) (m : Engine B Z A) (recorded ws : Words) : Bool :=
  let flat := CommitmentBook.App.Witness.flat ws
  let tops := ((CommitmentBook.App.Witness.owner ws).drop 111).take 8
  appBook (m.book x.seed) && CommitmentBook.App.Witness.check recorded ws &&
    decide (x.seed = RetainedEpilogue.Unified.Statement.digest
      (RetainedEpilogue.Unified.Blake.hashes.hash (CommitmentBook.App.Witness.fresh flat tops)))

theorem witness_seed {x : Active} {m : Engine B Z A} {recorded ws : Words}
    (ok : witness x m recorded ws = true) :
    x.n m = 11 ∧ ws.length = 3085 ∧
    ∃ v, CommitmentBook.App.decode recorded = some v ∧
      x.seed = RetainedEpilogue.Unified.Statement.digest (CommitmentBook.App.seed v) ∧
      ReleaseDebits.pieces v = x.n m := by
  simp only [witness,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨book,file⟩,seed⟩ := ok
  have n : x.n m = 11 := (app_components book).2
  have len := (CommitmentBook.App.Witness.exact_file file).1
  have pair := file
  simp only [CommitmentBook.App.Witness.check,decide_eq_true_eq] at pair
  have atOwner := pair.2.2.2
  have same := (CommitmentBook.App.Witness.recovered file atOwner).1
  refine ⟨n,len,_,atOwner,seed.trans (congrArg RetainedEpilogue.Unified.Statement.digest same),?_⟩
  rw [n]
  exact (CommitmentBook.App.owner_count atOwner).1

theorem eleven_price : startCost (.memory 11) = 108343098657308934144 := by decide +kernel

/-- No completed witness, positive verdict or assumption of successful
application search is required to debit this layout. -/
theorem eleven {log : SourceReadback.Log} {qs : List (Command U)}
    {b : FixedExecution.Bound U} {m : Engine B Z A} {rs : Journal}
    {o : ScopeLog D} {endAt : Nat} {events : List Event} {x : Active}
    (reg : registered log qs b m rs o = true) (hit : active b m rs endAt events = some x)
    (layout : appBook (m.book x.seed) = true) :
    let pre := earlier x rs endAt
    let post := later rs endAt o
    x.places m = 108343098657308934144 ∧
    journalCost pre + cpu post ≤ 447088810746541768704 ∧
    ((starts pre ++ post).map Start.size).sum ≤ 43 ∧
    ((starts pre ++ post).map Start.memoryCount).sum ≤ 4 ∧
    (o.attempts.map ReleaseDebits.attemptCost).sum =
      journalCost pre + 108343098657308934144 + cpu post := by
  intro pre post
  obtain ⟨eq,_,cost,_,_,sz,count⟩ := charged reg hit
  have n : x.n m = 11 := (app_components layout).2
  have price := (one_start hit).2.2.2.2.2.1
  rw [n,eleven_price] at price
  rw [n] at sz
  rw [price] at eq cost
  unfold cpuLimit at cost
  refine ⟨price,?_,sz,count,eq⟩
  change journalCost pre + 108343098657308934144 + cpu post ≤ _ at cost
  omega

/-! ## A strict improvement at every positive offset

The first request has no past key to reuse. Even an empty memory
inventory pays the fixed 33-row term. This lower bound needs neither
a successful dispatch report nor a positive component count.
-/

theorem initial_bill (d : Driver B Z A) {q : Request × Read}
    (askAt : FixedExecution.askNext d [] = some q) : FixedExecution.bill d [] ≠ [] := by
  have asked : (FixedExecution.atView d []).read = some q := by
    rw [FixedExecution.askNext] at askAt
    split at askAt
    · exact askAt
    · contradiction
  change (FixedExecution.inspect d d.count [] []).read = some q at asked
  change (FixedExecution.inspect d d.count [] []).starts ≠ []
  cases count : d.count with
  | zero => rw [count,FixedExecution.inspect] at asked; contradiction
  | succ k =>
    rw [count,FixedExecution.inspect] at asked
    rw [FixedExecution.inspect]
    cases pick : FixedExecution.nextStage d [] with
    | none => rw [pick] at asked; contradiction
    | some st =>
      have both : st.part.plan [] ≠ [] ∧ st.part.call [] ≠ none := by
        rw [FixedExecution.nextStage,Physical.policy,FixedInputs.Issuing.erase] at pick
        obtain ⟨choice,selectedAt,rfl⟩ := Option.map_eq_some_iff.mp pick
        obtain ⟨step,_,rfl⟩ := Option.map_eq_some_iff.mp selectedAt
        refine ⟨?_,step.first⟩
        cases step.choice with
        | search seed w det sched =>
          change (Worker.Events.plan (Physical.config d.book seed w det) sched []) ≠ []
          simp [Worker.Events.plan]
        | check => exact List.cons_ne_nil _ _
        | reuse idx => exact Fin.elim0 idx
      simp only [cut]
      cases call : st.part.call [] with
      | none => exact False.elim (both.2 call)
      | some => exact both.1

theorem minimum (x : Start) : 2421656911872 ≤ startCost x := by
  cases x with
  | lookup => decide +kernel
  | memory n =>
    have le : 33 ≤ n * 2^27 + 33 := Nat.le_add_left _ _
    exact Nat.mul_le_mul_left 192
      (Nat.mul_le_mul_right (2^19) (Nat.mul_le_mul_left 729 le))

theorem first_charge {d : Driver B Z A} {pre post : Journal} {xs : List Start}
    (ok : audit d (pre ++ post) xs = true) (ne : pre ≠ []) :
    2421656911872 ≤ journalCost pre := by
  cases pre with
  | nil => contradiction
  | cons r tail =>
    have scan := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    change route (FixedExecution.askNext d) (FixedExecution.bill d) []
      (r :: (tail ++ post)) = true at scan
    obtain ⟨askAt,startsAt⟩ := (route_step.mp scan).1
    have paid := initial_bill d askAt
    rw [← startsAt] at paid
    have someStart : starts (r :: tail) ≠ [] := by
      rw [starts,Chronology.events,List.flatMap_cons,List.filterMap_append]
      intro empty
      exact paid (List.append_eq_nil_iff.mp empty).1
    rw [journalCost]
    cases h : starts (r :: tail) with
    | nil => exact False.elim (someStart h)
    | cons a rest =>
      change 2421656911872 ≤ startCost a + cpu rest
      exact (minimum a).trans (Nat.le_add_right _ _)

theorem noninitial {log : SourceReadback.Log} {qs : List (Command U)}
    {b : FixedExecution.Bound U} {m : Engine B Z A} {rs : Journal}
    {o : ScopeLog D} {endAt : Nat} {events : List Event} {x : Active}
    (reg : registered log qs b m rs o = true)
    (hit : active b m rs endAt events = some x)
    (laterCut : 0 < (x.window endAt).offset) :
    x.part.past ≠ [] ∧ 2421656911872 ≤ journalCost (earlier x rs endAt) ∧
    cpu (later rs endAt o) ≤ 555431906982193790976 - x.places m ∧
    (appBook (m.book x.seed) = true → cpu (later rs endAt o) ≤ 447088808324884856832) := by
  have w := window_at hit
  have splitAt : rs = earlier x rs endAt ++ (x.part.rows ++ rs.drop endAt) :=
    w.2.1.trans (List.append_assoc ..)
  have ne : earlier x rs endAt ≠ [] := by
    have rows := (selected hit).2.2.2.2.2.2.2.1
    have positive : 0 < x.part.rows.length := List.length_pos_of_ne_nil rows
    have len := congrArg List.length splitAt
    rw [List.length_append,List.length_append] at len
    intro no
    have empty := congrArg List.length no
    rw [earlier,List.length_take,List.length_nil] at empty
    omega
  have test := (registration reg).2.2.2.1
  have lower : 2421656911872 ≤ journalCost (earlier x rs endAt) := by
    rw [splitAt] at test
    exact first_charge test ne
  have total := (charged reg hit).2.2.1
  unfold cpuLimit at total
  refine ⟨w.2.2.2 laterCut,lower,by omega,?_⟩
  intro layout
  have cost := (eleven reg hit layout).1
  omega

/-! ## Registration failures and independent source replay -/

section Scope
variable {log : SourceReadback.Log} {qs : List (Command U)} {b : FixedExecution.Bound U}
  {m : Engine B Z A} {rs : Journal} {o : ScopeLog D}
  {endAt : Nat} {events : List Event} {x : Active}
  {ev : Evidence D} {bits : Nat} {env : V33.NativeRoute.History.Policy}
  {book : SourceHistory.Book} {rec0 : SourceHistory.Record}
  {obs : SourceReads.Observations} {calls : SourceReads.Calls}
  {row : SubmissionBinding.Row U D} {c : SourceLiveIndex.Capture}
  {db : V33.NativeRoute.Index}

/-- Retain all refused entries on both sides, even before a failed
command replay. The claimant and CPU entry are conclusions. -/
theorem interrupted (reg : registered log qs b m rs o = true)
    (hit : active b m rs endAt events = some x)
    (no : Reservation.returned o.attempts = []) :
    o.used = false ∧
    ∃ i q, SubmissionBinding.index qs b.app.scope = some i ∧ qs[i]? = some q ∧
      q.scope = b.app.scope ∧
      (∀ j t, qs[j]? = some t → t.scope = b.app.scope → j = i) ∧
      SubmissionBinding.commandAt qs b = ReleaseIndependent.read q ∧
      (GuestPublication.replay q = none → SubmissionBinding.commandAt qs b = none) ∧
      ∃ before a after nonce, o.attempts = before ++ a :: after ∧
        a.claimed = true ∧ a.entered = true ∧ a.output = none ∧
        a.events[jobIndex x rs endAt]? = some (.memory (x.n m) nonce) ∧
        ReleaseDebits.attemptCost a = journalCost rs + cpu (waiting rs o) ∧
        (∀ t ∈ before ++ after, t.claimed = false ∧ t.entered = false ∧
          t.jobs = 0 ∧ t.events = [] ∧ t.output = none) := by
  obtain ⟨link,replay,_,_,_,_,total,_⟩ := registration reg
  obtain ⟨nonce,pos⟩ := reserved_event reg hit
  obtain ⟨a,member,claimed⟩ : ∃ a ∈ o.attempts, a.claimed = true := by
    cases eq : Reservation.claims o.attempts with
    | nil =>
      rw [(Reservation.through_claims replay).1,eq] at pos
      simp [Reservation.observed] at pos
    | cons a rest =>
      have yes : a ∈ Reservation.claims o.attempts := by rw [eq]; exact List.mem_cons_self
      exact ⟨a,List.mem_filter.mp yes⟩
  obtain ⟨fresh,only,allEvents,_,out⟩ := Reservation.exclusive replay member claimed
  rw [allEvents] at pos
  have noneAt : a.output = none := by
    rw [no] at out
    cases h : a.output with
    | none => rfl
    | some => simp [h] at out
  have entered : a.entered = true := by
    have valid := ((Reservation.replay_spec ..).mp replay).1 a member
    cases ent : a.entered with
    | true => rfl
    | false =>
      simp only [Reservation.valid,ent,Bool.false_eq_true,ite_false,Bool.and_eq_true,
        decide_eq_true_eq] at valid
      rw [valid.1.2] at pos
      simp at pos
  have positions : (SubmissionBinding.positions qs b.app.scope).length = 1 := by
    rw [SourceReadback.multiplicity link,only]; rfl
  obtain ⟨i,atI⟩ : ∃ i, SubmissionBinding.positions qs b.app.scope = [i] := by
    cases h : SubmissionBinding.positions qs b.app.scope with
    | nil => simp [h] at positions
    | cons i tail =>
      cases tail with
      | nil => exact ⟨i,rfl⟩
      | cons => simp [h] at positions
  have idx := (SubmissionBinding.index_iff ..).mpr atI
  obtain ⟨⟨q,atQ,scope⟩,unique⟩ := SubmissionBinding.unique_index idx
  have read : SubmissionBinding.commandAt qs b = ReleaseIndependent.read q := by
    rw [SubmissionBinding.commandAt,idx,Option.bind_some,atQ,Option.bind_some]
  have one : (o.attempts.map ReleaseDebits.attemptCost).sum = ReleaseDebits.attemptCost a := by
    rw [ReleaseDebits.attempts_eq,Reservation.launches,allEvents]; rfl
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp member
  refine ⟨fresh,i,q,idx,atQ,scope,unique,read,
    (fun failed => SubmissionBinding.rejected_slot (b := b) idx atQ failed),
    pre,a,post,nonce,eq,claimed,entered,noneAt,pos,one.symm.trans total,?_⟩
  have count : (Reservation.claims o.attempts).length = 1 := by rw [only]; rfl
  rw [eq,Reservation.claims,List.filter_append,List.filter_cons_of_pos claimed,
    List.length_append,List.length_cons] at count
  have empty : (pre ++ post).filter Reservation.Attempt.claimed = [] := by
    rw [← List.length_eq_zero_iff,List.filter_append,List.length_append]
    omega
  intro t mem
  have denied : t.claimed = false := by
    cases h : t.claimed with
    | false => rfl
    | true =>
      have bad := List.mem_filter (p := Reservation.Attempt.claimed) |>.mpr ⟨mem,h⟩
      simp [empty] at bad
  have here : t ∈ o.attempts := by
    rw [eq]
    exact List.mem_append.mpr ((List.mem_append.mp mem).imp_right (List.mem_cons_of_mem a))
  exact ⟨denied,Reservation.refused replay here denied⟩

/-- Replay of a claim alone cannot authorize any aggregate bound. -/
theorem insufficient :
    let a : Reservation.Attempt Unit := ⟨true,true,1,[.memory 55 0],none⟩
    Reservation.replay Integrated.quota false [a] = true ∧
      CPU.check Integrated.quota (Reservation.launches [a]) = false := by
  decide +kernel

variable [DecidableEq U]

/-- The storage reader requires a ticket. Any absent or unreturned
capture still uses the original command ordinal and review rule. -/
theorem no_ticket (absent : ev.capture = none ∨
      ∃ a, ev.capture = some a ∧ Reservation.returned a.attempts = [])
    (bits : Nat) (env : V33.NativeRoute.History.Policy) (book : SourceHistory.Book)
    (rec0 : SourceHistory.Record) (obs : SourceReads.Observations) (calls : SourceReads.Calls)
    (log : SourceReadback.Log) (qs : List (Command U)) (b : FixedExecution.Bound U)
    (m : Engine B Z A) (r : ReleaseIndependent.Readback) (z : Result) :
    SourceReads.check bits env book rec0 obs calls log qs b m ev = none ∧
    SourceLiveIndex.review bits env book
      (SourceReads.eligible (some (rec0,obs,calls)) b m ev) log qs b m ev r z = z.isSome ∧
    (SubmissionBinding.verdict bits env.bad qs b m ev r z).covered = false := by
  have fail : SourceReads.check bits env book rec0 obs calls log qs b m ev = none := by
    cases h : SourceReads.check bits env book rec0 obs calls log qs b m ev with
    | none => rfl
    | some triple =>
      obtain ⟨cap,idx,v⟩ := triple
      have hist := (SourceLiveIndex.check_iff.mp (SourceReads.check_iff.mp h).2.1).2.2
      have cert := SourceReadback.certify_iff.mp (SourceHistory.check_iff.mp hist).2
      have hit := (SourceReadback.recorded_cpu cert.source).2.1
      have saved := cert.capture
      rcases absent with miss | ⟨a,atA,empty⟩
      · rw [miss] at saved
        contradiction
      · have same := Option.some.inj (saved.symm.trans atA)
        simp [same,empty] at hit
  have review := MemoryStops.stopped_review (b := b) (qs := qs) m
    (SubmissionBinding.index qs b.app.scope) bits env.bad r z absent
  refine ⟨fail,?_,review.2.2⟩
  rw [SourceReads.observation_failure fail z]
  exact review.2.1

/-- On a returned trace the checked ticket already pays each preceding
gate. Recover the entire pre-answer test without another observation. -/
theorem gated_route (s : Scenario Request Z) (p : Plan Request)
    (h : Seen Request) (rs : Journal) (scan : Chronology.scan s p h rs = true)
    (paid : CPU.check Integrated.quota (issued p (Chronology.seen rs ++ h)) = true) :
    route (gated Integrated.quota p s).next p h rs = true ∧
    CPU.check Integrated.quota (issued p h) = true := by
  induction rs generalizing h with
  | nil => exact ⟨rfl,paid⟩
  | cons r rs ih =>
    obtain ⟨⟨call,bill⟩,rest⟩ := (Chronology.step s p).mp scan
    rw [seen_cons,List.append_assoc,List.singleton_append] at paid
    obtain ⟨tail,yes⟩ := ih _ rest paid
    refine ⟨route_step.mpr ⟨⟨?_,bill⟩,tail⟩,issued_tail Integrated.quota p _ _ yes⟩
    rw [issued] at yes
    simp only [gated,yes,ite_true,call]

theorem source_registered
    (ok : SourceReads.check bits env book rec0 obs calls log qs b m ev = some (c,db,row)) :
    ev.capture = some row.observed ∧
    registered log qs b m ev.journal (extract row.observed) = true ∧
    pendingEvents ev.journal (extract row.observed) = [] ∧
    MemoryOccurrence.launches ev.journal =
      row.ticket.runs.map (fun x => (x.dispatch.caps.count,x.memory)) := by
  let p := OuterSource.program b m
  let d := FixedExecution.driver b.app m
  let i := FixedExecution.selection b
  let s := FixedInputs.game i p
  let o := extract row.observed
  have hist := (SourceLiveIndex.check_iff.mp (SourceReads.check_iff.mp ok).2.1).2.2
  have cert := SourceReadback.certify_iff.mp (SourceHistory.check_iff.mp hist).2
  obtain ⟨replay,ticket,_⟩ := SourceReadback.recorded_cpu cert.source
  obtain ⟨_,_,_,_,events,_,paid⟩ := Reservation.sole_output replay ticket
  obtain ⟨_,checked,order,jobs,_⟩ :=
    MemoryOccurrence.registration (SourceReadback.released_iff.mpr cert.source)
  have same : Chronology.events ev.journal = Reservation.observed o.attempts :=
    order.trans events.symm
  have nil : pendingEvents ev.journal o = [] := by
    rw [pendingEvents,← same,List.drop_eq_nil_of_le le_rfl]
  have scanned : ReadCheck.audit s (FixedInputs.plan p) ev.journal = true :=
    (GuestPublication.audit_exact i p ev.journal).symm.trans checked
  have sequence := ((ReadCheck.audit_iff _ _ _).mp scanned).1
  have align := (Chronology.aligned _ _ sequence).1
  rw [same] at align
  have issuedOK := (check_perm Integrated.quota (aligned_starts _ align)).mpr paid
  have prefixOK := (gated_route s (FixedInputs.plan p) [] ev.journal sequence
    (by rw [List.append_nil]; exact issuedOK)).1
  have askAt : FixedExecution.askNext d = (gated Integrated.quota (FixedInputs.plan p) s).next :=
    funext (FixedExecution.ask_eq b d)
  have costs : FixedExecution.bill d = FixedInputs.plan p := FixedExecution.bill_eq d
  have precheck : audit d ev.journal (waiting ev.journal o) = true := by
    have data : (decide (ev.journal.length ≤ d.count * 2^64) &&
        ReadCheck.recordsAt id (fun j => some (d.book j.1).slot) ev.journal) = true :=
      (Bool.and_eq_true_iff.mp checked).1
    have empty : waiting ev.journal o = [] := by rw [waiting,nil]; rfl
    simp only [audit,empty,askAt,costs,Bool.and_eq_true]
    exact ⟨⟨Bool.and_eq_true_iff.mp data,prefixOK⟩,rfl⟩
  refine ⟨cert.capture,?_,nil,jobs⟩
  change registered log qs b m ev.journal o = true
  simp only [registered,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨cert.source.link,replay⟩,by rw [nil,List.append_nil,same]⟩,precheck⟩

/-- A source ticket can coexist with failure on the independent sender
side. Recover the invoice and original slot through the actual raw check.
The report supplies an exact complement for *any* selected worker cut. -/
theorem failed_sender {r : ReleaseIndependent.Readback}
    (width : 32 ≤ bits) (bad : r.returned = false ∨ SubmissionBinding.resolve r = none)
    (ok : SourceReads.check bits env book rec0 obs calls log qs b m ev = some (c,db,row))
    (hit : active b m ev.journal endAt events = some x) :
    let a := row.observed
    let rest := (x.window endAt).rest ev.journal
    (∃ i, SubmissionBinding.index qs b.app.scope = some i ∧ qs[i]? = some row.command.cmd ∧
      ∀ j q, qs[j]? = some q → q.scope = b.app.scope → j = i) ∧
    ReleaseIndependent.owner b (ReleaseIndependent.prepare qs)
      (SubmissionBinding.index qs b.app.scope) = true ∧
    (∀ z, (SubmissionBinding.verdict bits env.bad qs b m ev r z).covered ≠ true) ∧
    Chronology.events ev.journal = Reservation.observed a.attempts ∧
    CPU.check Integrated.quota (Reservation.launches a.attempts) = true ∧
    ReleaseDebits.supplement ev.journal ev.capture = 0 ∧
    x.places m + rest = (a.attempts.map ReleaseDebits.attemptCost).sum ∧
    x.places m + rest = CPU.allowance CPU.workers row.report.components
      row.report.components (row.report.rounds + 3) ∧
    rest ≤ 555431909403850702848 - x.places m := by
  intro a rest
  have hist := (SourceLiveIndex.check_iff.mp (SourceReads.check_iff.mp ok).2.1).2.2
  have src := (SourceHistory.check_iff.mp hist).2
  have cert := SourceReadback.certify_iff.mp src
  obtain ⟨pos,owner,_⟩ := SourceReadback.original src
  obtain ⟨paid,ticket,_⟩ := SourceReadback.recorded_cpu cert.source
  have quota := (Reservation.sole_output paid ticket).2.2.2.2.2.2
  have valid := (SourceHistory.stopped width hist).1
  have same := (HistoryRead.checks (BudgetProjection.checked valid).1).2.1
  obtain ⟨_,_,_,no,price,limit⟩ := SourceReads.failed width bad ok
  have amount : x.places m + rest = journalCost ev.journal := by
    have cost := MemoryStops.window_split (x.window endAt) ev.journal
    rw [(window_at hit).1,(one_start hit).2.2.2.2.2.2] at cost
    exact cost
  refine ⟨pos,owner,no,same,quota,?_,amount.trans price,
    amount.trans (ReleaseDebits.verified_cost valid).2.1,?_⟩
  · rw [cert.capture,ReleaseDebits.supplement,ite_eq_left same]
  · unfold cpuLimit at limit
    omega

end Scope

/-! ## Total accounting, including incomplete and inconsistent captures

A successful synchronization prices starts once and records the exact
common term in the original supplement. No synchronization leaves the
whole original invoice in the residual column. A failed stage locator
only prevents subdivision. It cannot erase an independently checked bill.
-/

structure CutInput (D : Type) where
  endAt : Nat
  events : List Event
  /-- Optional surviving reservation log only when the history is absent. -/
  withoutHistory : Option (ScopeLog D) := none

def scopeAt (ev : Evidence D) (input : CutInput D) : Option (ScopeLog D) :=
  match ev.capture with
  | some saved => some (extract saved)
  | none => input.withoutHistory

def extra (ev : Evidence D) (input : CutInput D) :=
  match ev.capture with
  | some _ => 0
  | none => (input.withoutHistory.map (scopeSupplement ev.journal)).getD 0

def gross (ev : Evidence D) (input : CutInput D) :=
  journalCost ev.journal + ((scopeAt ev input).map (scopeSupplement ev.journal)).getD 0

structure Invoice where
  linked : Bool
  beforeCut : Nat
  atCut : Nat
  afterCut : Nat
  awaiting : Nat
  common : Nat

def Invoice.amount (v : Invoice) := v.beforeCut + v.atCut + v.afterCut + v.awaiting

def detail (b : FixedExecution.Bound U) (m : Engine B Z A) (rs : Journal)
    (input : CutInput D) (o : ScopeLog D) : Invoice :=
  let waitingCost := cpu (waiting rs o)
  match active b m rs input.endAt input.events with
  | none => ⟨true,journalCost rs,0,0,waitingCost,overlap rs o⟩
  | some x =>
    ⟨true,journalCost (earlier x rs input.endAt),x.places m,
      journalCost (rs.drop input.endAt),waitingCost,overlap rs o⟩

theorem detail_total (b : FixedExecution.Bound U) (m : Engine B Z A) (rs : Journal)
    (input : CutInput D) (o : ScopeLog D) :
    let v := detail b m rs input o
    v.linked = true ∧ v.common = overlap rs o ∧
    v.amount = journalCost rs + cpu (waiting rs o) := by
  intro v
  dsimp only [v,detail]
  cases h : active b m rs input.endAt input.events with
  | none => exact ⟨rfl,rfl,rfl⟩
  | some x =>
    refine ⟨rfl,rfl,?_⟩
    have splitAt : rs = (earlier x rs input.endAt ++ x.part.rows) ++ rs.drop input.endAt :=
      (window_at h).2.1
    have eq := congrArg journalCost splitAt
    rw [MemoryStops.charged_append,MemoryStops.charged_append,
      (one_start h).2.2.2.2.2.2] at eq
    exact congrArg (fun n => n + cpu (waiting rs o)) eq.symm

def original (ev : Evidence D) :=
  journalCost ev.journal + ReleaseDebits.supplement ev.journal ev.capture

theorem gross_eq (ev : Evidence D) (input : CutInput D) :
    gross ev input = original ev + extra ev input := by
  unfold gross original scopeAt extra
  cases ev.capture <;> rfl

theorem no_extra (ev : Evidence D) (input : CutInput D)
    (usual : ev.capture.isSome = true ∨ input.withoutHistory = none) :
    extra ev input = 0 := by
  unfold extra
  cases h : ev.capture with
  | some => rfl
  | none =>
    rcases usual with supplied | no
    · rw [h] at supplied; contradiction
    · rw [no]; rfl

def fallback (ev : Evidence D) (input : CutInput D) : Invoice := ⟨false,gross ev input,0,0,0,0⟩

def invoice (log : SourceReadback.Log) (qs : List (Command U)) (b : FixedExecution.Bound U)
    (m : Engine B Z A) (ev : Evidence D) (input : CutInput D) : Invoice :=
  match scopeAt ev input with
  | none => fallback ev input
  | some o =>
    if registered log qs b m ev.journal o then detail b m ev.journal input o
    else fallback ev input

theorem invoice_spec (log : SourceReadback.Log) (qs : List (Command U))
    (b : FixedExecution.Bound U) (m : Engine B Z A) (ev : Evidence D) (input : CutInput D) :
    let v := invoice log qs b m ev input
    v.amount + v.common = gross ev input ∧
    (v.linked = true → v.amount ≤ cpuLimit ∧
      ∃ o, scopeAt ev input = some o ∧ registered log qs b m ev.journal o = true ∧
        v.amount = (o.attempts.map ReleaseDebits.attemptCost).sum) ∧
    (v.linked = false → v.amount = gross ev input ∧ v.common = 0) := by
  intro v
  have miss (no : v = fallback ev input) :
      v.amount + v.common = gross ev input ∧
      (v.linked = true → v.amount ≤ cpuLimit ∧
        ∃ o, scopeAt ev input = some o ∧ registered log qs b m ev.journal o = true ∧
          v.amount = (o.attempts.map ReleaseDebits.attemptCost).sum) ∧
      (v.linked = false → v.amount = gross ev input ∧ v.common = 0) := by
    rw [no]
    exact ⟨rfl,by intro bad; contradiction,fun _ => ⟨rfl,rfl⟩⟩
  obtain ⟨value,cap⟩ : ∃ value, scopeAt ev input = value := ⟨_,rfl⟩
  cases value with
  | none =>
    apply miss
    change invoice log qs b m ev input = _
    rw [invoice,cap]
  | some o =>
    by_cases reg : registered log qs b m ev.journal o = true
    · have same : v = detail b m ev.journal input o := by
        change invoice log qs b m ev input = _
        rw [invoice,cap]; exact ite_eq_left reg
      obtain ⟨seen,common,total⟩ := detail_total b m ev.journal input o
      obtain ⟨_,_,_,_,_,_,cost,le⟩ := registration reg
      rw [same,common,total,seen]
      refine ⟨?_,fun _ => ⟨le,o,cap,reg,cost.symm⟩,by intro no; contradiction⟩
      rw [gross,cap,Option.map_some,Option.getD_some,supplement_split reg,Nat.add_assoc]
    · apply miss
      change invoice log qs b m ev input = _
      rw [invoice,cap]; exact ite_eq_right reg

theorem old_invoice (b : FixedExecution.Bound U) (m : Engine B Z A) (ev : Evidence D) :
    original ev = ReleaseDebits.completeCost (OuterSource.program b m) ev.journal +
      ReleaseDebits.supplement ev.journal ev.capture := by
  rw [ReleaseDebits.completeCost,MemoryStops.no_tail]
  rfl

section Population
open LocalPrices (Assignment)
open scoped Classical

variable (labels : C → T) (jobs : T → FixedExecution.Bound U)
  (build : C → App U → Engine B Z A) (obs : C → Evidence D)
  (commands : List (Command U)) (logs : C → SourceReadback.Log)
  (cuts : C → CutInput D) (cs : Finset C)

local notation "fam" => FixedExecution.family labels jobs build

def line (i : C) :=
  let b := jobs (labels i)
  invoice (logs i) commands b (build i b.app) (obs i) (cuts i)

local notation "rowAt" => line labels jobs build obs commands logs cuts

theorem line_spec (i : C) :
    (rowAt i).amount + (rowAt i).common = ReleaseDebits.work fam i (obs i) + extra (obs i) (cuts i) ∧
    ((rowAt i).linked = true → (rowAt i).amount ≤ cpuLimit) ∧
    ((rowAt i).linked = false → (rowAt i).amount = ReleaseDebits.work fam i (obs i) + extra (obs i) (cuts i)) := by
  let b := jobs (labels i)
  have eq : gross (obs i) (cuts i) = ReleaseDebits.work fam i (obs i) + extra (obs i) (cuts i) :=
    (gross_eq (obs i) (cuts i)).trans
      (congrArg (fun n => n + extra (obs i) (cuts i)) (old_invoice b (build i b.app) (obs i)))
  have ok := invoice_spec (logs i) commands b (build i b.app) (obs i) (cuts i)
  exact ⟨ok.1.trans eq,fun yes => (ok.2.1 yes).1,fun no => (ok.2.2 no).1.trans eq⟩

/-- Exact reconciliation with the unchanged independent work function.
The common column is an audit difference. It is never available to spend. -/
theorem reconcile :
    (∑ i ∈ cs, (rowAt i).amount) + (∑ i ∈ cs, (rowAt i).common) =
      ReleaseDebits.total cs obs (ReleaseDebits.work fam) +
        (∑ i ∈ cs, extra (obs i) (cuts i)) := by
  rw [ReleaseDebits.total,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (line_spec labels jobs build obs commands logs cuts i).1

def outstanding (rows : C → Invoice) (cs : Finset C) := cs.filter fun i => (rows i).linked = false

def excess :=
  ∑ i ∈ outstanding rowAt cs,
    (ReleaseDebits.work fam i (obs i) + extra (obs i) (cuts i) - cpuLimit)

local notation "excessAt" => excess labels jobs build obs commands logs cuts cs

/-- Only unlinked invoices need an explicit overrun term. The full
original CPU allowance is kept on every coin, including the unlinked ones. -/
theorem balance :
    (∑ i ∈ cs, (rowAt i).amount) + (∑ i ∈ cs, (cpuLimit - (rowAt i).amount)) +
      cs.card * (54 * localPrice + cpuOverlap workers 54 5 + MeasuredBudget.publicRoom) =
    cs.card * 2^69 +
      excessAt := by
  have keep : cpuLimit + (54 * localPrice + cpuOverlap workers 54 5 +
      MeasuredBudget.publicRoom) = 2^69 := by
    rw [cpuLimit,← MeasuredBudget.full_ledger.1,← Nat.add_assoc,← Nat.add_assoc]
    exact MeasuredBudget.full_ledger.2.2.2
  have each : (∑ i ∈ cs, (rowAt i).amount) + (∑ i ∈ cs, (cpuLimit - (rowAt i).amount)) =
      cs.card * cpuLimit +
        excessAt := by
    rw [← Finset.sum_add_distrib,← smul_eq_mul,← Finset.sum_const,excess,
      outstanding,Finset.sum_filter,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨_,yes,no⟩ := line_spec labels jobs build obs commands logs cuts i
    by_cases miss : (rowAt i).linked = false
    · rw [ite_eq_left miss,no miss]
      omega
    · have flag : (rowAt i).linked = true := by
        cases h : (rowAt i).linked with
        | true => rfl
        | false => exact False.elim (miss h)
      rw [ite_eq_right miss,Nat.add_zero,Nat.add_sub_of_le (yes flag)]
  rw [each,add_right_comm,← Nat.mul_add,keep]

variable [DecidableEq U] (bits : Nat) (env : V33.NativeRoute.History.Policy)
  (books : C → SourceHistory.Book) (inputs : C → Option SourceReads.InputReads)
  (raw : C → ReleaseIndependent.Readback) (result : C → Result)
  (valid : Digest → Prop) (a : C → Assignment)

def reviews :=
  cs.filter fun i => SourceLiveIndex.review bits env (books i)
    (SourceReads.eligible (inputs i) (jobs (labels i)) (build i (jobs (labels i)).app) (obs i))
    (logs i) commands (jobs (labels i)) (build i (jobs (labels i)).app)
    (obs i) (raw i) (result i) = true

local notation "faults" => reviews labels jobs build obs commands logs cs bits env books inputs raw result
local notation "charge" => ReceiptCoverage.actualDebit fam valid cs a bits env.bad

/-- The three outside images are still the original ones. Stopped,
rejected, missing and duplicate entries have the same denominator and
the same release review as before. -/
theorem whole :
    ReleaseIndependent.fits cs.card (faults).card charge = true ↔
    (∑ i ∈ cs, (rowAt i).amount) + (∑ i ∈ cs, (cpuLimit - (rowAt i).amount)) +
      cs.card * (54 * localPrice + cpuOverlap workers 54 5) +
      charge * cs.card + (faults).card * 2^209 ≤
    cs.card * 2^69 + excessAt := by
  rw [ReleaseIndependent.fits,decide_eq_true_eq,
    ← balance labels jobs build obs commands logs cuts cs,
    Nat.mul_add cs.card (54 * localPrice + cpuOverlap workers 54 5),
    Nat.mul_comm MeasuredBudget.publicRoom cs.card]
  omega

theorem receipt (width : 32 ≤ bits) (live : cs.Nonempty)
    (ledger : (∑ i ∈ cs, (rowAt i).amount) + (∑ i ∈ cs, (cpuLimit - (rowAt i).amount)) +
      cs.card * (54 * localPrice + cpuOverlap workers 54 5) +
      charge * cs.card + (faults).card * 2^209 ≤
    cs.card * 2^69 + excessAt) :
    0 < cs.card ∧
      (cs.filter fun i => Ledger.NativeReceiptBudget.wrong (ReleaseReadback.model valid)
        (ReleaseCertificate.observation (jobs (labels i)).guest (result i))).card * 2^140 ≤
        cs.card := by
  have fits := (whole labels jobs build obs commands logs cuts cs bits env books inputs raw
    result valid a).mpr ledger
  rw [reviews,SourceReads.audit_eq (env := env) labels jobs build obs commands logs books inputs
    raw result cs width,ReleaseIndependent.fits,decide_eq_true_eq] at fits
  exact AcceptedClasses.production obs cs result labels jobs build commands valid a bits env.bad
    live fits

end Population

#print axioms route
#print axioms route_step
#print axioms seen_cons
#print axioms seen_append
#print axioms seen_length
#print axioms starts_append
#print axioms cpu_append
#print axioms route_order
#print axioms route_starts
#print axioms route_native
#print axioms leading
#print axioms audit
#print axioms audit_sound
#print axioms play_starts
#print axioms extension
#print axioms check_left
#print axioms ScopeLog
#print axioms extract
#print axioms launched
#print axioms paid_prefix
#print axioms pendingEvents
#print axioms waiting
#print axioms registered
#print axioms registration
#print axioms synchronized
#print axioms overlap
#print axioms scopeSupplement
#print axioms supplement_split
#print axioms cut_parts
#print axioms cut_journal
#print axioms Slice
#print axioms locate
#print axioms located
#print axioms Active
#print axioms Active.cfg
#print axioms Active.n
#print axioms Active.done
#print axioms Active.pending
#print axioms Active.cores
#print axioms Active.window
#print axioms Active.places
#print axioms workerAt
#print axioms active
#print axioms workerAt_spec
#print axioms selected
#print axioms window_at
#print axioms one_start
#print axioms earlier
#print axioms later
#print axioms residual_quota
#print axioms actual_order
#print axioms observed_order
#print axioms charged
#print axioms continuation
#print axioms skipWhir
#print axioms memory_event
#print axioms jobIndex
#print axioms at_event
#print axioms event_index
#print axioms reserved_event
#print axioms ticketRows
#print axioms unowned
#print axioms issueRange
#print axioms unowned_count
#print axioms appSlots
#print axioms appBook
#print axioms app_components
#print axioms witness
#print axioms witness_seed
#print axioms eleven_price
#print axioms eleven
#print axioms initial_bill
#print axioms minimum
#print axioms first_charge
#print axioms noninitial
#print axioms interrupted
#print axioms insufficient
#print axioms no_ticket
#print axioms gated_route
#print axioms source_registered
#print axioms failed_sender
#print axioms CutInput
#print axioms scopeAt
#print axioms extra
#print axioms gross
#print axioms Invoice
#print axioms Invoice.amount
#print axioms detail
#print axioms detail_total
#print axioms original
#print axioms gross_eq
#print axioms no_extra
#print axioms fallback
#print axioms invoice
#print axioms invoice_spec
#print axioms old_invoice
#print axioms line
#print axioms line_spec
#print axioms reconcile
#print axioms outstanding
#print axioms excess
#print axioms balance
#print axioms reviews
#print axioms whole
#print axioms receipt

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryReservation
