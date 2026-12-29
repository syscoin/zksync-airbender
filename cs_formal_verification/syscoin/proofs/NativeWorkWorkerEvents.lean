import NativeWorkWorkerProgress
import NativeWorkReadCheck

/-!
FF09. One started CPU search, including cuts inside the worker scope.
See transcript/src/pow.rs:989–1160 and pow/audit/packets.rs:1–100 at
e2e0a473bacb9a90ab81b688eefdbd52fd274bf2. Poll and update events use the
proposed mutex order on those atomics. There is no lock across a hash.

The oracle is charged at issue. Its work word stays in a private pending
slot until completion. A scheduler sees only the normalized event prefix.
Normalize a single start occurrence, rebasing Complete's ticket to its
issue position in that projection and moving the backfilled word and flag
to Complete. Positions include Start at zero. Verification is a probe-depth
read, including on rejection. A later challenge read is separately billed
at full depth (NativeWorkHashRead). A join turn authorizes the next
finalizer operation, one at a time.

Fix the schedule before the table. Config.prefer is unused here. A run
turn advances the selected lane by one event. The end of a normalized
record can be an explicit abort, including before the first issue.
Use the general invariant for such cuts, or checkedInvariant for a
nonempty stream and the empty-tail input to JointBound.prepare. These
checks do not establish Rust provenance, completeness or return eligibility.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Worker.Events
open QueryOracle NativeAttempts FreshTrials NativeWorkSchedule
open NativeMemoryTrials (Draw space)
open Blocks (Log)
open Blocks.Concrete (Scenario Plan visible ask gated)
open Blocks.WorkView (Read Seen Visible Caller reveal)
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J K : Type}

/-- Chronological positions are zero based. Internally history is newest first. -/
inductive Event where
  | start
  | poll (worker base observed : Nat)
  | issue (worker nonce : Nat)
  | complete (ticket word : Nat) (passed : Bool)
  | update (worker nonce previous : Nat)
  | verify (nonce : Nat)
  | digest (word : Nat)
  | full (nonce : Nat)
  deriving Repr, DecidableEq

inductive Turn where
  | run (worker : Nat)
  | join
  | abort
  deriving Repr, DecidableEq

abbrev Schedule := List Event → Turn

inductive Phase where
  | poll
  | ready
  | busy (ticket hidden : Nat)
  | offer
  | done
  deriving Repr, DecidableEq

structure Row where
  count : Nat
  phase : Phase
  deriving Repr, DecidableEq

structure Machine where
  rows : List Row
  winner : Option Nat
  history : List Event
  deriving Repr, DecidableEq

def Machine.counts (q : Machine) := q.rows.map Row.count

def Machine.put (q : Machine) (w n : Nat) (p : Phase) (win : Option Nat)
    (e : Event) : Machine := ⟨q.rows.set w ⟨n,p⟩,win,e :: q.history⟩

variable (c : Config J) (sched : Schedule)

/-- The only way back to poll is a failed completion at the end of a
whole block. A successful poll grants the block even if publication
occurs before the worker is next scheduled. Serial search never polls. -/
def resume (n : Nat) : Phase :=
  if n < c.cap then
    if serial c.header.slot || n % 65536 != 0 then .ready else .poll
  else .done

def initial : Machine :=
  ⟨List.replicate c.size ⟨0,resume c 0⟩,none,[.start]⟩

def grant (base : Nat) (old : Option Nat) : Bool :=
  match old with
  | none => true
  | some i => c.deterministic && decide (base < i)

/-- Both successful and losing atomics record the previous value. -/
theorem atomic (old : Option Nat) (i : Nat) (lt : i < sentinel)
    (valid : ∀ j, old = some j → j < sentinel) :
    (c.publish old i true).getD sentinel =
      if c.deterministic then min (old.getD sentinel) i
      else if old.getD sentinel = sentinel then i else old.getD sentinel := by
  cases old with
  | none => cases c.deterministic <;> simp [Config.publish,lt.le]
  | some j =>
    cases d : c.deterministic with
    | false =>
      simp only [Config.publish,d,ite_true,Bool.false_and,Bool.false_eq_true,ite_false,
        Option.getD_some]
      split
      · next eq => exact ((valid j rfl).ne eq).elim
      · rfl
    | true =>
      simp only [Config.publish,d,ite_true,Bool.true_and,decide_eq_true_eq,Option.getD_some]
      split <;> simp only [Option.getD_some] <;> omega

structure Change where
  phase : Phase
  winner : Option Nat
  event : Event

/-- One non-query transition. A parallel hit waits for its own atomic
turn. A serial hit needs no atomic and can be finalized immediately. -/
def localStep (old : Option Nat) (w n : Nat) : Phase → Option Change
  | .poll =>
    let base := nonce c.size w n
    some ⟨if grant c base old then .ready else .done,old,.poll w base (old.getD sentinel)⟩
  | .busy id v =>
    let e := Event.complete id v (c.pass v)
    if c.pass v then
      if serial c.header.slot then some ⟨.done,some (nonce c.size w (n-1)),e⟩
      else some ⟨.offer,old,e⟩
    else some ⟨resume c n,old,e⟩
  | .offer =>
    let i := nonce c.size w (n-1)
    some ⟨.done,c.publish old i true,.update w i (old.getD sentinel)⟩
  | _ => none

def quiet (q : Machine) : Option Machine :=
  match sched q.history with
  | .run w => do
    let x ← q.rows[w]?
    let change ← localStep c q.winner w x.count x.phase
    return q.put w x.count change.phase change.winner change.event
  | _ => none

def Phase.rank : Phase → Nat
  | .busy .. => 2
  | .poll | .offer => 1
  | _ => 0

def Machine.rank (q : Machine) := (q.rows.map (fun x => x.phase.rank)).sum

private theorem lower {old : Option Nat} {w n : Nat} {p : Phase} {r : Change}
    (eq : localStep c old w n p = some r) : r.phase.rank < p.rank := by
  cases p with
  | poll =>
    simp only [localStep,Option.some.injEq] at eq
    subst r
    dsimp only
    split <;> decide
  | busy id v =>
    simp only [localStep] at eq
    split at eq
    · split at eq <;> cases Option.some.inj eq <;> simp [Phase.rank]
    · cases Option.some.inj eq
      dsimp only
      unfold resume
      split
      · split <;> simp [Phase.rank]
      · simp [Phase.rank]
  | offer => cases Option.some.inj eq; simp [Phase.rank]
  | done | ready => contradiction

variable {q q' : Machine} {w n : Nat} {x : Row}

private theorem decompose {α : Type} {xs : List α} {a : α} (h : xs[w]? = some a) :
    (xs.take w).length = w ∧ xs = xs.take w ++ a :: xs.drop (w+1) ∧
      ∀ y, xs.set w y = xs.take w ++ y :: xs.drop (w+1) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨by rw [List.length_take,Nat.min_eq_left lt.le],
    by rw [← List.drop_eq_getElem_cons lt,List.take_append_drop],
    fun _ => by rw [List.set_eq_take_append_cons_drop,ite_eq_left lt]⟩

private theorem quiet_step (eq : quiet c sched q = some q') :
    ∃ w x r, q.rows[w]? = some x ∧ localStep c q.winner w x.count x.phase = some r ∧
      q' = q.put w x.count r.phase r.winner r.event := by
  unfold quiet at eq
  cases turn : sched q.history <;> rw [turn] at eq
  · rename_i i
    dsimp only at eq
    cases row : q.rows[i]? with
    | none => rw [row] at eq; contradiction
    | some a =>
      simp only [row,Option.bind_eq_bind,Option.bind] at eq
      cases act : localStep c q.winner i a.count a.phase with
      | none => rw [act] at eq; contradiction
      | some r =>
        rw [act] at eq
        exact ⟨i,a,r,row,act,(Option.some.inj eq).symm⟩
  · contradiction
  · contradiction

theorem rank_decreases (eq : quiet c sched q = some q') : q'.rank < q.rank := by
  obtain ⟨i,a,r,row,step,rfl⟩ := quiet_step c sched eq
  have lt := lower c step
  obtain ⟨_,parts,change⟩ := decompose row
  unfold Machine.rank Machine.put
  dsimp only
  rw [change]
  conv => rhs; rw [parts]
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

/-- Normalize precisely to the next issue, finalization, rejection or
abort. The rank proves termination even for an arbitrary scheduler. -/
def settle (q : Machine) : Machine :=
  match _eq : quiet c sched q with
  | none => q
  | some r => settle r
termination_by q.rank
decreasing_by exact rank_decreases c sched _eq

theorem settled (q : Machine) : quiet c sched (settle c sched q) = none := by
  induction q using settle.induct c sched with
  | case1 q eq => rw [settle,eq]; exact eq
  | case2 q r eq ih => rw [settle,eq]; exact ih

/-- A join is different from an abort or an invalid scheduler turn.
Only a join permits a full request. -/
inductive Demand where
  | issue (worker offset : Nat)
  | check (winner : Nat)
  | unmatched
  | exhausted
  | abort
  | invalid
  deriving Repr, DecidableEq

def demand (q : Machine) : Demand :=
  match sched q.history with
  | .abort => .abort
  | .join =>
    if q.rows.all (fun r => decide (r.phase = .done)) then
      match q.winner with
      | some i => .check i
      | none => if serial c.header.slot then .exhausted else .unmatched
    else .invalid
  | .run i =>
    match q.rows[i]? with
    | some ⟨n,.ready⟩ => .issue i n
    | _ => .invalid

def request : Demand → Option (J × Read)
  | .issue i n => some (c.header.key (nonce c.size i n),.probe)
  | .check i => some (c.header.key i,.probe)
  | .unmatched => some (c.header.key sentinel,.probe)
  | _ => none

def bill : Demand → List Start
  | .unmatched => [c.unmatched.charge]
  | _ => []

def issue (q : Machine) (w n v : Nat) : Machine :=
  q.put w (n+1) (.busy q.history.length v) q.winner (.issue w (nonce c.size w n))

/-- Each replay boundary includes the silent actions after the preceding
issue. Neither the work word nor pass flag is in the issue event. -/
def boundary : Seen J → Option Machine
  | [] => some (settle c sched (initial c))
  | (_, .word v) :: h => do
    let q ← boundary h
    match demand c sched q with
    | .issue w n => some (settle c sched (issue c q w n v))
    | _ => none
  | _ :: _ => none

def Demand.finalNonce : Demand → Option Nat
  | .check i => some i
  | .unmatched => some sentinel
  | _ => none

structure Final where
  nonce : Nat
  word : Nat
  prior : List Event
  deriving Repr, DecidableEq

def verified : Seen J → Option Final
  | (_, .word v) :: h => do
    let q ← boundary c sched h
    let i ← (demand c sched q).finalNonce
    return ⟨i,v,q.history⟩
  | _ => none

def Final.requested (u : Final) := Event.verify u.nonce :: u.prior
def Final.recorded (u : Final) :=
  if sched u.requested = .join then Event.digest u.word :: u.requested else u.requested

/-- An abort before the digest reveals no word to the scheduler. Only
a recorded passing verification can be followed by the full read. -/
def unlock (u : Final) :=
  decide (sched u.requested = .join) && c.pass u.word &&
    decide (sched (Event.digest u.word :: u.requested) = .join)

def next : Caller J := fun h =>
  match boundary c sched h with
  | some q => request c (demand c sched q)
  | none => do
    let u ← verified c sched h
    if unlock c sched u then some (c.header.key u.nonce,.full) else none

def plan : Plan J := fun h =>
  (if h.isEmpty then [c.header.charge] else []) ++
    match boundary c sched h with
    | some q => bill c (demand c sched q)
    | none => []

def job (s : Scenario J K) : Scenario J K :=
  {s with next := next c sched, fuel := c.fuel + 1}

/-- One extra unit beyond the R4 search-plus-finalizer budget permits
the optional separate full-depth request. -/
theorem fuel_bound (s : Scenario J K) : (job c sched s).fuel ≤ 2^64 := by
  have h := Worker.fuel_bound c
  change c.fuel + 1 ≤ 2^64
  omega

/-- A started search cut before its first read still owes the start. -/
def tail (h : Log J) := if h.isEmpty then [c.header.charge] else []

theorem private_word (q : Machine) (w n u v : Nat) :
    (issue c q w n u).history = (issue c q w n v).history ∧
    sched (issue c q w n u).history = sched (issue c q w n v).history ∧
    (issue c q w n u).counts = (issue c q w n v).counts := by
  simp only [issue,Machine.put,Machine.counts,List.map_set,and_self]

theorem join_only (q : Machine) (i : Nat) (full : demand c sched q = .check i) :
    sched q.history = .join ∧ q.winner = some i ∧ ∀ x ∈ q.rows, x.phase = .done := by
  unfold demand at full
  split at full
  · contradiction
  · rename_i turn
    split at full
    · rename_i live
      split at full
      · next j eq =>
        cases Demand.check.inj full
        exact ⟨turn,eq,fun x hx => of_decide_eq_true (List.all_eq_true.mp live x hx)⟩
      · split at full <;> contradiction
    · contradiction
  · split at full <;> contradiction

private theorem ready (req : demand c sched q = .issue w n) :
    q.rows[w]? = some ⟨n,.ready⟩ := by
  unfold demand at req
  split at req
  · contradiction
  · split at req
    · split at req
      · contradiction
      · split at req <;> contradiction
    · contradiction
  · split at req
    · next i m eq =>
      obtain ⟨rfl,rfl⟩ := Demand.issue.inj req
      exact eq
    · contradiction

private theorem parallel (req : demand c sched q = .unmatched) :
    serial c.header.slot = false ∧ q.winner = none ∧ ∀ x ∈ q.rows, x.phase = .done := by
  unfold demand at req
  split at req
  · contradiction
  · split at req
    · rename_i live
      split at req
      · contradiction
      · next eq =>
        split at req
        · contradiction
        · next par =>
          exact ⟨Bool.eq_false_iff.mpr par,eq,
            fun x hx => of_decide_eq_true (List.all_eq_true.mp live x hx)⟩
    · contradiction
  · split at req <;> contradiction

private theorem put_counts (row : q.rows[w]? = some x) (p : Phase) (win : Option Nat)
    (e : Event) : (q.put w x.count p win e).counts = q.counts := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp row
  simp only [Machine.counts,Machine.put,List.map_set]
  have h : w < (q.rows.map Row.count).length := by simpa
  rw [← List.getElem_map (f := Row.count) (h := h),List.set_getElem_self]

theorem settle_counts (q : Machine) : (settle c sched q).counts = q.counts := by
  induction q using settle.induct c sched with
  | case1 q eq => rw [settle,eq]
  | case2 q r eq ih =>
    rw [settle,eq]
    apply ih.trans
    obtain ⟨w,x,z,row,_,rfl⟩ := quiet_step c sched eq
    exact put_counts row _ _ _

/-! The local state needed for accounting. A pending work word refers to
the last issued nonce of its own worker. An offer has passed but has not
yet participated in the publication order. -/

private def Local (wins : Nat → Bool) (w n : Nat) : Phase → Prop
  | .poll | .ready =>
    n < c.cap ∧ lastPass wins (lane c.size w n) = none
  | .busy _ v =>
    0 < n ∧ wins (nonce c.size w (n-1)) = c.pass v
  | .offer =>
    0 < n ∧ wins (nonce c.size w (n-1)) = true
  | .done => True

private def Won (wins : Nat → Bool) (ns : List Nat) (winner : Option Nat) : Prop :=
  ∀ i, winner = some i → i ∈ candidates ns ∧ wins i = true ∧ i < sentinel

/-- Independently replay the hardware value, newest event first in the
input list. A mismatched observed or previous value rejects the log.
The state before the first operation is the u64 sentinel. -/
def atomicStep (old : Nat) : Event → Option Nat
  | .poll _ _ seen => if seen = old then some old else none
  | .update _ i prev =>
    if prev = old then
      some (if c.deterministic then min old i else if old = sentinel then i else old)
    else none
  | _ => some old

def register : List Event → Option Nat
  | [] => some sentinel
  | e :: es => (register es).bind fun old => atomicStep c old e

private structure Good (wins : Nat → Bool) (q : Machine) (t : Nat) : Prop where
  size : q.rows.length = c.size
  total : q.counts.sum = t
  atRow : ∀ w x, q.rows[w]? = some x → x.count ≤ c.cap ∧ Local c wins w x.count x.phase
  won : Won wins q.counts q.winner
  atomicLog : serial c.header.slot = false → register c q.history = some (q.winner.getD sentinel)

variable {wins : Nat → Bool} {t : Nat}

private theorem resume_ok (miss : lastPass wins (lane c.size w n) = none) :
    Local c wins w n (resume c n) := by
  unfold resume
  split
  · next lt => split <;> exact ⟨lt,miss⟩
  · trivial

private theorem init (wins : Nat → Bool) : Good c wins (initial c) 0 := by
  constructor
  · simp [initial]
  · simp [initial,Machine.counts]
  · intro i a ha
    have same := List.eq_of_mem_replicate (List.mem_iff_getElem?.mpr ⟨i,ha⟩ :
      a ∈ List.replicate c.size (Row.mk 0 (resume c 0)))
    subst a
    exact ⟨Nat.zero_le _,resume_ok c rfl⟩
  · intro i eq
    contradiction
  · exact fun _ => rfl

private theorem below (lt : w < c.size) (cap : n < c.cap) : nonce c.size w n < limit := by
  unfold Config.cap at cap
  split at cap
  · rename_i h
    have one : c.size = 1 := by simp [Config.size,h]
    rw [one,show w = 0 by omega,serial_index]
    exact cap
  · exact nonce_bound lt cap

private theorem Good.fuel (good : Good c wins q t) : t < c.fuel := by
  have all : ∀ n ∈ q.counts, n ≤ c.cap := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
    exact (good.atRow _ _ hi).1
  have le := List.sum_le_length_nsmul q.counts c.cap all
  rw [good.total,smul_eq_mul,Machine.counts,List.length_map,good.size] at le
  exact Nat.lt_succ_of_le le

private theorem Good.replace (good : Good c wins q t) (row : q.rows[w]? = some x)
    (p : Phase) (win : Option Nat) (e : Event) (cap : n ≤ c.cap) (ok : Local c wins w n p)
    {m : Nat} (len : (q.put w n p win e).counts.sum = m)
    (won : Won wins (q.put w n p win e).counts win)
    (log : serial c.header.slot = false →
      atomicStep c (q.winner.getD sentinel) e = some (win.getD sentinel)) :
    Good c wins (q.put w n p win e) m := by
  refine ⟨by rw [Machine.put,List.length_set,good.size],len,?_,won,?_⟩
  case refine_2 =>
    intro par
    change register c (e :: q.history) = _
    rw [register,good.atomicLog par]
    exact log par
  intro i y hy
  change (q.rows.set w ⟨n,p⟩)[i]? = some y at hy
  by_cases eq : w = i
  · subst i
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp row).choose] at hy
    cases Option.some.inj hy
    exact ⟨cap,ok⟩
  · rw [List.getElem?_set_ne eq] at hy
    exact good.atRow _ _ hy

private theorem Good.last (good : Good c wins q t) (row : q.rows[w]? = some x)
    (pos : 0 < x.count) :
    nonce c.size w (x.count-1) ∈ candidates q.counts ∧
    nonce c.size w (x.count-1) < sentinel := by
  obtain ⟨lt,val⟩ := List.getElem?_eq_some_iff.mp row
  have cap := (good.atRow _ _ row).1
  have hi := below c (w := w) (n := x.count-1) (by rw [← good.size]; exact lt) (by omega)
  constructor
  · have len : q.counts.length = c.size := by rw [Machine.counts,List.length_map,good.size]
    refine mem_candidates.mpr ⟨w,by rw [Machine.counts,List.length_map]; exact lt,
      x.count-1,?_,by rw [len]⟩
    simp only [Machine.counts,List.getElem_map,val]
    omega
  · unfold limit at hi
    unfold sentinel
    omega

private theorem failed (pos : 0 < n) (miss : wins (nonce c.size w (n-1)) = false) :
    lastPass wins (lane c.size w n) = none := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [lastPass,lane,List.range_succ,List.map_append,List.map_singleton,List.getLast?_concat]
    simp only [Nat.succ_sub_one] at miss
    simp [Option.filter,miss]

private theorem keep_win {ns : List Nat} {old : Option Nat} {i : Nat}
    (ok : Won wins ns old) (hit : i ∈ candidates ns ∧ wins i = true ∧ i < sentinel) :
    Won wins ns (c.publish old i true) := by
  unfold Config.publish
  simp only [ite_true]
  cases old with
  | none =>
    intro j eq
    cases Option.some.inj eq
    exact hit
  | some k =>
    dsimp only
    split
    · intro j eq
      cases Option.some.inj eq
      exact hit
    · exact ok

private theorem Good.silent (good : Good c wins q t) (step : quiet c sched q = some q') :
    Good c wins q' t := by
  obtain ⟨i,⟨n,p⟩,r,row,act,rfl⟩ := quiet_step c sched step
  obtain ⟨cap,localOk⟩ := good.atRow _ _ row
  have same := put_counts row r.phase r.winner r.event
  apply Good.replace c good row _ _ _ cap _ ((congrArg List.sum same).trans good.total)
  · rw [same]
    cases p with
    | ready | done => contradiction
    | poll => cases Option.some.inj act; exact good.won
    | busy id v =>
      simp only [localStep] at act
      split at act
      · rename_i hit
        split at act
        · cases Option.some.inj act
          obtain ⟨mem,lt⟩ := Good.last c good row localOk.1
          intro j eq
          cases Option.some.inj eq
          exact ⟨mem,localOk.2.trans hit,lt⟩
        · cases Option.some.inj act; exact good.won
      · cases Option.some.inj act; exact good.won
    | offer =>
      cases Option.some.inj act
      obtain ⟨mem,lt⟩ := Good.last c good row localOk.1
      exact keep_win c good.won ⟨mem,localOk.2,lt⟩
  · intro par
    cases p with
    | ready | done => contradiction
    | poll =>
      cases Option.some.inj act
      simp [atomicStep]
    | busy id v =>
      simp only [localStep,par,Bool.false_eq_true,ite_false] at act
      split at act <;> cases Option.some.inj act <;> rfl
    | offer =>
      cases Option.some.inj act
      have lt := (Good.last c good row localOk.1).2
      have cas := atomic c q.winner _ lt (fun j hj => (good.won j hj).2.2)
      dsimp only at cas ⊢
      rw [atomicStep,ite_eq_left rfl,cas]
  · cases p with
    | ready | done => contradiction
    | poll =>
      cases Option.some.inj act
      dsimp only
      split
      · exact localOk
      · trivial
    | busy id v =>
      simp only [localStep] at act
      split at act
      · rename_i hit
        split at act
        · cases Option.some.inj act; trivial
        · cases Option.some.inj act; exact ⟨localOk.1,localOk.2.trans hit⟩
      · rename_i miss
        cases Option.some.inj act
        exact resume_ok c (failed c localOk.1 (localOk.2.trans (Bool.eq_false_iff.mpr miss)))
    | offer => cases Option.some.inj act; trivial

private theorem Good.settled (good : Good c wins q t) : Good c wins (settle c sched q) t := by
  induction q using settle.induct c sched with
  | case1 q eq => rw [settle,eq]; exact good
  | case2 q r eq ih =>
    rw [settle,eq]
    exact ih (Good.silent c sched good eq)

private theorem split_counts (row : q.rows[w]? = some ⟨n,.ready⟩) :
    ∃ a b : List Nat, a.length = w ∧ q.counts = a ++ n :: b ∧
      ∀ v, (issue c q w n v).counts = a ++ (n+1) :: b := by
  have get : q.counts[w]? = some n := by
    rw [Machine.counts,List.getElem?_map,row]; rfl
  obtain ⟨len,eq,put⟩ := decompose get
  refine ⟨_,_,len,eq,fun v => ?_⟩
  simp only [issue,Machine.put,Machine.counts,List.map_set]
  exact put _

private theorem Good.issued (good : Good c wins q t) (row : q.rows[w]? = some ⟨n,.ready⟩)
    {v : Nat} (hit : c.pass v = wins (nonce c.size w n)) :
    Good c wins (issue c q w n v) (t+1) := by
  obtain ⟨a,b,len,eq,new⟩ := split_counts c row
  have size : (a ++ n :: b).length = c.size := by
    rw [← eq,Machine.counts,List.length_map,good.size]
  have add := advance a b n
  dsimp only at add
  rw [size,len,← eq,← new v] at add
  apply Good.replace c good row _ _ _ (good.atRow _ _ row).2.1
  · exact ⟨Nat.zero_lt_succ _,hit.symm⟩
  · change (issue c q w n v).counts.sum = _
    rw [new,← good.total,eq]
    simp only [List.sum_cons,List.sum_append]
    omega
  · intro i hi
    obtain ⟨mem,pass,lt⟩ := good.won i hi
    exact ⟨add.mem_iff.mp (List.mem_cons_of_mem _ mem),pass,lt⟩
  · exact fun _ => rfl

def cursor (q : Machine) : Cursor J := ⟨c.header,some c.seed,q.counts,[]⟩

variable {s : Scenario J K} {width : Nat} {g : J → Answer space}

private theorem probe_step (bind : Binding c s width)
    (good : Good c (okAt s.test g ∘ c.header.key) q t) (row : q.rows[w]? = some ⟨n,.ready⟩) :
    Step s g (cursor c q) (c.header.key (nonce c.size w n)) (cursor c (issue c q w n 0)) := by
  have lt := (List.getElem?_eq_some_iff.mp row).choose
  rw [good.size] at lt
  obtain ⟨cap,live⟩ := (good.atRow _ _ row).2
  obtain ⟨action,phys⟩ := bind.candidate _ (below c lt cap)
  obtain ⟨a,b,len,eq,new⟩ := split_counts c row
  have size : (a ++ n :: b).length = c.size := by
    rw [← eq,Machine.counts,List.length_map,good.size]
  rw [cursor,cursor,new,eq,← size,← len]
  apply Step.probe
  · rw [size,len]; exact live
  · rw [size,len]; exact action
  · dsimp only
    rw [size,len]; exact phys

variable {h : Log J} {cs : List (Cursor J)} {j : J}

private def Reads (g : J → Answer space) (h : Log J) :=
  ∀ p ∈ h, (g p.1).val = p.2

private theorem reads {p : Plan J} (run : Prefix s width g p h cs) : Reads g h := by
  induction run with
  | nil => intro p hp; contradiction
  | reply _ _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | old
    · rfl
    · exact ih _ old

private def Pre (s : Scenario J K) (h : Log J) (cs : List (Cursor J)) :=
  ∀ q, boundary c sched (visible s h) = some q →
    cs = (if (visible s h).isEmpty then [] else [cursor c q]) ∧
    ∀ g, Reads g h → Good c (okAt s.test g ∘ c.header.key) q h.length

private def Refers (cs : List (Cursor J)) (k : J) :=
  ∃ d rest i, cs = d :: rest ∧ d.header.key i = k ∧ NativeWorkSchedule.issued d.counts i = true

private def Holds (s : Scenario J K) (h : Log J) (cs : List (Cursor J)) :=
  Pre c sched s h cs ∧ ∀ u, verified c sched (visible s h) = some u →
    h.length ≤ c.fuel ∧ Refers cs (c.header.key u.nonce)

private theorem empty (s : Scenario J K) : Holds c sched s [] [] := by
  refine ⟨?_,fun _ eq => by contradiction⟩
  intro q eq
  change some (settle c sched (initial c)) = some q at eq
  cases Option.some.inj eq
  exact ⟨rfl,fun _ _ => Good.settled c sched (init c _)⟩

private theorem open_start {v : Seen J} {ds : List (Cursor J)}
    (bind : Binding c s width) (state : boundary c sched v = some q)
    (before : cs = if v.isEmpty then [] else [cursor c q])
    (more : Batch s width g [cursor c q] (bill c (demand c sched q)) [j] ds) :
    Batch s width g cs (plan c sched v) [j] ds := by
  rw [plan,state,before]
  cases v with
  | cons => exact more
  | nil =>
    change some (settle c sched (initial c)) = some q at state
    cases Option.some.inj state
    apply Batch.openJob (d := c.header) (p := c.size) (seed := c.seed)
      (xs := []) (ss := bill c (demand c sched (settle c sched (initial c)))) bind.shape
    have first : cursor c (settle c sched (initial c)) = Cursor.fresh c.header c.seed c.size := by
      rw [cursor,settle_counts]
      simp only [initial,Machine.counts,List.map_replicate,Cursor.fresh]
    rw [← first]
    exact more

private theorem project_cons {r : Read} (read : s.next (visible s h) = some (j,r))
    (a : Answer space) :
    visible s ((j,a.val) :: h) =
      (j,reveal (Blocks.Concrete.mode s j) r a.val) :: visible s h := by
  change (j,reveal (Blocks.Concrete.mode s j)
    (((s.next (visible s h)).map Prod.snd).getD .probe) a.val) :: visible s h = _
  rw [read]
  rfl

private theorem finished (read : s.next (visible s h) = some (j,.full))
    (a : Answer space) (ds : List (Cursor J)) :
    Holds c sched s ((j,a.val) :: h) ds := by
  constructor <;> intro q eq <;> rw [project_cons read a] at eq <;>
    cases m : Blocks.Concrete.mode s j <;> rw [m] at eq <;> contradiction

private theorem after_verification (state : boundary c sched (visible s h) = some q)
    {i : Nat} (cmd : (demand c sched q).finalNonce = some i)
    (read : s.next (visible s h) = some (c.header.key i,.probe))
    (short : h.length < c.fuel) {ds : List (Cursor J)}
    (seen : Refers ds (c.header.key i)) (a : Answer space) :
    Holds c sched s ((c.header.key i,a.val) :: h) ds := by
  let k := c.header.key i
  have proj : reveal (Blocks.Concrete.mode s k) .probe a.val =
      .word (word (Blocks.Concrete.mode s k) a.val) := by
    unfold word
    cases Blocks.Concrete.mode s k <;> rfl
  constructor
  · intro r eq
    rw [project_cons read a,proj,boundary,state] at eq
    cases d : demand c sched q <;> rw [d] at cmd <;> try contradiction
    all_goals
      simp only [Option.bind_eq_bind,Option.bind,d] at eq
      contradiction
  · intro u eq
    rw [project_cons read a,proj,verified,state] at eq
    simp only [Option.bind_eq_bind,Option.bind,cmd,pure,Option.some.injEq] at eq
    subst u
    exact ⟨short,seen⟩

private theorem after_probe (bind : Binding c s width) (ok : Holds c sched s h cs)
    (state : boundary c sched (visible s h) = some q)
    (cmd : demand c sched q = .issue w n)
    (read : s.next (visible s h) = some (c.header.key (nonce c.size w n),.probe))
    (a : Answer space) :
    Holds c sched s ((c.header.key (nonce c.size w n),a.val) :: h)
      [cursor c (issue c q w n 0)] := by
  let k := c.header.key (nonce c.size w n)
  let val := word (Blocks.Concrete.mode s k) a.val
  have proj : reveal (Blocks.Concrete.mode s k) .probe a.val = .word val := by
    unfold val word
    cases Blocks.Concrete.mode s k <;> rfl
  constructor
  case right =>
    intro u eq
    rw [project_cons read a,proj,verified,state] at eq
    simp only [Option.bind_eq_bind,Option.bind,cmd,Demand.finalNonce] at eq
    contradiction
  intro q' eq
  rw [project_cons read a,proj,boundary,state] at eq
  simp only [Option.bind_eq_bind,Option.bind,cmd,Option.some.injEq] at eq
  subst q'
  constructor
  · rw [project_cons read a]
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,cursor,settle_counts]
    rw [(private_word c sched q w n 0 val).2.2]
  · intro g record
    have prior := (ok.1 q state).2 g (fun p hp => record p (List.mem_cons_of_mem _ hp))
    have row := ready c sched cmd
    have lt := (List.getElem?_eq_some_iff.mp row).choose
    rw [prior.size] at lt
    have action := (bind.candidate _ (below c lt (prior.atRow _ _ row).2.1)).1
    have atKey : (g k).val = a.val := record (k,a.val) List.mem_cons_self
    apply Good.settled c sched
    apply Good.issued c prior row
    have pass := pass_eq c s g _ action
    rw [atKey] at pass
    exact pass

private theorem chosen (read : ask s h = some j) :
    ∃ r, s.next (visible s h) = some (j,r) := by
  change (s.next (visible s h)).map Prod.fst = some j at read
  cases eq : s.next (visible s h) with
  | none => rw [eq] at read; contradiction
  | some p =>
    obtain ⟨i,r⟩ := p
    rw [eq] at read
    cases Option.some.inj read
    exact ⟨r,rfl⟩

private theorem single_shape (bind : Binding c s width) : c.unmatched.shape width 1 := by
  have le := bind.shape
  unfold Header.shape at le
  unfold Header.shape Config.unmatched
  cases eq : c.header.slot with
  | lookup => rfl
  | memory =>
    rw [eq] at le
    exact Nat.le_trans bind.positive le

private def rule (s : Scenario J K) (bind : Binding c s width)
    (fuel : s.fuel = c.fuel + 1)
    (restrict : ∀ v k, s.next v = some k → next c sched v = some k)
    (last : Log J → List Start)
    (ends : ∀ h, ask s h = none → last h = [] ∨ last h = tail c h) :
    Adaptive.Invariant s width (plan c sched) last where
  holds := Holds c sched s
  init := empty c sched s
  stop := by
    intro g h cs run _ halt
    rcases ends h halt with nil | charge
    · rw [nil]; exact ⟨_,.idle⟩
    rw [charge]
    cases run with
    | nil =>
      exact ⟨_,.openJob (d := c.header) (p := c.size) (seed := c.seed)
        (ss := []) bind.shape .idle⟩
    | reply => exact ⟨_,.idle⟩
  progress := by
    intro g h cs j run ok req
    obtain ⟨r,read⟩ := chosen req
    have cmd := restrict _ _ read
    unfold next at cmd
    cases state : boundary c sched (visible s h) with
    | none =>
      simp only [state,Option.bind_eq_bind,Option.bind] at cmd
      cases seen : verified c sched (visible s h) with
      | none => rw [seen] at cmd; contradiction
      | some u =>
        simp only [seen] at cmd
        split at cmd
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj cmd)
          obtain ⟨short,d,rest,i,rfl,eq,issued⟩ := ok.2 u seen
          refine ⟨by rw [fuel]; exact Nat.lt_succ_of_le short,
            {d with checks := i :: d.checks} :: rest,?_,fun a _ => finished c sched read a _⟩
          have no : plan c sched (visible s h) = [] := by
            rw [plan,state]
            cases v : visible s h with
            | nil => rw [v] at state; contradiction
            | cons => rfl
          rw [no,← eq]
          exact Batch.use (pre := []) (post := rest) (Step.recheck (c := d) issued)
        · contradiction
    | some q =>
      obtain ⟨before,prior⟩ := ok.1 q state
      have good := prior g (reads run)
      have short := Good.fuel c good
      refine ⟨by rw [fuel]; exact Nat.lt_succ_of_lt short,?_⟩
      simp only [state] at cmd
      cases sel : demand c sched q <;> rw [sel] at cmd
      case issue w n =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj cmd)
        refine ⟨[cursor c (issue c q w n 0)],open_start c sched bind state before ?_,
          fun a _ => after_probe c sched bind ok state sel read a⟩
        rw [sel]
        exact Batch.use (pre := []) (post := [])
          (probe_step c bind good (ready c sched sel))
      case check i =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj cmd)
        have seen := (issued_iff _ i).mpr (good.won i (join_only c sched q i sel).2.1).1
        refine ⟨[{cursor c q with checks := [i]}],open_start c sched bind state before ?_,
          fun a _ => after_verification c sched state (i := i) (by rw [sel]; rfl)
            read short ⟨_,[],i,rfl,rfl,seen⟩ a⟩
        rw [sel]
        exact Batch.use (pre := []) (post := []) (Step.recheck (c := cursor c q) seen)
      case unmatched =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj cmd)
        have slot := (bind.exhaustion (parallel c sched sel).1).1
        refine ⟨[⟨c.unmatched,none,[1],[]⟩,cursor c q],open_start c sched bind state before ?_,
          fun a _ => after_verification c sched state (i := sentinel) (by rw [sel]; rfl)
            read short ⟨_,[cursor c q],0,rfl,rfl,by
              change NativeWorkSchedule.issued [1] 0 = true
              decide +kernel⟩ a⟩
        rw [sel]
        exact Batch.verify (d := c.unmatched) (single_shape c bind) slot
      all_goals contradiction

/-- Every scheduling function, without fairness or a progress premise.
The caller has started, so the tail covers a zero-issue abandonment. -/
def invariant (bind : Binding c s width) :
    Adaptive.Invariant (job c sched s) width (plan c sched) (tail c) :=
  rule c sched (job c sched s) ⟨bind.shape,bind.positive,bind.candidate,bind.exhaustion⟩
    rfl (fun _ _ x => x) _ (fun _ _ => .inr rfl)

/-- For the empty-tail interface in JointBound.prepare, it suffices
to check the single initial request, before consulting any table. -/
def issuingInvariant (bind : Binding c s width) (first : next c sched [] ≠ none) :
    Adaptive.Invariant (job c sched s) width (plan c sched) (fun _ => []) := by
  let inv := invariant c sched bind
  refine ⟨inv.holds,inv.init,?_,inv.progress⟩
  intro g h cs run ok stop
  cases h with
  | nil =>
    change (next c sched []).map Prod.fst = none at stop
    cases eq : next c sched [] with
    | none => exact (first eq).elim
    | some x => rw [eq] at stop; contradiction
  | cons => exact inv.stop run ok stop

/-- The ideal gate reserves a started empty prefix only if that
reservation fits. The issuing case uses the ordinary plan. -/
def gateTail (b : Quota) (h : Log J) :=
  if check b [c.header.charge] then tail c h else []

noncomputable def gatedInvariant (b : Quota) (bind : Binding c s width) :
    Adaptive.Invariant (gated b (plan c sched) (job c sched s)) width
      (plan c sched) (gateTail c b) := by
  refine rule c sched (gated b (plan c sched) (job c sched s))
    ⟨bind.shape,bind.positive,bind.candidate,bind.exhaustion⟩ rfl ?_ _ ?_
  · intro v k read
    unfold gated at read
    dsimp only at read
    split at read
    · exact read
    · contradiction
  · intro h _
    unfold gateTail
    split
    · exact .inr rfl
    · exact .inl rfl

theorem execution (bind : Binding c s width) (g : J → Answer space) :
    let t := job c sched s
    Execution t.test t.trace t.req (ask t) g t.fuel width
      (tail c (trace t g) ++ Blocks.Concrete.issued (plan c sched) (visible t (trace t g))) :=
  ((invariant c sched bind).tree g).execution g

theorem histories (b : Quota) (bind : Binding c s width) :
    let t := gated b (plan c sched) (job c sched s)
    Histories t.test t.trace t.req (ask t) t.fuel width b.lookups b.components b.programs := by
  intro t g
  apply checked_history _ _ _ _ (((gatedInvariant c sched b bind).tree g).execution g)
  have paid : check b (Blocks.Concrete.issued (plan c sched) (visible t (trace t g))) = true :=
    Blocks.Concrete.every_table b (plan c sched) (job c sched s) g
  change check b (gateTail c b (trace t g) ++
    Blocks.Concrete.issued (plan c sched) (visible t (trace t g))) = true
  cases eq : trace t g with
  | nil =>
    unfold gateTail
    split
    · next ok => exact ok
    · rfl
  | cons p h =>
    rw [eq] at paid
    unfold gateTail
    split <;> exact paid

/-! Refinement to the recorder interface. The request projection below
is a list equality in event order. It does not sort by worker or wait
for a probe to complete before counting it. -/

def projected : Event → Option (J × Read)
  | .issue _ i | .verify i => some (c.header.key i,.probe)
  | .full i => some (c.header.key i,.full)
  | _ => none

def depth : Visible → Read
  | .word _ => .probe
  | _ => .full

def pair (p : J × Visible) := (p.1,depth p.2)

/-- Newest first internally. The external checker takes chronological
observations. Only completed hashes expose their private words. -/
def journal (v : Seen J) : List Event :=
  match boundary c sched v with
  | some q => q.history
  | none =>
    match verified c sched v with
    | some u => u.recorded sched
    | none =>
      match v with
      | [] => []
      | _ :: h =>
        match verified c sched h with
        | some u => .full u.nonce :: u.recorded sched
        | none => []

private theorem quiet_projection (step : quiet c sched q = some q') :
    q'.history.filterMap (projected c) = q.history.filterMap (projected c) := by
  obtain ⟨i,⟨m,p⟩,r,_,act,rfl⟩ := quiet_step c sched step
  have skip : projected c r.event = none := by
    cases p with
    | done | ready => contradiction
    | poll | offer => cases Option.some.inj act; rfl
    | busy id v =>
      simp only [localStep] at act
      split at act
      · split at act <;> cases Option.some.inj act <;> rfl
      · cases Option.some.inj act; rfl
  simp only [Machine.put,List.filterMap_cons,skip]

theorem settle_projection (q : Machine) :
    (settle c sched q).history.filterMap (projected c) = q.history.filterMap (projected c) := by
  induction q using settle.induct c sched with
  | case1 q eq => rw [settle,eq]
  | case2 q r eq ih =>
    rw [settle,eq]
    exact ih.trans (quiet_projection c sched eq)

private theorem final_projection (q : Machine) (i v : Nat) :
    (Final.recorded sched ⟨i,v,q.history⟩).filterMap (projected c) =
      (c.header.key i,Read.probe) :: q.history.filterMap (projected c) := by
  unfold Final.recorded
  split <;> rfl

private theorem project_one {v : Seen J} {a : Visible}
    (cmd : next c sched v = some (j,depth a)) :
    (journal c sched ((j,a) :: v)).filterMap (projected c) =
      (j,depth a) :: (journal c sched v).filterMap (projected c) := by
  unfold next at cmd
  cases state : boundary c sched v with
  | none =>
    cases fin : verified c sched v with
    | none => simp only [state,fin,Option.bind_eq_bind,Option.bind] at cmd; contradiction
    | some u =>
      simp only [state,fin,Option.bind_eq_bind,Option.bind] at cmd
      split at cmd
      · obtain ⟨rfl,dep⟩ := Prod.mk.inj (Option.some.inj cmd)
        have prev : journal c sched v = u.recorded sched := by
          rw [journal.eq_def,state,fin]
        rw [prev]
        have close : verified c sched ((c.header.key u.nonce,a) :: v) = none ∧
            boundary c sched ((c.header.key u.nonce,a) :: v) = none := by
          cases a with
          | word => contradiction
          | lookup | memory => exact ⟨rfl,rfl⟩
        simp only [journal.eq_def,close.1,close.2,fin,← dep]
        rfl
      · contradiction
  | some q =>
    simp only [state] at cmd
    have prev : journal c sched v = q.history := by rw [journal.eq_def,state]
    rw [prev]
    cases turn : demand c sched q <;> rw [turn] at cmd
    case issue i m =>
      obtain ⟨rfl,dep⟩ := Prod.mk.inj (Option.some.inj cmd)
      cases a with
      | lookup | memory => contradiction
      | word u =>
        simp only [journal,boundary,state,Option.bind_eq_bind,Option.bind,turn,settle_projection]
        rfl
    case check i =>
      obtain ⟨rfl,dep⟩ := Prod.mk.inj (Option.some.inj cmd)
      cases a with
      | lookup | memory => contradiction
      | word u =>
        simp only [journal,boundary,verified,state,Option.bind_eq_bind,Option.bind,turn,
          Demand.finalNonce,pure]
        exact final_projection c sched q i u
    case unmatched =>
      obtain ⟨rfl,dep⟩ := Prod.mk.inj (Option.some.inj cmd)
      cases a with
      | lookup | memory => contradiction
      | word u =>
        simp only [journal,boundary,verified,state,Option.bind_eq_bind,Option.bind,turn,
          Demand.finalNonce,pure]
        exact final_projection c sched q sentinel u
    all_goals contradiction

private theorem empty_projection :
    (journal c sched []).filterMap (projected c) = [] := by
  simp only [journal,boundary,settle_projection]
  rfl

theorem prefix_projection (s : Scenario J K)
    (run : Prefix (job c sched s) width g (plan c sched) h cs) :
    let v := visible (job c sched s) h
    (journal c sched v).reverse.filterMap (projected c) = (v.map pair).reverse := by
  intro v
  rw [List.filterMap_reverse]
  apply congrArg List.reverse
  unfold v
  induction run with
  | nil => exact empty_projection c sched
  | @reply h xs ys j _ req _ ih =>
    obtain ⟨r,read⟩ := chosen req
    rw [project_cons read (g j),List.map_cons]
    have dep (m : Bool) : depth (reveal m r (g j).val) = r := by
      cases m <;> cases r <;> rfl
    rw [project_one c sched (by rw [dep]; exact read),ih]
    rfl

theorem native_projection (s : Scenario J K) (v : Seen J)
    (ok : Blocks.Concrete.authentic (job c sched s) v) :
    (journal c sched v).reverse.filterMap (projected c) = (v.map pair).reverse := by
  rw [List.filterMap_reverse]
  apply congrArg List.reverse
  induction v with
  | nil => exact empty_projection c sched
  | cons e h ih =>
    obtain ⟨j,a⟩ := e
    obtain ⟨prev,r,read,native⟩ := ok
    have dep : depth a = r := by
      rw [Blocks.Concrete.native_read native]
      cases r <;> cases Blocks.Concrete.mode (job c sched s) j <;> rfl
    rw [project_one c sched (by rw [dep]; exact read),List.map_cons,ih prev]
    rfl

open Blocks.Concrete

/-- Separate request classes even where the projected depths coincide. -/
inductive Operation where
  | probe (nonce : Nat)
  | verify (nonce : Nat)
  | full (nonce : Nat)
  deriving Repr, DecidableEq

def operation : Event → Option Operation
  | .issue _ i => some (.probe i)
  | .verify i => some (.verify i)
  | .full i => some (.full i)
  | _ => none

def expected (r : Chronology.Record J) : Operation :=
  let i := r.read.args.nonce.toNat
  match r.read.reading with
  | .probe .. => .probe i
  | .verify .. => .verify i
  | .lookup .. | .memory .. => .full i

/-- An invalid worker turn is safe as an ideal rejection but is never
accepted as a recorded abort. The scheduler explicitly cuts the run. -/
def legalEnd (v : Seen J) : Bool :=
  match boundary c sched v with
  | some q =>
    match demand c sched q with
    | .abort | .exhausted => true
    | _ => false
  | none =>
    match verified c sched v with
    | some u =>
      match sched u.requested with
      | .abort => true
      | .join => !c.pass u.word || decide (sched (u.recorded sched) = .abort)
      | .run _ => false
    | none => true

section Audit
variable [DecidableEq J]

/-- Validate a normalized, chronological single-start log. Missing
completions on an aborted prefix need no invented packet word. A
concrete read entry at each issue can be reconstructed from its inputs.
A full reply needs its own chain evidence. -/
def audit (s : Scenario J K) (obs : List Event) (rs : List (Chronology.Record J)) :=
  let t := job c sched s
  let v := Chronology.seen rs
  Chronology.scan t (plan c sched) [] rs &&
  ReadCheck.records t rs &&
  decide (rs.length ≤ t.fuel) &&
  legalEnd c sched v &&
  decide (obs = (journal c sched v).reverse) &&
  decide (obs.filterMap operation = rs.map expected)

theorem audit_sound {obs : List Event} {rs : List (Chronology.Record J)}
    (ok : audit c sched s obs rs = true) :
    let t := job c sched s
    let v := Chronology.seen rs
    HashRead.Evidence t v ∧ complete t v ∧ v = fixed t ∧
    Aligned (plan c sched) v (Chronology.events rs) ∧
    legalEnd c sched v = true ∧ obs = (journal c sched v).reverse ∧
    obs.filterMap operation = rs.map expected ∧
    obs.filterMap (projected c) = rs.map (fun r => (r.read.key,r.read.reading.depth)) := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨scan,reads⟩,bound⟩,legal⟩,same⟩,ops⟩ := ok
  intro t v
  obtain ⟨aligned,stop⟩ := Chronology.aligned t (plan c sched) scan
  have ev : HashRead.Evidence t v := by
    refine ⟨_,rfl,?_,Chronology.ordered t (plan c sched) scan⟩
    intro e he
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp he
    exact (ReadCheck.records_iff _ _).mp reads r mem
  have len : v.length ≤ t.fuel := by
    simpa only [v,Chronology.seen,HashRead.history,List.length_reverse,List.length_map] using bound
  have valid := HashRead.complete_log ev len stop
  refine ⟨ev,valid,full_play t v valid,aligned,legal,same,ops,?_⟩
  rw [same,native_projection c sched s v valid.1]
  simp only [v,Chronology.seen,HashRead.history,List.map_reverse,List.reverse_reverse,List.map_map]
  apply List.map_congr_left
  intro r _
  change (r.read.key,depth r.read.reading.view) = _
  cases r.read.reading <;> rfl

/-- For a nonempty capture the scan supplies the initial request needed
for the empty-tail interface. All subsequent branches still come from
the machine invariant, independently of the captured replies. -/
def checkedInvariant (bind : Binding c s width)
    {obs : List Event} {r : Chronology.Record J} {rs : List (Chronology.Record J)}
    (ok : audit c sched s obs (r :: rs) = true) :
    Adaptive.Invariant (job c sched s) width (plan c sched) (fun _ => []) := by
  apply issuingInvariant c sched bind
  simp only [audit,Bool.and_eq_true] at ok
  have first := ((Chronology.step (job c sched s) (plan c sched)).mp ok.1.1.1.1.1).1.1
  change next c sched [] = some _ at first
  rw [first]
  exact nofun

end Audit

/-- A response-independent schedule for replay tests. The first turn
follows Start. Exhausting the schedule requests an explicit cut. -/
def turns (xs : List Turn) : Schedule :=
  fun history => xs[history.length - 1]?.getD .abort

section Regression

private def pool (det : Bool) : Pool :=
  ⟨fun _ => ⟨0,by rw [NativeSampler.limit]; decide⟩,3,det,fun _ => 0⟩

private def search (det : Bool) := (pool det).search .memory 1

private def delay : Schedule := turns [
  .run 0,.run 1,.run 2,      -- three block grants
  .run 0,.run 1,             -- concurrent issues
  .run 0,.run 1,.run 1,      -- worker zero completes first, one publishes first
  .run 2,.run 2,.run 2,.run 2,.run 2, -- late issue, miss, second issue, pass, loss
  .run 0,.join,.join,.join]   -- delayed publication, verification, digest, full

private def wordsSeen : Seen Key :=
  [(encode 131073,.word 1),(encode 131072,.word 8192),
   (encode 65536,.word 5),(encode 0,.word 8191)]

private def expectedLog : List Event :=
  [.start,.poll 0 0 sentinel,.poll 1 65536 sentinel,.poll 2 131072 sentinel,
   .issue 0 0,.issue 1 65536,.complete 4 8191 true,.complete 5 5 true,
   .update 1 65536 sentinel,.issue 2 131072,.complete 9 8192 false,
   .issue 2 131073,.complete 11 1 true,.update 2 131073 65536,.update 0 0 65536]

/-- The same polls and completions can lead to two different rechecks.
CAS uses publication order. The deterministic job uses the lower nonce.
Both retain the successful late loser and the failure before it. -/
theorem delay_test :
    (journal (search false) delay wordsSeen).reverse = expectedLog ∧
    (journal (search true) delay wordsSeen).reverse = expectedLog ∧
    next (search false) delay wordsSeen = some (encode 65536,.probe) ∧
    next (search true) delay wordsSeen = some (encode 0,.probe) ∧
    next (search false) delay ((encode 65536,.word 5) :: wordsSeen) =
      some (encode 65536,.full) := by
  decide +kernel

theorem abort_test :
    let cfg := search false
    let cut := turns [.run 0,.run 0]
    let h : Seen Key := [(encode 0,.word 0)]
    let k : Seen Key := [(encode 0,.word 8192)]
    (journal cfg cut h).reverse = [.start,.poll 0 0 sentinel,.issue 0 0] ∧
    journal cfg cut h = journal cfg cut k ∧ next cfg cut h = none ∧
    legalEnd cfg cut h = true ∧ legalEnd cfg (turns [.run 0,.run 0,.join]) h = false ∧
    tail cfg [] = [.memory 1] ∧ plan cfg cut [] = [.memory 1] := by
  decide +kernel

theorem atomic_test :
    register (search false) expectedLog.reverse = some 65536 ∧
    register (search true) expectedLog.reverse = some 0 ∧
    register (search false) (.poll 2 196608 sentinel :: expectedLog.reverse) = none ∧
    register (search true) (.update 0 0 65536 :: expectedLog.reverse) = none := by
  decide +kernel

theorem serial_test :
    let cfg := (pool false).search (.lookup .unified_reduced_machine) 0
    let run := turns [.run 0,.run 0,.run 0,.run 0,.join,.join,.join]
    let pre : Seen Key := [(encode 1,.word 0),(encode 0,.word 4294967295)]
    let verifiedView := (encode 1,Visible.word 0) :: pre
    (journal cfg run verifiedView).reverse =
      [.start,.issue 0 0,.complete 1 4294967295 false,.issue 0 1,.complete 3 0 true,
        .verify 1,.digest 0] ∧
    next cfg run pre = some (encode 1,.probe) ∧
    next cfg run verifiedView = some (encode 1,.full) ∧
    next cfg (turns [.run 0,.run 0,.run 0,.run 0,.join]) verifiedView = none := by
  decide +kernel

end Regression

section Reachable
private theorem follow {p : Plan J} {last : Log J → List Start}
    (inv : Adaptive.Invariant s width p last) (run : Prefix s width g p h cs) :
    ∃ ds, Prefix s width g p h ds ∧ inv.holds h ds := by
  induction run with
  | nil => exact ⟨[],.nil,inv.init⟩
  | @reply h xs ys k _ read _ ih =>
    obtain ⟨ds,path,ok⟩ := ih
    obtain ⟨_,nextCs,step,keep⟩ := inv.progress path ok read
    exact ⟨nextCs,.reply path read step,keep _ (fun _ => rfl)⟩

/-- At any worker cut the published nonce is a passing, already charged
request. The value is exactly the result of replaying the ordered loads
and updates, including unsuccessful CAS or fetch_min operations. -/
theorem publication_order (bind : Binding c s width)
    (run : Prefix (job c sched s) width g (plan c sched) h cs)
    (state : boundary c sched (visible (job c sched s) h) = some q) :
    h.length = q.counts.sum ∧ h.length < c.fuel ∧
    (serial c.header.slot = false → register c q.history = some (q.winner.getD sentinel)) ∧
    (∀ i, q.winner = some i → i < sentinel ∧
      c.header.key i ∈ h.map Prod.fst ∧ okAt s.test g (c.header.key i) = true) := by
  obtain ⟨ds,path,ok⟩ := follow (invariant c sched bind) run
  change Holds c sched (job c sched s) h ds at ok
  obtain ⟨layout,prior⟩ := ok.1 q state
  have good := prior g (reads path)
  refine ⟨good.total.symm,Good.fuel c good,good.atomicLog,?_⟩
  intro i eq
  obtain ⟨mem,hit,lt⟩ := good.won i eq
  refine ⟨lt,?_,hit⟩
  have perm := (prefix_exact _ _ _ _ path).2.1
  rw [layout] at perm
  split at perm
  · have len := perm.length_eq
    simp only [List.length_map,List.flatMap_nil,List.length_nil] at len
    have nil : candidates q.counts = [] := List.eq_nil_of_length_eq_zero
      ((length_candidates _).trans (good.total.trans len))
    rw [nil] at mem
    contradiction
  · apply perm.mem_iff.mpr
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Cursor.keys,cursor,requests]
    exact List.mem_map_of_mem mem

end Reachable


#print axioms Event
#print axioms Turn
#print axioms Schedule
#print axioms Phase
#print axioms Row
#print axioms Machine
#print axioms Machine.counts
#print axioms Machine.put
#print axioms resume
#print axioms initial
#print axioms grant
#print axioms atomic
#print axioms Change
#print axioms localStep
#print axioms quiet
#print axioms Phase.rank
#print axioms Machine.rank
#print axioms rank_decreases
#print axioms settle
#print axioms settled
#print axioms Demand
#print axioms demand
#print axioms request
#print axioms bill
#print axioms issue
#print axioms boundary
#print axioms Demand.finalNonce
#print axioms Final
#print axioms verified
#print axioms Final.requested
#print axioms Final.recorded
#print axioms unlock
#print axioms next
#print axioms plan
#print axioms job
#print axioms fuel_bound
#print axioms tail
#print axioms private_word
#print axioms join_only
#print axioms settle_counts
#print axioms atomicStep
#print axioms register
#print axioms cursor
#print axioms invariant
#print axioms issuingInvariant
#print axioms gateTail
#print axioms gatedInvariant
#print axioms execution
#print axioms histories
#print axioms projected
#print axioms depth
#print axioms pair
#print axioms journal
#print axioms settle_projection
#print axioms prefix_projection
#print axioms native_projection
#print axioms Operation
#print axioms operation
#print axioms expected
#print axioms legalEnd
#print axioms audit
#print axioms audit_sound
#print axioms checkedInvariant
#print axioms turns
#print axioms delay_test
#print axioms abort_test
#print axioms atomic_test
#print axioms serial_test
#print axioms publication_order
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Worker.Events
