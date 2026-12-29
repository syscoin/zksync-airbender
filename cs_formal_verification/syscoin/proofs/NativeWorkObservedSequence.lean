import NativeWorkLaunchSequence
import NativeWorkRepeatReads
import NativeWorkRecordedChecks

/-!
Flat observations of successive CPU calls. A start index, an absolute
observation ticket and a Capture.events index are three different numbers.
The per-worker machine is replayed with its own local positions. Only the
completion of an outstanding probe can translate its absolute ticket.

Scope: completed, consecutive search callers, with arbitrary interleaving
of workers inside each search, and separate verifier invocations. Capture
metadata is the projection of starts and events, excluding caller/job/role,
counters and markers. A source, configured worker machine, and actual host
draws accompany the log. They are not recoverable from packets alone.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.Observed
open Blocks.Concrete Blocks.WorkView
open Worker (Config Binding)
open Worker.RecordedRun (Input packetInput onlyIssues scheduler feed)
open ProbePacket (Packet)
open NC4.Sidecar (Words)
open RetainedEpilogue.Unified
attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Statement.hash

variable {J K : Type} {s : Scenario J K}

inductive Op where
  | poll (start worker base observed : Nat)
  | publish (start worker nonce previous : Nat)
  | probe (start : Nat) (packet : Packet)
  | complete (ticket : Nat)
  deriving DecidableEq

inductive Observation where
  | start (id : Nat)
  | work (op : Op)
  | event (id : Nat)
  | digest (event : Nat) (words : Words)
  deriving DecidableEq

structure StartRow where
  seed : Words
  bits : Nat
  cores : Nat
  verification : Option Nat
  report : Option Nat
  deriving DecidableEq

inductive Event where
  | verification (seed : Words) (nonce : UInt64) (bits : Nat)
  | search (seed : Words) (bits : Nat) (prefixes : List Nat)
      (passing : List (Option Nat)) (winner : UInt64)
  deriving DecidableEq

structure Capture where
  starts : List StartRow
  events : List Event
  obs : List Observation
  deriving DecidableEq

/-- The pending list contains at most one packet per worker. It is
reset only after the last outstanding completion has been consumed. -/
abbrev Pending := List (Nat × Packet)

def pop (id : Nat) : Pending → Option (Packet × Pending)
  | [] => none
  | (k,p) :: xs =>
    if k = id then some (p,xs) else
      (pop id xs).map (fun r => (r.1,(k,p) :: r.2))

theorem pop_perm {id : Nat} {xs ys : Pending} {p : Packet} (hit : pop id xs = some (p,ys)) :
    xs.Perm ((id,p) :: ys) := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨k,q⟩ := x
    rw [pop] at hit
    split at hit
    · next eq =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      rw [eq]
    · obtain ⟨⟨_,tail⟩,h,eq⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ((ih h).cons _).trans (List.Perm.swap ..)

def packets : List Op → List Packet
  | [] => []
  | .probe _ p :: os => p :: packets os
  | _ :: os => packets os

def idle (lane : Nat) (live : Pending) :=
  live.all (fun p => decide (p.2.index ≠ lane))

/-- startPos points to Start itself. The first worker turn is local
ticket one. Probe fields are the completed five-word packet, while
RecordedRun keeps the candidate word private until the matching turn. -/
def scan (sid startPos : Nat) : Nat → Pending → List Op → Option (List Input)
  | _,live,[] => if live.isEmpty then some [] else none
  | i,live,.poll a w b x :: os =>
    if a = sid then (scan sid startPos (i+1) live os).map
      (.quiet w (.poll w b x) :: ·) else none
  | i,live,.publish a w n x :: os =>
    if a = sid then (scan sid startPos (i+1) live os).map
      (.quiet w (.update w n x) :: ·) else none
  | i,live,.probe a p :: os =>
    if a = sid ∧ idle p.index live then
      (scan sid startPos (i+1) ((startPos+i,p) :: live) os).map (packetInput p :: ·)
    else none
  | i,live,.complete id :: os => do
    let (p,ys) ← pop id live
    return .quiet p.index (.complete (id-startPos) p.raw.toNat p.passed) ::
      (← scan sid startPos (i+1) ys os)


/-! Stack-safe versions for large worker logs. The compiler rewrites
only by the equalities proved below. -/

private def forward (sid b : Nat) : Nat → Pending → List Op → List Input → Option (List Input)
  | _,live,[],acc => if live.isEmpty then some acc.reverse else none
  | i,live,.poll a w base x :: os,acc =>
    if a = sid then forward sid b (i+1) live os (.quiet w (.poll w base x) :: acc) else none
  | i,live,.publish a w n x :: os,acc =>
    if a = sid then forward sid b (i+1) live os (.quiet w (.update w n x) :: acc) else none
  | i,live,.probe a p :: os,acc =>
    if a = sid ∧ idle p.index live then
      forward sid b (i+1) ((b+i,p) :: live) os (packetInput p :: acc)
    else none
  | i,live,.complete id :: os,acc =>
    match pop id live with
    | none => none
    | some (p,ys) => forward sid b (i+1) ys os
        (.quiet p.index (.complete (id-b) p.raw.toNat p.passed) :: acc)

private theorem forward_eq (sid b i : Nat) (live : Pending) (os : List Op) (acc : List Input) :
    forward sid b i live os acc = (scan sid b i live os).map (acc.reverse ++ ·) := by
  induction os generalizing i live acc with
  | nil => rw [forward,scan]; split <;> simp
  | cons op os ih =>
    cases op with
    | poll | publish | probe =>
      rw [forward,scan]
      split <;> simp [ih,Function.comp_def]
    | complete id =>
      rw [forward,scan]
      cases h : pop id live with
      | none => rfl
      | some z =>
        obtain ⟨p,ys⟩ := z
        simp [ih,Option.bind_eq_bind,Option.bind]
        cases scan sid b (i+1) ys os <;> rfl

private def fastScan (sid b i : Nat) (live : Pending) (os : List Op) :=
  forward sid b i live os []

@[csimp] private theorem use_fastScan : scan = fastScan := by
  funext a b c d e
  simp [fastScan,forward_eq]

private def fastPackets (ops : List Op) :=
  ops.filterMap (fun op => match op with | .probe _ p => some p | _ => none)

@[csimp] private theorem use_fastPackets : packets = fastPackets := by
  funext os
  induction os with
  | nil => rfl
  | cons op os ih => cases op <;> rw [packets,ih] <;> first | rfl | intros; contradiction

/-- The relational projection retains both the search ID and every
absolute ticket. In particular, Complete carries no trusted worker,
work word or pass bit. All three are read from the outstanding issue. -/
inductive Projects (sid b : Nat) : Nat → Pending → List Op → List Input → Prop where
  | endAt (i) : Projects sid b i [] [] []
  | poll {i live os xs w base old}
      (rest : Projects sid b (i+1) live os xs) :
      Projects sid b i live (.poll sid w base old :: os) (.quiet w (.poll w base old) :: xs)
  | publish {i live os xs w n old}
      (rest : Projects sid b (i+1) live os xs) :
      Projects sid b i live (.publish sid w n old :: os) (.quiet w (.update w n old) :: xs)
  | probe {i live os xs p} (free : idle p.index live = true)
      (rest : Projects sid b (i+1) ((b+i,p) :: live) os xs) :
      Projects sid b i live (.probe sid p :: os) (packetInput p :: xs)
  | complete {i live os xs id p ys} (hit : pop id live = some (p,ys))
      (rest : Projects sid b (i+1) ys os xs) :
      Projects sid b i live (.complete id :: os)
        (.quiet p.index (.complete (id-b) p.raw.toNat p.passed) :: xs)

variable {sid b i : Nat} {live : Pending} {os : List Op} {xs : List Input}

theorem projection (ok : scan sid b i live os = some xs) : Projects sid b i live os xs := by
  induction os generalizing i live xs with
  | nil =>
    cases live with
    | nil => cases Option.some.inj ok; exact .endAt _
    | cons => contradiction
  | cons op os ih =>
    cases op with
    | poll | publish | probe =>
      rw [scan] at ok
      split at ok
      · next h =>
        obtain ⟨_,tail,rfl⟩ := Option.map_eq_some_iff.mp ok
        first
        | subst_vars; exact .poll (ih tail)
        | subst_vars; exact .publish (ih tail)
        | obtain ⟨rfl,free⟩ := h; exact .probe free (ih tail)
      · contradiction
    | complete =>
      simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨⟨p,ys⟩,hit,_,tail,rfl⟩ := ok
      exact .complete hit (ih tail)

def issues : Nat → List Op → List Nat
  | _,[] => []
  | n,.probe .. :: rest => n :: issues (n+1) rest
  | n,_ :: rest => issues (n+1) rest

def completions (ops : List Op) :=
  ops.filterMap (fun x => match x with | .complete id => some id | _ => none)

theorem Projects.balance (run : Projects sid b i live os xs) :
    onlyIssues xs = (packets os).map packetInput ∧
    ((live.map Prod.fst) ++ issues (b+i) os).Perm (completions os) := by
  induction run with
  | endAt => exact ⟨rfl,.nil⟩
  | poll _ ih | publish _ ih => exact ih
  | @probe i live os xs p _ _ ih =>
    refine ⟨?_,?_⟩
    · change packetInput p :: onlyIssues xs = packetInput p :: _
      rw [ih.1]
    · exact List.perm_middle.trans ih.2
  | @complete i live os xs id p ys hit _ ih =>
    refine ⟨ih.1,?_⟩
    exact (((pop_perm hit).map Prod.fst).append_right _).trans (ih.2.cons id)


theorem issue_position {id : Nat} (ops : List Op) (n : Nat) :
    id ∈ issues n ops ↔ ∃ j a p, id = n+j ∧ ops[j]? = some (.probe a p) := by
  induction ops generalizing n with
  | nil => simp [issues]
  | cons o os ih =>
    have split : (∃ j a p, id = n+j ∧ (o :: os)[j]? = some (.probe a p)) ↔
        (∃ a p, id = n ∧ o = .probe a p) ∨ id ∈ issues (n+1) os := by
      rw [ih]
      constructor
      · rintro ⟨_|j,a,p,h,e⟩
        · exact .inl ⟨a,p,h,Option.some.inj e⟩
        · exact .inr ⟨j,a,p,by omega,e⟩
      · rintro (⟨a,p,h,rfl⟩|⟨j,a,p,h,e⟩)
        · exact ⟨0,a,p,h,rfl⟩
        · exact ⟨j+1,a,p,by omega,e⟩
    rw [split]
    cases o <;> simp [issues]

theorem distinct (ops : List Op) (n : Nat) : (issues n ops).Nodup := by
  induction ops generalizing n with
  | nil => exact .nil
  | cons o os ih =>
    cases o with
    | poll | publish | complete => exact ih _
    | probe =>
      refine List.nodup_cons.mpr ⟨?_,ih _⟩
      intro mem
      obtain ⟨_,_,_,h,_⟩ := (issue_position _ _).mp mem
      omega

theorem Projects.tickets (run : Projects sid b 1 [] os xs) :
    (completions os).Nodup ∧ (completions os).Perm (issues (b+1) os) :=
  ⟨run.balance.2.nodup (distinct _ _),run.balance.2.symm⟩

/-! Job evidence and the abstract caller. The list of stage choices is
fixed, but the worker and recheck machines still branch on their actual
replies. No recorded candidate word is an argument to the scheduler. -/

structure Job (J : Type) where
  c : Config J
  l : ProbePacket.Launch
  ns : List Nat
  winner : UInt64
  final : FinalizeRead.Row
  padded : Words
  reduced : Words
  last : HashRead.Block

structure Job.Linked (s : Scenario J K) (j : Job J) : Prop where
  binding : Binding j.c s workers
  slot : j.c.header.slot = j.l.src.slot
  seed : j.c.seed = Statement.digest j.l.src.seed
  cores : j.c.cores = j.l.cores

def Job.done (j : Job J) (ops : List Op) (turns : List Input) :=
  Worker.RecordedRun.finish j.c j.l j.ns (packets ops) (ProbePacket.wire (packets ops))
    turns j.winner j.final.bytes j.padded j.reduced j.last

/-- Use the entire finalizer row, including its work width, nonce
limbs and all eight digest words. -/
def Job.check (j : Job J) (ops : List Op) (turns : List Input) : Bool :=
  match j.done ops turns with
  | none => false
  | some r => decide (r.words = j.final.words)

theorem Job.checked {j : Job J} (ok : j.check os xs = true) :
    j.done os xs = some j.final := by
  unfold check at ok
  cases h : j.done os xs with
  | none => rw [h] at ok; contradiction
  | some r =>
    rw [h] at ok
    have eq : r.words = j.final.words := of_decide_eq_true ok
    have w : FinalizeRead.decode r.bytes = some j.final :=
      (FinalizeRead.decode_iff ..).mpr (congrArg NC4.Sparse.bytesOf eq)
    rw [(FinalizeRead.decode_iff ..).mpr (rfl : r.bytes = r.bytes)] at w
    exact w

theorem Job.accepted {j : Job J} (ok : j.check os xs = true) :
    Worker.RecordedRun.accept j.c xs j.winner.toNat = true := by
  have done := Job.checked ok
  unfold Job.done Worker.RecordedRun.finish at done
  split at done
  · next gate =>
    simp only [Worker.RecordedRun.accepts,Bool.and_eq_true] at gate
    exact gate.1.1.1
  · contradiction

section Inventory
open Worker Worker.Events Worker.RecordedRun
variable {c : Config J} {sched : Schedule} {v : Seen J}
private theorem same_bill {q : Machine} (ok : boundary c sched v = some q)
    (no : bill c (demand c sched q) = []) (x : J × Visible) :
    inventory (launch c sched) (x :: v) = inventory (launch c sched) v := by
  have step : Events.plan c sched v = (launch c sched).last v := by
    rw [Events.plan,ok]
    simp only [no,List.append_nil]
    rfl
  change (chronological (Events.plan c sched) v ++ Events.plan c sched v) ++ [] = _
  rw [step,List.append_nil]; rfl

private theorem boundary_bill {q : Machine} (ok : boundary c sched v = some q) :
    inventory (launch c sched) v = [c.header.charge] := by
  induction v generalizing q with
  | nil => rfl
  | cons p h ih =>
    obtain ⟨j,x⟩ := p
    cases x with
    | memory | lookup => contradiction
    | word w =>
      rw [boundary] at ok
      cases eq : boundary c sched h with
      | none => rw [eq] at ok; contradiction
      | some a =>
        simp only [eq,Option.bind_eq_bind,Option.bind] at ok
        have no : bill c (demand c sched a) = [] := by
          cases cmd : demand c sched a <;> rw [cmd] at ok <;> first | rfl | contradiction
        exact (same_bill eq no _).trans (ih eq)

theorem winner_bill (ok : accept c xs i = true)
    (k : J) (w : Nat) (x : Visible) :
    inventory (launch c (scheduler xs)) ((k,x) :: (k,.word w) :: feed c [] xs) =
      [c.header.charge] := by
  obtain ⟨q,past,_,win,_⟩ := join c ok
  have no : bill c (demand c (scheduler xs) q) = [] := by rw [win]; rfl
  have be := (same_bill past no (k,Visible.word w)).trans (boundary_bill past)
  have finish : Events.plan c (scheduler xs) ((k,Visible.word w) :: feed c [] xs) = [] := by
    simp only [Events.plan,List.isEmpty_cons,Bool.false_eq_true,ite_false,boundary,past,
      Option.bind_eq_bind,Option.bind,win,List.nil_append]
  let v := (k,Visible.word w) :: feed c [] xs
  change (chronological (Events.plan c (scheduler xs)) v ++
    Events.plan c (scheduler xs) ((k,.word w) :: feed c [] xs)) ++ [] = _
  rw [finish,List.append_nil]
  exact be
end Inventory


/-- A search, a fresh invocation of verification, or a challenge read.
A full read following a verifier is gated by that actual verification
word, even on a table which differs from the one recorded. -/
inductive Command (J : Type) where
  | search (c : Config J) (schedule : Worker.Events.Schedule)
  | verify (key : J)
  | draw (key : J) (c : Config J)

def Command.stage : Command J → Stage J
  | .search c sched => .search c sched
  | .verify k => .reuse k .probe
  | .draw k _ => .reuse k .full

def Command.starts : Command J → List Start
  | .search c _ => [c.header.charge]
  | _ => []

structure Frame (J : Type) where
  cmd : Command J
  seen : Seen J

def Frame.Good (s : Scenario J K) (f : Frame J) :=
  complete (f.cmd.stage.part.game s (2^64)) f.seen ∧
  f.seen ≠ [] ∧ inventory f.cmd.stage.part f.seen = f.cmd.starts ∧
  match f.cmd with
  | .search c _ => Binding c s workers
  | _ => True

def Job.frame (j : Job J) (xs : List Input) : Frame J :=
  ⟨.search j.c (scheduler xs),RepeatReads.initialReads j.c j.l xs j.winner j.final⟩

theorem Job.good {j : Job J} (link : j.Linked s) (ok : j.check os xs = true) :
    (j.frame xs).Good s := by
  have r := Worker.RecordedRun.recorded j.c link.binding link.slot link.seed link.cores
    (Job.checked ok)
  exact ⟨recorded_job r.1,List.cons_ne_nil _ _,winner_bill (Job.accepted ok)
    (j.c.header.key j.winner.toNat) (j.final.output 0).toNat (j.final.project j.l).view,
    link.binding⟩

def Job.again (j : Job J) (v : RepeatReads.Visit) : List (Frame J) :=
  let k := v.key j.c
  ⟨.verify k,[(k,v.row.verify.view)]⟩ ::
    if v.call.draw.isSome then [⟨.draw k j.c,[(k,(v.row.project j.l).view)]⟩] else []

theorem Job.again_good {j : Job J} {v : RepeatReads.Visit}
    (link : j.Linked s) (ok : j.check os xs = true)
    (check : v.check j.l j.ns = true) :
    ∀ f ∈ j.again v, f.Good s := by
  have log := (RepeatReads.finished (Job.checked ok)).1
  have val := (RepeatReads.visit_iff log.launch _ _).mp check
  obtain ⟨req,slot⟩ := RepeatReads.binding_at link.binding link.slot link.seed
    (n := v.call.nonce) (.inl (val.issued_probe log).1)
  intro f mem
  rw [again] at mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact ⟨recorded_read (HashRead.read_at_key
      (val.row.toMatches s (v.key j.c) false req slot)) [],List.cons_ne_nil _ _,rfl,trivial⟩
  · split at tail
    · next has =>
      obtain ⟨d,eq⟩ := Option.isSome_iff_exists.mp has
      cases List.mem_singleton.mp tail
      have matching : HashRead.Matches s
          ⟨v.key j.c,v.row.args j.l,v.row.project j.l,false⟩ :=
        ⟨val.row.args,val.row.projection.1,
          (val.row.toMatches s (v.key j.c) false req slot).request,slot⟩
      have read := HashRead.read_at_key matching
      change NativeRead (s.req (v.key j.c)) (mode s (v.key j.c))
        (v.row.project j.l).depth (v.row.project j.l).view at read
      rw [val.row.projection.2.1,ite_eq_left (val.paid eq)] at read
      exact ⟨recorded_read read [],List.cons_ne_nil _ _,rfl,trivial⟩
    · contradiction

private theorem starts_read {v : Seen J} (auth : authentic s v) (ne : v ≠ []) :
    s.next [] ≠ none := by
  induction v with
  | nil => contradiction
  | cons p v ih =>
    obtain ⟨j,x⟩ := p
    obtain ⟨prev,_,step,_⟩ := auth
    cases v with
    | nil => rw [step]; exact Option.some_ne_none _
    | cons => exact ih prev (List.cons_ne_nil _ _)

def previous : List (Finished J) → Seen J
  | ⟨.reuse _ .probe,_,_,v⟩ :: _ => v
  | _ => []

def Frame.word (f : Frame J) : Seen J :=
  match f.cmd with | .verify _ => f.seen | _ => []

private theorem prev_eq (f : Frame J) (pre : List (Finished J)) :
    previous (f.cmd.stage.close f.seen :: pre) = f.word := by
  cases f with | mk d _ => cases d <;> rfl

variable [DecidableEq J]

def unlock (k : J) (c : Config J) : Seen J → Bool
  | [(i,.word w)] => decide (i = k) && c.pass w
  | _ => false

def Command.allowed (keys : List J) (word : Seen J) : Command J → Bool
  | .search .. => true
  | .verify k => decide (k ∈ keys)
  | .draw k c =>
    decide (k ∈ keys) && unlock k c word

def caller (cmds : List (Command J)) : Policy J := fun pre => do
  let d ← cmds[pre.length]?
  if d.allowed (pastKeys pre) (previous pre) then some d.stage else none

/-- This check needs just keys and the preceding verifier word. It does
not evaluate a whole journal again at every prefix. -/
def admitted : List (Frame J) → List J → Seen J → Bool
  | [],_,_ => true
  | f :: fs,keys,last => f.cmd.allowed keys last &&
    admitted fs (f.seen.map Prod.fst ++ keys) f.word

def views : List (Frame J) → Seen J
  | [] => []
  | f :: fs => views fs ++ f.seen

def charges (fs : List (Frame J)) := fs.flatMap (fun f => f.cmd.starts)


def policy (fs : List (Frame J)) := caller (fs.map Frame.cmd)

variable {fs : List (Frame J)}

private theorem selected {pre : List (Finished J)} {stage : Stage J}
    (hit : policy fs pre = some stage) :
    ∃ f ∈ fs, f.cmd.stage = stage ∧
      f.cmd.allowed (pastKeys pre) (previous pre) = true := by
  simp only [policy,caller,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨cmd,here,ok⟩ := hit
  split at ok
  · next yes =>
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? here)
    exact ⟨f,mem,Option.some.inj ok,yes⟩
  · contradiction

theorem bound (good : ∀ f ∈ fs, f.Good s) : Bound s workers (policy fs) := by
  intro pre stage pick
  obtain ⟨f,h,rfl,allow⟩ := selected pick
  have bind := (good f h).2.2.2
  cases d : f.cmd with
  | search => rw [d] at bind; exact bind
  | verify k =>
    rw [d] at allow
    change k ∈ pastKeys pre
    exact of_decide_eq_true allow
  | draw k c =>
    rw [d] at allow
    change k ∈ pastKeys pre
    rw [Command.allowed,Bool.and_eq_true] at allow
    exact of_decide_eq_true allow.1

/-- Only the first command of each fixed search is used here. A
nonempty authentic local view forces that command to issue before
any reply. Rechecks either issue immediately or are disabled. -/
theorem joined (good : ∀ f ∈ fs, f.Good s) (n : Nat) (pre : List (Finished J)) :
    Joined (policy fs) n pre := by
  induction n generalizing pre with
  | zero => trivial
  | succ n ih =>
    rw [Joined]
    cases eq : policy fs pre with
    | none => trivial
    | some stage =>
      obtain ⟨f,mem,rfl,_⟩ := selected eq
      have ok := good f mem
      exact ⟨fun bad => (starts_read ok.1.1 ok.2.1 bad).elim,fun _ => ih _⟩

private theorem build {tail : List (Frame J)} {pre : List (Finished J)}
    (atPos : fs.drop pre.length = tail)
    (good : ∀ f ∈ tail, f.Good s)
    (ok : admitted tail (pastKeys pre) (previous pre) = true) :
    Recorded s (policy fs) tail.length pre (views tail) (charges tail) := by
  induction tail generalizing pre with
  | nil => exact .done _
  | cons f tail ih =>
    have h := good f (List.mem_cons_self ..)
    rw [admitted,Bool.and_eq_true] at ok
    have next : policy fs pre = some f.cmd.stage := by
      have atIndex : fs[pre.length]? = some f := by
        simpa only [List.head?_drop,List.head?_cons] using congrArg List.head? atPos
      simp only [policy,caller,List.getElem?_map,atIndex,Option.map_some,
        Option.bind_eq_bind,Option.bind_some,ok.1,ite_true]
    have more := ih (pre := f.cmd.stage.close f.seen :: pre)
      (by rw [List.length_cons,← List.drop_drop,atPos]; rfl)
      (fun x hx => good _ (List.mem_cons_of_mem _ hx)) (by rw [prev_eq]; exact ok.2)
    have step := Recorded.step next h.1 more
    rw [h.2.2.1] at step
    exact step

theorem recorded (good : ∀ f ∈ fs, f.Good s) (ok : admitted fs [] [] = true) :
    Recorded s (policy fs) fs.length [] (views fs) (charges fs) :=
  build (pre := []) (List.drop_zero ..) good ok

/-- A separate ideal result. The sequence is held fixed across tables,
including the chosen worker turns. Only the keys actually issued on
that table can be reused. -/
noncomputable def prepare (good : ∀ f ∈ fs, f.Good s) (input : GuestInput.Data) :
    Adaptive.Invariant (gated Integrated.quota (Sequence.plan (policy fs) fs.length)
      (GuestInput.fixedInput (scenario s (policy fs) fs.length) input))
      workers (Sequence.plan (policy fs) fs.length) (fun _ => []) :=
  releaseInvariant (bound good) fs.length (joined good _ _) input


/-! The flat reader. Hints supply preimages and host-side material, plus
a claimed earlier start for each verifier occurrence. They contain no
worker turns, tickets, packet lists or lengths of observation slices.
We check the entire Capture, including the absence of a suffix. -/

inductive Hint (J : Type) where
  | search (j : Job J)
  | again (source : Nat) (visit : RepeatReads.Visit)

def sources (s : Scenario J K) (hs : List (Hint J)) :=
  ∀ j, Hint.search j ∈ hs → j.Linked s

def Capture.empty : Capture := ⟨[],[],[]⟩

def Capture.add (a z : Capture) : Capture :=
  ⟨a.starts ++ z.starts,a.events ++ z.events,a.obs ++ z.obs⟩

def Capture.take (t a : Capture) : Capture :=
  ⟨t.starts.take a.starts.length,t.events.take a.events.length,t.obs.take a.obs.length⟩

def Capture.drop (t a : Capture) : Capture :=
  ⟨t.starts.drop a.starts.length,t.events.drop a.events.length,t.obs.drop a.obs.length⟩

theorem Capture.split {t a : Capture} (h : t.take a = a) : t = a.add (t.drop a) := by
  calc
    t = (t.take a).add (t.drop a) := by
      simp only [take,add,drop,List.take_append_drop]
    _ = _ := by rw [h]

def body : List Observation → List Op
  | .work op :: rest => op :: body rest
  | _ => []


private def gather : List Observation → List Op → List Op
  | .work op :: rest,acc => gather rest (op :: acc)
  | _,acc => acc.reverse

private theorem gather_eq (xs : List Observation) (acc : List Op) :
    gather xs acc = acc.reverse ++ body xs := by
  induction xs generalizing acc with
  | nil => simp [gather,body]
  | cons x xs ih => cases x <;> simp [gather,body,ih]

private def fastBody (xs : List Observation) := gather xs []

@[csimp] private theorem use_fastBody : body = fastBody := by
  funext xs
  simp [fastBody,gather_eq]

def passing (n : Nat) (ps : List Packet) : List (Option Nat) :=
  (List.range n).map fun w =>
    (ps.find? (fun p => decide (p.index = w) && p.passed)).map Packet.value

def Job.seedWords (j : Job J) := List.ofFn j.l.seed

def Job.report (j : Job J) (ops : List Op) : Event :=
  .search j.seedWords j.l.bits j.ns (passing j.ns.length (packets ops)) j.winner

def Job.block (j : Job J) (sid e : Nat) (ops : List Op) : Capture :=
  ⟨[⟨j.seedWords,j.l.bits,j.l.cores,some e,some (e+1)⟩],
    [.verification j.seedWords j.winner j.l.bits,j.report ops],
    .start sid :: ops.map Observation.work ++
      [.event e,.digest e (List.ofFn j.final.output),.event (e+1)]⟩

def Job.repeatBlock (j : Job J) (e : Nat) (v : RepeatReads.Visit) : Capture :=
  ⟨[],[.verification j.seedWords v.call.nonce j.l.bits],
    [.event e,.digest e (List.ofFn v.row.output)]⟩

/-- Counters are the absolute positions of the next observation and the
next Capture.events entry. prev is in Capture.starts order. One fixed
deterministic_pow setting is used for the whole capture. -/
def read (det : Bool) : List (Hint J) → List (Job J) → Nat → Nat →
    Capture → Option (List (Frame J))
  | [],_,_,_,t => if t = Capture.empty then some [] else none
  | .search j :: hs,prev,b,e,t => do
    let ops := body t.obs.tail
    let a := j.block prev.length e ops
    if t.take a = a ∧ j.c.deterministic = det then
      let turns ← scan prev.length b 1 [] ops
      if j.check ops turns then
        let tail ← read det hs (prev ++ [j]) (b+a.obs.length) (e+2) (t.drop a)
        return j.frame turns :: tail
      else none
    else none
  | .again src v :: hs,prev,b,e,t => do
    let j ← prev[src]?
    let a := j.repeatBlock e v
    if t.take a = a ∧ v.check j.l j.ns = true then
      let tail ← read det hs prev (b+2) (e+1) (t.drop a)
      return j.again v ++ tail
    else none

def check (det : Bool) (hs : List (Hint J)) (t : Capture) : Option (List (Frame J)) :=
  (read det hs [] 0 0 t).filter (fun fs => admitted fs [] [])

/-- Exact reconstruction in all three index spaces. Arbitrary preceding
searches can be revisited. Their finalizer events cannot be used in
place of new verification events. -/
inductive Flat (det : Bool) : List (Hint J) → List (Job J) → Nat → Nat →
    Capture → List (Frame J) → Prop where
  | stop (prev b e) : Flat det [] prev b e .empty []
  | search {hs prev b e t fs os xs} {j : Job J}
      (config : j.c.deterministic = det)
      (order : Projects prev.length b 1 [] os xs)
      (done : j.check os xs = true)
      (rest : Flat det hs (prev ++ [j]) (b+(j.block prev.length e os).obs.length) (e+2) t fs) :
      Flat det (.search j :: hs) prev b e ((j.block prev.length e os).add t)
        (j.frame xs :: fs)
  | again {hs prev b e t fs src v} {j : Job J} (prior : prev[src]? = some j)
      (verified : v.check j.l j.ns = true)
      (rest : Flat det hs prev (b+2) (e+1) t fs) :
      Flat det (.again src v :: hs) prev b e ((j.repeatBlock e v).add t)
        (j.again v ++ fs)

variable {det : Bool} {hs : List (Hint J)} {prev : List (Job J)} {e : Nat} {t : Capture}

omit [DecidableEq J] in
theorem flat (ok : read det hs prev b e t = some fs) :
    Flat det hs prev b e t fs := by
  induction hs generalizing prev b e t fs with
  | nil =>
    rw [read] at ok
    split at ok
    · next eq => subst t; cases Option.some.inj ok; exact .stop ..
    · contradiction
  | cons a hs ih =>
    cases a with
    | search j =>
      rw [read] at ok
      split at ok
      · next h =>
        obtain ⟨hit,cfg⟩ := h
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
        obtain ⟨xs,parsed,ok⟩ := ok
        split at ok
        · next done =>
          simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
          obtain ⟨tail,rec,rfl⟩ := ok
          exact Eq.mpr (congrArg (fun tape => Flat det (.search j :: hs) prev b e tape
            (j.frame xs :: tail)) (Capture.split hit)) (.search cfg (projection parsed) done (ih rec))
        · contradiction
      · contradiction
    | again src v =>
      rw [read] at ok
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨j,prior,ok⟩ := ok
      split at ok
      · next h =>
        obtain ⟨hit,valid⟩ := h
        simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨tail,rec,rfl⟩ := ok
        exact Eq.mpr (congrArg (fun tape => Flat det (.again src v :: hs) prev b e tape
          (j.again v ++ tail)) (Capture.split hit)) (.again prior valid (ih rec))
      · contradiction


def ready (s : Scenario J K) (prev : List (Job J)) :=
  ∀ j ∈ prev, j.Linked s ∧ ∃ ops turns, j.check ops turns = true

omit [DecidableEq J] in
theorem Flat.good (run : Flat det hs prev b e t fs) (src : sources s hs) (past : ready s prev) :
    ∀ f ∈ fs, f.Good s := by
  induction run with
  | stop => simp
  | @search hs prev b e t fs os xs j _ _ done _ ih =>
    have link := src j (List.mem_cons_self ..)
    have old : ready s (prev ++ [j]) := by
      intro y hy
      rcases List.mem_append.mp hy with mem | mem
      · exact past y mem
      · cases List.mem_singleton.mp mem; exact ⟨link,os,xs,done⟩
    exact List.forall_mem_cons.mpr ⟨Job.good link done,
      ih (fun _ h => src _ (List.mem_cons_of_mem _ h)) old⟩
  | @again hs prev b e t fs index v j prior valid _ ih =>
    obtain ⟨link,_,_,done⟩ := past j (List.mem_of_getElem? prior)
    intro f hf
    rcases List.mem_append.mp hf with here | later
    · exact Job.again_good link done valid _ here
    · exact ih (fun _ h => src _ (List.mem_cons_of_mem _ h)) past _ later

def bills : List (Hint J) → List Start
  | [] => []
  | .search j :: rest => j.c.header.charge :: bills rest
  | .again .. :: rest => bills rest

omit [DecidableEq J] in
theorem Flat.starts (run : Flat det hs prev b e t fs) :
    charges fs = bills hs ∧ t.starts.length = (bills hs).length ∧
      t.events.length = hs.length + t.starts.length := by
  induction run with
  | stop => exact ⟨rfl,rfl,rfl⟩
  | search _ _ _ _ ih =>
    refine ⟨congrArg (List.cons _) ih.1,congrArg Nat.succ ih.2.1,?_⟩
    simp only [Job.block,Capture.add,List.length_append,List.length_cons,List.length_nil]
    omega
  | @again hs prev b e t fs index v j _ _ _ ih =>
    refine ⟨?_,ih.2.1,?_⟩
    · cases h : v.call.draw <;> rw [Job.again,h] <;> exact ih.1
    · simp only [Job.repeatBlock,Capture.add,List.length_append,List.length_cons,List.length_nil]
      omega

/-- Both R6 premises, with the original starts in chronological order.
The all-table conclusion concerns the fixed command list compiled from
this replay. Production use must bind that scheduling choice separately. -/
structure Evidence (s : Scenario J K) (det : Bool) (hs : List (Hint J)) (t : Capture)
    (fs : List (Frame J)) : Prop where
  project : Flat det hs [] 0 0 t fs
  good : ∀ f ∈ fs, f.Good s
  observed : Recorded s (policy fs) fs.length [] (views fs) (bills hs)
  clean : Joined (policy fs) fs.length []
  valid : Bound s workers (policy fs)
  exactStarts : t.starts.length = (bills hs).length

theorem sound (src : sources s hs) (ok : check det hs t = some fs) : Evidence s det hs t fs := by
  obtain ⟨success,accepted⟩ := Option.filter_eq_some_iff.mp ok
  have capture := flat success
  have good := capture.good src (by intro _ h; contradiction)
  have real := recorded good accepted
  rw [capture.starts.1] at real
  exact ⟨capture,good,real,joined good _ _,bound good,capture.starts.2.1⟩

theorem histories (src : sources s hs) (ok : check det hs t = some fs) :
    let g := gated Integrated.quota (Sequence.plan (policy fs) fs.length)
      (scenario s (policy fs) fs.length)
    Histories g.test g.trace g.req (ask g) g.fuel workers 54 54 5 :=
  quota_histories (sound src ok).valid _

noncomputable def release (src : sources s hs) (ok : check det hs t = some fs)
    (input : GuestInput.Data) :
    Adaptive.Invariant (gated Integrated.quota (Sequence.plan (policy fs) fs.length)
      (GuestInput.fixedInput (scenario s (policy fs) fs.length) input))
      workers (Sequence.plan (policy fs) fs.length) (fun _ => []) :=
  prepare (sound src ok).good input


/-! Positional consequences of the measured projection. -/
section Tickets
omit [DecidableEq J]

private def Earlier (sid b i : Nat) (live : Pending) (ops : List Op)
    (n id : Nat) (p : Packet) :=
  (id,p) ∈ live ∨ ∃ k < n, id = b+(i+k) ∧ ops[k]? = some (.probe sid p)

private theorem retained {n id : Nat} {p : Packet} (op : Op)
    (before : Earlier sid b (i+1) live os n id p) :
    Earlier sid b i live (op :: os) (n+1) id p := by
  rcases before with h | ⟨k,lt,e,w⟩
  · exact .inl h
  · exact .inr ⟨k+1,by omega,by omega,w⟩

private theorem locate (run : Projects sid b i live os xs) {id n : Nat}
    (atN : os[n]? = some (.complete id)) :
    ∃ p : Packet, Earlier sid b i live os n id p ∧
      xs[n]? = some (.quiet p.index (.complete (id-b) p.raw.toNat p.passed)) := by
  induction run generalizing n with
  | endAt => simp at atN
  | poll _ ih | publish _ ih =>
    cases n with
    | zero => simp at atN
    | succ n =>
      obtain ⟨p,old,step⟩ := ih (n := n) atN
      exact ⟨p,retained _ old,step⟩
  | @probe i live os xs p free _ ih =>
    cases n with
    | zero => simp at atN
    | succ n =>
      obtain ⟨q,old,step⟩ := ih (n := n) atN
      refine ⟨q,?_,step⟩
      rcases old with h | seen
      · rcases List.mem_cons.mp h with eq | prior
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact .inr ⟨0,Nat.zero_lt_succ _,rfl,rfl⟩
        · exact .inl prior
      · exact retained _ (.inr seen)
  | @complete i live os xs k p ys hit _ ih =>
    cases n with
    | zero =>
      cases Option.some.inj atN
      exact ⟨p,.inl ((pop_perm hit).mem_iff.mpr (List.mem_cons_self ..)),rfl⟩
    | succ n =>
      obtain ⟨q,old,step⟩ := ih (n := n) atN
      refine ⟨q,retained _ ?_,step⟩
      rcases old with mem | seen
      · exact .inl ((pop_perm hit).mem_iff.mpr (List.mem_cons_of_mem _ mem))
      · exact .inr seen

/-- Recover the actual issue, strictly earlier in this search, and
the corresponding worker input at this completion position. The absolute
ID remains unique even when a second search repeats the identical packet. -/
theorem Projects.origin (run : Projects sid b 1 [] os xs) {id n : Nat}
    (atN : os[n]? = some (.complete id)) :
    ∃ k < n, ∃ p : Packet, id = b+1+k ∧ os[k]? = some (.probe sid p) ∧
      xs[n]? = some (.quiet p.index (.complete (1+k) p.raw.toNat p.passed)) := by
  obtain ⟨p,old,step⟩ := locate run atN
  rcases old with no | ⟨k,lt,eq,atK⟩
  · contradiction
  · rw [show id-b = 1+k by omega] at step
    exact ⟨k,lt,p,by omega,atK,step⟩

theorem Projects.issue (run : Projects sid b i live os xs) {a n : Nat} {p : Packet}
    (atN : os[n]? = some (.probe a p)) :
    a = sid ∧ xs[n]? = some (packetInput p) := by
  induction run generalizing n with
  | endAt => simp at atN
  | poll _ ih | publish _ ih | complete _ _ ih =>
    cases n with
    | zero => simp at atN
    | succ n => exact ih (n := n) atN
  | probe _ _ ih =>
    cases n with
    | zero =>
      cases Option.some.inj atN
      exact ⟨rfl,rfl⟩
    | succ n => exact ih (n := n) atN

theorem checked_report {j : Job J} (done : j.check os xs = true) :
    ProbePacket.Checked j.l j.ns (packets os) ∧
    onlyIssues xs = (packets os).map packetInput ∧
    FinalizeRead.Rechecked j.l j.winner j.final ∧ j.final.passed = true ∧
    ∃ z, Worker.Events.boundary j.c (scheduler xs) (feed j.c [] xs) = some z ∧
      z.history = (xs.map Input.event).reverse ++ [.start] ∧
      Worker.Events.demand j.c (scheduler xs) z = .check j.winner.toNat := by
  obtain ⟨log,order,word,paid,_⟩ := RepeatReads.finished (Job.checked done)
  obtain ⟨z,state,hist,win,_⟩ := Worker.RecordedRun.join j.c (Job.accepted done)
  exact ⟨log,order,word,paid,z,state,hist,win⟩
end Tickets


/-- Every global completion points to a strictly earlier physical probe
and to a strictly earlier start. No lookup by seed, nonce or word. -/
def Attached (base : Nat) (obs : List Observation) :=
  ∀ n id, obs[n]? = some (.work (.complete id)) →
    ∃ a k sid p, a < k ∧ k < n ∧ id = base+k ∧
      obs[a]? = some (.start sid) ∧ obs[k]? = some (.work (.probe sid p))

private theorem append_attached {l r : List Observation}
    (left : Attached b l) (right : Attached (b+l.length) r) : Attached b (l ++ r) := by
  intro n id atN
  by_cases h : n < l.length
  · rw [List.getElem?_append_left h] at atN
    obtain ⟨a,k,sid,p,lt,lt',eq,st,pr⟩ := left n id atN
    exact ⟨a,k,sid,p,lt,lt',eq,by rwa [List.getElem?_append_left (by omega)],
      by rwa [List.getElem?_append_left (by omega)]⟩
  · rw [List.getElem?_append_right (by omega)] at atN
    obtain ⟨a,k,sid,p,lt,lt',eq,st,pr⟩ := right _ id atN
    refine ⟨l.length+a,l.length+k,sid,p,by omega,by omega,by omega,?_,?_⟩
    · rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    · rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

private theorem no_suffix (a b e : Nat) (ws : Words) :
    Attached a [.event b,.digest b ws,.event e] := by
  intro n id eq
  match n with
  | 0 | 1 | 2 | _+3 => simp at eq

omit [DecidableEq J] in
theorem Flat.attached (run : Flat det hs prev b e t fs) : Attached b t.obs := by
  induction run with
  | stop => intro n id h; change ([] : List Observation)[n]? = _ at h; simp at h
  | @again hs prev b e t fs src v j prior _ _ ih =>
    apply append_attached (l := (j.repeatBlock e v).obs) _ ih
    intro n id eq
    change [Observation.event e,.digest e (List.ofFn v.row.output)][n]? = _ at eq
    match n with
    | 0 | 1 | _+2 => simp at eq
  | @search hs prev b e t fs os xs j cfg order done _ ih =>
    apply append_attached (l := (j.block prev.length e os).obs) _ ih
    apply append_attached (l := .start prev.length :: os.map Observation.work)
      _ (no_suffix _ _ _ _)
    intro n id hit
    cases n with
    | zero => simp at hit
    | succ n =>
      rw [List.getElem?_cons_succ,List.getElem?_map] at hit
      obtain ⟨op,found,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      obtain ⟨k,lt,p,bind,atK,_⟩ := order.origin found
      exact ⟨0,k+1,prev.length,p,Nat.zero_lt_succ _,by omega,by omega,rfl,
        by rw [List.getElem?_cons_succ,List.getElem?_map,atK]; rfl⟩

theorem physical (ok : check det hs t = some fs) {n id : Nat}
    (hit : t.obs[n]? = some (.work (.complete id))) :
    ∃ a sid p, a < id ∧ id < n ∧ t.obs[a]? = some (.start sid) ∧
      t.obs[id]? = some (.work (.probe sid p)) := by
  have run := flat (Option.filter_eq_some_iff.mp ok).1
  obtain ⟨a,k,y,p,lt,lt',eq,atA,atK⟩ := run.attached n id hit
  rw [Nat.zero_add] at eq
  exact ⟨a,y,p,by omega,by omega,atA,eq.symm ▸ atK⟩



/-- Optional front-end check for configurations supplied separately from
the source preimages. Compare all seed limbs and the actual
lookup family, including families with equal work widths. The remaining scenario
obligation is the ordinary key binding. -/
def tag : NativeAttempts.Slot → Option Kind
  | .lookup k => some k
  | .memory => none

def linked : Hint J → Bool
  | .search j =>
    decide (tag j.c.header.slot = tag j.l.src.slot) &&
    decide (List.ofFn j.c.seed = List.ofFn (Statement.digest j.l.src.seed)) &&
    decide (j.c.cores = j.l.cores)
  | .again .. => true

def validate (det : Bool) (hs : List (Hint J)) (t : Capture) :=
  if hs.all linked then check det hs t else none

theorem validated (keys : ∀ j, Hint.search j ∈ hs → Binding j.c s workers)
    (ok : validate det hs t = some fs) : Evidence s det hs t fs := by
  unfold validate at ok
  split at ok
  · next all =>
    apply sound _ ok
    intro j mem
    have h := List.all_eq_true.mp all _ mem
    simp only [linked,Bool.and_eq_true,decide_eq_true_eq,List.ofFn_inj] at h
    have inj : Function.Injective tag := by
      intro a b eq
      cases a <;> cases b <;> simp_all only [tag,Option.some.injEq,reduceCtorEq]
    exact ⟨keys j mem,inj h.1.1,h.1.2,h.2⟩
  · contradiction

omit [DecidableEq J] in
/-- A failure row at an already issued key is accepted only without
an advancing read. The read is charged to the earlier occurrence. -/
theorem failed {j : Job J} {v : RepeatReads.Visit}
    (ok : j.check os xs = true) (visit : v.check j.l j.ns = true)
    (fail : v.row.passed = false) :
    v.call.draw = none ∧ (j.again v).map Frame.cmd = [.verify (v.key j.c)] ∧
    ∃ w, (v.key j.c, Visible.word w) ∈ feed j.c [] xs ∧ w = (v.row.output 0).toNat := by
  obtain ⟨log,order,_⟩ := RepeatReads.finished (Job.checked ok)
  have valid := (RepeatReads.visit_iff log.launch _ _).mp visit
  have stop := valid.native.2.2 fail
  refine ⟨stop,by rw [Job.again,stop]; rfl,_,?_,rfl⟩
  obtain ⟨_,p,mem,nonce,_,_,word,_⟩ := valid.issued_probe log
  have found : packetInput p ∈ onlyIssues xs :=
    order.symm ▸ List.mem_map_of_mem mem
  let x : J × Visible := (j.c.header.key p.value,.word p.raw.toNat)
  have keep (ys : List Input) (v : Seen J) (h : packetInput p ∈ ys ∨ x ∈ v) :
      x ∈ feed j.c v ys := by
    induction ys generalizing v with
    | nil => exact h.resolve_left (by simp)
    | cons y ys ih =>
      rw [feed]
      apply ih
      rcases h with hit | seen
      · rcases List.mem_cons.mp hit with rfl | after
        · exact .inr List.mem_cons_self
        · exact .inl after
      · right
        cases y with
        | quiet => exact seen
        | issue => exact List.mem_cons_of_mem _ seen
  rw [RepeatReads.Visit.key,← nonce,← word]
  exact keep xs [] (.inl (List.mem_filter.mp found).1)


/-! Exact consumption rules for appending complete observations. -/
section Append
omit [DecidableEq J]
private theorem front (x y : Capture) : (x.add y).take x = x ∧ (x.add y).drop x = y := by
  simp only [Capture.take,Capture.drop,Capture.add,List.take_left,List.drop_left,and_self]

private theorem crop (os : List Op) (v : List Observation) (e : Nat) :
    body (os.map Observation.work ++ .event e :: v) = os := by
  induction os with
  | nil => rfl
  | cons o os ih => rw [List.map_cons,List.cons_append,body,ih]


theorem push_search {j : Job J} (cfg : j.c.deterministic = det)
    (turns : scan prev.length b 1 [] os = some xs)
    (pass : j.check os xs = true)
    (rest : read det hs (prev ++ [j]) (b+(j.block prev.length e os).obs.length)
      (e+2) t = some fs) :
    read det (.search j :: hs) prev b e ((j.block prev.length e os).add t)
      = some (j.frame xs :: fs) := by
  have slice : body ((j.block prev.length e os).add t).obs.tail = os := by
    simp only [Capture.add,Job.block,List.append_assoc,List.cons_append,List.tail_cons,crop]
  rw [read,slice,ite_eq_left ⟨(front _ _).1,cfg⟩,turns]
  simp only [Option.bind_eq_bind,Option.bind_some,pass,ite_true,(front _ _).2,rest]
  rfl

theorem push_again {j : Job J} {index : Nat} {v : RepeatReads.Visit}
    (prior : prev[index]? = some j) (ok : v.check j.l j.ns = true)
    (rest : read det hs prev (b+2) (e+1) t = some fs) :
    read det (.again index v :: hs) prev b e ((j.repeatBlock e v).add t)
      = some (j.again v ++ fs) := by
  rw [read,prior]
  simp only [Option.bind_eq_bind,Option.bind_some,ok,and_true]
  rw [ite_eq_left (front _ _).1]
  simp only [(front _ _).2,rest,Option.bind_some]
  rfl

theorem eof (det : Bool) (prev : List (Job J)) (b e : Nat) :
    read det [] prev b e .empty = some [] := by
  rw [read,ite_eq_left rfl]

end Append

namespace Control
open Worker (Key)
open RecordedChecks (cfg inputs row)

def unified : Job Key :=
  ⟨cfg,RecordedChecks.launch,[16],15,row,RecordedChecks.padded,
    RecordedChecks.reduced,RecordedChecks.last⟩

def ops (sid off : Nat) : List Op :=
  RecordedChecks.packets.zipIdx.flatMap fun z =>
    [.probe sid z.1,.complete (off + (2*z.2+1))]

/-- One public Unified export. The projection onto the three arrays is
reconstructed. The exported serial frame stream does not serialize the
private Start struct. -/
def primary : Capture :=
  let seed := List.ofFn RecordedChecks.seed
  ⟨[⟨seed,5,1,some 0,some 1⟩],
    [.verification seed 15 5,.search seed 5 [16] [some 15] 15],
    [.start 0] ++ (ops 0 0).map Observation.work ++
      [.event 0,.digest 0 (List.ofFn RecordedChecks.output),.event 1]⟩

private theorem done (a b : Nat) : unified.check (ops a b) inputs = true := by
  have same : packets (ops a b) = RecordedChecks.packets := by rfl
  have result : unified.done (ops a b) inputs = some row := by
    rw [Job.done,same]
    exact RecordedChecks.finished
  rw [Job.check,result]
  exact decide_eq_true rfl

theorem positive : check false [.search unified] primary = some [unified.frame inputs] := by
  have hit := push_search (j := unified) (det := false) (prev := []) (b := 0) (e := 0)
    (os := ops 0 0) (xs := inputs) rfl (by decide +kernel) (done 0 0) (eof false _ _ _)
  have head : primary = unified.block 0 0 (ops 0 0) := by decide +kernel
  have got : read false [.search unified] [] 0 0 primary = some [unified.frame inputs] := by
    rw [head]
    simpa only [List.length_nil,Capture.add,Capture.empty,List.append_nil] using hit
  exact Option.filter_eq_some_iff.mpr ⟨got,rfl⟩

theorem actual (d : RecordedChecks.Client K) :
    Evidence (RecordedChecks.base d) false [.search unified] primary [unified.frame inputs] := by
  apply sound _ positive
  intro j mem
  cases List.mem_singleton.mp mem
  exact ⟨RecordedChecks.bound d,rfl,RecordedChecks.seed_binding,rfl⟩

/-- The real event bytes (four u64s per row) and every issue packet are
checked against RecordedChecks. A separate IO comparison binds these
known bytes to files. -/
def serialWords : Observation → Words
  | .start _ => RecordedChecks.frame 0 5 1 0
  | .work (.probe _ p) => RecordedChecks.frame 2 p.index p.value p.value
  | .work (.complete id) => RecordedChecks.frame 3 id 0 0
  | .event 0 => RecordedChecks.frame 5 15 0 0
  | .digest .. => RecordedChecks.frame 6 0 0 0
  | .event _ => RecordedChecks.frame 7 15 0 0
  | _ => []

theorem bytes :
    primary.obs.flatMap serialWords = RecordedChecks.eventWords ∧
    ProbePacket.wire (packets (body primary.obs.tail)) = RecordedChecks.packetBytes ∧
    primary.obs.length = 36 ∧ primary.events.length = 2 ∧
      (unified.frame inputs).seen = RecordedChecks.history := by
  exact ⟨by decide +kernel,rfl,rfl,rfl,rfl⟩

theorem rejected :
    (check false [.search unified]
      {primary with obs := primary.obs.set 2 (.work (.complete 0))}).isNone = true ∧
    (check false [.search unified] {primary with obs := (primary.obs.set 34
      (.digest 1 (List.ofFn RecordedChecks.output)))}).isNone = true ∧
    (check false [.search unified] {primary with events := primary.events.reverse}).isNone = true ∧
    (check false [.search unified] {primary with starts := []}).isNone = true ∧
    (check false [.search unified] {primary with events := (primary.events.set 1
      (.search (List.ofFn RecordedChecks.seed) 5 [16] [none] 15))}).isNone = true := by
  decide +kernel


/-- Synthetic concatenation of the same launch twice. Both occurrences
use the same seed and winner. A verifier after the second report refers
back to the first search and advances once. -/
def visit : RepeatReads.Visit :=
  ⟨⟨.verifier,15,false,some ⟨.padded,RecordedChecks.padded,
    RecordedChecks.reduced,RecordedChecks.last⟩⟩,row⟩

def pairHints : List (Hint Key) := [.search unified,.search unified,.again 0 visit]

def twice :=
  primary.add ((unified.block 1 2 (ops 1 36)).add (unified.repeatBlock 4 visit))

def pairFrames :=
  unified.frame inputs :: unified.frame inputs :: unified.again visit

private theorem visit_ok : visit.check unified.l unified.ns = true := by
  have data := RepeatReads.finished RecordedChecks.finished
  apply (RepeatReads.visit_iff data.1.launch _ _).mpr
  exact ⟨by decide +kernel,data.2.2.1,fun d eq => by cases Option.some.inj eq; exact data.2.2.2.2⟩

theorem two_jobs : check false pairHints twice = some pairFrames := by
  let r := unified.repeatBlock 4 visit
  have endV : read false [.again 0 visit] [unified,unified] 72 4 r =
      some (unified.again visit) := by
    have tail := push_again (prev := [unified,unified]) (b := 72) (e := 4) (index := 0)
      (j := unified) rfl visit_ok (eof false _ _ _)
    simpa only [Capture.add,Capture.empty,List.append_nil] using tail
  have tail : read false [.search unified,.again 0 visit] [unified] 36 2
      ((unified.block 1 2 (ops 1 36)).add r) =
      some (unified.frame inputs :: unified.again visit) :=
    push_search (os := ops 1 36) rfl (by decide +kernel) (done 1 36) endV
  have head : primary = unified.block 0 0 (ops 0 0) := by decide +kernel
  have got : read false pairHints [] 0 0 twice = some pairFrames := by
    rw [twice,head]
    exact push_search (os := ops 0 0) rfl (by decide +kernel) (done 0 0) tail
  rw [check,got]
  exact Option.filter_eq_some_iff.mpr ⟨rfl,by decide +kernel⟩

theorem composed (d : RecordedChecks.Client K) :
    Recorded (RecordedChecks.base d) (policy pairFrames) 4 [] (views pairFrames)
      [.lookup,.lookup] ∧ Joined (policy pairFrames) 4 [] := by
  have src : sources (RecordedChecks.base d) pairHints := by
    intro j h
    simp [pairHints] at h
    subst j
    exact ⟨RecordedChecks.bound d,rfl,RecordedChecks.seed_binding,rfl⟩
  have result := sound src two_jobs
  exact ⟨result.observed,result.clean⟩

/-- One search shared by two concurrent workers. The first issue completes
second. Completion of another start or duplicate completion fails. -/
private def short (n : Nat) (p q : Packet) : List Op :=
  [.poll 1 0 0 Worker.sentinel,.poll 1 1 65536 Worker.sentinel,
    .probe 1 p,.probe 1 q,.complete (n+4),.publish 1 1 65536 Worker.sentinel,
    .complete (n+3),.publish 1 0 0 65536]

private def p0 : Packet := ⟨0,0,0,2,true⟩
private def p1 : Packet := ⟨1,65536,0,3,true⟩

private def dual (det : Bool) : Config Key :=
  (Worker.Pool.mk cfg.seed 2 det (fun _ => 0)).search .memory 2

private def race (det : Bool) (winner : Nat) :=
  match scan 1 36 1 [] (short 36 p0 p1) with
  | none => false
  | some ys => Worker.RecordedRun.accept (dual det) ys winner

/-- Worker and ticket controls only. The small words here are synthetic
and are not offered as checked hashes. -/
theorem delayed :
    race false 65536 = true ∧ race true 0 = true ∧ race false 0 = false ∧
    scan 1 36 1 [] (short 0 p0 p1) = none ∧
    scan 1 36 1 [] ((short 36 p0 p1).set 6 (.complete 40)) = none ∧
    scan 1 36 1 [] ((short 36 p0 p1).set 2 (.probe 0 p0)) = none ∧
    scan 1 36 1 [] (short 36 p0 p0) = none ∧
    scan 1 36 1 [] ((short 36 p0 p1).take 6) = none := by
  decide +kernel

end Control

#print axioms Op
#print axioms Observation
#print axioms StartRow
#print axioms Event
#print axioms Capture
#print axioms Pending
#print axioms pop
#print axioms pop_perm
#print axioms packets
#print axioms idle
#print axioms scan
#print axioms Projects
#print axioms projection
#print axioms issues
#print axioms completions
#print axioms Projects.balance
#print axioms issue_position
#print axioms distinct
#print axioms Projects.tickets
#print axioms Job
#print axioms Job.Linked
#print axioms Job.done
#print axioms Job.check
#print axioms Job.checked
#print axioms Job.accepted
#print axioms winner_bill
#print axioms Command
#print axioms Command.stage
#print axioms Command.starts
#print axioms Frame
#print axioms Frame.Good
#print axioms Job.frame
#print axioms Job.good
#print axioms Job.again
#print axioms Job.again_good
#print axioms previous
#print axioms Frame.word
#print axioms unlock
#print axioms Command.allowed
#print axioms caller
#print axioms admitted
#print axioms views
#print axioms charges
#print axioms policy
#print axioms bound
#print axioms joined
#print axioms recorded
#print axioms prepare
#print axioms Hint
#print axioms sources
#print axioms Capture.empty
#print axioms Capture.add
#print axioms Capture.take
#print axioms Capture.drop
#print axioms Capture.split
#print axioms body
#print axioms passing
#print axioms Job.seedWords
#print axioms Job.report
#print axioms Job.block
#print axioms Job.repeatBlock
#print axioms read
#print axioms check
#print axioms Flat
#print axioms flat
#print axioms ready
#print axioms Flat.good
#print axioms bills
#print axioms Flat.starts
#print axioms Evidence
#print axioms sound
#print axioms histories
#print axioms release
#print axioms Projects.origin
#print axioms Projects.issue
#print axioms checked_report
#print axioms Attached
#print axioms Flat.attached
#print axioms physical
#print axioms tag
#print axioms linked
#print axioms validate
#print axioms validated
#print axioms failed
#print axioms push_search
#print axioms push_again
#print axioms eof
#print axioms Control.unified
#print axioms Control.ops
#print axioms Control.primary
#print axioms Control.positive
#print axioms Control.actual
#print axioms Control.serialWords
#print axioms Control.bytes
#print axioms Control.rejected
#print axioms Control.visit
#print axioms Control.pairHints
#print axioms Control.twice
#print axioms Control.pairFrames
#print axioms Control.two_jobs
#print axioms Control.composed
#print axioms Control.delayed
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.Observed
