import NativeWorkAppDenseMixedRetry
import NativeWorkAppDenseDrawPosted
import NativeWorkAppDenseCorrespond
import NativeWorkAppDenseMixTrace
import NativeWorkAppDenseFrameRecord
import NativeWorkAppDenseFrameJoined
import NativeWorkAppDenseWorkerJoin
import NativeWorkAppDenseWorkerStop

/-!
Fifth (21-bit) deterministic two-lane search in the mixed caller.

The online theorem quantifies over tables and selectors. The separate
a posteriori replay uses only the erased lane/ticket choices. Existence
of that replay says nothing about independence of the recorded schedule.

The cut is Verification 8. The full answer and Search 9 belong to
the continuation, even on a concrete successful execution.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseParallelFifth
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation Op)
open ProbePacket (Packet)
open DenseWorkers (Pool Job Lane State)
open DenseDispatch (Oracle Input Command Public Plan input concrete key)
open DenseDriver (Choice Node Signal Exposure summary)
open DenseMix (Notice Frame Policy Instruction publicSignal)
open DenseMixTrace (posted)
open DenseNotices (hide)
open DenseEnabled (choices)
open DenseRank (rank)
open DenseLocks (Safe)
open DenseDrawBoot (continueWith)
open DenseMixedRetry (pay)
open DenseWinners (winner)
open DenseWhir (Fold)
open DenseReceived (Verified Session)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete
attribute [local irreducible] DenseCascade.program DenseAbsorbs.plan DenseMix.run
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done
attribute [local irreducible] DenseFramePath.pre DenseFramePath.request

variable {m : Nat} {H : Oracle} {c : Input} {p u : Pool} {t last : Nat}
variable {hs : List Notice} {ns : List Signal} {os : List Observation}
variable {es : List Exposure} {js : List Job} {j : Job}
variable {cmd : Command} {v : Plan} {f : Frame}

/-- The worker clock excludes intervening ordinary calls. -/
def tick : List Notice → Nat
  | [] => 0
  | .regular _ _ :: xs => tick xs
  | .worker _ :: xs => tick xs + 1

def reports : List Notice → Nat
  | [] => 0
  | .worker (.report _) :: xs => reports xs + 1
  | _ :: xs => reports xs

/-- The newest uninterrupted worker segment is rebuilt from public
notices. The result of an outstanding probe is always blank. -/
def view : List Notice → Option (Input × Nat × Pool)
  | .worker (.launch a) :: xs => some (a,tick xs + 1,a.initial)
  | .worker (.worker x) :: xs => do
      let (a,i,s) ← view xs
      let y ← DenseNotices.receive a i s x
      return (a,i+1,y)
  | _ => none

def push (x : Public) (xs : List Notice) :=
  publicSignal (.worker x) :: xs

theorem reports_push (x : Public) (xs : List Notice) :
    reports (push x xs) = reports xs := by
  cases x <;> rfl

theorem view_push (x : Public) (seen : view hs = some (c,t,hide p)) :
    view (push x hs) =
      (DenseNotices.receive c t (hide p) x).bind (fun y => some (c,t+1,y)) := by
  have expand : view (push x hs) = (do
      let (a,i,s) ← view hs
      let y ← DenseNotices.receive a i s x
      return (a,i+1,y)) := by cases x <;> rfl
  rw [expand,seen]; rfl

/-- Canonicalize the eight words exactly as DenseWorkers.jobs does. -/
def spec (a : Seed) : Input := ⟨⟨(List.ofFn a.get).toArray⟩,21⟩

theorem spec_words (a : Seed) : (spec a).seed.get = a.get :=
  GkrReads.seed_get a.get

theorem spec_key (a : Seed) (n : Nat) :
    key (spec a) n =
      List.ofFn a.get ++ [DenseDispatch.low n,DenseDispatch.high n] := by
  change List.ofFn (spec a).seed.get ++ _ = _
  rw [spec_words]

/-- A preference can name a lane operation or a pending ticket.
An unavailable preference falls back to the first enabled operation.
The fallback never discards a busy or offering lane. -/
def turn (wanted : Option Command) (xs : List Command) : Choice :=
  match wanted with
  | none => DenseCaller.choose 0 xs
  | some a => if a ∈ xs then .worker a else DenseCaller.choose 0 xs

theorem turn_empty (wanted : Option Command) : turn wanted [] = .join := by
  cases wanted <;> simp [turn,DenseCaller.choose]

theorem turn_enabled (wanted : Option Command) {xs : List Command} (ne : xs ≠ []) :
    ∃ a ∈ xs, turn wanted xs = .worker a := by
  cases wanted with
  | none => exact DenseCaller.chooses 0 ne
  | some a =>
    by_cases yes : a ∈ xs
    · exact ⟨a,yes,ite_eq_left yes⟩
    · rw [turn,ite_eq_right yes]
      exact DenseCaller.chooses 0 ne

structure Route (m : Nat) where
  prior : Policy m
  offer : List Notice → Option Seed
  select : List Notice → Nat → Pool → Option Command

def Route.policy (r : Route m) : Policy m := fun xs =>
  if reports xs = 4 then
    match view xs with
    | some (_,i,s) => .worker (turn (r.select xs i s) (choices s.lanes))
    | none =>
      match r.offer xs with
      | some a => .worker (.launch (spec a))
      | none => r.prior xs
  else r.prior xs

variable {r : Route m} {a : Seed}

/-- A public handoff. No endpoint, event rows or table are inputs. -/
structure Ready (r : Route m) (f : Frame) (a : Seed) : Prop where
  idle : f.cursor = ⟨tick f.history,4,.idle⟩
  live : f.live = true
  four : reports f.history = 4
  clear : view f.history = none
  offered : r.offer f.history = some a

theorem launch_choice (h : Ready r f a) :
    r.policy f.history = .worker (.launch (spec a)) := by
  simp only [Route.policy,h.four,↓reduceIte,h.clear,h.offered]

def decision (r : Route m) (xs : List Notice) (i : Nat) (s : Pool) :=
  turn (r.select xs i (hide s)) (choices s.lanes)

theorem decision_eq (r : Route m) (four : reports hs = 4)
    (seen : view hs = some (c,t,hide p)) :
    r.policy hs = .worker (decision r hs t p) := by
  simp only [Route.policy,four,↓reduceIte,seen,decision,hide,DenseEnabled.masked]

/-- Refinement of Segment with a local scheduling check at every turn. -/
inductive Walk (r : Route m) (H : Oracle) (c : Input) :
    List Notice → Nat → Pool → List Signal → List Observation →
      List Exposure → Nat → Pool → Prop where
  | done {xs : List Notice} {i : Nat} {s : Pool}
      (stop : DenseDriver.close c s = true) :
      Walk r H c xs i s [] [] [] i s
  | more {xs : List Notice} {i k : Nat} {s z : Pool} {b : Command} {w : Plan}
      {signals : List Signal} {records : List Observation} {reads : List Exposure}
      (chosen : decision r xs i s = .worker b)
      (step : DenseDispatch.dispatch c 4 i s b = some w)
      (tail : Walk r H c (push w.visible xs) (i+1) (w.action.run H).pool
        signals records reads k z) :
      Walk r H c xs i s (.worker w.visible :: signals)
        (.work (w.action.run H).op :: records)
        ((DenseDriver.worker ⟨i,4,.live c s⟩ c w).see H ++ reads) k z

theorem segment (h : Walk r H c hs t p ns os es last u) :
    DenseCaller.Segment H c 4 t p ns os es last u := by
  induction h with
  | done stop => exact .done stop
  | more _ step _ ih => exact .more step ih

theorem progress (r : Route m) (H : Oracle) (multi : 16 < c.bits)
    (xs : List Notice) (safe : Safe c t p) (fuel : Nat) (enough : rank c p ≤ fuel) :
    ∃ signals records reads k z, Walk r H c xs t p signals records reads k z := by
  induction fuel generalizing xs t p with
  | zero =>
    by_cases empty : choices p.lanes = []
    · exact ⟨[],[],[],t,p,.done ((DenseEnabled.join safe multi).mpr empty)⟩
    obtain ⟨b,h,_⟩ := turn_enabled (r.select xs t (hide p)) empty
    obtain ⟨w,step⟩ := DenseEnabled.legal safe 4 h
    have := DenseRank.decreases H multi safe step
    omega
  | succ k ih =>
    by_cases empty : choices p.lanes = []
    · exact ⟨[],[],[],t,p,.done ((DenseEnabled.join safe multi).mpr empty)⟩
    obtain ⟨b,h,go⟩ := turn_enabled (r.select xs t (hide p)) empty
    obtain ⟨w,step⟩ := DenseEnabled.legal safe 4 h
    have := DenseRank.decreases H multi safe step
    obtain ⟨signals,records,reads,i,z,tail⟩ :=
      ih (push w.visible xs) (DenseLocks.advance H safe step) (by omega)
    exact ⟨_,_,_,i,z,.more go step tail⟩

def afterTurn (H : Oracle) (c : Input) (t : Nat) (f : Frame) (v : Plan) : Frame :=
  let y := v.action.run H
  ⟨⟨t+1,4,.live c y.pool⟩,push v.visible f.history,
   f.records ++ [.work y.op],f.other,true⟩

theorem worker_next (cur : f.cursor = ⟨t,4,.live c p⟩)
    (step : DenseDispatch.dispatch c 4 t p cmd = some v) :
    DenseDriver.next f.cursor (.worker cmd) =
      some (DenseDriver.worker ⟨t,4,.live c p⟩ c v) := by
  simp only [cur,DenseDriver.next,step,Option.map_some]

theorem worker_frame (H : Oracle) (f : Frame) (c : Input) (p : Pool)
    (t : Nat) (v : Plan) :
    continueWith H f (DenseDriver.worker ⟨t,4,.live c p⟩ c v) =
      afterTurn H c t f v := by
  rw [continueWith,DenseDriver.worker_step]
  rfl

def closed (c : Input) (f : Frame) (ns : List Signal) (os : List Observation)
    (last : Nat) (u : Pool) : Frame :=
  ⟨⟨last+1,4,.verify (summary c u)⟩,
    .worker (.join u.best) :: ((ns.map publicSignal).reverse ++ f.history),
    (f.records ++ os) ++ [.event 8],f.other,true⟩

theorem walk_run (h : Walk r H c hs t p ns os es last u) (multi : 16 < c.bits)
    : Safe c t p → reports hs = 4 → view hs = some (c,t,hide p) →
    ∀ f : Frame, f.history = hs → f.cursor = ⟨t,4,.live c p⟩ → f.live = true →
    ∀ fuel : Nat, rank c p + 1 ≤ fuel →
    DenseMix.run r.policy fuel f H = ⟨closed c f ns os last u,es⟩ := by
  induction h with
  | @done xs i s stop =>
    intro safe four seen f hist cur live fuel enough
    cases fuel with
    | zero => omega
    | succ k =>
      have go : DenseMix.proceed f = true := by
        rw [DenseMix.proceed,cur,live]; rfl
      have cmd : r.policy f.history = .worker .join := by
        rw [hist,decision_eq r four seen,decision,(DenseEnabled.join safe multi).mp stop,
          turn_empty]
      let y : Node := .skip ⟨⟨i+1,4,.verify (summary c s)⟩,.join s.best,.event 8⟩
      have nxt : DenseDriver.next f.cursor .join = some y := by
        simp only [cur,DenseDriver.next,stop,guard,Bind.bind,pure]
        rfl
      have atEnd : DenseMix.atJoin (continueWith H f y).cursor = true := rfl
      rw [DenseDrawBoot.step H k go cmd nxt,DenseMixStop.stopped _ _ _ atEnd]
      simp only [closed,List.map_nil,List.reverse_nil,List.nil_append,List.append_nil]; rfl
  | @more xs i k s z b w signals records reads chosen step _ ih =>
    intro safe four seen f hist cur live fuel enough
    cases fuel with
    | zero => omega
    | succ n =>
      have go : DenseMix.proceed f = true := by
        rw [DenseMix.proceed,cur,live]; rfl
      have act : r.policy f.history = .worker (.worker b) := by
        rw [hist,decision_eq r four seen,chosen]
      have newView : view (push w.visible xs) =
          some (c,i+1,hide (w.action.run H).pool) := by
        rw [view_push _ seen,DenseNotices.receive_step H step]; rfl
      have dec := DenseRank.decreases H multi safe step
      have tail := ih (DenseLocks.advance H safe step)
        ((reports_push w.visible xs).trans four) newView
        (afterTurn H c i f w) (congrArg (push w.visible) hist) rfl rfl n (by omega)
      rw [DenseDrawBoot.step H n go act (worker_next cur step),worker_frame,tail]
      simp only [closed,afterTurn,push,List.map_cons,List.reverse_cons,
        List.append_assoc,List.cons_append,List.nil_append]

def opening (f : Frame) (c : Input) : Frame :=
  ⟨⟨tick f.history+1,4,.live c c.initial⟩,
    .worker (.launch c) :: f.history,f.records ++ [.start 4],f.other,true⟩

def launchNode (i : Nat) (c : Input) : Node :=
  .skip ⟨⟨i+1,4,.live c c.initial⟩,.launch c,.start 4⟩

theorem launch_next (h : Ready r f a) :
    DenseDriver.next f.cursor (.launch (spec a)) =
      some (launchNode (tick f.history) (spec a)) := by
  rw [h.idle]; rfl

def fuel := DenseRank.cost + 2

theorem budget :
    DenseRank.cap = 9223372036854710272 ∧
    2 * DenseRank.cap + 131070 = NativeWorkSchedule.limit ∧
    fuel = 36893769622395551746 := by
  obtain ⟨x,y,z⟩ := DenseRank.constants
  exact ⟨x,y,by decide +kernel⟩

abbrev Started (r : Route m) (H : Oracle) (f : Frame) (c : Input)
    (ns : List Signal) (os : List Observation) (es : List Exposure)
    (last : Nat) (u : Pool) :=
  Walk r H c (opening f c).history (tick f.history+1) c.initial ns os es last u

theorem run_from (ready : Ready r f a)
    (path : Started r H f (spec a) ns os es last u)
    (n : Nat) (bound : fuel ≤ n) :
    DenseMix.run r.policy n f H =
      ⟨closed (spec a) (opening f (spec a)) ns os last u,es⟩ := by
  cases n with
  | zero => unfold fuel at bound; omega
  | succ k =>
    have go : DenseMix.proceed f = true := by
      rw [DenseMix.proceed,ready.idle,ready.live]; rfl
    have multi : 16 < (spec a).bits := (by decide : 16 < 21)
    have enough : rank (spec a) (spec a).initial + 1 ≤ k := by
      rw [DenseRank.initial multi]
      unfold fuel at bound
      omega
    have see : view (opening f (spec a)).history =
        some (spec a,tick f.history+1,hide (spec a).initial) := by
      rw [DenseNotices.initial]; rfl
    have tail := walk_run path multi (DenseLocks.start _ _) ready.four see
      (opening f (spec a)) rfl rfl rfl k enough
    exact (DenseDrawBoot.step H k go (launch_choice ready) (launch_next ready)).trans
      (congrArg (pay []) tail)

theorem paid (multi : 16 < c.bits) (path : Started r H f c ns os es last u) :
    DenseBill.Account H c (u.lanes.map Lane.count) es ∧
    DenseMinimum.ResultOK H c es u.best ∧
    (DenseExposure.seen (es ++ [.full (key c u.best) (H (key c u.best))])).card =
      DenseBill.cost (u.lanes.map Lane.count) u.best := by
  have seg := segment path
  have cost := DenseBill.tally seg
  have result := DenseMinimum.closed (es := es) multi seg
    (DenseLocks.start _ _) (DenseMinimum.initial _ _ _) (fun _ h => h)
  exact ⟨cost,result,DenseBill.support cost result⟩

/-- Full-domain producer. A hit on one worker does not cancel an
outstanding issue, a block already admitted, or a later publication.
Exhaustion is included. The verification request is still unread. -/
theorem all_tables (ready : Ready r f a) (H : Oracle) :
    ∃ signals records reads k z,
      Started r H f (spec a) signals records reads k z ∧
      (∀ n, fuel ≤ n → DenseMix.run r.policy n f H =
        ⟨closed (spec a) (opening f (spec a)) signals records k z,reads⟩) ∧
      DenseBill.Account H (spec a) (z.lanes.map Lane.count) reads ∧
      DenseMinimum.ResultOK H (spec a) reads z.best ∧
      (DenseExposure.seen (reads ++
        [.full (key (spec a) z.best) (H (key (spec a) z.best))])).card =
        DenseBill.cost (z.lanes.map Lane.count) z.best := by
  have multi : 16 < (spec a).bits := (by decide : 16 < 21)
  obtain ⟨ss,rows,log,i,s,h⟩ := progress r H multi (opening f (spec a)).history
    (DenseLocks.start (spec a) (tick f.history+1)) DenseRank.cost
    (DenseRank.initial multi).le
  exact ⟨ss,rows,log,i,s,h,run_from ready h,paid (f := f) multi h⟩

/-- The current driver can perform this read, but run stops before it.
The next state includes rejection, including a failing sentinel check. -/
theorem verification (c : Input) (f : Frame) (ns : List Signal)
    (os : List Observation) (k : Nat) (s : Pool) (H : Oracle) :
    let x := (closed c f ns os k s).cursor
    let d := H (key c s.best)
    let w := List.ofFn d
    ∃ node, DenseDriver.next x .digest = some node ∧
      node.see H = [.full (key c s.best) d] ∧
      node.run H =
        ⟨⟨k+2,4,if HashRead.passes (d 0) c.bits then .publish (summary c s) w
          else .rejected⟩,.digest w,.digest 8 w⟩ := by
  intro x d w
  exact ⟨.verify (key c s.best) (DenseDriver.digest x (summary c s)),rfl,rfl,rfl⟩

/-- Local public agreement up to the handoff suffices. In particular
the prelude need not have the same length on different tables. -/
def Earlier (r : Route m) (H : Oracle) : Nat → Frame → Prop
  | 0,_ => True
  | i+1,x =>
    (reports x.history ≠ 4 ∨ (view x.history = none ∧ r.offer x.history = none)) ∧
    Earlier r H i (DenseMix.advance x (r.prior x.history) H).value

theorem splice (r : Route m) (H : Oracle) (j k : Nat) (f : Frame)
    (before : Earlier r H j f)
    (go : DenseMix.proceed (DenseMix.run r.prior j f H).value = true) :
    DenseMix.run r.policy (k+j) f H =
      pay (DenseMix.run r.prior j f H).log
        (DenseMix.run r.policy k (DenseMix.run r.prior j f H).value H) := by
  induction j generalizing f with
  | zero => rw [DenseMix.run]; rfl
  | succ j ih =>
    have live := DenseMixedRetry.initial_live r.prior (j+1) f H go
    rw [Earlier] at before
    obtain ⟨first,rest⟩ := before
    have eq : r.policy f.history = r.prior f.history := by
      rcases first with ne | ⟨empty,no⟩
      · rw [Route.policy,ite_eq_right ne]
      · by_cases four : reports f.history = 4
        · simp only [Route.policy,four,↓reduceIte,empty,no]
        · rw [Route.policy,ite_eq_right four]
    rw [DenseMixedRetry.next_frame _ _ _ _ live] at go ⊢
    let d := DenseMix.advance f (r.prior f.history) H
    change DenseMix.proceed (DenseMix.run r.prior j d.value H).value = true at go
    have tail := ih d.value rest go
    rw [Nat.add_succ,DenseMixedRetry.next_frame _ _ _ _ live,eq]
    change pay d.log (DenseMix.run r.policy (k+j) d.value H) = _
    rw [tail,DenseMixedRetry.pay_pay]
    rfl

theorem from_boot (r : Route m) (H : Oracle) (j bound : Nat)
    (before : Earlier r H j DenseMix.boot)
    (ready : Ready r (DenseMix.run r.prior j DenseMix.boot H).value a)
    (room : j + fuel ≤ bound) :
    let x := DenseMix.run r.prior j DenseMix.boot H
    ∃ signals records reads k z,
      Started r H x.value (spec a) signals records reads k z ∧
      DenseMix.run r.policy bound DenseMix.boot H =
        ⟨closed (spec a) (opening x.value (spec a)) signals records k z,x.log ++ reads⟩ ∧
      DenseBill.Account H (spec a) (z.lanes.map Lane.count) reads ∧
      DenseMinimum.ResultOK H (spec a) reads z.best := by
  intro x
  have go : DenseMix.proceed x.value = true := by
    change DenseMix.proceed (DenseMix.run r.prior j DenseMix.boot H).value = true
    rw [DenseMix.proceed,ready.idle,ready.live]; rfl
  obtain ⟨ss,rows,log,i,s,path,run,cost,out,_⟩ := all_tables ready H
  refine ⟨ss,rows,log,i,s,path,?_,cost,out⟩
  have split := splice r H j (bound-j) DenseMix.boot before go
  rw [show bound-j+j = bound by omega,run (bound-j) (by omega)] at split
  exact split

/-! The concrete direction starts at checked physical rows. -/

def rows (ops : List Op) := ops.map Observation.work

def scan (j : Job) : Nat → Pool → List Op → Option Pool
  | _,s,[] => if j.matches s then some s else none
  | i,s,o::tail => (DenseWorkers.move j 4 i s o).bind fun z => scan j (i+1) z tail

variable {ops : List Op}

theorem scan_close (ok : scan j t p ops = some u) : j.matches u = true := by
  induction ops generalizing t p with
  | nil =>
    rw [scan] at ok
    split at ok <;> try contradiction
    cases ok
    assumption
  | cons o ops ih =>
    rw [scan,Option.bind_eq_some_iff] at ok
    obtain ⟨s,_,h⟩ := ok
    exact ih h

theorem matched (multi : 16 < j.key.bits) (ok : j.matches u = true) :
    DenseDriver.close (input j) u = true ∧
    summary (input j) u = DenseControl.report j ∧
    u.lanes.map Lane.count = j.lengths ∧ u.lanes.map Lane.hit = j.passing ∧
    u.best = winner j ∧ u.pending = [] := by
  simp only [Job.matches,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨idle,done⟩,ns⟩,ps⟩,best⟩ := ok
  change u.best = winner j at best
  refine ⟨?_,?_,ns,ps,best,List.isEmpty_iff.mp idle⟩
  · have w : 16 < (input j).bits := multi
    simp only [DenseDriver.close,idle,done,w,decide_true,Bool.true_or,Bool.and_true]
  · simp only [summary,DenseControl.report,ns,ps,best]

/-- This checks one public decision per actual turn. No equality of
private words, guesses of passing nonces, or final lengths are used
to select a command. -/
def Selects (r : Route m) (j : Job) :
    List Notice → Nat → Pool → List Op → Prop
  | _,_,_,[] => True
  | xs,i,s,o::tail =>
    decision r xs i s = .worker (DenseDispatch.forget o) ∧
    ∀ w, DenseDispatch.dispatch (input j) 4 i s (DenseDispatch.forget o) = some w →
      Selects r j (push w.visible xs) (i+1) (w.action.run concrete).pool tail

/-- This instance witnesses single-trace replay only. -/
def replay (r : Route m) (start : Nat) (cmds : List Command) : Route m :=
  {r with select := fun _ i _ => cmds[i-start]?}

theorem replay_selects (ok : scan j t p ops = some u)
    (r : Route m) (xs : List Notice) (start : Nat) (cmds : List Command)
    (matchAt : ∀ k o, ops[k]? = some o → cmds[t+k-start]? = some (DenseDispatch.forget o)) :
    Selects (replay r start cmds) j xs t p ops := by
  induction ops generalizing t p xs with
  | nil => exact True.intro
  | cons o tail ih =>
    rw [scan,Option.bind_eq_some_iff] at ok
    obtain ⟨s,mv,next⟩ := ok
    obtain ⟨w,step,result⟩ := DenseDispatch.reconstruct mv
    have eligible := DenseEnabled.selected step
    rw [Selects]
    constructor
    · have here : cmds[t-start]? = some (DenseDispatch.forget o) := matchAt 0 o rfl
      simp only [decision,replay,here,turn,eligible,↓reduceIte]
    · intro v h
      have eq := Option.some.inj (h.symm.trans step)
      subst v
      rw [result]
      apply ih (xs := push w.visible xs) next
      intro k x pos
      rw [show t+1+k-start = t+(k+1)-start by omega]
      exact matchAt (k+1) x pos

theorem replay_exists (ok : scan j t p ops = some u) (r : Route m) (xs : List Notice) :
    Selects (replay r t (ops.map DenseDispatch.forget)) j xs t p ops := by
  apply replay_selects ok
  intro k o pos
  rw [show t+k-t = k by omega,List.getElem?_map,pos]; rfl

/-- Recover every plan and its concrete result from the physical
check. The exposure list has the same order as issues, even when
completion order differs. -/
theorem reconstruct (pos : js[4]? = some j) (multi : 16 < j.key.bits)
    (ok : scan j t p ops = some u) (sel : Selects r j hs t p ops) :
    ∃ signals, Walk r concrete (input j) hs t p signals (rows ops)
      ((rows ops).flatMap (DenseControl.bill js)) (t+ops.length) u := by
  induction ops generalizing t p hs with
  | nil =>
    rw [scan] at ok
    split at ok <;> try contradiction
    rename_i valid
    cases ok
    exact ⟨[],.done (matched multi valid).1⟩
  | cons o tail ih =>
    rw [scan,Option.bind_eq_some_iff] at ok
    obtain ⟨s,mv,next⟩ := ok
    obtain ⟨w,step,result⟩ := DenseDispatch.reconstruct mv
    rw [Selects] at sel
    have recSel := sel.2 w step
    rw [result] at recSel
    obtain ⟨ss,h⟩ := ih next recSel
    have same : (w.action.run concrete).pool = s := congrArg DenseDispatch.Update.pool result
    rw [← same] at h
    have all := Walk.more sel.1 step h
    rw [DenseControl.charged pos mv step] at all
    have op : (w.action.run concrete).op = o := congrArg DenseDispatch.Update.op result
    rw [op,show t+1+tail.length = t+(tail.length+1) by omega] at all
    exact ⟨_,all⟩


def tailRows (ops : List Op) : List DenseMixTrace.Row :=
  (rows ops).map DenseMixTrace.Row.worker ++ [.worker (.event 8)]

def fifthRows (ops : List Op) : List DenseMixTrace.Row :=
  .worker (.start 4) :: tailRows ops

theorem posts_body (multi : 16 < j.key.bits)
    (ok : scan j t p ops = some u)
    (safe : Safe (input j) t p)
    (f : Frame) (cur : f.cursor = ⟨t,4,.live (input j) p⟩)
    (four : reports f.history = 4)
    (seen : view f.history = some (input j,t,hide p))
    (sel : Selects r j f.history t p ops) :
    posted r.policy js (tailRows ops) f := by
  induction ops generalizing t p f with
  | nil =>
    have done : j.matches p = true := by
      by_contra h
      rw [scan,ite_eq_right h] at ok
      contradiction
    have empty := (DenseEnabled.join safe multi).mp (matched multi done).1
    have go : r.policy f.history = .worker .join := by
      rw [decision_eq r four seen,decision,empty,turn_empty]
    change posted r.policy js [.worker (.event 8)] f
    rw [posted,go]
    exact ⟨rfl,True.intro⟩
  | cons o tail ih =>
    rw [scan,Option.bind_eq_some_iff] at ok
    obtain ⟨s,mv,next⟩ := ok
    obtain ⟨w,step,result⟩ := DenseDispatch.reconstruct mv
    rw [Selects] at sel
    have go : r.policy f.history = .worker (.worker (DenseDispatch.forget o)) := by
      rw [decision_eq r four seen,sel.1]
    change posted r.policy js (.worker (.work o) :: tailRows tail) f
    rw [DenseDrawPosted.worker_iff (f := f) (p := r.policy) (worker_next cur step)
      rfl go,worker_frame]
    refine ⟨rfl,?_⟩
    have eq : (w.action.run concrete).pool = s := congrArg DenseDispatch.Update.pool result
    rw [← eq] at next
    apply ih (f := afterTurn concrete (input j) t f w) next
      (DenseLocks.advance concrete safe step) rfl
    · exact (reports_push w.visible f.history).trans four
    · change view (push w.visible f.history) = _
      rw [view_push _ seen,DenseNotices.receive_step concrete step]; rfl
    · exact sel.2 w step

/-- This discharges the existing posted predicate for all the rows
from Start 4 through Event 8. No hypotheses about the other 31 jobs. -/
theorem posts (pos : js[4]? = some j) (ready : Ready r f a)
    (cfg : input j = spec a)
    (ok : scan j (tick f.history+1) (input j).initial ops = some u)
    (sel : Selects r j (opening f (input j)).history (tick f.history+1)
      (input j).initial ops) :
    posted r.policy js (fifthRows ops) f := by
  have multi : 16 < j.key.bits := by
    change 16 < (input j).bits
    rw [cfg]
    exact (by decide : 16 < 21)
  have four : reports (opening f (input j)).history = 4 := ready.four
  have seen : view (opening f (input j)).history =
      some (input j,tick f.history+1,hide (input j).initial) := by
    rw [DenseNotices.initial]; rfl
  have tail := posts_body (js := js) multi ok (DenseLocks.start _ _)
    (opening f (input j)) rfl four seen sel
  rw [fifthRows,DenseDrawPosted.worker_iff (f := f) (p := r.policy)
    (launch_next ready) rfl (launch_choice ready)]
  constructor
  · rw [DenseControl.erase,List.getElem?_map,pos,Option.map_some,cfg]; rfl
  · rw [cfg] at tail
    exact tail

theorem origins (ok : scan j t p ops = some u)
    (source : DenseWinners.Origin os 4 p) (incl : ∀ o ∈ ops, Observation.work o ∈ os) :
    DenseWinners.Hits os 4 j := by
  induction ops generalizing t p with
  | nil =>
    have done : j.matches p = true := by
      by_contra h
      rw [scan,ite_eq_right h] at ok
      contradiction
    exact DenseWinners.closing source done
  | cons o ops ih =>
    rw [scan,Option.bind_eq_some_iff] at ok
    obtain ⟨s,mv,tail⟩ := ok
    exact ih tail (DenseWinners.keep source (incl o List.mem_cons_self) mv)
      (fun x hx => incl x (List.mem_cons_of_mem _ hx))

/-- Packet-valued conservation retains the identity of a losing or
late completion even when its raw word equals another packet's. -/
theorem balance (ok : scan j t p ops = some u) :
    ∃ out : Observed.Pending,
      out.map Prod.fst = (rows ops).flatMap DenseWorkers.finishedAt ∧
      (DenseWorkers.tickets t (rows ops) ++ p.pending).Perm (out ++ u.pending) := by
  induction ops generalizing t p with
  | nil =>
    rw [scan] at ok
    split at ok <;> try contradiction
    cases ok
    exact ⟨[],rfl,List.Perm.refl _⟩
  | cons o ops ih =>
    rw [scan,Option.bind_eq_some_iff] at ok
    obtain ⟨s,mv,tail⟩ := ok
    obtain ⟨x,tx,bx⟩ := DenseWorkers.move_pending mv
    obtain ⟨y,ty,by'⟩ := ih tail
    refine ⟨x++y,?_,?_⟩
    · rw [List.map_append,tx,ty]; rfl
    · change (DenseWorkers.tickets t (.work o :: rows ops) ++ p.pending).Perm _
      rw [DenseWorkers.tickets,List.append_assoc,List.append_assoc]
      have swap := (List.perm_append_comm (l₁ := DenseWorkers.posted t (.work o))
        (l₂ := DenseWorkers.tickets (t+1) (rows ops))).append_right p.pending
      rw [List.append_assoc,List.append_assoc] at swap
      refine swap.trans ((bx.append_left _).trans ?_)
      have swap' := (List.perm_append_comm (l₁ := DenseWorkers.tickets (t+1) (rows ops))
        (l₂ := x)).append_right s.pending
      rw [List.append_assoc,List.append_assoc] at swap'
      exact swap'.trans (by'.append_left x)

def bill (js : List Job) (ops : List Op) := (rows ops).flatMap (DenseControl.bill js)

structure Delivered (r : Route m) (f : Frame) (js : List Job) (j : Job)
    (ops : List Op) : Prop where
  requested : posted r.policy js (fifthRows ops) f
  run : ∀ n, fuel ≤ n →
    let z := DenseMix.run r.policy n f concrete
    z.value.cursor = ⟨tick f.history+1+ops.length+1,4,.verify (DenseControl.report j)⟩ ∧
    z.value.history.head? = some (.worker (.join (winner j))) ∧
    z.value.live = true ∧ z.value.other = f.other ∧
    z.value.records = ((f.records ++ [.start 4]) ++ rows ops) ++ [.event 8] ∧
    z.log = bill js ops
  account : DenseBill.Account concrete (input j) j.lengths (bill js ops)
  minimum : DenseMinimum.ResultOK concrete (input j) (bill js ops) (winner j)
  hits : DenseWinners.Hits (rows ops) 4 j
  matchedTickets : (DenseWorkers.tickets (tick f.history+1) (rows ops) |>.map Prod.fst).Perm
    ((rows ops).flatMap DenseWorkers.finishedAt)
  distinct : (DenseWorkers.tickets (tick f.history+1) (rows ops) |>.map Prod.fst).Nodup

theorem deliver (pos : js[4]? = some j) (ready : Ready r f a)
    (cfg : input j = spec a)
    (ok : scan j (tick f.history+1) (input j).initial ops = some u)
    (sel : Selects r j (opening f (input j)).history (tick f.history+1)
      (input j).initial ops) :
    Delivered r f js j ops := by
  have multi : 16 < j.key.bits := by
    change 16 < (input j).bits
    rw [cfg]
    exact (by decide : 16 < 21)
  obtain ⟨signals,path⟩ := reconstruct pos multi ok sel
  have begun : Started r concrete f (input j) signals (rows ops)
      (bill js ops) (tick f.history+1+ops.length) u := path
  obtain ⟨_,rep,ns,_,best,empty⟩ := matched multi (scan_close ok)
  obtain ⟨cost,out,_⟩ := paid (c := input j) multi begun
  rw [ns] at cost
  rw [best] at out
  obtain ⟨packets,finished,perm⟩ := balance ok
  have idle : (input j).initial.pending = [] := rfl
  rw [idle,empty,List.append_nil,List.append_nil] at perm
  refine ⟨posts pos ready cfg ok sel,?_,cost,out,?_,?_,(DenseWorkers.tickets_distinct _ _).1⟩
  · intro n enough z
    rw [cfg] at begun rep
    have eq := run_from ready begun n enough
    dsimp only [z]
    rw [eq]
    exact ⟨congrArg (fun x => DenseDriver.Cursor.mk (tick f.history+1+ops.length+1)
      4 (.verify x)) rep,congrArg (fun i => some (Notice.worker (.join i))) best,
      rfl,rfl,rfl,rfl⟩
  · exact origins ok (DenseWinners.launch _ 4 j)
      (fun o h => List.mem_map.mpr ⟨o,h,rfl⟩)
  · rw [← finished]
    exact perm.map Prod.fst


/-! Extract the fifth segment from the existing chronological checker.
The reported job is not consulted by the online policy. -/

variable {s endState : State} {n : Nat}

theorem from_active (rest : s.rest = j :: js) (mode : s.status = .active p)
    (id : s.sid = 4) (past : 4 < endState.sid)
    (run : os.foldlM DenseWorkers.advance s = some endState) :
    ∃ ops z suffix,
      os = rows ops ++ .event 8 :: .digest 8 j.digest :: .event 9 :: suffix ∧
      scan j s.tick p ops = some z := by
  induction os generalizing s p with
  | nil =>
    cases Option.some.inj run
    omega
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
    obtain ⟨x,one,tail⟩ := run
    obtain ⟨jobs,status,sid,now,issued,passed⟩ := s
    change jobs = j :: js at rest
    change sid = 4 at id
    subst jobs
    subst sid
    change status = .active p at mode
    subst status
    cases o <;> simp only [DenseWorkers.advance,Bind.bind,pure,guard,
      Option.bind_eq_some_iff] at one <;> try contradiction
    case work op =>
      obtain ⟨y,mv,eq⟩ := one
      have more : x.rest = j :: js ∧ x.status = .active y ∧ x.sid = 4 ∧
          x.tick = now+1 := by
        cases op <;> cases eq <;> exact ⟨rfl,rfl,rfl,rfl⟩
      obtain ⟨next,active,sid,time⟩ := more
      obtain ⟨ops,z,suffix,events,ok⟩ := ih next active sid tail
      refine ⟨op::ops,z,suffix,?_,?_⟩
      · rw [events]; rfl
      · rw [scan,mv,Option.bind_some]
        rw [time] at ok
        exact ok
    case event k =>
      obtain ⟨_,guarded,eq⟩ := one
      split at guarded <;> try contradiction
      rename_i test
      simp only [Bool.and_eq_true,beq_iff_eq] at test
      cases eq
      obtain ⟨b,bs,suffix,same,after⟩ := DenseWorkerJoin.following
        (s := ⟨j::js,.waitDigest,4,now+1,issued,passed⟩)
        rfl past tail
      change j :: js = b :: bs at same
      have head := (List.cons.inj same).1
      subst b
      change os = .digest 8 j.digest :: .event 9 :: suffix at after
      refine ⟨[],p,suffix,?_,?_⟩
      · rw [test.1,after]; rfl
      · rw [scan,ite_eq_left test.2]

theorem from_start (rest : s.rest = j :: js) (mode : s.status = .beginJob)
    (id : s.sid = 4) (past : 4 < endState.sid)
    (run : os.foldlM DenseWorkers.advance s = some endState) :
    ∃ ops z suffix,
      os = .start 4 :: (rows ops ++ .event 8 :: .digest 8 j.digest :: .event 9 :: suffix) ∧
      scan j (s.tick+1) (input j).initial ops = some z := by
  cases os with
  | nil => cases Option.some.inj run; omega
  | cons o os =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
    obtain ⟨x,one,tail⟩ := run
    obtain ⟨jobs,status,sid,now,issued,passed⟩ := s
    change jobs = j :: js at rest
    change sid = 4 at id
    subst jobs
    subst sid
    change status = .beginJob at mode
    subst status
    cases o <;> simp only [DenseWorkers.advance,Bind.bind,pure,guard,
      Option.bind_eq_some_iff] at one <;> try contradiction
    obtain ⟨_,guarded,eq⟩ := one
    split at guarded <;> try contradiction
    rename_i test
    cases eq
    obtain ⟨ops,z,suffix,events,ok⟩ := from_active
      (s := ⟨j::js,.active j.initial,4,now+1,issued,passed⟩)
      (j := j) (js := js) (p := j.initial) rfl rfl rfl past tail
    exact ⟨ops,z,suffix,by rw [beq_iff_eq.mp test,events],ok⟩

theorem extract (pos : js[4]? = some j)
    (run : os.foldlM DenseWorkers.advance ({rest := js} : State) = some endState)
    (past : 4 < endState.sid) :
    ∃ pre ops z suffix,
      os = pre ++ .start 4 :: (rows ops ++ .event 8 :: .digest 8 j.digest :: .event 9 :: suffix) ∧
      scan j (pre.length+1) (input j).initial ops = some z := by
  obtain ⟨xs,ys,v,w,eq,pre,_,jump,sid,mode,tail⟩ :=
    DenseWorkerStop.boundary (k := 3) run (by exact Nat.zero_le 3) (by omega)
  let front := xs ++ [Observation.event 7]
  have first : front.foldlM DenseWorkers.advance ({rest := js} : State) = some w := by
    simp only [front,List.foldlM_append,Bind.bind,pre,List.foldlM_cons,List.foldlM_nil]
    change (DenseWorkers.advance v (.event (2*3+1))).bind (fun x => some x) = some w
    rw [jump]; rfl
  have info := DenseWorkers.run first
  have time : w.tick = front.length := by simpa only [Nat.zero_add] using info.tick
  have rest : w.rest[0]? = some j := by
    rw [show w.rest = js.drop w.sid from info.jobs js rfl,List.getElem?_drop,sid]
    exact pos
  obtain ⟨jobs,h⟩ : ∃ jobs, w.rest = j :: jobs := by
    cases e : w.rest with
    | nil => rw [e] at rest; contradiction
    | cons y jobs =>
      rw [e] at rest
      have equal : y = j := Option.some.inj rest
      exact ⟨jobs,by rw [equal]⟩
  obtain ⟨ops,z,suffix,events,ok⟩ := from_start h mode sid past tail
  rw [time] at ok
  refine ⟨front,ops,z,suffix,?_,ok⟩
  rw [eq,events]
  simp only [front,List.append_assoc,List.cons_append,List.nil_append]

/-- The source loop has no shortened final block on either lane. -/
theorem block (i w : Nat) (lane : w < 2) (lt : i < DenseRank.cap) :
    let b := (w + i / 65536 * 2) * 65536
    i / 65536 < NativeWorkSchedule.rounds 2 ∧
    min 65536 (NativeWorkSchedule.limit - b) = 65536 ∧
    NativeWorkSchedule.nonce 2 w i = b + i % 65536 := by
  intro b
  have cap := DenseRank.constants.1
  have domain := DenseRank.constants.2.1
  have rounds : DenseRank.cap = NativeWorkSchedule.rounds 2 * 65536 := rfl
  dsimp only [b]
  exact ⟨by omega,Nat.min_eq_left (by omega),rfl⟩

theorem local_move (ok : scan j t p ops = some u) {o : Op} {i : Nat}
    (atPos : ops[i]? = some o) :
    ∃ x y, DenseWorkers.move j 4 (t+i) x o = some y := by
  induction ops generalizing t p i with
  | nil => simp at atPos
  | cons a tail ih =>
    rw [scan,Option.bind_eq_some_iff] at ok
    obtain ⟨x,mv,rest⟩ := ok
    cases i with
    | zero =>
      have eq : a = o := Option.some.inj atPos
      subst o
      exact ⟨p,x,mv⟩
    | succ i =>
      rw [show t+i.succ = t+1+i by omega]
      exact ih rest atPos

theorem candidate (pos : js[4]? = some j) (cfg : input j = spec a)
    (ok : scan j t p ops = some u) {packet : Packet} {i sid : Nat}
    (hit : ops[i]? = some (.probe sid packet)) :
    sid = 4 ∧ packet.index < 2 ∧
    (∃ count < DenseRank.cap,
      packet.value = (packet.index + count / 65536 * 2) * 65536 + count % 65536 ∧
      ∃ x y : Pool, y.pending = (t+i,packet) :: x.pending ∧
        x.lanes[packet.index]?.map Lane.count = some count ∧
        y.lanes[packet.index]?.map Lane.count = some (count+1)) ∧
    key (spec a) packet.value = List.ofFn a.get ++ [packet.lo,packet.hi] ∧
    packet.raw = concrete (key (spec a) packet.value) 0 ∧
    packet.passed = HashRead.passes packet.raw 21 ∧
    Exposure.partialWord (key (spec a) packet.value) packet.raw ∈ bill js ops := by
  obtain ⟨x,y,mv⟩ := local_move ok hit
  obtain ⟨rfl,_,pending,z,laneBefore,_,valid,laneAfter⟩ := DenseWorkers.issued_at mv
  obtain ⟨lane,room,nonce,raw,pass⟩ := DenseWorkers.valid_iff.mp valid
  have width : j.key.bits = 21 := congrArg Input.bits cfg
  have two : j.size = 2 := by rw [Job.size,width]; rfl
  have cap : j.cap = DenseRank.cap := by rw [Job.cap,width]; rfl
  rw [two] at lane nonce
  rw [cap] at room
  rw [width] at pass
  refine ⟨rfl,lane,⟨z.count,room,nonce,x,y,pending,?_,?_⟩,?_,?_,pass,?_⟩
  · rw [laneBefore]; rfl
  · rw [laneAfter]; rfl
  · rw [Packet.value,DenseDispatch.key_eq]
    change List.ofFn (spec a).seed.get ++ _ = _
    rw [spec_words]
  · rw [← cfg,DenseDispatch.raw]
    exact raw
  · apply List.mem_flatMap.mpr
    refine ⟨.work (.probe 4 packet),List.mem_map.mpr
      ⟨_,List.mem_of_getElem? hit,rfl⟩,?_⟩
    simp only [DenseControl.bill,pos,cfg,List.mem_singleton]

theorem delivery (ok : scan j t p ops = some u) {ticket i : Nat}
    (hit : ops[i]? = some (.complete ticket)) :
    ticket < t+i ∧ ∃ x y : Pool, ∃ packet : Packet,
      DenseWorkers.move j 4 (t+i) x (.complete ticket) = some y ∧
      Observed.pop ticket x.pending = some (packet,y.pending) ∧
      ∃ w, DenseDispatch.dispatch (input j) 4 (t+i) x (.complete ticket) = some w ∧
        publicSignal (.worker w.visible) =
          .worker (.worker (.complete ticket 0 packet.passed)) := by
  obtain ⟨x,y,mv⟩ := local_move ok hit
  obtain ⟨w,step,res⟩ := DenseDispatch.reconstruct mv
  change DenseDispatch.dispatch (input j) 4 (t+i) x (.complete ticket) = some w at step
  obtain ⟨packet,rest,pop,lt,visible,h⟩ := DenseDispatch.delivered step
  have pend := (h concrete).1
  rw [res] at pend
  exact ⟨lt,x,y,packet,mv,by rw [show y.pending = rest from pend,pop],
    w,step,by rw [visible]; rfl⟩


/-- Offsets in the physical issue stream, with the count taken before
this packet. Count other lanes, launches and completions zero times. -/
theorem physical_nonce (pos : js[4]? = some j) (cfg : input j = spec a)
    (run : os.foldlM DenseWorkers.advance ({rest := js} : State) = some endState)
    {i : Nat} {packet : Packet} (hit : os[i]? = some (.work (.probe 4 packet))) :
    let count := (os.take i).countP (DenseWorkers.issuedBy 4 packet.index)
    let base := (packet.index + count / 65536 * 2) * 65536
    packet.index < 2 ∧ count < DenseRank.cap ∧
    count / 65536 < NativeWorkSchedule.rounds 2 ∧
    min 65536 (NativeWorkSchedule.limit - base) = 65536 ∧
    packet.value = base + count % 65536 ∧
    packet.lo = DenseDispatch.low packet.value ∧
    packet.hi = DenseDispatch.high packet.value ∧
    packet.raw = concrete (List.ofFn a.get ++ [packet.lo,packet.hi]) 0 ∧
    packet.passed = HashRead.passes packet.raw 21 := by
  intro count base
  obtain ⟨b,index,val⟩ := DenseWorkers.probe_ordinal run hit
  have same := Option.some.inj (index.symm.trans pos)
  subst b
  obtain ⟨lane,room,nonce,raw,pass⟩ := DenseWorkers.valid_iff.mp val
  have bits : j.key.bits = 21 := congrArg Input.bits cfg
  rw [show j.size = 2 by rw [Job.size,bits]; rfl] at lane nonce
  rw [show j.cap = DenseRank.cap by rw [Job.cap,bits]; rfl] at room
  obtain ⟨round,full,_⟩ := block count packet.index lane room
  obtain ⟨lo,hi⟩ := DenseDispatch.split_nonce packet.lo packet.hi
  rw [bits] at pass
  refine ⟨lane,room,round,full,nonce,lo.symm,hi.symm,?_,pass⟩
  have word : packet.raw = concrete (key (input j) packet.value) 0 := by
    rw [DenseDispatch.raw]; exact raw
  rw [cfg,Packet.value,DenseDispatch.key_eq] at word
  change packet.raw = concrete (List.ofFn (spec a).seed.get ++ _) 0 at word
  rw [spec_words] at word
  exact word

/-- The full verification node and subsequent report are exhibited
separately. No second full answer is charged to the join prefix. -/
theorem actual_next (auth : DenseControl.Authorized j) (i : Nat) :
    let x : DenseDriver.Cursor := ⟨i,4,.verify (DenseControl.report j)⟩
    let k := key (input j) (winner j)
    ∃ node, DenseDriver.next x .digest = some node ∧
      node.see concrete = [.full k (concrete k)] ∧
      (node.run concrete).recorded = .digest 8 j.digest ∧
      DenseDriver.next (node.run concrete).state .report =
        some (.skip ⟨⟨i+2,5,.idle⟩,.report (DenseControl.report j),.event 9⟩) := by
  intro x k
  have pass : HashRead.passes (concrete k 0) (DenseControl.report j).cfg.bits = true :=
    auth.2.2.2
  have d : j.digest = List.ofFn (concrete k) := auth.2.2.1
  refine ⟨.verify k (DenseDriver.digest x (DenseControl.report j)),rfl,rfl,?_,?_⟩
  · rw [d]; rfl
  · simp only [Node.run,DenseDriver.digest,pass,↓reduceIte]
    rfl

/-- With a different causal selector the minimum is still the same
on this table. The records, incomplete read list and counts may change. -/
theorem same_minimum (ready : Ready r f a) (cfg : input j = spec a)
    (known : DenseCorrespond.Certified es j) (n : Nat) (enough : fuel ≤ n) :
    let z := DenseMix.run r.policy n f concrete
    ∃ k pool,
      z.value.cursor = ⟨k,4,.verify (summary (spec a) pool)⟩ ∧
      pool.best = winner j ∧
      DenseBill.Account concrete (spec a) (pool.lanes.map Lane.count) z.log ∧
      DenseMinimum.ResultOK concrete (spec a) z.log pool.best := by
  intro z
  have bits : j.key.bits = 21 := congrArg Input.bits cfg
  have past := known (by omega)
  rw [cfg] at past
  obtain ⟨ss,records,reads,i,s,_,eq,price,out,_⟩ := all_tables ready concrete
  have win := DenseMinimum.unique out past
  dsimp only [z]
  rw [eq n enough]
  exact ⟨i+1,s,rfl,win,price,out⟩

/-- A single capture, keeping the raw fifth-job slice and its
absolute launch offset. No controller data for later jobs. -/
structure Physical (js : List Job) (os : List Observation) (j : Job)
    (pre : List Observation) (ops : List Op) (a : Seed) : Prop where
  pos : js[4]? = some j
  cfg : input j = spec a
  stream : ∃ suffix, os = pre ++ .start 4 ::
    (rows ops ++ .event 8 :: .digest 8 j.digest :: .event 9 :: suffix)
  checked : ∃ z, scan j (pre.length+1) (input j).initial ops = some z
  exactCounts : ∀ w, os.countP (DenseWorkers.issuedBy 4 w) = (j.lengths[w]?).getD 0
  auth : DenseControl.Authorized j
  outcome : DenseCorrespond.Certified (os.flatMap (DenseControl.bill js)) j

variable {pre : List Observation}

theorem selected_delivery (h : Physical js os j pre ops a)
    (ready : Ready r f a) (clock : tick f.history = pre.length)
    (sel : Selects r j (opening f (input j)).history (tick f.history+1)
      (input j).initial ops) :
    Delivered r f js j ops := by
  obtain ⟨z,ok⟩ := h.checked
  rw [← clock] at ok
  exact deliver h.pos ready h.cfg ok sel

theorem recorded_delivery (h : Physical js os j pre ops a)
    (ready : Ready r f a) (clock : tick f.history = pre.length) :
    Delivered (replay r (pre.length+1) (ops.map DenseDispatch.forget)) f js j ops := by
  obtain ⟨z,ok⟩ := h.checked
  have sel := replay_exists ok r (opening f (input j)).history
  rw [← clock] at ok sel ⊢
  have beginAt : Ready (replay r (tick f.history+1) (ops.map DenseDispatch.forget)) f a :=
    ⟨ready.idle,ready.live,ready.four,ready.clear,ready.offered⟩
  exact deliver h.pos beginAt h.cfg ok sel

/-- A public online prefix producer may compute the query seed from
its own 9452 words. Equality of these words is needed only at the
particular concrete handoff. -/
def prefixOffer (g : View) (extWords : Words) (source : List Notice → Option Words)
    (xs : List Notice) : Option Seed :=
  (source xs).map (fun ws => DenseFramePath.pre g extWords ws)

theorem prefix_eq (g : View) (extWords tape : Words) (source : List Notice → Option Words)
    (h : source hs = some (tape.take 9452)) :
    prefixOffer g extWords source hs = some (DenseFramePath.pre g extWords tape) := by
  rw [prefixOffer,h,Option.map_some]
  simp only [DenseFramePath.pre,List.take_take,Nat.min_eq_left (le_refl 9452)]

variable {g : View} {extWords ref tape calls reads actions : Words} {b : Fold} {session : Session}
variable {st ev bytes : List NC4.Sparse.Byte}

/-- The fifth job is obtained by position, not by searching for a
matching nonce. Its actual seed, both limbs, and terminal verification
are tied to the received query. -/
theorem received (verified : Verified g extWords ref tape calls reads actions b session)
    (plan : DenseWorkers.inputs b.s st ev = some js)
    (run : os.foldlM DenseWorkers.advance ({rest := js} : State) = some endState)
    (finish : DenseWorkers.done endState n = true) :
    ∃ j pre ops,
      Physical js os j pre ops (DenseFramePath.pre g extWords tape) ∧
      key (input j) (winner j) = DenseFramePath.request g extWords tape ∧
      j.key.lo = tape[9452]?.getD 0 ∧ j.key.hi = tape[9453]?.getD 0 ∧
      (∃ rs events, EventWire.checkPair st ev = some (rs,events) ∧
        DenseFrameRecord.Report g extWords tape rs events j) ∧
      DenseOccurrence.Bound js os 4 (DenseFramePath.pre g extWords tape)
        (tape[9452]?.getD 0) (tape[9453]?.getD 0) 21 := by
  obtain ⟨rs,events,y,wire,pos,item,report⟩ := DenseFrameRecord.fifth verified plan
  obtain ⟨_,_,seed⟩ := DenseWinners.passing plan pos
  have raw : y.key = ⟨List.ofFn (DenseFramePath.pre g extWords tape).get,
      tape[9452]?.getD 0,tape[9453]?.getD 0,21⟩ := by
    rw [item,DenseFrameSlot.item,DenseFramePath.pre]
  have cfg : input y = spec (DenseFramePath.pre g extWords tape) := by
    rw [input,seed,raw]; rfl
  have auth := DenseCorrespond.every plan run finish y (List.mem_of_getElem? pos)
  have late := (DenseWorkers.closed finish).2.2.1
  obtain ⟨front,body,z,suffix,stream,ok⟩ := extract pos run (by omega)
  have len := (DenseWorkers.inputs_index plan).2.2.2.1
  have capture : Physical js os y front body (DenseFramePath.pre g extWords tape) :=
    ⟨pos,cfg,⟨suffix,stream⟩,⟨z,ok⟩,DenseWorkers.report_exact run finish len pos,
      auth.1,auth.2⟩
  refine ⟨y,front,body,capture,?_,?_,?_,⟨rs,events,wire,report⟩,
    DenseFrameJoined.winner verified plan run finish⟩
  · rw [cfg,winner,raw,DenseDispatch.key_eq,DenseFramePath.request,DenseLinks.rootInput]
    change List.ofFn (spec (DenseFramePath.pre g extWords tape)).seed.get ++ _ = _
    rw [spec_words]
  · rw [raw]
  · rw [raw]

/-- Direct streaming entry point. Only the independently checked
input stream supplies the fifth selector comparison. The all-table
run theorem uses no recorded controls. -/
theorem stream {decoder : ObservationWire.Stream}
    (verified : Verified g extWords ref tape calls reads actions b session)
    (plan : DenseWorkers.inputs b.s st ev = some js)
    (chunks : DenseWorkers.Segments js bytes decoder endState)
    (eof : ObservationWire.finish decoder = true)
    (finish : DenseWorkers.done endState decoder.count = true) :
    ∃ os j pre ops, ObservationWire.decode bytes = some os ∧
      Physical js os j pre ops (DenseFramePath.pre g extWords tape) ∧
      key (input j) (winner j) = DenseFramePath.request g extWords tape ∧
      (∀ i packet, os[i]? = some (.work (.probe 4 packet)) →
        DenseWorkers.valid j packet ((os.take i).countP (DenseWorkers.issuedBy 4 packet.index))
          = true) ∧
      ∀ (r : Route m) (f : Frame),
        Ready r f (DenseFramePath.pre g extWords tape) → tick f.history = pre.length →
        (Selects r j (opening f (input j)).history (tick f.history+1) (input j).initial ops →
          Delivered r f js j ops) ∧
        Delivered (replay r (pre.length+1) (ops.map DenseDispatch.forget)) f js j ops := by
  obtain ⟨all,decoded,run,_⟩ := DenseWorkers.exact_stream chunks eof finish
  obtain ⟨y,front,body,h,k,_⟩ := received verified plan run finish
  refine ⟨all,y,front,body,decoded,h,k,?_,?_⟩
  · intro i packet hit
    obtain ⟨z,pos,val⟩ := DenseWorkers.probe_ordinal run hit
    have eq := Option.some.inj (pos.symm.trans h.pos)
    subst z
    exact val
  · intro route frame ready clock
    exact ⟨selected_delivery h ready clock,recorded_delivery h ready clock⟩


/-! Conservation of successes, including a fetch_min that leaves
the shared minimum unchanged. Count at the private, backfilled issue
row. This accounting potential is never evaluated by Route.policy. -/

def flag (target value : Nat) : Nat := if target = value then 1 else 0

def success (target : Nat) (x : Packet) : Nat :=
  if x.passed then flag target x.value else 0

def hits (target : Nat) : Observation → Nat
  | .work (.probe _ x) => success target x
  | _ => 0

def publications (target : Nat) : Observation → Nat
  | .work (.publish _ _ value _) => flag target value
  | _ => 0

def offered (target : Nat) (x : Lane) : Nat :=
  if x.phase = .offer then
    match x.hit with
    | some value => flag target value
    | none => 0
  else 0

def queued (target : Nat) (xs : Observed.Pending) :=
  (xs.map fun e => success target e.2).sum

def debt (target : Nat) (s : Pool) :=
  (s.lanes.map (offered target)).sum + queued target s.pending

theorem replace_sum (F : Lane → Nat) {xs : List Lane} {i : Nat} {x : Lane}
    (pos : xs[i]? = some x) (y : Lane) :
    ((xs.set i y).map F).sum + F x = (xs.map F).sum + F y := by
  induction xs generalizing i with
  | nil => simp at pos
  | cons z xs ih =>
    cases i with
    | zero =>
      have eq : z = x := Option.some.inj pos
      subst z
      change F y + (xs.map F).sum + F x = F x + (xs.map F).sum + F y
      omega
    | succ i =>
      rw [List.getElem?_cons_succ] at pos
      have h := ih pos
      change F z + ((xs.set i y).map F).sum + F x =
        F z + (xs.map F).sum + F y
      omega

theorem transfer (target : Nat) {i : Nat} {x : Lane} {y : Lane} {best : Nat}
    {pending : Observed.Pending} {o : Observation} (pos : p.lanes[i]? = some x)
    (one : hits target o + (offered target x + queued target p.pending) =
      publications target o + (offered target y + queued target pending)) :
    hits target o + debt target p =
      publications target o + debt target ⟨p.lanes.set i y,best,pending⟩ := by
  have h := replace_sum (offered target) pos y
  simp only [debt]
  omega

theorem queued_pop (target : Nat) {i : Nat} {ps qs : Observed.Pending} {x : Packet}
    (found : Observed.pop i ps = some (x,qs)) :
    queued target ps = success target x + queued target qs := by
  have eq := ((Observed.pop_perm found).map (fun a => success target a.2)).sum_eq
  simpa only [queued,List.map_cons,List.sum_cons] using eq

theorem conserve_step (target : Nat) (H : Oracle) (multi : 16 < c.bits)
    (step : DenseDispatch.dispatch c 4 t p cmd = some v) :
    let y := v.action.run H
    hits target (.work y.op) + debt target p =
      publications target (.work y.op) + debt target y.pool := by
  cases cmd with
  | issue w =>
    obtain ⟨x,lane,ready,_,rfl⟩ := DenseDispatch.issue step
    simp only [DenseDispatch.reservation,DenseDispatch.Request.run]
    apply transfer target lane
    simp [hits,publications,offered,ready,queued]
  | poll i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,lane,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have poll := of_decide_eq_true h
    cases out
    simp only [DenseDispatch.Request.run]
    apply transfer target lane
    split <;> simp [hits,publications,offered,poll]
  | publish i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,lane,value,saved,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have offer := of_decide_eq_true h
    cases out
    simp only [DenseDispatch.Request.run]
    apply transfer target lane
    simp [hits,publications,offered,offer,saved]
  | complete k =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨⟨packet,rest⟩,found,x,lane,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have busy := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    cases out
    simp only [DenseDispatch.Request.run]
    apply transfer target lane
    rw [queued_pop target found]
    cases passed : packet.passed <;>
      simp [hits,publications,offered,busy,success,passed,show ¬ c.bits ≤ 16 by omega]

theorem zero_offers (target : Nat) (xs : List Lane)
    (noneDue : ∀ x ∈ xs, offered target x = 0) :
    (xs.map (offered target)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,noneDue x List.mem_cons_self,
      ih (fun y h => noneDue y (List.mem_cons_of_mem _ h)),Nat.zero_add]

theorem conserve (target : Nat) (multi : 16 < c.bits)
    (seg : DenseCaller.Segment H c 4 t p ns os es last u) :
    (os.map (hits target)).sum + debt target p = (os.map (publications target)).sum := by
  induction seg with
  | @done i state stop =>
    simp only [DenseDriver.close,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,
      decide_eq_true_eq] at stop
    have clear := zero_offers target state.lanes (fun x h => by simp [offered,stop.1.2 x h])
    simp only [debt,stop.1.1,clear,queued,List.map_nil,List.sum_nil,Nat.zero_add]
  | more step _ ih =>
    have one := conserve_step target H multi step
    dsimp only at one
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    omega

theorem no_debt (target : Nat) (c : Input) : debt target c.initial = 0 := by
  have clear : ∀ x ∈ c.initial.lanes, offered target x = 0 := by
    intro x h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    simp [offered]
  rw [debt,zero_offers target _ clear]; rfl

/-- For every nonce, not just the eventual minimum. The sum on
the right counts all publications regardless of their previous value. -/
theorem all_successes (target : Nat) (multi : 16 < c.bits)
    (path : Started r H f c ns os es last u) :
    (os.map (hits target)).sum = (os.map (publications target)).sum := by
  have eq := conserve target multi (segment path)
  rw [no_debt,Nat.add_zero] at eq
  exact eq

theorem physical_successes (h : Physical js os j pre ops a) (target : Nat) :
    ((rows ops).map (hits target)).sum = ((rows ops).map (publications target)).sum := by
  obtain ⟨z,ok⟩ := h.checked
  let r₀ : Route 0 := ⟨fun _ => .stop,fun _ => none,fun _ _ _ => none⟩
  have bits : j.key.bits = 21 := congrArg Input.bits h.cfg
  have multi : 16 < j.key.bits := by omega
  obtain ⟨_,path⟩ := reconstruct h.pos multi ok (replay_exists ok r₀ [])
  have eq := conserve (c := input j) target multi (segment path)
  rw [no_debt,Nat.add_zero] at eq
  exact eq


/-- Fixed-budget composition on the actual table. The prelude is a
run of the old public policy, not a precomputed fifth launch.
Only the scheduling comparisons in Selects are needed after launch.
The exact fifth suffix of posted and the exact chronological bill
are conclusions. -/
theorem coupled (r : Route m) (jumps bound : Nat)
    (capture : Physical js os j pre ops a)
    (before : Earlier r concrete jumps DenseMix.boot)
    (ready : Ready r (DenseMix.run r.prior jumps DenseMix.boot concrete).value a)
    (clock : tick (DenseMix.run r.prior jumps DenseMix.boot concrete).value.history = pre.length)
    (earlierRows : (DenseMix.run r.prior jumps DenseMix.boot concrete).value.records = pre)
    (turns :
      let x := (DenseMix.run r.prior jumps DenseMix.boot concrete).value
      Selects r j (opening x (input j)).history (tick x.history+1) (input j).initial ops)
    (room : jumps + fuel ≤ bound) :
    let x := DenseMix.run r.prior jumps DenseMix.boot concrete
    let z := DenseMix.run r.policy bound DenseMix.boot concrete
    posted r.policy js (fifthRows ops) x.value ∧
    z.value.cursor = ⟨pre.length+1+ops.length+1,4,.verify (DenseControl.report j)⟩ ∧
    z.value.records = ((pre ++ [.start 4]) ++ rows ops) ++ [.event 8] ∧
    z.value.other = x.value.other ∧ z.log = x.log ++ bill js ops ∧
    (∃ suffix, os = z.value.records ++ .digest 8 j.digest :: .event 9 :: suffix) ∧
    (∀ target, ((rows ops).map (hits target)).sum =
      ((rows ops).map (publications target)).sum) ∧
    (∀ n, DenseMix.run r.policy n z.value concrete = ⟨z.value,[]⟩) := by
  intro x z
  have live : DenseMix.proceed x.value = true := by
    change DenseMix.proceed (DenseMix.run r.prior jumps DenseMix.boot concrete).value = true
    rw [DenseMix.proceed,ready.idle,ready.live]; rfl
  have sent := selected_delivery capture ready clock turns
  have split := splice r concrete jumps (bound-jumps) DenseMix.boot before live
  rw [show bound-jumps+jumps = bound by omega] at split
  let y := DenseMix.run r.policy (bound-jumps) x.value concrete
  have eq : z = pay x.log y := split
  obtain ⟨cur,_,_,other,records,cost⟩ := sent.run (bound-jumps) (by omega)
  have state : z.value = y.value :=
    Eq.trans (congrArg (fun e : DenseJournal.Entry Frame => e.value) eq) rfl
  have final : z.value.cursor =
      ⟨pre.length+1+ops.length+1,4,.verify (DenseControl.report j)⟩ := by
    rw [state]
    exact cur.trans (congrArg
      (fun i => DenseDriver.Cursor.mk (i+1+ops.length+1) 4 (.verify (DenseControl.report j)))
      clock)
  have recs : z.value.records = ((pre ++ [.start 4]) ++ rows ops) ++ [.event 8] := by
    rw [state]
    rw [earlierRows] at records
    exact records
  refine ⟨sent.requested,final,recs,?_,?_,?_,physical_successes capture,?_⟩
  · rw [state]; exact other
  · rw [eq]
    exact congrArg (fun log => x.log ++ log) cost
  · obtain ⟨suffix,wire⟩ := capture.stream
    refine ⟨suffix,?_⟩
    rw [wire,recs]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  · intro n
    exact DenseMixStop.stopped r.policy n z.value (by rw [final]; rfl) concrete

#print axioms reports_push
#print axioms view_push
#print axioms spec_words
#print axioms spec_key
#print axioms turn_empty
#print axioms turn_enabled
#print axioms launch_choice
#print axioms decision_eq
#print axioms segment
#print axioms progress
#print axioms worker_next
#print axioms worker_frame
#print axioms walk_run
#print axioms launch_next
#print axioms budget
#print axioms run_from
#print axioms paid
#print axioms all_tables
#print axioms verification
#print axioms splice
#print axioms from_boot
#print axioms scan_close
#print axioms matched
#print axioms replay_selects
#print axioms replay_exists
#print axioms reconstruct
#print axioms posts_body
#print axioms posts
#print axioms origins
#print axioms balance
#print axioms deliver
#print axioms from_active
#print axioms from_start
#print axioms extract
#print axioms block
#print axioms local_move
#print axioms candidate
#print axioms delivery
#print axioms physical_nonce
#print axioms actual_next
#print axioms same_minimum
#print axioms selected_delivery
#print axioms recorded_delivery
#print axioms prefix_eq
#print axioms received
#print axioms stream
#print axioms replace_sum
#print axioms transfer
#print axioms queued_pop
#print axioms conserve_step
#print axioms zero_offers
#print axioms conserve
#print axioms no_debt
#print axioms all_successes
#print axioms physical_successes
#print axioms coupled

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseParallelFifth
