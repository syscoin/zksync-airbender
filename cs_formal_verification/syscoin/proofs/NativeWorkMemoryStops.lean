import NativeWorkMemoryOccurrence
import NativeWorkReleaseCoverageCount
import NativeWorkReleaseDebits
import NativeWorkSourceReadback
import NativeWorkWorkerEvents
import NativeWorkLaunchSequence

/-!
FF09 v33. Lean 4.35.0. Base 91a0c21b026d78b25b3309400adbc21975453c7b
plus the coordinator's checked NativeWorkMemoryOccurrence.

Three counts have different units. A worker issue consumes a read at issue
time. A possible passing worker consumes at most one place within its
launch reservation. A full name is a candidate payment in each enabled
outside channel. Neither a pending word nor a rejected verification
manufactures a full name. Equal starts are charged by occurrence.

The worker calculation uses the scheduler and book of the selected
segment. The quiet-step proofs follow the transition equations in
NativeWorkWorkerEvents. No successful continuation is required.
Registration and the interpreter are independent of worker replay.
The final ledger retains every coin.
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24576

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryStops

open Blocks.Concrete
open Blocks.WorkView (Seen Visible)
open CPU.Bridge.Sequence
open BudgetProjection (Journal Evidence Result)
open FixedInputs (Family Program Selection)
open FixedExecution (App Engine)
open MemoryAttachment (Item Record)
open MemoryOccurrence (Block Saved bindRows)
open CursorEvidence (Recording)
open ReleaseDebits (cpu startCost journalCost cpuLimit)
open NativeChain (Digest)

attribute [local irreducible] RetainedEpilogue.Unified.Blake.hashes
  RetainedEpilogue.Unified.Statement.hash NativeMemoryTrials.space
  NativeSampler.limit Fintype.card V33.Guest.keccak
  V33.NativeRoute.Release.output ReleaseReadback.model

variable {A B C D S T U W Z : Type}

/-! ## Job gaps on the completed branch -/

def orphan (es : List Item) (x : Block) :=
  if MemoryLabels.owned es x.sid then 0 else x.job.ns.sum

theorem orphan_packets (es : List Item) (sid : Nat) (ps : List ProbePacket.Packet) :
    MemoryDecode.unowned es (ps.map fun p => (sid,p)) =
      if MemoryLabels.owned es sid then 0 else ps.length := by
  unfold MemoryDecode.unowned
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.countP_cons,ih,List.length_cons]
    cases MemoryLabels.owned es sid <;> simp

theorem orphan_one (es : List Item) {x : Block} {t : Observed.Capture} {det : Bool}
    (pass : x.accept t det = true) :
    MemoryDecode.unowned es x.slotsIn = orphan es x ∧
      (orphan es x = 0 ↔ MemoryLabels.owned es x.sid = true) := by
  obtain ⟨log,_,_,_,pre,p,post,cut,_⟩ := MemoryOccurrence.search pass
  have len := log.order.length_eq
  rw [List.length_map,NativeWorkSchedule.length_candidates] at len
  have pos : 0 < x.ps.length := by rw [cut,List.length_append,List.length_cons]; omega
  unfold orphan
  rw [← len]
  refine ⟨orphan_packets es x.sid x.ps,?_⟩
  cases MemoryLabels.owned es x.sid <;> simp [Nat.ne_of_gt pos]

theorem orphan_all (es : List Item) (ys : List Block)
    {t : Observed.Capture} {det : Bool} (ok : ∀ x ∈ ys, x.accept t det = true) :
    MemoryDecode.unowned es (ys.flatMap MemoryOccurrence.Block.slotsIn) =
        (ys.map (orphan es)).sum ∧
      ((ys.map (orphan es)).sum = 0 ↔ ∀ x ∈ ys, MemoryLabels.owned es x.sid = true) := by
  induction ys with
  | nil => simp [MemoryDecode.unowned]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := orphan_one es (ok x List.mem_cons_self)
    obtain ⟨c,d⟩ := ih (fun y h => ok y (List.mem_cons_of_mem _ h))
    rw [List.flatMap_cons,List.map_cons,List.sum_cons]
    constructor
    · unfold MemoryDecode.unowned at a c ⊢
      rw [List.countP_append,a,c]
    · rw [show orphan es x + (xs.map (orphan es)).sum = 0 ↔
          orphan es x = 0 ∧ (xs.map (orphan es)).sum = 0 by omega,b,d,List.forall_mem_cons]

section Gaps
variable {d : MemoryLabels.Export} {o : MemoryLabels.Output} {rs : Journal}
  {s : Saved} {z : Recording} {bs : List Block}

theorem gap_sum (run : MemoryLabels.run d rs = some o) (rows : bindRows s o z rs = some bs) :
    MemoryDecode.gaps o rs = (bs.map (orphan o.entries)).sum ∧
      (MemoryDecode.gaps o rs = 0 ↔ ∀ x ∈ bs, ∃ k, d.owners[x.sid]? = some (some k)) := by
  obtain ⟨_,all,_,_,_,slots,_⟩ := MemoryOccurrence.bound rows
  have h := MemoryLabels.decoded run
  obtain ⟨count,zero⟩ := orphan_all o.entries bs (t := o.capture) (det := s.deterministic)
    (fun x hx => (all x hx).1)
  rw [MemoryDecode.gaps,slots,count,zero]
  exact ⟨rfl,forall_congr' fun x => forall_congr' fun _ =>
    MemoryLabels.owner_iff h.reg h.book x.sid⟩

theorem other_width (run : MemoryLabels.run d rs = some o)
    (rows : bindRows s o z rs = some bs) {x : Block} (hx : x ∈ bs) (diff : x.width ≠ 2) :
    orphan o.entries x = x.job.ns.sum ∧ 0 < orphan o.entries x := by
  obtain ⟨_,all,_,_,_,eq,_⟩ := MemoryOccurrence.bound rows
  obtain ⟨pass,ev,_⟩ := all x hx
  obtain ⟨_,_,_,_,pre,p,post,cut,_⟩ := MemoryOccurrence.search pass
  have slot : (x.sid,p) ∈ MemoryLabels.slots (Chronology.events rs) o.capture.obs := by
    rw [eq]
    refine List.mem_flatMap.mpr ⟨x,hx,?_⟩
    unfold MemoryOccurrence.Block.slotsIn
    refine List.mem_map.mpr ⟨p,?_,rfl⟩
    rw [cut]
    exact List.mem_append_right _ List.mem_cons_self
  have no : MemoryLabels.owned o.entries x.sid ≠ true := by
    intro own
    have legal := (MemoryLabels.recovered (MemoryLabels.decoded run).labels).2.1
    have two := MemoryLabels.role (List.all_eq_true.mp legal _ (MemoryLabels.issue_mem slot)) own
    apply diff
    simpa only [MemoryLabels.components,ev,Option.some.injEq] using two
  exact ⟨ite_eq_right no,Nat.pos_of_ne_zero (fun h => no ((orphan_one _ pass).2.mp h))⟩

end Gaps

/-! ## Prefix accounting inside one worker machine

An offer has already spent its place even if another publication wins.
A ready or polling lane can still use one place. A busy lane has
already issued and can still pass. This latter place occurs only once.
-/

open Blocks (Request cpuOverlap)
open CPU.Bridge
open CPU.Bridge.Worker (Config)
open CPU.Bridge.Worker.Events (Event Machine Row Schedule Phase Change
  initial issue localStep quiet settle demand boundary verified)

def busy (x : CPU.Bridge.Worker.Events.Row) : Bool :=
  match x.phase with
  | .busy .. => true
  | _ => false

def available (x : CPU.Bridge.Worker.Events.Row) : Bool :=
  match x.phase with
  | .poll | .ready | .busy .. => true
  | .offer | .done => false

def ended : Event → Bool
  | .complete .. => true
  | _ => false

def passed : Event → Bool
  | .complete _ _ b => b
  | _ => false

def usedSlots (q : Machine) := q.history.countP passed + q.rows.countP available
def reads (q : Machine) := q.history.countP ended + q.rows.countP busy

theorem busy_le (rows : List CPU.Bridge.Worker.Events.Row) : rows.countP busy ≤ rows.countP available := by
  induction rows with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨n,p⟩ := x
    cases p <;> simp only [List.countP_cons,busy,available,Bool.false_eq_true,↓reduceIte] <;> omega

section MachineSteps
variable (c : Config Request) (sched : Schedule)
  {q r : Machine} {w n : Nat}

/-- The only transition spending a fresh passing place is completion.
Failure can at most return the worker to the available pool. -/
theorem transition {old : Option Nat} {p : Phase} {a : Change}
    (step : localStep c old w n p = some a) :
    (if ended a.event then 1 else 0) + (if busy ⟨n,a.phase⟩ then 1 else 0) =
        (if busy ⟨n,p⟩ then 1 else 0) ∧
    (if passed a.event then 1 else 0) + (if available ⟨n,a.phase⟩ then 1 else 0) ≤
        (if available ⟨n,p⟩ then 1 else 0) := by
  cases p with
  | poll =>
    rw [localStep] at step
    cases Option.some.inj step
    by_cases grant : Worker.Events.grant c (NativeWorkSchedule.nonce c.size w n) old = true
      <;> simp [ended,passed,busy,available,grant]
  | ready | done => simp [localStep] at step
  | offer =>
    rw [localStep] at step
    cases Option.some.inj step
    exact ⟨rfl,le_rfl⟩
  | busy id v =>
    simp only [localStep] at step
    split at step
    · next yes =>
      split at step <;> cases Option.some.inj step <;> simp [ended,passed,busy,available,yes]
    · next no =>
      cases Option.some.inj step
      have h : busy ⟨n,Worker.Events.resume c n⟩ = false := by
        unfold Worker.Events.resume
        split
        · split <;> rfl
        · rfl
      change (1 + (if busy ⟨n,Worker.Events.resume c n⟩ then 1 else 0) : Nat) = 1 ∧
        (if c.pass v then 1 else 0) + (if available ⟨n,Worker.Events.resume c n⟩ then 1 else 0) ≤ 1
      rw [h]
      change (1 + 0 : Nat) = 1 ∧ (if c.pass v then 1 else 0) +
        (if available ⟨n,Worker.Events.resume c n⟩ then 1 else 0) ≤ 1
      rw [ite_eq_right no]
      split <;> decide

theorem replacing {α : Type} {xs : List α} {x : α} (hit : xs[w]? = some x)
    (y : α) (p : α → Bool) :
    (xs.set w y).countP p + (if p x then 1 else 0) =
      xs.countP p + (if p y then 1 else 0) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  have parts : xs = xs.take w ++ xs[w] :: xs.drop (w+1) := by
    rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
  rw [List.set_eq_take_append_cons_drop,ite_eq_left lt]
  conv => rhs; lhs; rw [parts]
  simp only [List.countP_append,List.countP_cons]
  omega

theorem silent (eq : quiet c sched q = some r) :
    reads r = reads q ∧ usedSlots r ≤ usedSlots q := by
  have step : ∃ i x a, q.rows[i]? = some x ∧
      localStep c q.winner i x.count x.phase = some a ∧
      r = q.put i x.count a.phase a.winner a.event := by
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
        | some b =>
          rw [act] at eq
          exact ⟨i,a,b,row,act,(Option.some.inj eq).symm⟩
    · contradiction
    · contradiction
  obtain ⟨i,⟨k,p⟩,a,row,act,rfl⟩ := step
  obtain ⟨count,spend⟩ := transition c act
  have h := replacing row ⟨k,a.phase⟩ busy
  have u := replacing row ⟨k,a.phase⟩ available
  simp only [reads,usedSlots,Machine.put,List.countP_cons]
  dsimp only at count spend
  omega

theorem normalized (q : Machine) :
    reads (settle c sched q) = reads q ∧ usedSlots (settle c sched q) ≤ usedSlots q := by
  induction q using settle.induct c sched with
  | case1 q eq => rw [settle,eq]; exact ⟨rfl,le_rfl⟩
  | case2 q r eq ih =>
    rw [settle,eq]
    have h := silent c sched eq
    exact ⟨ih.1.trans h.1,ih.2.trans h.2⟩

theorem boot :
    reads (initial c) = 0 ∧ usedSlots (initial c) ≤ c.size := by
  have init (k : Nat) (p : Phase) (idle : busy ⟨0,p⟩ = false) :
      (List.replicate k (⟨0,p⟩ : CPU.Bridge.Worker.Events.Row)).countP busy = 0 ∧
      (List.replicate k (⟨0,p⟩ : CPU.Bridge.Worker.Events.Row)).countP available ≤ k := by
    induction k with
    | zero => exact ⟨rfl,le_rfl⟩
    | succ k ih =>
      constructor
      · rw [List.replicate_succ,List.countP_cons,idle,ih.1]
        all_goals rfl
      · exact List.countP_le_length.trans (le_of_eq (List.length_replicate ..))
  have idle : busy ⟨0,Worker.Events.resume c 0⟩ = false := by
    unfold Worker.Events.resume
    split
    · split <;> rfl
    · rfl
  simpa [reads,usedSlots,initial,ended,passed] using init c.size _ idle

theorem issuing (turn : demand c sched q = .issue w n) (v : Nat) :
    reads (issue c q w n v) = reads q + 1 ∧
    usedSlots (issue c q w n v) = usedSlots q := by
  have row : q.rows[w]? = some ⟨n,.ready⟩ := by
    unfold demand at turn
    split at turn
    · contradiction
    · split at turn
      · split at turn
        · contradiction
        · split at turn <;> contradiction
      · contradiction
    · split at turn
      · next i m eq =>
        obtain ⟨rfl,rfl⟩ := Worker.Events.Demand.issue.inj turn
        exact eq
      · contradiction
  have b := replacing row ⟨n+1,.busy q.history.length v⟩ busy
  have a := replacing row ⟨n+1,.busy q.history.length v⟩ available
  simp only [busy,available,Bool.false_eq_true,↓reduceIte] at b a
  simp only [reads,usedSlots,issue,Machine.put,List.countP_cons,ended,passed,Bool.false_eq_true,↓reduceIte]
  omega

/-- All cuts, including the empty prefix. The first term in the
inventory is the zero-read tail. It cannot also be in issued. -/
theorem worker_cut {v : Seen Request} (state : boundary c sched v = some q) :
    reads q = v.length ∧ usedSlots q ≤ c.size ∧
    v.filterMap ReleaseDebits.readCode = [] ∧
    (if v.isEmpty then [c.header.charge] else []) ++
      issued (Worker.Events.plan c sched) v = [c.header.charge] := by
  induction v generalizing q with
  | nil =>
    change some (settle c sched (initial c)) = some q at state
    cases Option.some.inj state
    have h := normalized c sched (initial c)
    exact ⟨h.1.trans (boot c).1,h.2.trans (boot c).2,rfl,rfl⟩
  | cons x v ih =>
    obtain ⟨j,y⟩ := x
    cases y with
    | lookup | memory => contradiction
    | word u =>
      rw [boundary] at state
      obtain ⟨t,prior,step⟩ := Option.bind_eq_some_iff.mp state
      cases turn : demand c sched t <;> rw [turn] at step <;> try contradiction
      rename_i i k
      cases Option.some.inj step
      obtain ⟨len,cap,empty,inv⟩ := ih prior
      have one := issuing c sched turn u
      have h := normalized c sched (issue c t i k u)
      refine ⟨h.1.trans (one.1.trans (congrArg Nat.succ len)),
        h.2.trans (one.2.le.trans cap),?_,?_⟩
      · exact empty
      · change issued (Worker.Events.plan c sched) ((j,.word u) :: v) = _
        simpa only [issued,Worker.Events.plan,prior,turn,Worker.Events.bill,List.append_nil] using inv

theorem held {v : Seen Request} (state : boundary c sched v = some q) :
    q.history.countP ended + q.rows.countP busy = v.length ∧
    q.history.countP passed + q.rows.countP busy ≤ c.size := by
  obtain ⟨num,cap,_⟩ := worker_cut c sched state
  exact ⟨num,(Nat.add_le_add_left (busy_le q.rows) _).trans cap⟩

/-- At the finalizer all workers have drained. Both a recheck of
the winner and the unmatched sentinel read are probe-depth. -/
theorem final_cut {v : Seen Request} {i : Nat} {j : Request} {u : Nat}
    (state : boundary c sched v = some q)
    (last : (demand c sched q).finalNonce = some i) :
    q.rows.countP busy = 0 ∧ q.history.countP ended = v.length ∧
    boundary c sched ((j,.word u) :: v) = none ∧
    verified c sched ((j,.word u) :: v) = some ⟨i,u,q.history⟩ ∧
    ((j,.word u) :: v).filterMap ReleaseDebits.readCode = [] ∧
    issued (Worker.Events.plan c sched) ((j,.word u) :: v) =
      Worker.Events.bill c (demand c sched q) ++ [c.header.charge] := by
  have done : ∀ x ∈ q.rows, x.phase = .done := by
    unfold demand at last
    split at last
    · contradiction
    · split at last
      · next all => exact fun x hx => of_decide_eq_true (List.all_eq_true.mp all x hx)
      · contradiction
    · split at last <;> contradiction
  have empty : q.rows.countP busy = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    simp [busy,done x hx]
  obtain ⟨len,_,bare,inv⟩ := worker_cut c sched state
  unfold reads at len
  rw [empty,Nat.add_zero] at len
  refine ⟨empty,len,?_,?_,bare,?_⟩
  · simp only [boundary,state,Option.bind_eq_bind,Option.bind]
    cases h : demand c sched q <;> rw [h] at last
    contradiction
  · simp only [verified,state,Option.bind_eq_bind,Option.bind,last,pure]
  · rw [issued,Worker.Events.plan,state]
    change ((if v.isEmpty then [c.header.charge] else []) ++
      Worker.Events.bill c (demand c sched q)) ++ issued (Worker.Events.plan c sched) v = _
    cases v with
    | nil =>
      cases h : demand c sched q <;> rw [h] at last <;> try contradiction
      all_goals rfl
    | cons x v =>
      change Worker.Events.bill c (demand c sched q) ++
        issued (Worker.Events.plan c sched) (x :: v) = _
      exact congrArg (Worker.Events.bill c (demand c sched q) ++ ·) inv

theorem rejected {v : Seen Request} {i u : Nat} {j : Request}
    (state : boundary c sched v = some q)
    (last : (demand c sched q).finalNonce = some i)
    (failed : c.pass u = false) :
    Worker.Events.next c sched ((j,.word u) :: v) = none ∧
    ((j,.word u) :: v).filterMap ReleaseDebits.readCode = [] := by
  obtain ⟨_,_,no,hit,bare,_⟩ := final_cut c sched (j := j) (u := u) state last
  refine ⟨?_,bare⟩
  simp [Worker.Events.next,no,hit,Worker.Events.unlock,failed]

end MachineSteps

/-! ## From selected searches to the journal

The unit below is the original price per possible passing memory
worker. In particular the CPU ledger does not price every failed
word as a separate passing worker.
-/

def place (n : Nat) := 729 * (n * 2^27 + 33) * 2^19

theorem pair_price : startCost (.memory 2) = 19698747191775461376 := by decide +kernel

theorem charged_append (a b : Journal) :
    journalCost (a ++ b) = journalCost a + journalCost b := by
  simp only [journalCost,ReleaseDebits.starts,Chronology.events,List.flatMap_append,
    List.filterMap_append,cpu,List.map_append,List.sum_append]

theorem bill_at {rs : Journal} {p : Plan Request}
    (align : Aligned p (Chronology.seen rs) (Chronology.events rs)) :
    journalCost rs = cpu (issued p (Chronology.seen rs)) :=
  (ReleaseDebits.cpu_perm (aligned_starts p align)).symm

section Selected
variable {b : FixedExecution.Bound U} {m : Engine B Z A} {seed : Seed}
  {w : Fin CPU.workers} {det : Bool} {sched : Schedule} {pre : FixedExecution.Past}
  {rs : Journal} {obs : List Event} {q : Machine}

local notation "prog" => OuterSource.program b m
local notation "base" => Physical.model (FixedInputs.template (FixedExecution.selection b) prog)
  (FixedInputs.Program.book prog)
local notation "cfg" => Physical.config (FixedInputs.Program.book prog) seed w det

local notation "checked" => Worker.Events.audit cfg sched base obs rs = true

/-- Recover the actual stage and the continuation argument. A stopped
worker satisfying legalEnd can be followed by another stage. The
continuation receives the entire failed view in its keys and the exact
Stage.close projection in its replies. -/
theorem selected_stage (choice : (prog).select pre = some (.search seed w det sched)) (ok : checked) :
    FixedInputs.policy prog pre = some (.search cfg sched) ∧
    complete ((launch cfg sched).game base (2^64)) (Chronology.seen rs) ∧
    obs.filterMap Worker.Events.operation = rs.map Worker.Events.expected ∧
    obs.filterMap (Worker.Events.projected cfg) =
      rs.map (fun r => (r.read.key,r.read.reading.depth)) := by
  obtain ⟨_,done,_,_,_,_,ops,keys⟩ := Worker.Events.audit_sound cfg sched (s := base) ok
  refine ⟨?_,recorded_job done,ops,keys⟩
  rw [FixedInputs.policy,Physical.policy,choice]; rfl

/-- An actual selector step composes even after interruption. There is
no extra inventory for a completed worker that was already issued. -/
theorem continue_at (choice : (prog).select pre = some (.search seed w det sched)) (ok : checked)
    {k : Nat} {later : Seen Request} {xs : List CPU.Start}
    (rest : Recorded base (FixedInputs.policy prog) k
      ((Stage.search cfg sched).close (Chronology.seen rs) :: pre) later xs) :
    Recorded base (FixedInputs.policy prog) (k+1) pre
      (later ++ Chronology.seen rs) (CPU.Bridge.Sequence.inventory (launch cfg sched) (Chronology.seen rs) ++ xs) :=
  .step (selected_stage choice ok).1 (selected_stage choice ok).2.1 rest

private theorem issued_total (xs : List CPU.Start) (a : CPU.Start) (empty : Bool)
    (e : (if empty then [a] else []) ++ xs = [a]) :
    cpu xs + (if empty then startCost a else 0) = startCost a := by
  cases empty with
  | false =>
    have eq : xs = [a] := e
    simp [eq,cpu]
  | true =>
    have eq : xs = [] := List.cons.inj e |>.2
    simp [eq,cpu]

private theorem charged_cut (p : Plan Request) (rs : Journal) (n : Nat)
    (align : Aligned p (Chronology.seen rs) (Chronology.events rs))
    (bill : (if (Chronology.seen rs).isEmpty then [CPU.Start.memory n] else []) ++
      issued p (Chronology.seen rs) = [.memory n]) :
    journalCost rs + (if (Chronology.seen rs).isEmpty then startCost (.memory n) else 0) =
      startCost (.memory n) := by
  rw [bill_at align]
  exact issued_total _ _ _ bill

private theorem charged_view (p : Plan Request) (rs : Journal) (xs : List CPU.Start)
    (align : Aligned p (Chronology.seen rs) (Chronology.events rs))
    (v : Seen Request) (view : Chronology.seen rs = v) (bill : issued p v = xs) :
    journalCost rs = cpu xs := by
  rw [bill_at align,view,bill]

private theorem cut_ledger (c : Config Request) (n : Nat) (w : Fin CPU.workers)
    (cut : boundary c sched (Chronology.seen rs) = some q)
    (size : c.size = w.val+1)
    (charge : c.header.charge = .memory n)
    (align : Aligned (Worker.Events.plan c sched) (Chronology.seen rs) (Chronology.events rs))
    (order : obs = (Worker.Events.journal c sched (Chronology.seen rs)).reverse) :
    let done := q.history.countP passed
    let pending := q.rows.countP busy
    obs = q.history.reverse ∧
    q.history.countP ended + pending = rs.length ∧
    done + pending ≤ w.val + 1 ∧
    ReleaseDebits.fullRows rs = [] ∧
    journalCost rs + (if (Chronology.seen rs).isEmpty then startCost (.memory n) else 0) =
      startCost (.memory n) ∧
    done * place n + pending * place n + (w.val+1-(done+pending)) * place n =
      (w.val+1) * place n ∧
    (w.val+1) * place n ≤ startCost (.memory n) := by
  intro done pending
  have h := worker_cut c sched cut
  have bill := h.2.2.2
  have heldAt := held c sched cut
  have count : done + pending ≤ w.val+1 := heldAt.2.trans_eq size
  rw [Worker.Events.journal.eq_def,cut] at order
  refine ⟨order,?_,count,h.2.2.1,?_,?_,?_⟩
  · simpa only [Chronology.seen,HashRead.history,List.length_reverse,List.length_map]
      using heldAt.1
  · rw [charge] at bill
    exact charged_cut _ _ _ align bill
  · rw [← Nat.add_mul,← Nat.add_mul,Nat.add_sub_of_le count]
  · exact Nat.mul_le_mul_right (place n) (show w.val+1 ≤ 192 from w.isLt)

private theorem single_charge (s : CPU.Start) : cpu [s] = startCost s := by simp [cpu]

private theorem double_charge (s : CPU.Start) : cpu [s,s] = startCost s + startCost s := by
  simp [cpu]

private theorem verified_charge (c : Config Request) (n : Nat)
    (charge : c.header.charge = .memory n)
    (again : c.unmatched.charge = c.header.charge)
    (d : Worker.Events.Demand) {i : Nat} (last : d.finalNonce = some i)
    (value : Nat) (cost : value = cpu (Worker.Events.bill c d ++ [c.header.charge])) :
    let price := startCost (.memory n)
    (d = .check i ∧ value = price) ∨
    (d = .unmatched ∧ i = Worker.sentinel ∧ value = price + price) := by
  intro price
  cases d with
  | check j =>
    have e : j = i := Option.some.inj last
    refine Or.inl ⟨congrArg Worker.Events.Demand.check e,?_⟩
    change value = cpu [c.header.charge] at cost
    rw [charge] at cost
    exact cost.trans (single_charge _)
  | unmatched =>
    have e : Worker.sentinel = i := Option.some.inj last
    refine Or.inr ⟨rfl,e.symm,?_⟩
    change value = cpu [c.unmatched.charge,c.header.charge] at cost
    rw [again,charge] at cost
    exact cost.trans (double_charge _)
  | issue _ _ | exhausted | abort | invalid => cases last

private theorem verify_ledger (c : Config Request) (n : Nat)
    (charge : c.header.charge = .memory n)
    (again : c.unmatched.charge = c.header.charge)
    (align : Aligned (Worker.Events.plan c sched) (Chronology.seen rs) (Chronology.events rs))
    (stop : Worker.Events.next c sched (Chronology.seen rs) = none)
    {v : Seen Request} {i u : Nat} {j : Request}
    (view : Chronology.seen rs = (j,.word u) :: v)
    (prior : boundary c sched v = some q)
    (last : (demand c sched q).finalNonce = some i) :
    let price := startCost (.memory n)
    q.rows.countP busy = 0 ∧ q.history.countP ended + 1 = rs.length ∧
    ReleaseDebits.fullRows rs = [] ∧
    Worker.Events.next c sched (Chronology.seen rs) = none ∧
    ((demand c sched q = .check i ∧ journalCost rs = price) ∨
      (demand c sched q = .unmatched ∧ i = Worker.sentinel ∧ journalCost rs = price + price)) := by
  intro price
  obtain ⟨empty,num,_,_,bare,bill⟩ := final_cut c sched (j := j) (u := u) prior last
  have len := congrArg List.length view
  simp only [Chronology.seen,HashRead.history,List.length_reverse,List.length_map,
    List.length_cons] at len
  refine ⟨empty,by omega,?_,stop,?_⟩
  · rw [ReleaseDebits.fullRows,view]; exact bare
  have cost := charged_view _ _ _ align _ view bill
  exact verified_charge c n charge again (demand c sched q) last _ cost

/-- Only the search starts in the local worker audit are priced here.
An empty local cut has no reply on which to put a start. It carries the
reservation in the segment tail instead. The application selector can
choose only issuing stages. -/
theorem cut_cost (choice : (prog).select pre = some (.search seed w det sched)) (mem : (m.book seed).slot = .memory)
    (ok : checked) (cut : boundary cfg sched (Chronology.seen rs) = some q) :
    let n := (m.book seed).size
    let done := q.history.countP passed
    let pending := q.rows.countP busy
    FixedInputs.policy prog pre = some (.search cfg sched) ∧
    obs = q.history.reverse ∧
    q.history.countP ended + pending = rs.length ∧
    done + pending ≤ w.val + 1 ∧
    ReleaseDebits.fullRows rs = [] ∧
    journalCost rs + (if (Chronology.seen rs).isEmpty then startCost (.memory n) else 0) =
      startCost (.memory n) ∧
    done * place n + pending * place n + (w.val+1-(done+pending)) * place n =
      (w.val+1) * place n ∧
    (w.val+1) * place n ≤ startCost (.memory n) := by
  intro n done pending
  obtain ⟨_,_,_,align,_,order,_⟩ := Worker.Events.audit_sound cfg sched (s := base) ok
  have slot : (cfg).header.slot = .memory := mem
  have size : (cfg).size = w.val+1 := by
    rw [Worker.Config.size,slot]; rfl
  have charge : (cfg).header.charge = .memory n := by
    rw [Header.charge,slot]; rfl
  exact ⟨(selected_stage choice ok).1, cut_ledger cfg n w cut size charge align order⟩

/-- The two-component case also gives a numerical ceiling on the
*remaining* workers after the completed passes, including every busy
lane. This amount is part of the original start. -/
theorem two_components (choice : (prog).select pre = some (.search seed w det sched)) (mem : (m.book seed).slot = .memory)
    (two : (m.book seed).size = 2) (ok : checked)
    (cut : boundary cfg sched (Chronology.seen rs) = some q) :
    let done := q.history.countP passed
    let pending := q.rows.countP busy
    q.history.countP ended + pending = rs.length ∧
    pending ≤ 192 - done ∧
    pending * place 2 ≤ (w.val+1-done) * place 2 ∧
    (w.val+1-done) * place 2 ≤ 19698747191775461376 - done * place 2 ∧
    (rs ≠ [] → journalCost rs = 19698747191775461376) := by
  intro done pending
  obtain ⟨_,_,num,cap,_,cost,_,le⟩ := cut_cost choice mem ok cut
  rw [two,pair_price] at cost le
  have width : w.val+1 ≤ 192 := w.isLt
  have fit : done + pending ≤ w.val+1 := cap
  have spend : done * place 2 + (w.val+1-done) * place 2 ≤ 19698747191775461376 := by
    rw [← Nat.add_mul,Nat.add_sub_of_le (show done ≤ w.val+1 by omega)]
    exact le
  refine ⟨num,by omega,Nat.mul_le_mul_right _ (by omega),by omega,?_⟩
  intro ne
  have nz : (Chronology.seen rs).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have size := congrArg List.length (List.isEmpty_iff.mp yes)
    simp only [Chronology.seen,HashRead.history,List.length_reverse,List.length_map,
      List.length_nil] at size
    exact ne (List.eq_nil_of_length_eq_zero size)
  simpa only [nz,Bool.false_eq_true,↓reduceIte,Nat.add_zero] using cost

/-- Check after the last probe, including a rejected digest or a
scheduler abort before the optional full request. The extra single
verification launch exists only at the unmatched sentinel. -/
theorem verification_cost (choice : (prog).select pre = some (.search seed w det sched)) (mem : (m.book seed).slot = .memory)
    (ok : checked) {v : Seen Request} {i u : Nat} {j : Request}
    (view : Chronology.seen rs = (j,.word u) :: v)
    (prior : boundary cfg sched v = some q)
    (last : (demand cfg sched q).finalNonce = some i) :
    let price := startCost (.memory (m.book seed).size)
    FixedInputs.policy prog pre = some (.search cfg sched) ∧
    q.rows.countP busy = 0 ∧ q.history.countP ended + 1 = rs.length ∧
    ReleaseDebits.fullRows rs = [] ∧
    Worker.Events.next cfg sched (Chronology.seen rs) = none ∧
    ((demand cfg sched q = .check i ∧ journalCost rs = price) ∨
      (demand cfg sched q = .unmatched ∧ i = Worker.sentinel ∧ journalCost rs = price + price)) := by
  intro price
  obtain ⟨_,done,_,align,_⟩ := Worker.Events.audit_sound cfg sched (s := base) ok
  have charge : (cfg).header.charge = .memory (m.book seed).size := by
    rw [CPU.Bridge.Header.charge,show (cfg).header.slot = .memory from mem]; rfl
  have again : (cfg).unmatched.charge = (cfg).header.charge := rfl
  exact ⟨(selected_stage choice ok).1,
    verify_ledger cfg (m.book seed).size charge again align done.2.2 view prior last⟩

/-- Obtain the actual per-lane count and the schedule's whole-block
capacity from the fixed-read audit. The invariant is run on the same
keys and modes as the registered program, for any auxiliary padding. -/
theorem prefix_capacity (choice : (prog).select pre = some (.search seed w det sched)) (mem : (m.book seed).slot = .memory)
    (ok : checked) (cutAt : boundary cfg sched (Chronology.seen rs) = some q)
    (e : Nat) (pad : Request → Blocks.Raw) :
    let t := Worker.Events.job cfg sched base
    let g := FixedInputs.fixedVector (FixedExecution.selection b) prog e pad
    FixedInputs.policy prog pre = some (.search cfg sched) ∧
    visible t (trace t g) = Chronology.seen rs ∧
    q.counts.sum = rs.length ∧
    rs.length ≤ (w.val+1) * (NativeWorkSchedule.rounds (w.val+1) * 65536) ∧
    rs.length ≤ 18446744073709551614 ∧
    Worker.Events.register cfg q.history = some (q.winner.getD Worker.sentinel) ∧
    ∀ i, q.winner = some i → (cfg).header.key i ∈ (Chronology.seen rs).map Prod.fst := by
  intro t g
  have eq := (Worker.Events.audit_sound cfg sched (s := base) ok).2.2.1
  have same : visible t (trace t g) = Chronology.seen rs :=
    (Blocks.WorkView.blake t.next t.req t.fuel t.test (e := e) pad).trans eq.symm
  have bind := Physical.binding (FixedInputs.template (FixedExecution.selection b) prog)
    (prog).book seed w det
  have here : boundary cfg sched (visible t (trace t g)) = some q := by rw [same,cutAt]
  obtain ⟨_,_,_,path,_⟩ := ((Worker.Events.invariant cfg sched bind).tree g).stopped g
  obtain ⟨sum,lt,reg,won⟩ := Worker.Events.publication_order cfg sched bind path here
  have len : (trace t g).length = rs.length := by
    have h : (visible t (trace t g)).length = (trace t g).length :=
      (Blocks.WorkView.shape (mode t) t.next _).2
    rw [same] at h
    simpa only [Chronology.seen,HashRead.history,List.length_reverse,List.length_map] using h.symm
  have cap : rs.length < (cfg).fuel := by rw [← len]; exact lt
  have slot : (cfg).header.slot = .memory := mem
  have bound := Worker.fuel_bound cfg
  refine ⟨(selected_stage choice ok).1,same,sum.symm.trans len,?_,by omega,
    reg (by rw [slot]; rfl),?_⟩
  · have size : (cfg).size = w.val+1 := by rw [Worker.Config.size,slot]; rfl
    rw [Worker.Config.fuel,Worker.Config.cap,size,slot] at cap
    exact Nat.le_of_lt_succ cap
  · intro i hi
    rw [← same]
    have names : (visible t (trace t g)).map Prod.fst = (trace t g).map Prod.fst :=
      (Blocks.WorkView.shape (mode t) t.next _).1
    rw [names]
    exact (won i hi).2.1

end Selected

/-! ## Interrupted registration and the actual independent review -/

open CPU
open GuestPublication (Command)

section Registration
variable {reg : SourceReadback.Log} {qs : List (Command U)} {b : FixedExecution.Bound U}
  {o : HistoryRead.Observation D} {a : Reservation.Attempt D}
  {ev : Evidence D}

theorem interrupted_slot
    (link : SourceReadback.aligned reg qs b.app.scope o.attempts = true)
    (replay : Reservation.replay Integrated.quota o.used o.attempts = true)
    (member : a ∈ o.attempts) (claimed : a.claimed = true) (stop : a.output = none) :
    o.used = false ∧ Reservation.returned o.attempts = [] ∧
    (o.attempts.map ReleaseDebits.attemptCost).sum = ReleaseDebits.attemptCost a ∧
    ∃ i q, SubmissionBinding.index qs b.app.scope = some i ∧ qs[i]? = some q ∧
      q.scope = b.app.scope ∧
      (∀ k r, qs[k]? = some r → r.scope = b.app.scope → k = i) ∧
      SubmissionBinding.commandAt qs b = ReleaseIndependent.read q := by
  obtain ⟨fresh,only,events,_⟩ := Reservation.exclusive replay member claimed
  have len : (SubmissionBinding.positions qs b.app.scope).length = 1 := by
    rw [SourceReadback.multiplicity link,only]; rfl
  obtain ⟨i,pos⟩ : ∃ i, SubmissionBinding.positions qs b.app.scope = [i] := by
    cases h : SubmissionBinding.positions qs b.app.scope with
    | nil => simp [h] at len
    | cons i xs =>
      cases xs with
      | nil => exact ⟨i,rfl⟩
      | cons j ys => simp [h] at len
  have idx := (SubmissionBinding.index_iff ..).mpr pos
  obtain ⟨⟨q,atQ,name⟩,unique⟩ := SubmissionBinding.unique_index idx
  refine ⟨fresh,(Reservation.interrupted replay member claimed stop).2,?_,
    i,q,idx,atQ,name,unique,?_⟩
  · rw [ReleaseDebits.attempts_eq,Reservation.launches,events]; rfl
  · rw [SubmissionBinding.commandAt,idx,Option.bind_some,atQ,Option.bind_some]

/-- The registration record gives a slot even if replay of that command
fails. Only the independent assignment test supplies the guest link. -/
theorem interrupted_assignment [DecidableEq U]
    (link : SourceReadback.aligned reg qs b.app.scope o.attempts = true)
    (replay : Reservation.replay Integrated.quota o.used o.attempts = true)
    (member : a ∈ o.attempts) (claimed : a.claimed = true) (stop : a.output = none) :
    ∃ i q, SubmissionBinding.index qs b.app.scope = some i ∧ qs[i]? = some q ∧
      (ReleaseIndependent.owner b (ReleaseIndependent.prepare qs) (some i) = true ↔
        ∃ r, GuestPublication.replay q = some r ∧ ReleaseIndependent.rebind b q = some b ∧
          q.limit = b.site.budget ∧ r.result.b = (FixedExecution.selection b).batch) := by
  obtain ⟨_,_,_,i,q,idx,atQ,_⟩ := interrupted_slot (b := b) link replay member claimed stop
  refine ⟨i,q,idx,atQ,?_⟩
  rw [ReleaseIndependent.owner_iff]
  constructor
  · rintro ⟨j,p,r,same,atP,more⟩
    cases Option.some.inj same
    cases Option.some.inj (atQ.symm.trans atP)
    exact ⟨r,more⟩
  · rintro ⟨r,more⟩
    exact ⟨i,q,r,rfl,atQ,more⟩

theorem no_dump (i : Selection W) (p : Program S Z A)
    (absent : ev.capture = none ∨
      ∃ x, ev.capture = some x ∧ Reservation.returned x.attempts = []) :
    ReleaseIndependent.checkedDump i p ev = none := by
  rw [ReleaseIndependent.checkedDump]
  rcases absent with miss | ⟨x,cap,empty⟩
  · rw [miss]; rfl
  rw [cap,Option.bind_some,GuestPublication.return_exact,← BudgetProjection.verify_eq]
  cases h : BudgetProjection.verify i p ev.journal ev.provider x with
  | none => rfl
  | some v =>
    obtain ⟨t,hist,d⟩ := v
    obtain ⟨_,_,_,_,run,_⟩ := HistoryRead.checks (BudgetProjection.checked h).1
    have only := (HistoryRead.cpu_checked run).2.1
    rw [empty] at only
    contradiction

theorem stopped_review [DecidableEq U] (m : Engine B Z A) (slot : Option Nat)
    (bits : Nat) (bad : Adapter.Reader) (raw : ReleaseIndependent.Readback) (z : Result)
    (absent : ev.capture = none ∨
      ∃ x, ev.capture = some x ∧ Reservation.returned x.attempts = []) :
    let verdict := ReleaseIndependent.inspect b (OuterSource.program b m) ev
      (ReleaseIndependent.prepare qs) slot bits bad raw z
    verdict.ready = false ∧ verdict.review = z.isSome ∧ verdict.covered = false := by
  intro verdict
  have no := no_dump (FixedExecution.selection b) (OuterSource.program b m) absent
  cases z <;> simp [verdict,ReleaseIndependent.inspect,no,
    ReleaseIndependent.Verdict.review,ReleaseIndependent.Verdict.covered]

end Registration

/-! ## Physical windows on the original journal

Offsets are chronological. The split works at every pair of offsets,
including missing observations or cuts beyond the end. A claimed
interruption is never treated as a quota certificate.
-/

structure Window where
  offset : Nat
  count : Nat

def Window.rows (w : Window) (log : Journal) :=
  (log.drop w.offset).take w.count

def Window.rest (w : Window) (log : Journal) :=
  journalCost (log.take w.offset) + journalCost ((log.drop w.offset).drop w.count)

theorem window_split (w : Window) (log : Journal) :
    journalCost (w.rows log) + w.rest log = journalCost log := by
  have split (xs : Journal) (i : Nat) :
      journalCost (xs.take i) + journalCost (xs.drop i) = journalCost xs := by
    rw [← charged_append,List.take_append_drop]
  have a := split log w.offset
  have b := split (log.drop w.offset) w.count
  unfold Window.rows Window.rest
  omega

def residualWork (w : Window) (ev : Evidence D) :=
  w.rest ev.journal + ReleaseDebits.supplement ev.journal ev.capture

theorem app_work (b : FixedExecution.Bound U) (m : Engine B Z A) (w : Window) (ev : Evidence D) :
    let p := OuterSource.program b m
    journalCost (w.rows ev.journal) + residualWork w ev =
      ReleaseDebits.completeCost p ev.journal + ReleaseDebits.supplement ev.journal ev.capture := by
  intro p
  have joined : Joined (FixedInputs.policy p) p.count [] :=
    FixedInputs.Issuing.joined p (FixedExecution.choose (FixedExecution.driver b.app m)) rfl
  rw [ReleaseDebits.joined_cost _ _ joined,residualWork,← Nat.add_assoc,window_split]

theorem interrupted_work (w : Window) {ev : Evidence D} {o : HistoryRead.Observation D}
    (cap : ev.capture = some o) {a : Reservation.Attempt D}
    (replay : Reservation.replay Integrated.quota o.used o.attempts = true)
    (member : a ∈ o.attempts) (claimed : a.claimed = true) :
    residualWork w ev = w.rest ev.journal +
      (if Chronology.events ev.journal = a.events then 0 else ReleaseDebits.attemptCost a) := by
  have events := (Reservation.exclusive replay member claimed).2.2.1
  rw [residualWork,cap,ReleaseDebits.supplement,events,ReleaseDebits.attempts_eq,
    Reservation.launches,events]; rfl

/-- The window's invoice, including outstanding workers, is already in
the journal. No rebate follows from stopped replay. Exact agreement of
the event streams eliminates the supplementary duplicate invoice. -/
theorem quota_window (w : Window) {ev : Evidence D} {o : HistoryRead.Observation D}
    (cap : ev.capture = some o)
    (same : Chronology.events ev.journal = Reservation.observed o.attempts)
    (ok : CPU.check Integrated.quota (Reservation.launches o.attempts) = true) :
    journalCost (w.rows ev.journal) + residualWork w ev ≤ cpuLimit ∧
    residualWork w ev ≤ 555431909403850702848 - journalCost (w.rows ev.journal) := by
  have le : journalCost ev.journal ≤ cpuLimit := by
    rw [journalCost,ReleaseDebits.starts,same]
    exact ReleaseDebits.cpu_le ok
  have cost : journalCost (w.rows ev.journal) + residualWork w ev ≤ cpuLimit := by
    rw [residualWork,cap,ReleaseDebits.supplement,ite_eq_left same,Nat.add_zero,window_split]
    exact le
  refine ⟨cost,?_⟩
  unfold cpuLimit at cost
  omega

/-! ## Outside channels

Use the memory work word in the original read, before deduplication.
The bound on hidden lanes concerns names in the original ideal model.
It does not turn a work word into a full exposure. A probe and a
verification can describe the same set of possible names.
-/

open LocalPrices (Assignment Tag tagAt)
open ReleaseDebits (Code code missing names)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open NativeSampler.Memory (Lane)
open WhirLocal.Packing (cell)
open scoped Classical

def short (r : Record) : Option (Request × Nat) :=
  if MemoryLabels.memory r then
    match r.read.reading.view with
    | .word x => some (r.read.key,x)
    | _ => none
  else none

def wordsAt (rs : Journal) := rs.filterMap short

theorem word_count (rs : Journal) :
    (wordsAt rs).length = MemoryLabels.observed rs + rs.countP MemoryDecode.verification := by
  unfold wordsAt
  induction rs with
  | nil => rfl
  | cons r xs ih =>
    rw [List.filterMap_cons,MemoryLabels.observed_cons,List.countP_cons]
    cases h : r.read.reading <;> cases m : r.read.args.src.isMemory <;>
      simp only [short,MemoryLabels.memory,MemoryLabels.probe,MemoryDecode.verification,
        h,m,HashRead.Reading.view,Bool.false_eq_true,↓reduceIte,Option.isSome_some,
        Option.isSome_none,List.length_cons] at ih ⊢ <;> omega

theorem labelled_words {d : MemoryLabels.Export} {rs : Journal} {o : MemoryLabels.Output}
    (run : MemoryLabels.run d rs = some o) :
    (wordsAt rs).length = MemoryDecode.gaps o rs +
      MemoryLabels.total o.capture o.entries + rs.countP MemoryDecode.verification := by
  rw [word_count,MemoryDecode.issues run]

theorem word_limit (rs : Journal) : (wordsAt rs).length ≤ rs.length := by
  exact List.length_filterMap_le short rs

noncomputable section

def band (x : Request × Nat) : Finset Code :=
  (Finset.univ : Finset Lane).image fun l =>
    (ReleaseDebits.address x.1,true,x.2,NativeSampler.words l)

def bands (rs : Journal) := (wordsAt rs).toFinset.biUnion band

theorem band_size (x : Request × Nat) : (band x).card ≤ 2^192 := by
  unfold band
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_univ,NativeSampler.Memory.lane_size]

theorem bands_size (rs : Journal) :
    (bands rs).card ≤ (wordsAt rs).toFinset.card * 2^192 ∧
    (wordsAt rs).toFinset.card * 2^192 ≤ (wordsAt rs).length * 2^192 := by
  refine ⟨?_,Nat.mul_le_mul_right _ (List.toFinset_card_le _)⟩
  unfold bands
  refine le_trans Finset.card_biUnion_le ?_
  calc
    _ ≤ ∑ _x ∈ (wordsAt rs).toFinset, (2^192 : Nat) :=
      Finset.sum_le_sum fun x _ => band_size x
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]

/-- The word is constrained by an actual stopped play. This argument
uses no agreement about unobserved fields. -/
theorem observed_word (s : Scenario Request Z) (g : VectorTable Request)
    {j : Request} {u : Nat} (mem : mode s j = true)
    (seen : (j,.word u) ∈ visible s (trace s g)) :
    code (tagAt s g j) ∈ band (j,u) := by
  have past (n : Nat) (h : Seen Request)
      (init : (j,.word u) ∈ h → ∃ d, Visible.word u = ReleaseCoverageCount.answer s g j d)
      (hit : (j,.word u) ∈ Blocks.WorkView.play s.next (ReleaseCoverageCount.answer s g) n h) :
      ∃ d, Visible.word u = ReleaseCoverageCount.answer s g j d := by
    induction n generalizing h with
    | zero => exact init hit
    | succ n ih =>
      rw [Blocks.WorkView.play] at hit
      cases step : s.next h with
      | none => rw [step] at hit; exact init hit
      | some x =>
        obtain ⟨k,d⟩ := x
        rw [step] at hit
        refine ih _ ?_ hit
        intro found
        rcases List.mem_cons.mp found with eq | old
        · obtain ⟨rfl,eq⟩ := Prod.mk.inj eq
          exact ⟨d,eq⟩
        · exact init old
  rw [ReleaseCoverageCount.played] at seen
  obtain ⟨d,eq⟩ := past _ [] (by simp) seen
  have value : u = (g j).val.2.1 := by
    cases d <;> simp only [ReleaseCoverageCount.answer,mem,Blocks.WorkView.reveal,
      Visible.word.injEq,reduceCtorEq] at eq
    exact eq
  rw [value,LocalPrices.tagAt,ite_eq_left mem]
  exact Finset.mem_image.mpr ⟨(cell (g j)).2.2,Finset.mem_univ _,rfl⟩

/-- If the selector addresses this recorded window of the stopped
play, a full occurrence is an exact name. A memory word occurrence
restricts it to a band. Extra earlier/later rows and repeated reads
cause no ambiguity about the table value. -/
theorem selected_name (s : Scenario Request Z) (g : VectorTable Request)
    (pick : ReleaseCoverageCount.Pick) (rs : Journal) (more older : Seen Request)
    (order : visible s (trace s g) = more ++ (Chronology.seen rs ++ older)) :
    let j := pick (trace s g)
    let u := code (tagAt s g j)
    (ReleaseDebits.exposes rs j → u ∈ names rs) ∧
    (mode s j = true → ∀ w, (j,w) ∈ wordsAt rs → u ∈ bands rs) := by
  intro j u
  constructor
  · rintro ⟨x,y,h,eq⟩
    have seen : (j,x) ∈ visible s (trace s g) := by
      rw [order]; exact List.mem_append_right _ (List.mem_append_left _ h)
    have same : u = y := ReleaseDebits.visible_name s g j x y seen eq
    rw [same]
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨(j,x),h,eq⟩)
  · intro mem w hit
    refine Finset.mem_biUnion.mpr ⟨(j,w),List.mem_toFinset.mpr hit,?_⟩
    apply observed_word s g mem
    obtain ⟨r,occ,eq⟩ := List.mem_filterMap.mp hit
    have pair : r.read.pair = (j,.word w) := by
      unfold short at eq
      split at eq
      · split at eq
        · next v h =>
          obtain ⟨hj,hw⟩ := Prod.mk.inj (Option.some.inj eq)
          exact Prod.ext hj (h.trans (congrArg Visible.word hw))
        · contradiction
      · contradiction
    rw [order]
    apply List.mem_append_right
    apply List.mem_append_left
    rw [Chronology.seen,HashRead.history,List.mem_reverse]
    exact List.mem_map.mpr ⟨r.read,List.mem_map.mpr ⟨r,occ,rfl⟩,pair⟩

/-- Keep the complement. In particular, a transfer on a different
view need not use a name from this journal, and the wire gate can
leave transfer payment empty even when a prefix had a full reply. -/
def outsideNames (rs : Journal) (z : Finset (Tag Request)) (paid : Finset Code) :=
  missing z paid \ bands rs

theorem outside_cause (s : Scenario Request Z) (pick : ReleaseCoverageCount.Pick)
    (event : ReleaseCoverageCount.Event) (rs : Journal) (paid : Finset Code) {u : Code}
    (left : u ∈ outsideNames rs (LocalPrices.tags s pick event) paid) :
    u ∉ paid ∧ ∃ g : VectorTable Request,
      let h := trace s g
      event h ∧ code (tagAt s g (pick h)) = u ∧
      ∀ more older, visible s h = more ++ (Chronology.seen rs ++ older) →
        (names rs ⊆ paid → ¬ ReleaseDebits.exposes rs (pick h)) ∧
        (mode s (pick h) = true → ∀ w, (pick h,w) ∉ wordsAt rs) := by
  obtain ⟨gap,out⟩ := Finset.mem_sdiff.mp left
  obtain ⟨no,g,yes,eq⟩ := (ReleaseDebits.missing_iff s pick event paid u).mp gap
  refine ⟨no,g,yes,eq,?_⟩
  intro more older order
  have hit := selected_name s g pick rs more older order
  rw [← eq] at no out
  exact ⟨fun sub exp => no (sub (hit.1 exp)),fun m w hw => out (hit.2 m w hw)⟩

def consumed (z : Finset (Tag Request)) (paid : Finset Code) :=
  z.image code ∩ paid

def outstanding (rs : Journal) (z : Finset (Tag Request)) (paid : Finset Code) :=
  missing z paid ∩ bands rs

theorem partition (rs : Journal) (z : Finset (Tag Request)) (paid : Finset Code) :
    z.card = (consumed z paid).card + (outstanding rs z paid).card +
      (outsideNames rs z paid).card := by
  have a := Finset.card_sdiff_add_card_inter (z.image code) paid
  have b := Finset.card_sdiff_add_card_inter (missing z paid) (bands rs)
  rw [Finset.card_image_of_injective z ReleaseDebits.code_inj] at a
  unfold consumed outstanding outsideNames
  unfold missing at b ⊢
  omega

/-- Remove all names already in the bill before bounding the band. -/
theorem word_debit (rs : Journal) (z : Finset (Tag Request)) (paid : Finset Code) :
    (outstanding rs z paid).card + (bands rs ∩ paid).card ≤
        (wordsAt rs).toFinset.card * 2^192 := by
  have sub : outstanding rs z paid ⊆ bands rs \ paid := by
    intro u h
    obtain ⟨left,right⟩ := Finset.mem_inter.mp h
    exact Finset.mem_sdiff.mpr ⟨right,(Finset.mem_sdiff.mp left).2⟩
  have disjoint := Finset.card_sdiff_add_card_inter (bands rs) paid
  exact (Nat.add_le_add_right (Finset.card_le_card sub) _).trans
    (disjoint.le.trans (bands_size rs).1)

/-- The entire selected window is used. In particular, counting the
busy probes again after counting the rows would be incorrect. -/
theorem stopped_band {c : Config Request} {sched : Schedule} {q : Machine} {rs : Journal}
    (cut : boundary c sched (Chronology.seen rs) = some q)
    (z : Finset (Tag Request)) (paid : Finset Code) :
    (outstanding rs z paid).card + (bands rs ∩ paid).card ≤
      (q.history.countP ended + q.rows.countP busy) * 2^192 := by
  have count := (held c sched cut).1
  simp only [Chronology.seen,HashRead.history,List.length_reverse,List.length_map] at count
  rw [count]
  exact (word_debit rs z paid).trans ((bands_size rs).2.trans
    (Nat.mul_le_mul_right _ (word_limit rs)))

/-- In exact mode use only realized missing names. In ceiling mode
one may instead reserve unrepresented lanes for every distinct word
in the window. Empty intersections need no reservation in either mode.
The other missing names remain explicit under both choices. -/
def channel (ceiling : Bool) (rs : Journal) (z : Finset (Tag Request)) (paid : Finset Code) :=
  let n := (outstanding rs z paid).card
  let cap := (wordsAt rs).toFinset.card * 2^192 - (bands rs ∩ paid).card
  (consumed z paid).card + (if ceiling = true ∧ n ≠ 0 then cap else n) +
    (outsideNames rs z paid).card

theorem channel_le (ceiling : Bool) (rs : Journal) (z : Finset (Tag Request))
    (paid : Finset Code) : z.card ≤ channel ceiling rs z paid := by
  have le := word_debit rs z paid
  rw [partition rs z paid]
  dsimp only [channel]
  split <;> omega

theorem channel_exact (rs : Journal) (z : Finset (Tag Request)) (paid : Finset Code) :
    channel false rs z paid = z.card := by
  simpa only [channel,Bool.false_eq_true,false_and,ite_false] using (partition rs z paid).symm

/-! ## Original population

The start decomposition is an identity for every physical window.
An invalid window gives no worker theorem. No member is dropped by a
failed gate, an absent observation, a negative result, or an overrun.
The three maxima are taken separately before rounding.
-/

def channels (ceiling : Bool) (rs : Journal) (i : Selection W) (p : Program S Z A)
    (a : Assignment) (valid : Digest → Prop) (bits : Nat) (bad : Adapter.Reader)
    (paid : ReleaseDebits.Covers) : ReleaseDebits.Counts :=
  ⟨channel ceiling rs (LocalPrices.extraTags i p a) paid.extra,
   channel ceiling rs (LocalPrices.boundaryTags i p valid a bits bad) paid.boundary,
   channel ceiling rs (LocalPrices.transferTags i p a bits bad) paid.transfer⟩

section Population
variable (labels : C → T) (jobs : T → FixedExecution.Bound U)
  (build : C → App U → Engine B Z A) (obs : C → Evidence D)
  (windows : C → Window) (bits : Nat) (bad : Adapter.Reader)
  (valid : Digest → Prop) (a : C → Assignment) (cs : Finset C)

local notation "fam" => FixedExecution.family labels jobs build
local notation "paidAt" => ReleaseDebits.perCoin fam obs bits bad

def windowCost (cs : Finset C) (obs : C → Evidence D) (windows : C → Window) :=
  ∑ c ∈ cs, journalCost ((windows c).rows (obs c).journal)

def remainingCost (cs : Finset C) (obs : C → Evidence D) (windows : C → Window) :=
  ∑ c ∈ cs, residualWork (windows c) (obs c)

theorem population_split :
    windowCost cs obs windows + remainingCost cs obs windows =
      ReleaseDebits.total cs obs (ReleaseDebits.work fam) := by
  unfold windowCost remainingCost ReleaseDebits.total
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact app_work (jobs (labels c)) (build c (jobs (labels c)).app) (windows c) (obs c)

def atCoin (ceiling : Bool) (c : C) :=
  channels ceiling ((windows c).rows (obs c).journal) ((fam).selected c)
    ((fam).program c) (a c) valid bits bad (paidAt c)

local notation "invoice" => atCoin labels jobs build obs windows bits bad valid a

def debit (ceiling : Bool) :=
  ReceiptCoverage.outside
    (cs.sup fun c => (invoice ceiling c).extra)
    (cs.sup fun c => (invoice ceiling c).boundary)
    (cs.sup fun c => (invoice ceiling c).transfer)

local notation "price" => debit labels jobs build obs windows bits bad valid a cs

theorem debit_exact :
    price false = ReceiptCoverage.actualDebit fam valid cs a bits bad := by
  simp only [debit,atCoin,channels,channel_exact,ReceiptCoverage.actualDebit,
    ReceiptCoverage.tagPeak]

theorem debit_le (ceiling : Bool) :
    ReceiptCoverage.actualDebit fam valid cs a bits bad ≤ price ceiling := by
  unfold debit
  apply ReceiptCoverage.actualDebit_le
  constructor
  · intro c hc
    exact (channel_le ceiling ((windows c).rows (obs c).journal) _ (paidAt c).extra).trans
      (Finset.le_sup (f := fun k => (invoice ceiling k).extra) hc)
  · intro c hc
    exact (channel_le ceiling ((windows c).rows (obs c).journal) _ (paidAt c).boundary).trans
      (Finset.le_sup (f := fun k => (invoice ceiling k).boundary) hc)
  · intro c hc
    exact (channel_le ceiling ((windows c).rows (obs c).journal) _ (paidAt c).transfer).trans
      (Finset.le_sup (f := fun k => (invoice ceiling k).transfer) hc)

variable [DecidableEq U] (commands : List (Command U))
  (raw : C → ReleaseIndependent.Readback) (result : C → Result)


local notation "reviewAt" => ReleaseIndependent.checkAt labels jobs build obs
  (ReleaseIndependent.prepare commands) (fun c => SubmissionBinding.index commands (FixedExecution.App.scope (FixedExecution.Bound.app (jobs (labels c))))) bits bad raw result

theorem whole (ceiling : Bool) :
    ReleaseIndependent.fits cs.card
      (cs.filter fun c => (reviewAt c).review = true).card (price ceiling) = true ↔
    windowCost cs obs windows + remainingCost cs obs windows +
      ReleaseDebits.total cs obs (ReleaseDebits.spare fam) +
      cs.card * (54 * localPrice + cpuOverlap workers 54 5) +
      price ceiling * cs.card +
      (cs.filter fun c => (reviewAt c).review = true).card * 2^209 ≤
    cs.card * 2^69 + ReleaseDebits.total cs obs (ReleaseDebits.overrun fam) := by
  rw [population_split labels jobs build obs windows cs,ReleaseIndependent.fits,
    decide_eq_true_eq,← ReleaseDebits.population_balance fam cs obs,
    Nat.mul_add cs.card (54 * localPrice + cpuOverlap workers 54 5),
    Nat.mul_comm MeasuredBudget.publicRoom cs.card]
  omega

theorem receipt (ceiling : Bool) (live : cs.Nonempty)
    (ok : ReleaseIndependent.fits cs.card
      (cs.filter fun c => (reviewAt c).review = true).card (price ceiling) = true) :
    0 < cs.card ∧
      (cs.filter fun c => Ledger.NativeReceiptBudget.wrong (ReleaseReadback.model valid)
        (ReleaseCertificate.observation (jobs (labels c)).guest (result c))).card * 2^140 ≤
        cs.card := by
  have fit := (ReleaseIndependent.fits_iff labels jobs build obs (fun c => SubmissionBinding.index commands (FixedExecution.App.scope (FixedExecution.Bound.app (jobs (labels c))))) bits bad raw result
    commands cs _).mp ok
  exact AcceptedClasses.production obs cs result labels jobs build commands valid a bits bad live
    (ReceiptCoverage.countsFit_mono le_rfl
      (debit_le labels jobs build obs windows bits bad valid a cs ceiling) fit)

end Population
end

/-! ## A selected initial memory search on the original stopped game

The next segment is arbitrary. At a worker boundary every previous
request was issued by the left segment. Recover the starts from the
actual chain even if the next operation would have run the continuation.
This calculation has no assumption about a capture or its legal end.
-/

theorem before_next (c : Config Request) (sched : Schedule)
    (later : Seen Request → Segment Request) {v : Seen Request} {q : Machine}
    (state : boundary c sched v = some q) :
    cut (launch c sched) v = .left v ∧
    issued (link (launch c sched) later).plan v = issued (Worker.Events.plan c sched) v := by
  induction v generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons x v ih =>
    obtain ⟨j,y⟩ := x
    cases y with
    | lookup | memory => contradiction
    | word u =>
      rw [boundary] at state
      obtain ⟨t,prior,step⟩ := Option.bind_eq_some_iff.mp state
      cases turn : demand c sched t <;> rw [turn] at step <;> try contradiction
      rename_i i k
      have ask : (launch c sched).call v =
          some (c.header.key (NativeWorkSchedule.nonce c.size i k),.probe) := by
        change Worker.Events.next c sched v = _
        simp only [Worker.Events.next,prior,turn,Worker.Events.request]
      obtain ⟨pos,order⟩ := ih prior
      constructor
      · simp only [cut,pos,ask]
      · rw [issued,issued,order]
        change (dispatch (launch c sched) later (cut (launch c sched) v)).starts ++ _ = _
        rw [pos,dispatch,ask]; rfl

theorem no_tail (b : FixedExecution.Bound U) (m : Engine B Z A) (v : Seen Request) :
    ReleaseDebits.lastBatch (OuterSource.program b m) v = [] := by
  let p := OuterSource.program b m
  have joined : Joined (FixedInputs.policy p) p.count [] :=
    FixedInputs.Issuing.joined p (FixedExecution.choose (FixedExecution.driver b.app m)) rfl
  change ReleaseDebits.lastBatch p v = []
  unfold ReleaseDebits.lastBatch limitTail
  split
  · rfl
  · rename_i stop
    simp only [closed p.count [] joined _ stop,ite_self]

section Initial
variable (b : FixedExecution.Bound U) (m : Engine B Z A)
  {seed : Seed} {w : Fin CPU.workers} {det : Bool} {sched : Schedule} {q : Machine}

local notation "programAt" => OuterSource.program b m
local notation "configAt" => Physical.config (FixedInputs.Program.book programAt) seed w det
local notation "gameAt" => FixedInputs.stopped (FixedExecution.selection b) programAt

theorem first_inventory {k : Nat} (budget : (programAt).count = k+1)
    (choice : (programAt).select [] = some (.search seed w det sched))
    (mem : (m.book seed).slot = .memory) {v : Seen Request}
    (cutAt : boundary configAt sched v = some q) (nonempty : v ≠ []) :
    ReleaseDebits.settled programAt v = [.memory (m.book seed).size] := by
  have pick : FixedInputs.policy programAt [] = some (.search configAt sched) := by
    rw [FixedInputs.policy,Physical.policy,choice]
    rfl
  have charge : (configAt).header.charge = .memory (m.book seed).size := by
    rw [CPU.Bridge.Header.charge,show (configAt).header.slot = .memory from mem]
    rfl
  have paid := (worker_cut configAt sched cutAt).2.2.2
  have skip : v.isEmpty = false := by
    cases v with
    | nil => contradiction
    | cons => rfl
  rw [skip,ite_eq_right Bool.false_ne_true,List.nil_append,charge] at paid
  rw [ReleaseDebits.settled,no_tail,List.nil_append,FixedInputs.plan,
    CPU.Bridge.Sequence.plan,budget,chain,pick]
  refine Eq.trans (before_next configAt sched _ cutAt).2 ?_
  exact paid

/-- A two-component first launch, at any configured CPU width.
This is the actual stopped execution and its original reservation.
The bound includes all discarded worker passes and all busy lanes.
No log equality, success, or assertion about the arbiter is an input. -/
theorem stopped_first {k : Nat} (budget : (programAt).count = k+1)
    (choice : (programAt).select [] = some (.search seed w det sched))
    (mem : (m.book seed).slot = .memory) (two : (m.book seed).size = 2)
    (g : VectorTable Request)
    (cutAt : boundary configAt sched (visible gameAt (trace gameAt g)) = some q)
    (nonempty : visible gameAt (trace gameAt g) ≠ []) :
    let s := gameAt
    let v := visible s (trace s g)
    v.filterMap ReleaseDebits.readCode = [] ∧
    q.history.countP ended + q.rows.countP busy = v.length ∧
    (q.history.countP passed + q.rows.countP busy) * place 2 ≤ 19698747191775461376 ∧
    cpu (ReleaseDebits.settled programAt v) = 19698747191775461376 ∧
    ∃ xs : List (CPU.Launch Request),
      ((trace s g).map Prod.fst).Perm (xs.flatMap fun x => x.job.keys) ∧
      (xs.map CPU.Launch.start).Perm [.memory 2] ∧
      ((xs.map CPU.Launch.run).map WorkStops.Run.total).sum ≤ 19698747191775461376 := by
  intro s v
  have order : ReleaseDebits.settled programAt v = [.memory 2] := by
    rw [first_inventory b m budget choice mem cutAt nonempty,two]
  have cost : cpu (ReleaseDebits.settled programAt v) = 19698747191775461376 := by
    rw [order]
    simp only [cpu,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,pair_price]
  have live := held configAt sched cutAt
  obtain ⟨run,_⟩ := ReleaseDebits.stopped_jobs (FixedExecution.selection b) programAt g
  obtain ⟨xs,_,keys,jobs,_,starts⟩ := run
  have le := ReleaseDebits.runs_le s g xs (ReleaseDebits.settled programAt v) starts jobs
  refine ⟨(worker_cut configAt sched cutAt).2.2.1,live.1,?_,cost,xs,keys,?_,le.trans_eq cost⟩
  · have size : (configAt).size = w.val+1 := by
      rw [Worker.Config.size,show (configAt).header.slot = .memory from mem]
      rfl
    rw [← pair_price]
    exact Nat.mul_le_mul_right (place 2) (live.2.trans (size.le.trans w.isLt))
  · rw [← order]
    exact starts

end Initial

/-! ## Exclusion test for an interrupted search or a verifier stop

The alternatives below concern the complete stopped view. A word-only
suffix after earlier full replies does not suffice. No payment or
conformance assumption about other coins is used to state the test.
-/

theorem no_full_at_cut (c : Config Request) (sched : Schedule) (v : Seen Request)
    (stop : (boundary c sched v).isSome = true ∨ (verified c sched v).isSome = true) :
    v.filterMap ReleaseDebits.readCode = [] := by
  rcases stop with before | after
  · obtain ⟨_,state⟩ := Option.isSome_iff_exists.mp before
    exact (worker_cut c sched state).2.2.1
  · obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp after
    cases v with
    | nil => contradiction
    | cons x v =>
      obtain ⟨j,y⟩ := x
      cases y with
      | lookup | memory => contradiction
      | word u =>
        rw [verified] at h
        obtain ⟨q,state,_⟩ := Option.bind_eq_some_iff.mp h
        exact (worker_cut c sched state).2.2.1

section Exclusion
variable (labels : C → T) (jobs : T → FixedExecution.Bound U)
  (build : C → App U → Engine B Z A) (obs : C → Evidence D)
  (windows : C → Window) (bits : Nat) (bad : Adapter.Reader)
  (valid : Digest → Prop) (a : C → Assignment) (cs : Finset C)

local notation "familyAt" => FixedExecution.family labels jobs build
local notation "spentAt" => debit labels jobs build obs windows bits bad valid a cs

/-- Any one such failure on one original table excludes both numerical
tests at *every* fault count. Extra is a separate raw-log predicate.
This implication does not require it to depend only on the view. -/
theorem excludes (c : C) (hc : c ∈ cs) (g : VectorTable Request)
    (cfg : Config Request) (sched : Schedule)
    (stop : let s := FixedInputs.stopped ((familyAt).selected c) ((familyAt).program c)
            let v := visible s (trace s g)
            (boundary cfg sched v).isSome = true ∨ (verified cfg sched v).isSome = true)
    (violation : let i := (familyAt).selected c
                 let p := (familyAt).program c
                 let h := trace (FixedInputs.stopped i p) g
                 LocalPrices.transportCheck i p bits bad h ∨
                   LocalPrices.boundaryCheck i p valid bits bad h)
    (ceiling : Bool) (faults : Nat) :
    ReleaseIndependent.fits cs.card faults (spentAt ceiling) = false := by
  let s := FixedInputs.stopped ((familyAt).selected c) ((familyAt).program c)
  have empty := no_full_at_cut cfg sched (visible s (trace s g)) stop
  apply Bool.eq_false_iff.mpr
  intro paid
  have ok : ReceiptCoverage.countsFit cs.card faults (spentAt ceiling) := by
    rw [ReleaseIndependent.fits,decide_eq_true_eq] at paid
    exact paid
  have enough : ReceiptCoverage.countsFit cs.card faults
      (ReleaseCoverageCount.debit familyAt valid cs a bits bad) := by
    rw [ReleaseCoverageCount.debit_eq]
    exact ReceiptCoverage.countsFit_mono le_rfl
      (debit_le labels jobs build obs windows bits bad valid a cs ceiling) ok
  obtain ⟨_,_,_,_,all⟩ :=
    ReleaseCoverageCount.affordable familyAt valid cs a bits bad faults enough c hc
  have impossible (z : Finset (Tag Request)) :
      ¬ ReleaseCoverageCount.shown (visible s (trace s g)) z := by
    rintro ⟨u,_,hit⟩
    rw [empty] at hit
    cases hit
  rcases violation with transport | outside
  · exact impossible _ ((all g).1 transport)
  · exact impossible _ ((all g).2 outside)

end Exclusion

/-! ## Executable first-search case

This test consumes the registered selector at the empty past. The
engine supplies both the book and the scheduler. There is no supplied
width, launch identity, prior history or position in this test. The
journal is checked in its entirety as a single aborted worker job.
Other cuts can use the earlier window lemmas. Failure leaves the
whole CPU invoice in remainingCost.
-/

def auditAt (i : Selection W) (p : Program S Z A) (c : Config Request) (sched : Schedule)
    (events : List Event) (rs : Journal) : Bool :=
  let t := Worker.Events.job c sched (FixedInputs.template i p)
  let v := Chronology.seen rs
  Chronology.scan t (Worker.Events.plan c sched) [] rs &&
    ReadCheck.recordsAt id (fun j => some (p.book j.1).slot) rs &&
    decide (rs.length ≤ t.fuel) &&
    Worker.Events.legalEnd c sched v &&
    decide (events = (Worker.Events.journal c sched v).reverse) &&
    decide (events.filterMap Worker.Events.operation = rs.map Worker.Events.expected)

theorem scan_eq (x y : Scenario Request Z) (p : Plan Request) (same : x.next = y.next)
    (v : Seen Request) (rs : Journal) :
    Chronology.scan x p v rs = Chronology.scan y p v rs := by
  induction rs generalizing v with
  | nil => rw [Chronology.scan,Chronology.scan,same]
  | cons r rs ih => rw [Chronology.scan,Chronology.scan,same,ih]

theorem audit_eq (i : Selection W) (p : Program S Z A) (c : Config Request) (sched : Schedule)
    (events : List Event) (rs : Journal) :
    auditAt i p c sched events rs = Worker.Events.audit c sched
      (Physical.model (FixedInputs.template i p) p.book) events rs := by
  let x := Worker.Events.job c sched (FixedInputs.template i p)
  let y := Worker.Events.job c sched (Physical.model (FixedInputs.template i p) p.book)
  have slots : (fun j : Request => some (p.book j.1).slot) =
      fun j => (y.test j).slot := by
    funext j
    change some (p.book j.1).slot =
      ((p.book j.1).test ((p.book j.1).rows (p.rows j) j.2) j.2).slot
    cases p.book j.1 <;> rfl
  unfold auditAt Worker.Events.audit ReadCheck.records
  dsimp only
  rw [slots,scan_eq x y (Worker.Events.plan c sched) rfl]; rfl

def memorySlot : NativeAttempts.Slot → Bool
  | .memory => true
  | .lookup _ => false

structure Report where
  cores : Nat
  completions : Nat
  passes : Nat
  pending : Nat
  deriving Repr

def report (width : Nat) (q : Machine) : Report :=
  ⟨width,q.history.countP ended,q.history.countP passed,q.rows.countP busy⟩

def first (b : FixedExecution.Bound U) (m : Engine B Z A) (events : List Event)
    (rs : Journal) : Option Report :=
  let p := OuterSource.program b m
  match p.select [] with
  | some (.search seed w det sched) =>
    let cfg := Physical.config p.book seed w det
    if 0 < p.count ∧ rs.isEmpty = false ∧ memorySlot (m.book seed).slot = true ∧
        (m.book seed).size = 2 ∧
        auditAt (FixedExecution.selection b) p cfg sched events rs = true then
      (boundary cfg sched (Chronology.seen rs)).map (report (w.val+1))
    else none
  | _ => none

theorem first_sound {b : FixedExecution.Bound U} {m : Engine B Z A}
    {events : List Event} {rs : Journal} {r : Report} (ok : first b m events rs = some r) :
    journalCost rs = 19698747191775461376 ∧
    ReleaseDebits.fullRows rs = [] ∧
    r.completions + r.pending = rs.length ∧ r.passes + r.pending ≤ r.cores ∧
    r.cores ≤ 192 ∧
    r.pending * place 2 ≤ (r.cores-r.passes) * place 2 ∧
    (r.cores-r.passes) * place 2 ≤ 19698747191775461376 - r.passes * place 2 ∧
    ∃ q : Machine, events = q.history.reverse ∧ r = report r.cores q := by
  unfold first at ok
  dsimp only at ok
  cases choice : (OuterSource.program b m).select [] with
  | none => rw [choice] at ok; contradiction
  | some d =>
    rw [choice] at ok
    cases d with
    | reuse | check => contradiction
    | search seed w det sched =>
      dsimp only at ok
      split at ok
      · next yes =>
        obtain ⟨_,nonempty,kind,two,audit⟩ := yes
        obtain ⟨q,cutAt,rfl⟩ := Option.map_eq_some_iff.mp ok
        have mem : (m.book seed).slot = .memory := by
          cases h : (m.book seed).slot <;> rw [h] at kind
          · contradiction

        have ne : rs ≠ [] := by intro nil; rw [nil] at nonempty; contradiction
        rw [audit_eq] at audit
        obtain ⟨_,order,_,width,bare,_⟩ :=
          cut_cost (b := b) (m := m) choice mem audit cutAt
        obtain ⟨num,_,live,bound,price⟩ :=
          two_components (b := b) (m := m) choice mem two audit cutAt
        exact ⟨price ne,bare,num,width,w.isLt,live,bound,q,order,rfl⟩
      · contradiction

def firstWindow (b : FixedExecution.Bound U) (m : Engine B Z A) (events : List Event)
    (rs : Journal) : Window :=
  ⟨0,if (first b m events rs).isSome then rs.length else 0⟩

theorem first_cost (b : FixedExecution.Bound U) (m : Engine B Z A)
    (events : List Event) (rs : Journal) :
    journalCost ((firstWindow b m events rs).rows rs) =
      if (first b m events rs).isSome then 19698747191775461376 else 0 := by
  unfold firstWindow Window.rows
  cases h : first b m events rs with
  | none => rfl
  | some r =>
    simpa only [Option.isSome_some,ite_true,List.drop_zero,List.take_length] using
      (first_sound h).1

section Automatic
variable (labels : C → T) (jobs : T → FixedExecution.Bound U)
  (build : C → App U → Engine B Z A) (obs : C → Evidence D)
  (events : C → List Event) (cs : Finset C)

def ranges (c : C) :=
  let b := jobs (labels c)
  firstWindow b (build c b.app) (events c) (obs c).journal

def hits (c : C) :=
  let b := jobs (labels c)
  (first b (build c b.app) (events c) (obs c).journal).isSome

local notation "rangesAt" => ranges labels jobs build obs events
local notation "foundAt" => hits labels jobs build obs events

theorem first_population :
    windowCost cs obs rangesAt = (cs.filter fun c => foundAt c = true).card *
      19698747191775461376 := by
  rw [windowCost,← smul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact first_cost (jobs (labels c)) (build c (jobs (labels c)).app) (events c) (obs c).journal

variable [DecidableEq U] (bits : Nat) (bad : Adapter.Reader)
  (valid : Digest → Prop) (a : C → Assignment)
  (commands : List (Command U)) (raw : C → ReleaseIndependent.Readback) (result : C → Result)

local notation "appFamily" => FixedExecution.family labels jobs build
local notation "appPrices" => debit labels jobs build obs rangesAt bits bad valid a cs

local notation "checkAt" => ReleaseIndependent.checkAt labels jobs build obs
  (ReleaseIndependent.prepare commands) (fun c => SubmissionBinding.index commands (FixedExecution.App.scope (FixedExecution.Bound.app (jobs (labels c))))) bits bad raw result

/-- The exact first-search portion and its complement inside the old
test. The hit count is a multiplier only, never a new denominator. -/
theorem first_ledger (ceiling : Bool) :
    ReleaseIndependent.fits cs.card (cs.filter fun c => (checkAt c).review = true).card
      (appPrices ceiling) = true ↔
    (cs.filter fun c => foundAt c = true).card * 19698747191775461376 +
      remainingCost cs obs rangesAt + ReleaseDebits.total cs obs (ReleaseDebits.spare appFamily) +
      cs.card * (54 * localPrice + cpuOverlap workers 54 5) +
      appPrices ceiling * cs.card +
      (cs.filter fun c => (checkAt c).review = true).card * 2^209 ≤
    cs.card * 2^69 + ReleaseDebits.total cs obs (ReleaseDebits.overrun appFamily) := by
  rw [whole labels jobs build obs rangesAt bits bad valid a cs commands raw result ceiling,
    first_population labels jobs build obs events cs]

end Automatic

#print axioms orphan
#print axioms orphan_packets
#print axioms orphan_one
#print axioms orphan_all
#print axioms gap_sum
#print axioms other_width
#print axioms busy
#print axioms available
#print axioms ended
#print axioms passed
#print axioms usedSlots
#print axioms reads
#print axioms busy_le
#print axioms transition
#print axioms replacing
#print axioms silent
#print axioms normalized
#print axioms boot
#print axioms issuing
#print axioms worker_cut
#print axioms held
#print axioms final_cut
#print axioms rejected
#print axioms place
#print axioms pair_price
#print axioms charged_append
#print axioms bill_at
#print axioms selected_stage
#print axioms continue_at
#print axioms cut_cost
#print axioms two_components
#print axioms verification_cost
#print axioms prefix_capacity
#print axioms interrupted_slot
#print axioms interrupted_assignment
#print axioms no_dump
#print axioms stopped_review
#print axioms Window
#print axioms Window.rows
#print axioms Window.rest
#print axioms window_split
#print axioms residualWork
#print axioms app_work
#print axioms interrupted_work
#print axioms quota_window
#print axioms short
#print axioms wordsAt
#print axioms word_count
#print axioms labelled_words
#print axioms word_limit
#print axioms band
#print axioms bands
#print axioms band_size
#print axioms bands_size
#print axioms observed_word
#print axioms selected_name
#print axioms outsideNames
#print axioms outside_cause
#print axioms consumed
#print axioms outstanding
#print axioms partition
#print axioms word_debit
#print axioms stopped_band
#print axioms channel
#print axioms channel_le
#print axioms channel_exact
#print axioms channels
#print axioms windowCost
#print axioms remainingCost
#print axioms population_split
#print axioms atCoin
#print axioms debit
#print axioms debit_exact
#print axioms debit_le
#print axioms whole
#print axioms receipt
#print axioms before_next
#print axioms no_tail
#print axioms first_inventory
#print axioms stopped_first
#print axioms no_full_at_cut
#print axioms excludes
#print axioms auditAt
#print axioms scan_eq
#print axioms audit_eq
#print axioms memorySlot
#print axioms Report
#print axioms report
#print axioms first
#print axioms first_sound
#print axioms firstWindow
#print axioms first_cost
#print axioms ranges
#print axioms hits
#print axioms first_population
#print axioms first_ledger

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryStops
