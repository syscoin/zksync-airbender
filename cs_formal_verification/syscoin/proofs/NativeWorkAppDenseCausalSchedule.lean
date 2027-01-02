import NativeWorkAppDenseDispatcher
import NativeWorkAppDensePhysicalStream
import NativeWorkAppDensePhysicalPrefix
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseFifthDelivery
import NativeWorkAppDenseRetainedPrior
import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDenseJournal
import NativeWorkAppDenseBill
import NativeWorkAppDenseJoint
import NativeWorkAppDenseDomain
import NativeWorkAppDenseExposure
import NativeWorkAppDenseMixedRetry
import NativeWorkAppDenseWorkers
import NativeWorkFirstChronology
import NativeWorkFirstJoint
import NativeWorkFirstCoverage
import NativeWorkFirstAgreement

/-!
FF09 v33 at feb1dfec73e2fa687c58b6de12470e83f9550257.

One public program and one external timing input are parameters of a
whole experiment. The program sees the actual mixed history (newest
notice first), including already public regular answers, worker reports,
launch configuration, and previously completed tests. The only live
worker interface is the ordered enabled menu and the absolute worker
tick. Timing is cut off at that tick. No public notice contains a
completed probe word. The worker log may contain a backpatched word
and pass flag at issue, so it cannot itself serve as this history.

The journal and pricing results quantify over the program and timing
before the table. There is no averaging over clocks. The concrete
comparison is separate and uses the generated arrival history. Even
a mismatch retains the physical scan, its minimum and its own charges.
An abstract timing input does not certify lock arrivals, independence,
completeness of a capture, or implementation of this program by Rayon.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCausalSchedule

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Observed (Observation Op)
open DenseWorkers (Job Pool State)
open DenseDispatch (Oracle concrete Input input Command Public Plan forget key)
open DenseDriver (Choice Signal Exposure)
open DenseMix (Frame Notice publicSignal)
open DenseNotices (hide)
open DenseParallelFifth (Route Walk Started opening closed tick spec push Selects fifthRows)
open DenseBatchPosting (Selector Returns Arrival publicRun)
open DenseDispatcher (strip disclose announce model nextAt past released collect)
open DenseJournal (Call nextCall)
open DenseAffineBase (leaves)

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseDispatch.concrete DenseWorkers.valid DenseWorkers.move
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done DenseWhir.replay
attribute [local irreducible] DenseMix.run DenseIssuedRun.run DenseSerialFFT.columns
attribute [local irreducible] DenseDepot.build DenseFifthDelivery.run DenseOutside.run
attribute [local irreducible] DenseLaunch.gkr DenseBranches.make DenseQueryCall.run
attribute [local irreducible] DenseMixing.mix DenseProposal.produce DenseContest.search
attribute [local irreducible] DenseJournal.search DenseNextCommit.run Fintype.card

/-! ## Public information and compilation -/

abbrev Timing := Nat → Nat
abbrev Program := List Notice → Nat → List Command → Timing → Option Command

structure Source where
  program : Program
  timing : Timing

def through (t : Nat) (d : Timing) : Timing := fun i => if i ≤ t then d i else 0

def clean : Notice → Notice
  | .worker s => publicSignal s
  | .regular k a => .regular k a

def wanted (S : Source) (hs : List Notice) (t : Nat) (menu : List Command) :=
  S.program (hs.map clean) t menu (through t S.timing)

def selector (S : Source) : Selector := fun hs t pool =>
  wanted S hs t (DenseEnabled.choices pool.lanes)

def act (S : Source) (hs : List Notice) (t : Nat) (pool : Pool) : Choice :=
  DenseParallelFifth.turn (selector S hs t pool) (DenseEnabled.choices pool.lanes)

variable {S T : Source} {m n t k i : Nat} {hs gs : List Notice}
variable {p q z : Pool} {c : Input} {cmd : Command} {v : Plan}
variable {H G : Oracle} {r : Route m} {ns : List Signal}
variable {es : List Exposure} {os : List Observation} {ops : List Op} {j : Job}
variable {js : List Job} {f : Frame}

/-- A specification for a pre-existing public algorithm with a timing
interface. It suffices that the output be invariant to later samples. -/
def Adapted (a : Program) : Prop :=
  ∀ hs t menu (d e : Timing), (∀ i ≤ t, d i = e i) → a hs t menu d = a hs t menu e

theorem implements (S : Source) (causal : Adapted S.program)
    (hs : List Notice) (t : Nat) (menu : List Command) :
    wanted S hs t menu = S.program (hs.map clean) t menu S.timing := by
  apply causal
  intro i le
  simp only [through,ite_eq_left le]

theorem clip_eq {d e : Timing} (pastEq : ∀ i ≤ t, d i = e i) :
    through t d = through t e := by
  funext i
  by_cases h : i ≤ t
  · simp only [through,ite_eq_left h,pastEq i h]
  · simp only [through,ite_eq_right h]

theorem public_step (policy : S.program = T.program)
    (time : ∀ i ≤ t, S.timing i = T.timing i)
    (history : hs.map clean = gs.map clean)
    (menu : DenseEnabled.choices p.lanes = DenseEnabled.choices q.lanes) :
    act S hs t p = act T gs t q := by
  unfold act selector wanted
  rw [policy,history,menu,clip_eq time]

theorem push_eq (msg : Public) (hs : List Notice) :
    push (strip msg) hs = push msg hs := by
  cases msg <;> rfl

theorem push_clean (msg : Public) (hs : List Notice) :
    (push msg hs).map clean = push msg (hs.map clean) := by
  cases msg <;> rfl

theorem decision (h : r.select = selector S) (hs : List Notice) (t : Nat) (p : Pool) :
    DenseParallelFifth.decision r hs t p = act S hs t (hide p) := by
  rw [DenseParallelFifth.decision,h]
  rewrite [← DensePhysicalPrefix.masked p]
  rfl

theorem closed_act (S : Source) (hs : List Notice) (t : Nat)
    (stop : DenseDriver.close c p = true) :
    act S hs t (hide p) = .join := by
  change DenseParallelFifth.turn _ (DensePhysicalPrefix.enabled p) = _
  rw [DensePhysicalPrefix.masked,DensePhysicalPrefix.closed_empty stop,
    DenseParallelFifth.turn_empty]

/-- Every old readiness calendar embeds with exactly its prior selector.
No readiness rule is required of a general program. -/
def ofCalendar (D : DenseDispatcher.Calendar) : Source :=
  ⟨fun _ t menu _ => DenseDispatcher.arbiter D t menu,fun _ => 0⟩

theorem calendar_eq (D : DenseDispatcher.Calendar) :
    selector (ofCalendar D) = DensePhysicalPrefix.pick (DenseDispatcher.arbiter D) := rfl

/-- The choice below is made before advancing the public state. Only a
completion consumes a bit. Requests and public notices are reconstructed
from the mask, even for a backpatched log. -/
def advance (bits t : Nat) (hs : List Notice) (p : Pool) (cmd : Command)
    (bitsIn : List Bool) : Option (List Notice × Pool × List Bool) := do
  let (msg,rest) ← announce bits p cmd bitsIn
  let next ← DenseNotices.receive (model bits) t p msg
  return (push msg hs,next,rest)

theorem advance_eq (H : Oracle) (hs : List Notice)
    (step : DenseDispatch.dispatch c 4 t p cmd = some v) (rest : List Bool) :
    advance c.bits t hs (hide p) cmd (disclose v.visible ++ rest) =
      some (push v.visible hs,hide (v.action.run H).pool,rest) := by
  simp only [advance,DenseDispatcher.announce_step step,Bind.bind,Option.bind_some,
    DenseDispatcher.receive_public,DenseNotices.receive_step H step,pure,push_eq]

def forecast (S : Source) (bits : Nat) :
    Nat → List Notice → Nat → Pool → List Bool → Option Choice
  | 0,hs,t,p,_ => some (act S hs t p)
  | n+1,hs,t,p,rest =>
    match act S hs t p with
    | .worker b => do
      let (gs,q,more) ← advance bits t hs p b rest
      forecast S bits n gs (t+1) q more
    | _ => none

/-- Even supplying a whole independent timing stream cannot make a
future sample visible. The current sample is available at the decision. -/
theorem forecast_local (policy : S.program = T.program) (bits i : Nat)
    (hs gs : List Notice) (t : Nat) (p : Pool) (rest : List Bool)
    (history : hs.map clean = gs.map clean)
    (time : ∀ j ≤ t+i, S.timing j = T.timing j) :
    forecast S bits i hs t p rest = forecast T bits i gs t p rest := by
  induction i generalizing hs gs t p rest with
  | zero =>
    exact congrArg some (public_step (p := p) (q := p) (t := t) policy time history rfl)
  | succ i ih =>
    have now : act S hs t p = act T gs t p :=
      public_step (p := p) (q := p) (t := t) policy (fun j le => time j (by omega)) history rfl
    rewrite [forecast,forecast,now]
    cases act T gs t p <;> try rfl
    case worker b =>
      cases emit : announce bits p b rest with
      | none =>
        simp only [advance,emit,Bind.bind]
        all_goals rfl
      | some pair =>
        obtain ⟨msg,more⟩ := pair
        cases recv : DenseNotices.receive (model bits) t p msg with
        | none =>
          simp only [advance,emit,Bind.bind,Option.bind_some,recv]
          all_goals rfl
        | some q =>
          simp only [advance,emit,Bind.bind,Option.bind_some,recv,pure]
          exact ih (push msg hs) (push msg gs) (t+1) q more
            (by rw [push_clean,push_clean,history]) (fun j le => time j (by omega))

/-! ## Projection on every table, including the decision to join -/

theorem projection (sel : r.select = selector S)
    (path : Walk r H c hs t p ns os es k z) (i : Nat) (le : i ≤ os.length)
    (extra : List Bool) :
    forecast S c.bits i hs t (hide p) (past ns i ++ extra) = some (nextAt os i) := by
  induction path generalizing i with
  | @done xs now s stop =>
    have zero : i = 0 := Nat.eq_zero_of_le_zero le
    subst i
    exact congrArg some (closed_act S xs now stop)
  | @more xs now last s u b w signals records reads chosen step tail ih =>
    rw [decision sel] at chosen
    cases i with
    | zero =>
      change some (act S xs now (hide s)) = some (.worker (forget (w.action.run H).op))
      rw [DenseDispatcher.command_of_dispatch H step,chosen]
    | succ i =>
      have lt : i ≤ records.length := Nat.le_of_succ_le_succ le
      have eq : past (.worker w.visible :: signals) (i+1) ++ extra =
          disclose w.visible ++ (past signals i ++ extra) := by
        simp only [past,List.take_succ_cons,List.flatMap_cons,released,List.append_assoc]
      rw [eq,forecast,chosen]
      simp only [Bind.bind,advance_eq H xs step,Option.bind_some]
      exact ih i lt

theorem readback (path : Walk r H c hs t p ns os es k z) (i : Nat) :
    collect p.pending t (os.take i) = some (past ns i) := by
  induction path generalizing i with
  | done => cases i <;> rfl
  | more chosen step tail ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.take_succ_cons,collect,DenseDispatcher.feedback_step H step,
        Bind.bind,Option.bind_some,ih,pure,past,List.flatMap_cons,released]

def Predicts (S : Source) (c : Input) (hs : List Notice) (t : Nat)
    (os : List Observation) : Prop :=
  ∀ i ≤ os.length, ∃ bits, collect [] t (os.take i) = some bits ∧
    ∀ extra, forecast S c.bits i hs t c.initial (bits ++ extra) = some (nextAt os i)

theorem predicts (sel : r.select = selector S)
    (path : Walk r H c hs t c.initial ns os es k z) : Predicts S c hs t os := by
  intro i le
  refine ⟨past ns i,readback path i,?_⟩
  intro extra
  have h := projection sel path i le extra
  rw [DenseNotices.initial] at h
  exact h

/-- Only the prior public notices at launch, completion bits strictly
before i, and timing through i need agree. No equality of records,
pending packets, or of the two tables is assumed. -/
theorem causal {n' : Nat} {r' : Route n'} {ns' : List Signal}
    {os' : List Observation} {es' : List Exposure} {k' : Nat} {z' : Pool}
    (left : r.select = selector S) (right : r'.select = selector T)
    (a : Walk r H c hs t c.initial ns os es k z)
    (b : Walk r' G c gs t c.initial ns' os' es' k' z')
    (history : hs.map clean = gs.map clean) (policy : S.program = T.program)
    (time : ∀ j ≤ t+i, S.timing j = T.timing j)
    (le : i ≤ os.length) (le' : i ≤ os'.length) (same : past ns i = past ns' i) :
    nextAt os i = nextAt os' i := by
  have x := projection left a i le []
  have y := projection right b i le' []
  rw [forecast_local policy _ _ hs gs _ _ _ history time,same,y] at x
  exact (Option.some.inj x).symm

/-! ## Executable comparison

The checker receives only the erased requests and the bits released at
completion. No logged request is passed to the source. An unenabled or
incorrect command fails even on a singleton. Exact consumption of the
bit list is required. The empty command list alone never proves a join.
-/

def agrees (want : Choice) (actual : Command) : Bool :=
  match want with
  | .worker x => decide (x = actual)
  | _ => false

theorem agrees_iff (want : Choice) (actual : Command) :
    agrees want actual = true ↔ want = .worker actual := by
  cases want <;> simp [agrees]

def compareOps (S : Source) (bits : Nat) :
    List Notice → Nat → Pool → List Command → List Bool → Bool
  | _,_,_,[],replies => replies.isEmpty
  | hs,t,p,b::tail,replies =>
    agrees (act S hs t p) b &&
      match advance bits t hs p b replies with
      | none => false
      | some (gs,q,rest) => compareOps S bits gs (t+1) q tail rest

def test (S : Source) (c : Input) (hs : List Notice) (t : Nat) (ops : List Op) : Bool :=
  match collect [] t (DenseParallelFifth.rows ops) with
  | none => false
  | some bits => compareOps S c.bits hs t c.initial (ops.map forget) bits

/-- The actual worker transition relation, with no condition at EOF. -/
def Moves (j : Job) : Nat → Pool → List Op → Prop
  | _,_,[] => True
  | t,p,o::xs => ∃ u, DenseWorkers.move j 4 t p o = some u ∧ Moves j (t+1) u xs

theorem scan_moves (ok : DenseParallelFifth.scan j t p ops = some z) :
    Moves j t p ops := by
  induction ops generalizing t p with
  | nil => exact True.intro
  | cons o xs ih =>
    rw [DenseParallelFifth.scan,Option.bind_eq_some_iff] at ok
    obtain ⟨u,step,tail⟩ := ok
    rw [Moves]
    exact ⟨u,step,ih tail⟩

/-- This characterization uses the worker scan even on mismatches.
Moving from the issued packet to the history uses only the projection
released at the corresponding completion. -/
theorem compare_scan (sel : r.select = selector S)
    (ok : Moves j t p ops) (hs : List Notice) :
    ∃ bits, collect p.pending t (DenseParallelFifth.rows ops) = some bits ∧
      (compareOps S j.key.bits hs t (hide p) (ops.map forget) bits = true ↔
        Selects r j hs t p ops) := by
  induction ops generalizing t p hs with
  | nil => exact ⟨[],rfl,⟨fun _ => True.intro,fun _ => rfl⟩⟩
  | cons op rest ih =>
    rw [Moves] at ok
    obtain ⟨u,moved,next⟩ := ok
    obtain ⟨w,step,result⟩ := DenseDispatch.reconstruct moved
    obtain ⟨bits,back,recEq⟩ := ih (hs := push w.visible hs) next
    have fb := DenseDispatcher.feedback_step concrete step
    rw [result] at fb
    change DenseDispatcher.feedback p.pending t (.work op) =
      some (u.pending,disclose w.visible) at fb
    have after := advance_eq concrete hs step bits
    rw [result] at after
    change advance j.key.bits t hs (hide p) (forget op) (disclose w.visible ++ bits) =
      some (push w.visible hs,hide u,bits) at after
    refine ⟨disclose w.visible ++ bits,?_,?_⟩
    · change collect p.pending t (.work op :: DenseParallelFifth.rows rest) = _
      simp only [collect,fb,Bind.bind,Option.bind_some,back,pure]
    · rw [List.map_cons,compareOps,after,Bool.and_eq_true,agrees_iff,Selects,decision sel]
      refine and_congr_right fun _ => ?_
      constructor
      · intro yes a h
        have same := Option.some.inj (h.symm.trans step)
        subst a
        rw [result]
        exact recEq.mp yes
      · intro all
        have yes := all w step
        rw [result] at yes
        exact recEq.mpr yes

theorem test_moves (sel : r.select = selector S)
    (ok : Moves j t (input j).initial ops) (hs : List Notice) :
    test S (input j) hs t ops = true ↔ Selects r j hs t (input j).initial ops := by
  obtain ⟨bits,back,agree⟩ := compare_scan sel ok hs
  change collect [] t (DenseParallelFifth.rows ops) = some bits at back
  rw [DenseNotices.initial] at agree
  rw [test,back]
  exact agree

theorem test_iff (sel : r.select = selector S)
    (ok : DenseParallelFifth.scan j t (input j).initial ops = some z) (hs : List Notice) :
    test S (input j) hs t ops = true ↔ Selects r j hs t (input j).initial ops :=
  test_moves sel (scan_moves ok) hs

/-! ## Actual logged-cap caller through the sixth launch

Generalize the checked PhysicalPrefix and RegisteredPrior compositions
to this selector. Keep the retained generator, original budget and
31-step continuation, including failed verification. -/

noncomputable section
open scoped Classical
open DenseRegisteredPrior (launch)
open DenseFifthDelivery (root)
variable {jobs : Masks.Jobs} {base : View} {e : Words}

def prior (S : Source) (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words) :=
  DenseRetainedPrior.run m DenseBatchPosting.budget jobs base e (selector S)

def run (S : Source) (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words) :=
  nextCall (prior S m jobs base e) (DenseRegisteredPrior.launch m)

def resumed (S : Source) (m n : Nat) (jobs : Masks.Jobs) (base : View) (e : Words) :=
  nextCall (publicRun m jobs base e (selector S)) (DenseFifthDelivery.resume m n)

theorem old_run (D : DenseDispatcher.Calendar) (m : Nat) (jobs : Masks.Jobs)
    (base : View) (e : Words) :
    run (ofCalendar D) m jobs base e =
      DenseRegisteredPrior.run (DenseDispatcher.arbiter D) m jobs base e := rfl

theorem checked (S : Source) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (room : v.tops.length + e.length + 128 ≤ m+10) :
    DenseJournal.Checked m (run S m jobs v e) := by
  unfold run prior
  apply DenseJournal.compose (DenseRetainedPrior.checked _ _ _ _ _ _ room)
  intro p
  rw [DenseRegisteredPrior.launch,DenseFifthDelivery.openSix]
  cases p.1.cursor.mode <;> try exact DenseJournal.constant _ _
  simp only
  split
  · exact DenseMix.admitted _ _
  · exact DenseJournal.constant _ _

theorem public_trace (S : Source) (m n : Nat) (jobs : Masks.Jobs) (v : View)
    (e : Words) (H : Oracle) :
    let b := DenseBatchPosting.config jobs v e false H
    let ctl := DenseBatchPosting.route m b (selector S)
    let y := DenseFifthDelivery.run ctl.policy DenseBatchPosting.budget n H
    let header := DenseLookup.header b.v e
    resumed S m n jobs v e H =
      ⟨y.value,(DenseDepot.build (leaves jobs) H).log ++
        (.full header (H header) :: y.log)⟩ := by
  intro b ctl y header
  have order := DenseBatchPosting.ordered DenseBatchPosting.budget m jobs v e (selector S) H
  dsimp only at order
  unfold y header ctl b
  rw [resumed,publicRun,DenseFifthDelivery.run]
  simp only [nextCall,order,List.append_assoc,List.cons_append]

theorem retained (S : Source) (m : Nat) (jobs : Masks.Jobs) (v : View)
    (e : Words) (H : Oracle) :
    let p := prior S m jobs v e H
    let x := resumed S m 31 jobs v e H
    p.value.1 = x.value ∧ p.log = x.log := by
  dsimp only [prior]
  rw [DenseRetainedPrior.ordered,public_trace]
  exact ⟨rfl,rfl⟩

theorem ledger (S : Source) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (H : Oracle) :
    (run S m jobs v e H).log = (resumed S m 31 jobs v e H).log := by
  rw [run,nextCall]
  change (prior S m jobs v e H).log ++ (DenseRegisteredPrior.launch m (prior S m jobs v e H).value H).log = _
  rw [DenseRegisteredPrior.launch_log,List.append_nil]
  exact (retained S m jobs v e H).2

/-- No publication means no new record. Even the branch that emits a
stop command retains the existing worker records and exposure list. -/
theorem no_start (S : Source) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (H : Oracle) (noneSent : (prior S m jobs v e H).value.2 = none) :
    let x := resumed S m 31 jobs v e H
    let z := run S m jobs v e H
    z.value.records = x.value.records ∧ z.log = x.log := by
  intro x z
  let p := prior S m jobs v e H
  have same : p.value.1 = x.value := (retained S m jobs v e H).1
  refine ⟨?_,ledger S m jobs v e H⟩
  change (DenseRegisteredPrior.launch m p.value H).value.records = x.value.records
  change p.value.2 = none at noneSent
  rw [← same,DenseRegisteredPrior.launch,DenseFifthDelivery.openSix]
  cases p.value.1.cursor.mode <;> try rfl
  simp only
  split
  · rw [DenseFifthDelivery.sixth,noneSent]
    all_goals rfl
  · rfl

theorem rejected {t : Nat} {rep : DenseDriver.Report}
    (S : Source) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) (H : Oracle)
    (cur : (DenseBatchPosting.publicRun m jobs v e (selector S) H).value.cursor =
      ⟨t,4,.verify rep⟩)
    (live : (DenseBatchPosting.publicRun m jobs v e (selector S) H).value.live = true)
    (bits : rep.cfg.bits = 21)
    (bad : HashRead.passes (H (root rep) 0) rep.cfg.bits = false) :
    let pre := DenseBatchPosting.publicRun m jobs v e (selector S) H
    let z := run S m jobs v e H
    z.value = DenseFifthDelivery.received pre.value t rep (H (root rep)) ∧
    z.value.cursor.mode = .rejected ∧
    z.log = pre.log ++ [.full (root rep) (H (root rep))] := by
  intro pre z
  let p := prior S m jobs v e H
  let y := DenseFifthDelivery.received pre.value t rep (H (root rep))
  obtain ⟨step,mode⟩ := DenseFifthDelivery.rejected m 31 H cur live bits bad
  have paid : resumed S m 31 jobs v e H =
      ⟨y,pre.log ++ [.full (root rep) (H (root rep))]⟩ := by
    change (⟨(DenseFifthDelivery.resume m 31 pre.value H).value,
      pre.log ++ (DenseFifthDelivery.resume m 31 pre.value H).log⟩ : DenseJournal.Entry DenseMix.Frame) = _
    rw [step]
  have frame : p.value.1 = y :=
    (retained S m jobs v e H).1.trans (congrArg (fun a : DenseJournal.Entry DenseMix.Frame => a.value) paid)
  have fail : y.cursor.mode = .rejected := mode
  have unchanged : z.value = y := by
    change (DenseRegisteredPrior.launch m p.value H).value = y
    rw [DenseRegisteredPrior.launch,frame,DenseFifthDelivery.openSix,fail]
    all_goals rfl
  exact ⟨unchanged,by rw [unchanged,fail],(ledger S m jobs v e H).trans
    (congrArg (fun a : DenseJournal.Entry DenseMix.Frame => a.log) paid)⟩

theorem population (S : Source) (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words)
    (room : base.tops.length + e.length + 128 ≤ m+10) :
    let call := run S m jobs base e
    (∑ a ∈ DenseJournal.paths m call, DenseJournal.weight m a) =
      Fintype.card (Blocks.Table m) ∧
    ∀ H, (DenseJournal.tables m call H).card = DenseJournal.weight m (call H) ∧
      ∀ G, call G = call H ↔ DenseExposure.Same H G (DenseExposure.seen (call H).log) := by
  have ok := checked S m jobs base e room
  exact ⟨DenseJournal.conservation ok, fun H =>
    ⟨DenseJournal.free ok H,DenseJournal.agrees ok H⟩⟩

private theorem no_publication (n m : Nat) (sel : Selector)
    (jobs : Masks.Jobs) (v : View) (e : Words) (H : Oracle)
    (stop : DenseFifthDelivery.joined
      (DenseBatchPosting.publicWith n m jobs v e sel H).value = false) :
    (DenseRetainedPrior.run m n jobs v e sel H).value.2 = none := by
  rw [DenseBatchPosting.ordered] at stop
  rw [DenseRetainedPrior.ordered]
  let b := DenseBatchPosting.config jobs v e false H
  have closed : DenseFifthDelivery.joined (DenseRetainedPrior.joinedRun m n b sel H).value =
      false := stop
  change DenseRetainedPrior.publish jobs (DenseRetainedPrior.image jobs H) b
    (DenseRetainedPrior.joinedRun m n b sel H).value
    (DenseRetainedPrior.delivered m n b sel H).value = none
  rw [DenseRetainedPrior.publish,closed]
  all_goals rfl

private theorem no_resume (q : Call Frame) (m : Nat) (H : Oracle)
    (stop : DenseFifthDelivery.joined (q H).value = false) :
    nextCall q (DenseFifthDelivery.resume m 31) H = q H := by
  simp only [nextCall,DenseFifthDelivery.resume,stop,Bool.false_eq_true,↓reduceIte,
    DenseJournal.fixed,List.append_nil]

theorem stopped (S : Source) (m : Nat) (jobs : Masks.Jobs) (base : View)
    (e : Words) (H : Oracle)
    (stop : DenseFifthDelivery.joined (publicRun m jobs base e (selector S) H).value = false) :
    let y := publicRun m jobs base e (selector S) H
    (prior S m jobs base e H).value.2 = none ∧
      (run S m jobs base e H).value.records = y.value.records ∧
      (run S m jobs base e H).log = y.log := by
  intro y
  have absent : (prior S m jobs base e H).value.2 = none :=
    no_publication DenseBatchPosting.budget m (selector S) jobs base e H stop
  have cut : resumed S m 31 jobs base e H = y :=
    no_resume (publicRun m jobs base e (selector S)) m H stop
  have h := no_start S m jobs base e H absent
  dsimp only at h
  rw [cut] at h
  exact ⟨absent,h⟩

/-! ## A common fifth minimum and verification suffix

Reachability ends before the launch. Neither a recorded schedule nor a
successful fifth test is needed. The quantifier order below gives one
minimum per table. Each interleaving still has its own ordered exposure
list, counts, notices and final clock.
-/

/-- Charge the depot and the ordinary header as well as the mixed journal.
Here the entire caller stops at the join, before its full digest read. -/
theorem with_depot {r : DenseBatchPosting.Receipt} (S : Source) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (H : Oracle) (eight : v.tops.length = 8) {last : Frame} {es : DensePrior.Log}
    (w : Returns (DenseBatchPosting.config jobs v e false H) H r)
    (eq : DenseMix.run (DenseBatchPosting.route m (DenseBatchPosting.config jobs v e false H) (selector S)).policy
      DenseBatchPosting.budget DenseMix.boot H = ⟨last,DenseBatchPosting.log (DenseBatchPosting.config jobs v e false H) H r ++ es⟩) :
    publicRun m jobs v e (selector S) H =
      ⟨last,(DenseDepot.build (leaves jobs) H).log ++
        ((DenseOutside.run (jobs 6) (DenseSavedCall.source jobs v H) e H).log ++ es)⟩ := by
  let b := DenseBatchPosting.config jobs v e false H
  have hdr : DenseBatchPosting.Header b H :=
    ⟨rfl,DenseGkrPosted.lead_size jobs v H eight⟩
  have bill := DenseBatchPosting.generated_bill hdr w rfl
  have pre : (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs v H) e H).log =
      .full (DenseLookup.header b.v e) (H (DenseLookup.header b.v e)) ::
        DenseBatchPosting.log b H r := bill
  have order := DenseBatchPosting.ordered DenseBatchPosting.budget m jobs v e (selector S) H
  dsimp only at order
  rewrite [publicRun,order,eq,pre]
  rfl


def suffix (H : Oracle) (k : Words) : DensePrior.Log :=
  if HashRead.passes (H k 0) 21 then DenseLinks.reads H k 32 else [.full k (H k)]

theorem suffix_eq {rep : DenseDriver.Report} (m : Nat) (H : Oracle)
    (cur : f.cursor = ⟨t,4,.verify rep⟩) (live : f.live = true)
    (bits : rep.cfg.bits = 21) :
    (DenseFifthDelivery.resume m 31 f H).log = suffix H (root rep) := by
  cases pass : HashRead.passes (H (root rep) 0) 21 with
  | false =>
    have h : HashRead.passes (H (root rep) 0) rep.cfg.bits = false := by rw [bits,pass]
    rewrite [(DenseFifthDelivery.rejected m 31 H cur live bits h).1,suffix,pass]
    rfl
  | true =>
    have h : HashRead.passes (H (root rep) 0) rep.cfg.bits = true := by rw [bits,pass]
    rewrite [(DenseFifthDelivery.continued m 31 H cur live bits h).1,suffix,pass]
    rfl

def initialLog (jobs : Masks.Jobs) (base : View) (e : Words) (H : Oracle) :=
  (DenseDepot.build (leaves jobs) H).log ++
    (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs base H) e H).log

theorem all_tables (m : Nat) (jobs : Masks.Jobs) (base : View)
    (e : Words) (eight : base.tops.length = 8) (top : Masks.TopOK base.tops = true)
    (space : 192 ≤ m+10) (H : Oracle) {seed : Seed}
    (hit : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs base H) e H).value = some seed) :
    let b := DenseBatchPosting.config jobs base e false H
    let c := spec seed
    ∃ receipt frame keys w,
      Returns b H receipt ∧ Arrival m b H receipt frame keys ∧
      ∀ S : Source,
        let ctl := DenseBatchPosting.route m b (selector S)
        let start := opening frame c
        ctl.policy frame.history = .worker (.launch c) ∧
        ∃ signals records reads last endPool,
          Started ctl H frame c signals records reads last endPool ∧
          Predicts S c start.history (tick frame.history+1) records ∧
          endPool.best = w ∧
          DenseMinimum.ResultOK H c reads w ∧
          DenseBill.Account H c (endPool.lanes.map DenseWorkers.Lane.count) reads ∧
          (∀ a, (records.map (DenseParallelFifth.hits a)).sum =
            (records.map (DenseParallelFifth.publications a)).sum) ∧
          publicRun m jobs base e (selector S) H =
            ⟨closed c start signals records last endPool,initialLog jobs base e H ++ reads⟩ ∧
          (run S m jobs base e H).log =
            (initialLog jobs base e H ++ reads) ++ suffix H (key c w) := by
  intro b c
  obtain ⟨receipt,frame,keys,returns,arrival,_,emitted,_⟩ :=
    DenseBatchPosting.on_launch jobs base e H eight top space hit false (by simp)
  have seedEq : (DenseBatchPosting.output b H receipt).2 = seed := congrArg Prod.snd emitted
  -- The constant fallback is only an existence witness for the minimum.
  have pilot := DenseBatchPosting.handoff arrival returns (fun _ _ _ => none)
  dsimp only at pilot
  rw [seedEq] at pilot
  obtain ⟨_,_,_,_,refPool,_,_,_,minRef⟩ := pilot
  refine ⟨receipt,frame,keys,refPool.best,returns,arrival,?_⟩
  intro S ctl start
  have cmd := (DenseBatchPosting.at_fifth arrival (selector S)).2.2.2
  have path := DenseBatchPosting.handoff arrival returns (selector S)
  dsimp only at path
  rw [seedEq] at cmd path
  obtain ⟨signals,records,reads,last,u,walk,ran,bill,best⟩ := path
  have same := DenseMinimum.unique best minRef
  let atJoin := closed c start signals records last u
  have joined : publicRun m jobs base e (selector S) H =
      ⟨atJoin,initialLog jobs base e H ++ reads⟩ := by
    rw [initialLog,List.append_assoc]
    exact with_depot S m jobs base e H eight returns ran
  refine ⟨cmd,signals,records,reads,last,u,walk,
    predicts (r := ctl) (S := S) rfl walk,same,?_,bill,?_,joined,?_⟩
  · rw [← same]
    exact best
  · intro a
    exact DenseParallelFifth.all_successes (f := frame) (c := c) a
      (by change 16 < 21; decide) walk
  · have cur : atJoin.cursor = ⟨last+1,4,.verify (DenseDriver.summary c u)⟩ := rfl
    have post := suffix_eq m H cur rfl rfl
    rw [ledger,resumed,nextCall,joined,← same]
    exact congrArg (fun l => (initialLog jobs base e H ++ reads) ++ l) post

/-- For a generated wire with a query, the retained message also
agrees for all schedules, even in a comparison with a different bill.
The complementary branch retains its own issued-run log. -/
theorem generated {pol : DenseContest.Policy}
    (space : 192 ≤ m+10) (top : Masks.TopOK base.tops = true)
    (eight : base.tops.length = 8) :
    let xs := DenseKeptWire.wire jobs pol base e
    let send := DenseNextCommit.run m jobs pol base e concrete
    (xs.length ≤ 9452 → send =
      ⟨none,(DenseIssuedRun.run jobs pol base e concrete).log⟩) ∧
    (9452 < xs.length → ∀ S : Source, (prior S m jobs base e concrete).value.2 = send.value) := by
  intro xs send
  refine ⟨DenseRegisteredPrior.short m top eight,?_⟩
  intro large S
  obtain ⟨pkt,issued⟩ := (DenseRegisteredPrior.issued_iff (jobs := jobs) (pol := pol)
    (e := e) top eight).mpr large
  obtain ⟨_,_,_,win,_⟩ := DenseIssuedRun.iff_issued.mp issued
  obtain ⟨_,_,_,_,_,_,_,_,_,held,_⟩ :=
    DenseRetainedPrior.generated space top eight win (selector S)
  exact held

/-! ## Worker evidence, independent of any scheduling claim

Derive a segment directly from the transition relation. In particular
the proof of the physical account does not construct a replay policy.
Keep the ticket permutation in addition to the ordered bill. -/

open DenseParallelFifth (rows bill scan Physical)
open DenseWinners (winner)
open DenseMixTrace (posted)

theorem segment (pos : js[4]? = some j) (wide : 16 < j.key.bits)
    (ok : scan j t p ops = some z) :
    ∃ signals, DenseCaller.Segment concrete (input j) 4 t p signals (DenseParallelFifth.rows ops)
      ((DenseParallelFifth.rows ops).flatMap (DenseControl.bill js)) (t+ops.length) z := by
  induction ops generalizing t p with
  | nil =>
    rw [scan] at ok
    split at ok
    · rename_i valid
      cases ok
      exact ⟨[],.done (DenseParallelFifth.matched wide valid).1⟩
    · contradiction
  | cons o tail ih =>
    rw [scan,Option.bind_eq_some_iff] at ok
    obtain ⟨u,moved,next⟩ := ok
    obtain ⟨w,step,result⟩ := DenseDispatch.reconstruct moved
    obtain ⟨ss,h⟩ := ih next
    have same : (w.action.run concrete).pool = u := congrArg DenseDispatch.Update.pool result
    rw [← same] at h
    have all := DenseCaller.Segment.more step h
    rw [DenseControl.charged pos moved step] at all
    have op : (w.action.run concrete).op = o := congrArg DenseDispatch.Update.op result
    rw [op,show t+1+tail.length = t+(tail.length+1) by omega] at all
    exact ⟨_,all⟩

structure PaidSlice (js : List Job) (j : Job) (t : Nat) (ops : List Op) : Prop where
  account : DenseBill.Account concrete (input j) j.lengths (bill js ops)
  minimum : DenseMinimum.ResultOK concrete (input j) (bill js ops) (winner j)
  balanced : ∃ out : Observed.Pending, out.map Prod.fst = (DenseParallelFifth.rows ops).flatMap DenseWorkers.finishedAt ∧
    (DenseWorkers.tickets t (DenseParallelFifth.rows ops)).Perm out
  allHits : ∀ a, ((DenseParallelFifth.rows ops).map (DenseParallelFifth.hits a)).sum =
    ((DenseParallelFifth.rows ops).map (DenseParallelFifth.publications a)).sum

theorem physical_account (pos : js[4]? = some j) (wide : 16 < j.key.bits)
    (ok : scan j t (input j).initial ops = some z) : PaidSlice js j t ops := by
  obtain ⟨signals,path⟩ := segment pos wide ok
  obtain ⟨_,_,counts,_,best,empty⟩ :=
    DenseParallelFifth.matched wide (DenseParallelFifth.scan_close ok)
  have cost := DenseBill.tally path
  have result := DenseMinimum.closed (c := input j) (es := bill js ops) wide path
    (DenseLocks.start _ _) (DenseMinimum.initial _ _ _) (fun _ h => h)
  rw [counts] at cost
  rw [best] at result
  obtain ⟨out,ends,perm⟩ := DenseParallelFifth.balance ok
  have idle : (input j).initial.pending = [] := rfl
  rw [idle,empty,List.append_nil,List.append_nil] at perm
  refine ⟨cost,result,⟨out,ends,perm⟩,?_⟩
  intro a
  have eq := DenseParallelFifth.conserve (c := input j) a wide path
  rw [DenseParallelFifth.no_debt,Nat.add_zero] at eq
  exact eq

variable {b : DenseBatchPosting.Setup} {receipt : DenseBatchPosting.Receipt}
variable {ks : List Words} {seed : Seed} {stop : State} {count : Nat}

/-- The full comparison is equivalent to actual posting, and to Delivery,
when the bytes, generated inputs and job boundaries check. Declining the
comparison cannot remove the account of the observed work. -/
theorem compatibility {state : DenseWhir.State} {st ev : List NC4.Sparse.Byte}
    (S : Source)
    (plan : DenseWorkers.inputs state st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop)
    (done : DenseWorkers.done stop count = true)
    (w : Returns b concrete receipt) (path : Arrival m b concrete receipt f ks)
    (fits : DenseBatchPosting.inputs b concrete receipt js)
    (ready : DenseParallelFifth.Ready (DenseBatchPosting.route m b (selector S)) f seed)
    (cap : Physical js os j ((DenseBatchPosting.rows b concrete receipt ks).flatMap
      DenseMixTrace.events) ops seed) :
    let xs := DenseBatchPosting.rows b concrete receipt ks
    let ctl := DenseBatchPosting.route m b (selector S)
    let hs := (opening f (input j)).history
    let t := tick f.history+1
    let verdict := test S (input j) hs t ops
    tick f.history = (xs.flatMap DenseMixTrace.events).length ∧
    f.records = xs.flatMap DenseMixTrace.events ∧ PaidSlice js j t ops ∧
    (verdict = true ↔ posted ctl.policy js (xs ++ fifthRows ops) DenseMix.boot) ∧
    (verdict = true ↔ DenseFifthDelivery.Delivery ctl xs js j ops DenseBatchPosting.budget os) ∧
    (verdict = true → Predicts S (input j) hs t (DenseParallelFifth.rows ops)) := by
  intro xs ctl hs t verdict
  obtain ⟨cut,_⟩ := DenseFifthDelivery.physical_cut plan steps done cap
  have old := (path.path.post rfl js fits []).mpr (by trivial)
  rw [List.append_nil] at old
  have init : DenseFifthDelivery.prior ctl xs = ⟨f,DenseBatchPosting.log b concrete receipt⟩ :=
    DenseBatchPosting.exact_run path.path
  have offered : ctl.offer (DenseFifthDelivery.prior ctl xs).value.history = some seed := by
    rw [init]
    exact ready.offered
  obtain ⟨_,time,records,_⟩ := DenseFifthDelivery.entrance (r := ctl) cut old
    (fun _ _ => offered)
  rw [init] at time records
  have clock : tick f.history = (xs.flatMap DenseMixTrace.events).length := time
  obtain ⟨z,ok⟩ := cap.checked
  have bits : j.key.bits = 21 := congrArg Input.bits cap.cfg
  have wide : 16 < j.key.bits := by omega
  have valid : scan j t (input j).initial ops = some z := by
    unfold t
    rw [clock]
    exact ok
  have check : verdict = true ↔ Selects ctl j hs t (input j).initial ops :=
    test_iff (S := S) (r := ctl) rfl valid hs
  have deliver (yes : verdict = true) :
      DenseFifthDelivery.Delivery ctl xs js j ops DenseBatchPosting.budget os := by
    have sched : DenseFifthDelivery.Scheduling ctl xs js j ops DenseBatchPosting.budget := by
      refine ⟨old,(DenseBatchPosting.at_fifth path (selector S)).1,?_,
        DenseBatchPosting.room_for_fifth path w⟩
      rw [init]
      have actual := check.mp yes
      unfold t at actual
      rw [clock] at actual
      exact actual
    exact DenseFifthDelivery.produce plan steps done cap sched (fun _ _ => offered)
  have backward (fit : posted ctl.policy js (xs ++ fifthRows ops) DenseMix.boot) :
      verdict = true := by
    have body := (DenseBatchPosting.strip path (selector S) fits (fifthRows ops)).mp fit
    exact check.mpr (DensePhysicalPrefix.posted_turns ready cap.cfg valid body)
  refine ⟨clock,records,physical_account cap.pos wide valid,
    ⟨fun yes => (deliver yes).posts,backward⟩,⟨deliver,fun d => backward d.posts⟩,?_⟩
  intro yes
  obtain ⟨signals,walk⟩ := DenseParallelFifth.reconstruct cap.pos wide valid (check.mp yes)
  exact predicts (S := S) (r := ctl) rfl walk

/-- The middle of the registered ledger can now be compared without
any hypothesis about which requests were dispatched. A different
number or ordering of paid probes remains a real difference. -/
def observedLog (jobs : Masks.Jobs) (base : View) (e : Words)
    (js : List Job) (j : Job) (ops : List Op) :=
  initialLog jobs base e concrete ++
    (bill js ops ++ suffix concrete (key (input j) (winner j)))

def laneCounts (S : Source) (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words) :=
  match (publicRun m jobs base e (selector S) concrete).value.cursor.mode with
  | .verify rep => rep.counts
  | _ => []

theorem middle (S : Source) (eight : base.tops.length = 8)
    (w : Returns (DenseBatchPosting.config jobs base e false concrete) concrete receipt)
    (path : Arrival m (DenseBatchPosting.config jobs base e false concrete) concrete receipt f ks)
    (cfg : input j = spec (DenseBatchPosting.output
      (DenseBatchPosting.config jobs base e false concrete) concrete receipt).2)
    (paid : PaidSlice js j t ops) :
    let z := run S m jobs base e concrete
    let addr := key (input j) (winner j)
    ∃ counts reads,
      counts = laneCounts S m jobs base e ∧
      DenseBill.Account concrete (input j) counts reads ∧
      DenseMinimum.ResultOK concrete (input j) reads (winner j) ∧
      z.log = initialLog jobs base e concrete ++ (reads ++ suffix concrete addr) ∧
      (z.log = observedLog jobs base e js j ops ↔ reads = bill js ops) := by
  intro z addr
  have h := DenseBatchPosting.handoff path w (selector S)
  dsimp only at h
  rw [← cfg] at h
  obtain ⟨signals,records,reads,last,u,_,ran,cost,best⟩ := h
  have same := DenseMinimum.unique best paid.minimum
  have joined := with_depot S m jobs base e concrete eight w ran
  let frame := closed (input j) (opening f (input j)) signals records last u
  have cur : frame.cursor = ⟨last+1,4,.verify (DenseDriver.summary (input j) u)⟩ := rfl
  have bits : (input j).bits = 21 := congrArg Input.bits cfg
  have tail : (DenseFifthDelivery.resume m 31 frame concrete).log =
      suffix concrete (key (input j) u.best) := suffix_eq m concrete cur rfl bits
  rw [same] at tail best
  have eq : z.log = initialLog jobs base e concrete ++ (reads ++ suffix concrete addr) := by
    unfold z
    rw [ledger,resumed,nextCall,joined]
    change ((DenseDepot.build (leaves jobs) concrete).log ++
        ((DenseOutside.run (jobs 6) (DenseSavedCall.source jobs base concrete) e concrete).log ++
        reads)) ++ (DenseFifthDelivery.resume m 31 frame concrete).log = _
    rw [tail]
    simp only [initialLog,addr,List.append_assoc]
  have counts : u.lanes.map DenseWorkers.Lane.count = laneCounts S m jobs base e := by
    rewrite [laneCounts,joined]
    rfl
  refine ⟨_,reads,counts,cost,best,eq,?_⟩
  rw [eq]
  exact DenseRegisteredPrior.cancel_middle (initialLog jobs base e concrete)
    (suffix concrete addr) reads (bill js ops)

theorem matched_log (S : Source) (eight : base.tops.length = 8)
    (w : Returns (DenseBatchPosting.config jobs base e false concrete) concrete receipt)
    (path : Arrival m (DenseBatchPosting.config jobs base e false concrete) concrete receipt f ks)
    (d : DenseFifthDelivery.Delivery
      (DenseBatchPosting.route m (DenseBatchPosting.config jobs base e false concrete) (selector S))
      (DenseBatchPosting.rows (DenseBatchPosting.config jobs base e false concrete) concrete
        receipt ks) js j ops DenseBatchPosting.budget os) :
    (run S m jobs base e concrete).log = observedLog jobs base e js j ops ∧
    ∃ rest, os = (resumed S m 31 jobs base e concrete).value.records ++ .start 5 :: rest := by
  let cfg := DenseBatchPosting.config jobs base e false concrete
  let ctl := DenseBatchPosting.route m cfg (selector S)
  let xs := DenseBatchPosting.rows cfg concrete receipt ks
  let y := DenseFifthDelivery.run ctl.policy DenseBatchPosting.budget 31 concrete
  let addr := key (input j) (winner j)
  have init : DenseFifthDelivery.prior ctl xs =
      ⟨f,DenseBatchPosting.log cfg concrete receipt⟩ := DenseBatchPosting.exact_run path.path
  obtain ⟨_,_,_,rest,_,paid⟩ := DenseFifthDelivery.completed d 31
  have price : y.log = ((DenseFifthDelivery.prior ctl xs).log ++ bill js ops) ++
      DenseLinks.reads concrete addr 32 := paid
  rw [init] at price
  have header : DenseBatchPosting.Header cfg concrete :=
    ⟨rfl,DenseGkrPosted.lead_size jobs base concrete eight⟩
  have previous : (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs base concrete)
      e concrete).log = .full (DenseLookup.header cfg.v e) (concrete (DenseLookup.header cfg.v e)) ::
        DenseBatchPosting.log cfg concrete receipt := DenseBatchPosting.generated_bill header w rfl
  have hit : HashRead.passes (concrete addr 0) 21 = true := by
    have ok := d.hit
    rw [d.bits] at ok
    exact ok
  have tail : suffix concrete addr = DenseLinks.reads concrete addr 32 := ite_eq_left hit
  have order := public_trace S m 31 jobs base e concrete
  dsimp only at order
  rw [ledger,order]
  refine ⟨?_,rest⟩
  change (DenseDepot.build (leaves jobs) concrete).log ++
    (.full (DenseLookup.header cfg.v e) (concrete (DenseLookup.header cfg.v e)) :: y.log) =
    initialLog jobs base e concrete ++ (bill js ops ++ suffix concrete addr)
  rw [initialLog,previous,tail,price]
  simp only [List.cons_append,List.append_assoc]

/-! ## Registered capture

The worker bytes lack the earlier ordinary answers. Reconstruct the
history from the charged caller up to the cut. A caller retaining the
public history can use test directly. The observation count supplies
the boundary for readback only, never a scheduler argument to run.
-/

def previous (m : Nat) (b : DenseBatchPosting.Setup) (now : Nat) : Frame :=
  (DenseMix.run (DenseBatchPosting.prior m b)
    (now + 24 + DenseBatchPosting.visits b) DenseMix.boot concrete).value

theorem previous_eq (path : Arrival m b concrete receipt f ks) :
    previous m b (tick f.history) = f := by
  unfold previous
  rw [path.time.clock,← path.fuel,DenseBatchPosting.exact_run path.path]

def verdict (S : Source) (m : Nat) (b : DenseBatchPosting.Setup)
    (js : List Job) (os : List Observation) : Bool :=
  match js[4]? with
  | none => false
  | some j =>
    let now := DensePhysicalStream.base js 4
    let hs := (opening (previous m b now) (input j)).history
    test S (input j) hs (now+1) (DensePhysicalStream.selectOps js 4 j os)

theorem verdict_eq {pre : List Observation}
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop)
    (done : DenseWorkers.done stop count = true)
    (path : Arrival m b concrete receipt f ks)
    (cap : Physical js os j pre ops seed) (clock : tick f.history = pre.length) :
    verdict S m b js os =
      test S (input j) (opening f (input j)).history (tick f.history+1) ops := by
  have over : 4 < stop.sid := by rw [(DenseWorkers.closed done).2.2.1]; decide
  obtain ⟨left,body,_⟩ := DensePhysicalStream.canonical steps cap
  have len := (DensePhysicalStream.interval steps cap.pos over).2.1
  rw [left] at len
  have now : DensePhysicalStream.base js 4 = tick f.history := len.symm.trans clock.symm
  simp only [verdict,cap.pos,body,now,previous_eq path]

/-- All these fields concern one job and the same chronological
capture. Both accounts and their common winner survive a mismatch. -/
def Compared (S : Source) (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words)
    (js : List Job) (os : List Observation) : Prop :=
  let b := DenseBatchPosting.config jobs base e false concrete
  let ctl := DenseBatchPosting.route m b (selector S)
  let yes := verdict S m b js os
  ∃ receipt frame ks j ops,
    let xs := DenseBatchPosting.rows b concrete receipt ks
    let front := xs ++ fifthRows ops
    let hs := (opening frame (input j)).history
    let t := tick frame.history+1
    Returns b concrete receipt ∧ Arrival m b concrete receipt frame ks ∧
    js[4]? = some j ∧ DensePhysicalStream.selectOps js 4 j os = ops ∧
    DensePhysicalStream.commands js 4 j os = ops.map forget ∧
    tick frame.history = (xs.flatMap DenseMixTrace.events).length ∧
    frame.records = xs.flatMap DenseMixTrace.events ∧
    (∀ (i : Nat) (job : Job), js[i]? = some job → ∀ lane,
      os.countP (DenseWorkers.issuedBy i lane) = (job.lengths[lane]?).getD 0) ∧
    PaidSlice js j t ops ∧
    (∃ counts reads,
      counts = laneCounts S m jobs base e ∧
      DenseBill.Account concrete (input j) counts reads ∧
      DenseMinimum.ResultOK concrete (input j) reads (winner j) ∧
      (run S m jobs base e concrete).log = initialLog jobs base e concrete ++
        (reads ++ suffix concrete (key (input j) (winner j))) ∧
      ((run S m jobs base e concrete).log = observedLog jobs base e js j ops ↔
        reads = bill js ops)) ∧
    yes = test S (input j) hs t ops ∧
    (yes = true ↔ posted ctl.policy js front DenseMix.boot) ∧
    (yes = true ↔ DenseFifthDelivery.Delivery ctl xs js j ops DenseBatchPosting.budget os) ∧
    (yes = true → Predicts S (input j) hs t (DenseParallelFifth.rows ops) ∧
      (run S m jobs base e concrete).log = observedLog jobs base e js j ops ∧
      ∃ rest, os = (resumed S m 31 jobs base e concrete).value.records ++ .start 5 :: rest)

open DenseKeptWire (wire)
open DenseFifthDelivery (baseView)
variable {pol : DenseContest.Policy} {ys ref calls reads actions : Words}
variable {u : DenseWhir.Fold} {s : DenseReceived.Session} {st ev : List NC4.Sparse.Byte}

theorem compare_received (S : Source) (space : 192 ≤ m+10)
    (top : Masks.TopOK base.tops = true)
    (large : 9452 < (wire jobs pol base e).length)
    (h : DenseReceived.Verified (baseView jobs base) e ref
      (wire jobs pol base e ++ ys) calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop)
    (done : DenseWorkers.done stop count = true) :
    Compared S m jobs base e js os := by
  let b := DenseBatchPosting.config jobs base e false concrete
  let tape := wire jobs pol base e ++ ys
  have eight : base.tops.length = 8 := (DenseGkrPosted.front_room h.front).1
  obtain ⟨pkt,hit⟩ := (DenseRegisteredPrior.issued_iff top eight).mpr large
  obtain ⟨r,f,ks,w,path,atFour,_,_,_,fits,_,_,_,_,ready,_⟩ :=
    DenseBatchPosting.receipt eight top space hit ys h plan false (selector S)
  obtain ⟨j,ops,cap,_,_,counts,_⟩ :=
    DensePhysicalPrefix.receive h plan steps done w fits ks
  have seedEq : DenseFramePath.pre (baseView jobs base) e tape = s.opening.s.seed := by
    rw [DenseFramePath.pre,DensePrefixCuts.seed (baseView jobs base) e tape (le_refl _)]
    exact (DensePrefixQuery.before h).2.2.2.1.symm
  have actual : DenseParallelFifth.Ready (DenseBatchPosting.route m b (selector S)) f
      (DenseFramePath.pre (baseView jobs base) e tape) := by
    rw [seedEq]
    exact ready
  have cfg : input j = spec (DenseBatchPosting.output b concrete r).2 := by
    have eq := congrArg Prod.snd (Option.some.inj (atFour.symm.trans path.actual))
    exact cap.cfg.trans (congrArg spec (seedEq.trans eq))
  obtain ⟨clock,records,paid,post,give,pred⟩ :=
    compatibility S plan steps done w path fits actual cap
  obtain ⟨_,body,commands⟩ := DensePhysicalStream.canonical steps cap
  have testEq := verdict_eq (S := S) steps done path cap clock
  have charge := middle S eight w path cfg paid
  dsimp only [Compared]
  refine ⟨r,f,ks,j,ops,w,path,cap.pos,body,commands,clock,records,counts,paid,charge,
    testEq,?_,?_,?_⟩
  · rw [testEq]
    exact post
  · rw [testEq]
    exact give
  · intro yes
    have ok := testEq.symm.trans yes
    exact ⟨pred ok,matched_log S eight w path (give.mp ok)⟩

/-- No pre-supplied Success, issued packet, Selects, Delivery or
calendar verdict. The owner and actual producer wire association are
independent comparisons. All discarded ticket witnesses are retained. -/
theorem registered {a : DenseRegisteredPrior.Capture} (m : Nat) (space : 192 ≤ m+10)
    (ok : a.inspect = some (u,js,os,stop))
    (link : a.sourceOK jobs pol base = true) :
    ∃ session, DenseRegisteredPrior.Checked a u session js os stop ∧
      ∀ S : Source, Compared S m jobs base a.e js os ∧
        (prior S m jobs base a.e concrete).value.2 =
          (DenseNextCommit.run m jobs pol base a.e concrete).value := by
  obtain ⟨session,capture⟩ := DenseRegisteredPrior.inspect ok
  obtain ⟨view,tape,large⟩ := DenseRegisteredPrior.source_fields capture.verified link
  have top := capture.top
  have h := capture.verified
  rw [view] at top h
  rw [tape] at h
  have eight : base.tops.length = 8 := (DenseGkrPosted.front_room h.front).1
  refine ⟨session,capture,?_⟩
  intro S
  exact ⟨compare_received S space top large h capture.plan capture.steps capture.done,
    (generated (base := base) (jobs := jobs) (pol := pol) (e := a.e) space top eight).2 large S⟩

/-! ## Pricing on the original joint population

The attempt rows and focus are held fixed in this section. A history
may depend on the whole underlying sample, including failed or privately
scheduled attempts. Its clearing event uses the recorded job family and
receipt. A separately declared comparison registry supplies the callers
for *classification*. Changing that registry may change the exceptions.
It cannot change the raw event. No equality of two generated histories,
exposure lists or resulting class labels is used here.
-/

namespace Budget

open DenseFirstChronology (Choose clearing)
open DenseFirstCoverage (Programs Invocation Recipe History actual execute submitted
  declared entries anyClear anyMiss anyOther)
open DenseFirstJoint (Population chance sample)
open DenseFirstAgreement (missedSources residual)
open DenseKeptTransfer (clears)

variable {U A : Type}

structure Registry where
  source : Nat → Source
  send : Nat → Choose

def compile (g : Registry) : Programs :=
  ⟨fun i => selector (g.source i),g.send⟩

def family : Invocation → Masks.Jobs
  | .coded d => d.fields.jobs
  | .direct a => a.jobs

theorem actual_jobs (g : Programs) (i : Invocation) :
    (actual g i).jobs = family i := by
  cases i <;> rfl

/-- This event has no scheduling-program parameter. The exact physical
focus and both optional records must be present at the same ordinal. -/
def selected (h : History m A) (x : Population m) :=
  ∃ j a i recpt, (h x).focus = some j ∧ (h x).rows[j]? = some a ∧
    a.work = some i ∧ a.receipt = some recpt ∧ clears recpt.session (family i)

/-- Includes every occurrence, with or without a focus. Existential
membership of the event does not bill overlapping attempts twice. -/
def anywhere (h : History m A) (x : Population m) :=
  ∃ (j : Nat), ∃ a i recpt, (h x).rows[j]? = some a ∧
    a.work = some i ∧ a.receipt = some recpt ∧ clears recpt.session (family i)

theorem selected_eq (g : Programs) (h : History m A) :
    selected h = clearing (DenseFirstCoverage.pick g h) := by
  funext x
  apply propext
  constructor
  · rintro ⟨j,a,i,y,focus,atJ,work,recpt,clear⟩
    refine ⟨actual g i,y,(submitted g h x _ _).mpr
      ⟨j,a,i,focus,atJ,work,recpt,rfl⟩,?_⟩
    rw [actual_jobs]
    exact clear
  · rintro ⟨src,y,picked,clear⟩
    obtain ⟨j,a,i,focus,atJ,work,recpt,rfl⟩ := (submitted g h x _ _).mp picked
    rw [actual_jobs] at clear
    exact ⟨j,a,i,y,focus,atJ,work,recpt,clear⟩

theorem anywhere_eq (g : Programs) (h : History m A) :
    anywhere h = anyClear g h := by
  funext x
  apply propext
  constructor
  · rintro ⟨j,a,i,y,atJ,work,recpt,clear⟩
    refine ⟨a,List.mem_of_getElem? atJ,i,y,work,recpt,?_,trivial⟩
    rw [actual_jobs]
    exact clear
  · rintro ⟨a,mem,i,y,work,recpt,clear,_⟩
    obtain ⟨j,lt,atJ⟩ := List.mem_iff_getElem.mp mem
    rw [actual_jobs] at clear
    exact ⟨j,a,i,y,(List.getElem?_eq_getElem lt).trans (congrArg some atJ),work,recpt,clear⟩

/-- Bind the recipe used by price to the very same source, selector,
timing and actual through-sixth-launch ledger. Even an alternative
sender does not edit the call's ordered exposures. -/
theorem coded (g : Registry) (d : Recipe) (space : 192 ≤ m+10) :
    let a := execute (compile g) d
    let S := g.source d.fields.scheduler
    let z := run S m a.jobs a.base a.extra
    DenseJournal.Checked m z ∧
    DenseFirstChronology.Certified m (a.caller m) ∧
    (∑ path ∈ DenseJournal.paths m z, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) ∧
    (DenseFirstChronology.risk m a).card * 2^256 ≤
      (729 * 2^64 + 1485) * Fintype.card (Blocks.Table m) ∧
    ∀ H,
      let y := publicRun m a.jobs a.base a.extra (selector S) H
      (z H).log = (a.caller m H).log ++ (DenseFifthDelivery.resume m 31 y.value H).log := by
  intro a S z
  have room : a.base.tops.length + a.extra.length + 128 ≤ m+10 := by
    rw [a.top,a.width]
    omega
  have ok : DenseJournal.Checked m z := checked S m a.jobs a.base a.extra room
  refine ⟨ok,DenseFirstChronology.publicSpec a.jobs a.base a.extra a.select a.choose a.width room,
    DenseJournal.conservation ok,DenseFirstChronology.each (m := m) a space,?_⟩
  intro H y
  unfold z
  rw [ledger]
  have charge := DenseFirstCoverage.full_log a m H
  have same : (prior S m a.jobs a.base a.extra H).log =
      (resumed S m 31 a.jobs a.base a.extra H).log := (retained S m a.jobs a.base a.extra H).2
  exact same.symm.trans charge

/-- For a retained sender one representative suffices on the four-return
branch. This transfers the full receipt classification, without assuming
any agreement of schedules or any successful fifth verification. -/
theorem representative (g : Registry) (p : DenseFirstCoverage.Plan U)
    (stamp : DenseFirstCoverage.Stamp) {code : Nat}
    (eight : base.tops.length = 8) (width : e.length = 42)
    (listed : DenseFirstCoverage.check p stamp ⟨jobs,base,e,code,none⟩ = true)
    (space : 192 ≤ m+10) (S : Source) (x : Population m)
    (w : Returns (DenseBatchPosting.config jobs base e false (DenseDomain.oracle (sample x)))
      (DenseDomain.oracle (sample x)) receipt) :
    let a : DenseFirstChronology.Source :=
      ⟨jobs,base,e,selector S,DenseFirstCoverage.retained jobs base e,eight,width⟩
    let as := declared (compile g) p
    DenseFirstCoverage.seen as x a ∧
    ∃ b ∈ as, b.jobs = a.jobs ∧
      ∀ y, DenseFirstPopulation.label b.jobs (b.caller m) (sample x) y =
        DenseFirstPopulation.label a.jobs (a.caller m) (sample x) y := by
  intro a as
  have found : DenseFirstCoverage.seen as x a :=
    DenseFirstCoverage.retained_cover (compile g) p stamp eight width listed w space (selector S)
  refine ⟨found,?_⟩
  obtain ⟨b,mem,same,offer⟩ := found
  exact ⟨b,mem,same,fun y => DenseFirstCoverage.same_label (a := a) (b := b)
    (t := sample x) y same offer⟩

/-- No bound on the number of schedules or attempts. Only the original
expanded entry list appears in the price. All exceptional terms refer
to the declared comparison registry, including missed direct sources. -/
theorem withLedger (g : Registry) (p : DenseFirstCoverage.Plan U) (h : History m A)
    (space : 192 ≤ m+10) :
    let b := compile g
    let as := declared b p
    let sel := DenseFirstCoverage.pick b h
    chance (selected h) ≤ chance (missedSources as sel) + chance (residual as sel) +
      DenseFirstCoverage.cost as ∧
    chance (anywhere h) ≤ chance (anyMiss b p h) +
      chance (fun x => ¬ anyMiss b p h x ∧ anyOther b p h x) + DenseFirstCoverage.cost as := by
  intro b as sel
  rw [selected_eq b,anywhere_eq b]
  exact ⟨DenseFirstAgreement.withLedger b p h space,DenseFirstCoverage.all_attempts b p h space⟩

theorem units209 (g : Registry) (p : DenseFirstCoverage.Plan U) (h : History m A)
    (space : 192 ≤ m+10) (small : (entries p).length ≤ 4095) :
    let b := compile g
    let as := declared b p
    let sel := DenseFirstCoverage.pick b h
    let price := (DenseFirstJoint.units (entries p).length : ℚ) / 2^209
    chance (selected h) ≤ chance (missedSources as sel) + chance (residual as sel) + price ∧
    chance (anywhere h) ≤ chance (anyMiss b p h) +
      chance (fun x => ¬ anyMiss b p h x ∧ anyOther b p h x) + price := by
  intro b as sel price
  have size : as.length = (entries p).length := DenseFirstCoverage.declared_length b p
  have bound : DenseFirstCoverage.cost as ≤ price := by
    rw [DenseFirstCoverage.cost,size]
    exact DenseFirstJoint.rounds_up _ small
  obtain ⟨one,all⟩ := withLedger g p h space
  exact ⟨one.trans (add_le_add_right bound _),all.trans (add_le_add_right bound _)⟩

end Budget

/-! ## Stopped calls and incomplete captures

An interruption can be selected from public history and the external
timing prefix. This is a model of stopping the existing caller, through
the join, before the next mixed instruction. It retains the depot and
header and does not change the production fuel. The proof concerns
the exact raw log, including repetitions. A prefix reader can account
for physical work even in the absence of an interruption rule.
-/

abbrev Halt := List Notice → Nat → Timing → Bool

def cutPolicy (S : Source) (halt : Halt) (p : DenseMix.Policy m) : DenseMix.Policy m :=
  fun xs => if halt (xs.map clean) (tick xs) (through (tick xs) S.timing)
    then .stop else p xs

theorem silent (p : DenseMix.Policy m) (n : Nat) (f : Frame) (H : Oracle)
    (dead : f.live = false) : (DenseMix.run p n f H).log = [] := by
  cases n with
  | zero => simp only [DenseMix.run,DenseJournal.fixed]
  | succ n =>
    have no : DenseMix.proceed f ≠ true := by simp [DenseMix.proceed,dead]
    simp only [DenseMix.run,ite_eq_right no,DenseJournal.fixed]

theorem cut_log (S : Source) (halt : Halt) (p : DenseMix.Policy m)
    (n : Nat) (f : Frame) (H : Oracle) :
    ∃ tail, (DenseMix.run p n f H).log =
      (DenseMix.run (cutPolicy S halt p) n f H).log ++ tail := by
  induction n generalizing f with
  | zero =>
    exact ⟨[],by simp only [DenseMix.run,DenseJournal.fixed,List.append_nil]⟩
  | succ n ih =>
    by_cases go : DenseMix.proceed f = true
    · rw [DenseMixedRetry.next_frame p f H n go,
        DenseMixedRetry.next_frame (cutPolicy S halt p) f H n go]
      have choice : cutPolicy S halt p f.history = .stop ∨
          cutPolicy S halt p f.history = p f.history := by
        unfold cutPolicy
        split
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases choice with stop | more
      · rw [stop]
        have nil := silent (cutPolicy S halt p) n
          (DenseMix.advance f (.stop : DenseMix.Instruction m) H).value H rfl
        simp only [DenseMixedRetry.pay,nil]
        change ∃ tail : DensePrior.Log, _ = ([] : DensePrior.Log) ++ [] ++ tail
        exact ⟨_,rfl⟩
      · rw [more]
        obtain ⟨tail,eq⟩ := ih (DenseMix.advance f (p f.history) H).value
        exact ⟨tail,by simp only [DenseMixedRetry.pay,eq,List.append_assoc]⟩
    · exact ⟨[],by simp only [DenseMix.run,ite_eq_right go,List.append_nil]⟩

def interruptedWith (bound : Nat) (S : Source) (halt : Halt) (m : Nat) (jobs : Masks.Jobs)
    (base : View) (e : Words) : Call Frame :=
  nextCall (DenseDepot.build (leaves jobs)) fun img =>
    let v := DenseBaseCall.input base img
    nextCall (DenseJournal.read (DenseLookup.header v e)) fun seed =>
      let ctl := DenseBatchPosting.route m ⟨jobs 6,v,e,seed,false⟩ (selector S)
      DenseMix.run (cutPolicy S halt ctl.policy) bound DenseMix.boot

def interrupted := interruptedWith DenseBatchPosting.budget

private theorem cut_prefix (bound : Nat) (S : Source) (halt : Halt) (m : Nat)
    (jobs : Masks.Jobs) (base : View) (e : Words) (H : Oracle) :
    let q := interruptedWith bound S halt m jobs base e
    let x := DenseBatchPosting.publicWith bound m jobs base e (selector S) H
    ∃ tail, x.log = (q H).log ++ tail := by
  intro q x
  let b := DenseBatchPosting.config jobs base e false H
  let ctl := DenseBatchPosting.route m b (selector S)
  obtain ⟨tail,eq⟩ := cut_log S halt ctl.policy bound DenseMix.boot H
  have part : x.log = (q H).log ++ tail := by
    change ((DenseDepot.build (leaves jobs) H).log ++
      ([DenseDriver.Exposure.full (DenseLookup.header b.v e) (H (DenseLookup.header b.v e))] ++
        (DenseMix.run ctl.policy bound DenseMix.boot H).log)) =
      ((DenseDepot.build (leaves jobs) H).log ++
        ([DenseDriver.Exposure.full (DenseLookup.header b.v e) (H (DenseLookup.header b.v e))] ++
          (DenseMix.run (cutPolicy S halt ctl.policy) bound DenseMix.boot H).log)) ++ tail
    rw [eq]
    simp only [List.append_assoc]
  exact ⟨tail,part⟩

theorem interruption (S : Source) (halt : Halt) (m : Nat) (jobs : Masks.Jobs)
    (base : View) (e : Words) (room : base.tops.length + e.length + 128 ≤ m+10) :
    let q := interrupted S halt m jobs base e
    DenseJournal.Checked m q ∧
    (∑ a ∈ DenseJournal.paths m q, DenseJournal.weight m a) =
      Fintype.card (Blocks.Table m) ∧
    ∀ H, ∃ tail, (run S m jobs base e H).log = (q H).log ++ tail := by
  intro q
  have ok : DenseJournal.Checked m q := by
    unfold q interrupted interruptedWith
    apply DenseJournal.compose (DenseDepot.checked (m := m) (f := leaves jobs)
      (DenseGather.width (DenseSerialFFT.columns jobs)) (by omega))
    intro img
    refine DenseJournal.compose (DenseJournal.ordinary ?_) ?_
    · simp only [DenseLookup.header,DenseBaseCall.input,List.length_append,List.length_take]
      omega
    · intro seed
      exact DenseMix.checked ..
  refine ⟨ok,DenseJournal.conservation ok,?_⟩
  intro H
  let x := publicRun m jobs base e (selector S) H
  let y := DenseFifthDelivery.resume m 31 x.value H
  obtain ⟨tail,part⟩ := cut_prefix DenseBatchPosting.budget S halt m jobs base e H
  change x.log = (q H).log ++ tail at part
  refine ⟨tail ++ y.log,?_⟩
  rw [ledger]
  change x.log ++ y.log = _
  rw [part,List.append_assoc]

/-- This assertion concerns the reader's accepted prefix even if EOF
has carry bytes or a worker still has outstanding probes. The passed
count below is audit data and is never supplied to the scheduler. -/
theorem partial_stream {bs : List NC4.Sparse.Byte} {reader : ObservationWire.Stream}
    (trace : DenseWorkers.Segments js bs reader stop) :
    ∃ os, ObservationWire.Reached bs os reader ∧
      os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop ∧
      stop.tick = reader.count ∧
      stop.issued = (DenseWorkers.tickets 0 os).length ∧
      stop.passed = ((DenseWorkers.tickets 0 os).map fun x => x.2.passed.toNat).sum ∧
      ∃ out : Observed.Pending, out.map Prod.fst = os.flatMap DenseWorkers.finishedAt ∧
        (DenseWorkers.tickets 0 os).Perm (out ++ DenseWorkers.live stop) := by
  obtain ⟨os,wire,h⟩ := DenseWorkers.segments trace
  have steps := (DenseWorkers.chunk_iff.mp h).2
  obtain ⟨time,_,issues,hits,out,ends,bal⟩ := DenseWorkers.run steps
  refine ⟨os,wire,steps,?_,?_,?_,out,ends,?_⟩
  · exact time.trans ((Nat.zero_add _).trans wire.2.symm)
  · exact issues.trans (Nat.zero_add _)
  · exact hits.trans (Nat.zero_add _)
  · change (DenseWorkers.tickets 0 os ++ []).Perm _ at bal
    rwa [List.append_nil] at bal


/-- Forecast each actual turn in an open scan. At a cut the last
observed turn says nothing about the next one. In particular, no
synthetic join is appended. -/
theorem strict_moves (sel : r.select = selector S)
    (ok : Moves j t p ops) (chosen : Selects r j hs t p ops) :
    ∀ i < ops.length, ∃ bits,
      collect p.pending t ((DenseParallelFifth.rows ops).take i) = some bits ∧
      ∀ extra, forecast S j.key.bits i hs t (hide p) (bits ++ extra) =
        some (nextAt (DenseParallelFifth.rows ops) i) := by
  induction ops generalizing t p hs with
  | nil =>
    intro i lt
    exact False.elim (Nat.not_lt_zero _ lt)
  | cons op rest ih =>
    rw [Moves] at ok
    obtain ⟨u,moved,next⟩ := ok
    obtain ⟨w,step,result⟩ := DenseDispatch.reconstruct moved
    rw [Selects,decision sel] at chosen
    have more := chosen.2 w step
    rw [result] at more
    intro i lt
    cases i with
    | zero =>
      exact ⟨[],rfl,fun _ => congrArg some chosen.1⟩
    | succ i =>
      have le : i < rest.length := by
        rw [List.length_cons] at lt
        omega
      obtain ⟨bits,back,pred⟩ := ih next more i le
      have fb := DenseDispatcher.feedback_step concrete step
      rw [result] at fb
      change DenseDispatcher.feedback p.pending t (.work op) =
        some (u.pending,disclose w.visible) at fb
      refine ⟨disclose w.visible ++ bits,?_,?_⟩
      · change collect p.pending t (.work op :: (DenseParallelFifth.rows rest).take i) = _
        simp only [collect,fb,Bind.bind,Option.bind_some,back,pure]
      · intro extra
        have eq := advance_eq concrete hs step (bits ++ extra)
        rw [result] at eq
        change advance j.key.bits t hs (hide p) (forget op)
          (disclose w.visible ++ (bits ++ extra)) =
          some (push w.visible hs,hide u,bits ++ extra) at eq
        rw [List.append_assoc,forecast,chosen.1]
        simp only [Bind.bind,eq,Option.bind_some]
        exact pred extra

theorem online (mv : Moves j t (input j).initial ops)
    (yes : test S (input j) hs t ops = true) :
    ∀ i < ops.length, ∃ bits,
      collect [] t ((DenseParallelFifth.rows ops).take i) = some bits ∧
      ∀ extra, forecast S (input j).bits i hs t (input j).initial (bits ++ extra) =
        some (nextAt (DenseParallelFifth.rows ops) i) := by
  let ctl : Route 0 := ⟨fun _ => .stop,fun _ => none,selector S⟩
  have chosen := (test_moves (r := ctl) (S := S) rfl mv hs).mp yes
  have out := strict_moves (S := S) (r := ctl) rfl mv chosen
  rw [DenseNotices.initial] at out
  exact out

/-- A private race cannot be justified by a public rule if two open
runs require different next commands on indistinguishable inputs.
There is no restriction on their unreleased packet contents. -/
theorem conflict {j' : Job} {other : List Op}
    (program : S.program = T.program) (history : hs.map clean = gs.map clean)
    (time : ∀ k ≤ t+i, S.timing k = T.timing k)
    (left : Moves j t (input j).initial ops) (right : Moves j' t (input j').initial other)
    (config : input j = input j') (lt : i < ops.length) (lt' : i < other.length)
    (feedback : collect [] t ((DenseParallelFifth.rows ops).take i) = collect [] t ((DenseParallelFifth.rows other).take i))
    (different : nextAt (DenseParallelFifth.rows ops) i ≠ nextAt (DenseParallelFifth.rows other) i) :
    ¬ (test S (input j) hs t ops = true ∧ test T (input j') gs t other = true) := by
  rintro ⟨a,b⟩
  obtain ⟨xs,hx,px⟩ := online left a i lt
  obtain ⟨ys,hy,py⟩ := online right b i lt'
  have same := Option.some.inj (hx.symm.trans (feedback.trans hy))
  have eq := px []
  rw [forecast_local program _ _ hs gs _ _ _ history time,config,same,py []] at eq
  exact different (Option.some.inj eq).symm

theorem active_moves {s : State} {tail : List Job}
    (rest : s.rest = j::tail) (active : s.status = .active p) (id : s.sid = 4)
    (steps : (DenseParallelFifth.rows ops).foldlM DenseWorkers.advance s = some stop) :
    Moves j s.tick p ops := by
  induction ops generalizing s p with
  | nil => exact True.intro
  | cons op xs ih =>
    change (.work op :: DenseParallelFifth.rows xs).foldlM DenseWorkers.advance s = some stop at steps
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
    obtain ⟨u,one,more⟩ := steps
    simp only [DenseWorkers.advance,rest,active,id,Bind.bind,pure,Option.bind_eq_some_iff] at one
    obtain ⟨q,mv,eq⟩ := one
    have fields : u.rest = j::tail ∧ u.status = .active q ∧ u.sid = 4 ∧
        u.tick = s.tick+1 := by
      cases op <;> cases eq <;> exact ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨a,b,c,d⟩ := fields
    have done := ih a b c more
    rw [d] at done
    rw [Moves]
    exact ⟨q,mv,done⟩

/-- Use this on a JobClock worker prefix ending anywhere inside job 4,
including immediately after its start. Only the start marker and rows
already consumed appear on the input side. Supply the public launch
history separately. The readback never supplies it to the source. -/
theorem active_prefix {pre : List Observation}
    (steps : (pre ++ .start 4 :: DenseParallelFifth.rows ops).foldlM DenseWorkers.advance
      ({rest := js} : State) = some stop) :
    pre.length = DensePhysicalStream.base js 4 ∧
    ∃ j, js[4]? = some j ∧ Moves j (pre.length+1) (input j).initial ops ∧
      ∀ (S : Source) (hs : List Notice),
        test S (input j) hs (pre.length+1) ops = true →
        ∀ i < ops.length, ∃ bits,
          collect [] (pre.length+1) ((DenseParallelFifth.rows ops).take i) = some bits ∧
          ∀ extra, forecast S j.key.bits i hs (pre.length+1) (input j).initial
            (bits ++ extra) = some (nextAt (DenseParallelFifth.rows ops) i) := by
  simp only [List.foldlM_append,List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
  obtain ⟨s,early,x,start,work⟩ := steps
  obtain ⟨idle,id⟩ := DenseFifthDelivery.start_state start
  refine ⟨DensePhysicalStream.base_eq early id idle,?_⟩
  have info := DenseWorkers.run early
  have now : s.tick = pre.length := info.tick.trans (Nat.zero_add _)
  have rest : s.rest = js.drop 4 := by rw [← id]; exact info.jobs js rfl
  cases eq : s.rest with
  | nil =>
    simp [DenseWorkers.advance,eq] at start
  | cons j tail =>
    have pos : js[4]? = some j := by
      have h : s.rest[0]? = some j := by rw [eq]; rfl
      rw [rest,List.getElem?_drop,Nat.add_zero] at h
      exact h
    have boot : x.rest = j::tail ∧ x.status = .active j.initial ∧
        x.sid = 4 ∧ x.tick = pre.length+1 := by
      simp only [DenseWorkers.advance,eq,idle,guard,Bind.bind,pure,Option.bind_eq_some_iff] at start
      obtain ⟨_,_,update⟩ := start
      cases update
      exact ⟨rfl,rfl,id,congrArg (fun n => n+1) now⟩
    obtain ⟨jobs,mode,sid,time⟩ := boot
    have mv := active_moves jobs mode sid work
    rw [time] at mv
    refine ⟨j,pos,mv,?_⟩
    intro S hs yes
    exact online (j := j) mv yes

/-! ## What can transfer without agreement on the interleaving?

A lane issues a contiguous initial interval of its own progression.
Recover the entire set of probe keys from the vector of counts. This
works because the account is both injective on issued addresses and
has the full sum of the lane counts. No order or multiplicity is
changed in either raw log. The finite sets below are used only for
the existing distinct-word table measure.
-/

open NativeWorkSchedule (nonce)
open DenseExposure (seen)

def catalog (c : Input) (first : Nat) : List Nat → List Words
  | [] => []
  | n::ns => ((List.range n).map fun i => key c (nonce c.width first i)) ++
      catalog c (first+1) ns

theorem catalog_length (c : Input) (first : Nat) (ns : List Nat) :
    (catalog c first ns).length = ns.sum := by
  induction ns generalizing first with
  | nil => rfl
  | cons n ns ih =>
    rw [catalog,List.length_append,List.length_map,List.length_range,ih,List.sum_cons]

theorem catalog_at (c : Input) {counts : List Nat} {k n i : Nat}
    (pos : counts[k]? = some n) (lt : i < n) (first : Nat) :
    key c (nonce c.width (first+k) i) ∈ catalog c first counts := by
  induction counts generalizing k first with
  | nil => simp at pos
  | cons x xs ih =>
    rw [catalog,List.mem_append]
    cases k with
    | zero =>
      change some x = some n at pos
      cases pos
      exact Or.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩)
    | succ k =>
      change xs[k]? = some n at pos
      rw [show first+k.succ = first+1+k by omega]
      exact Or.inr (ih (k := k) (first := first+1) pos)

theorem keys_of_counts {counts : List Nat} (a : DenseBill.Account H c counts es) :
    (es.map DenseDriver.partialKey).toFinset = (catalog c 0 counts).toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨item,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨lane,n,i,pos,_,lt,_,rfl⟩ := a.entry item mem
    have h := catalog_at c pos lt 0
    rw [Nat.zero_add] at h
    exact List.mem_toFinset.mpr h
  · rw [List.toFinset_card_of_nodup a.unique,List.length_map,a.count]
    rw [← catalog_length c 0 counts]
    exact List.toFinset_card_le _

theorem same_cells {counts : List Nat} {other : DensePrior.Log}
    (a : DenseBill.Account H c counts es) (b : DenseBill.Account G c counts other) :
    seen es = seen other := by
  rw [DenseBill.footprint a,DenseBill.footprint b,keys_of_counts a,keys_of_counts b]

theorem probe_domain {counts : List Nat} (m : Nat) (a : DenseBill.Account H c counts es) :
    seen es ⊆ DenseDomain.domain m := by
  rw [DenseBill.footprint a]
  rintro ⟨xs,i⟩ member
  obtain ⟨item,mem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp
    (Finset.mem_product.mp member).1)
  change DenseDriver.partialKey item = xs at eq
  subst xs
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := a.entry item mem
  apply DenseDomain.mem_iff.mpr
  simp only [DenseBill.probe,DenseDriver.partialKey,DenseDispatch.key,List.length_append,
    List.length_ofFn,List.length_cons,List.length_nil]
  omega

theorem substitute_bill {counts : List Nat} {head tail actual : DensePrior.Log}
    (a : DenseBill.Account H c counts es)
    (bound : seen (head ++ (actual ++ tail)) ⊆ DenseDomain.domain m) :
    seen (head ++ (es ++ tail)) ⊆ DenseDomain.domain m := by
  simp only [DenseExposure.append] at bound ⊢
  intro x mem
  rcases Finset.mem_union.mp mem with front | rest
  · exact bound (Finset.mem_union.mpr (.inl front))
  rcases Finset.mem_union.mp rest with probe | last
  · exact probe_domain m a probe
  · exact bound (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr last))))

/-- Tables agreeing on the billed cells of this particular capture
have an exact cardinality even on a failed comparison. This alone is
not the probability of a particular physical schedule. For equality
with the *public caller's* table class it suffices to match the count
vector. Matching the commands implies the stronger ordered-log result.
The whole population of that caller is conserved in every case. -/
theorem registered_mass {a : DenseRegisteredPrior.Capture} (m : Nat)
    (space : 192 ≤ m+10) (ok : a.inspect = some (u,js,os,stop))
    (link : a.sourceOK jobs pol base = true) (S : Source) :
    let q := run S m jobs base a.e
    let b := DenseBatchPosting.config jobs base a.e false concrete
    DenseJournal.Checked m q ∧
    (∑ path ∈ DenseJournal.paths m q, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) ∧
    ∃ j, js[4]? = some j ∧
      let ops := DensePhysicalStream.selectOps js 4 j os
      let recorded := observedLog jobs base a.e js j ops
      let cells := seen recorded
      let addr := key (input j) (winner j)
      (bill js ops).length = j.lengths.sum ∧
      (seen (bill js ops ++ [.full addr (concrete addr)])).card =
        DenseBill.cost j.lengths (winner j) ∧
      (DenseJoint.tables m concrete cells).card * (2^32)^cells.card =
        Fintype.card (Blocks.Table m) ∧
      (verdict S m b js os = true → (q concrete).log = recorded) ∧
      (laneCounts S m jobs base a.e = j.lengths ∨ verdict S m b js os = true →
        seen (q concrete).log = cells ∧
        DenseJournal.tables m q concrete = DenseJoint.tables m concrete cells ∧
        ∀ G, q G = q concrete ↔ DenseExposure.Same concrete G cells) := by
  intro q b
  obtain ⟨s,capture,all⟩ := registered m space ok link
  have front := capture.verified
  rw [(DenseRegisteredPrior.source_fields front link).1] at front
  have eight : base.tops.length = 8 := (DenseGkrPosted.front_room front.front).1
  have width : a.e.length = 42 := (DenseGkrPosted.front_room front.front).2.1
  have good : DenseJournal.Checked m q :=
    checked S m jobs base a.e (by rw [eight,width]; omega)
  refine ⟨good,DenseJournal.conservation good,?_⟩
  have h := (all S).1
  dsimp only [Compared] at h
  obtain ⟨r,f,ks,j,ops,_,_,pos,body,_,_,_,_,paid,middlePart,_,_,_,success⟩ := h
  obtain ⟨counts,reads,vector,cost,_,order,_⟩ := middlePart
  refine ⟨j,pos,?_⟩
  intro work recorded cells addr
  have bytes : recorded = observedLog jobs base a.e js j ops := by
    unfold recorded work
    rw [body]
  have exactLog (pass : verdict S m b js os = true) : (q concrete).log = recorded :=
    (success pass).2.1.trans bytes.symm
  have bound := good.bound concrete
  change seen (run S m jobs base a.e concrete).log ⊆ DenseDomain.domain m at bound
  rw [order] at bound
  have valid : cells ⊆ DenseDomain.domain m := by
    unfold cells
    rw [bytes]
    exact substitute_bill paid.account bound
  refine ⟨?_,?_,DenseJoint.mass valid concrete,exactLog,?_⟩
  · unfold work
    rw [body]
    exact paid.account.count
  · unfold work
    rw [body]
    exact DenseBill.support paid.account paid.minimum
  · intro byCounts
    have eq : seen (q concrete).log = cells := by
      rcases byCounts with same | passed
      · rw [vector,same] at cost
        unfold q cells
        rw [order,bytes,observedLog]
        simp only [DenseExposure.append,same_cells cost paid.account]
      · exact congrArg seen (exactLog passed)
    refine ⟨eq,?_,?_⟩
    · ext x
      simp only [DenseJournal.tables,DenseJoint.tables,Finset.mem_filter,
        DenseJournal.agrees good,eq]
    · intro G
      rw [DenseJournal.agrees good,eq]

end

#print axioms through
#print axioms clean
#print axioms wanted
#print axioms selector
#print axioms act
#print axioms Adapted
#print axioms implements
#print axioms clip_eq
#print axioms public_step
#print axioms push_eq
#print axioms push_clean
#print axioms decision
#print axioms closed_act
#print axioms ofCalendar
#print axioms calendar_eq
#print axioms advance
#print axioms advance_eq
#print axioms forecast
#print axioms forecast_local
#print axioms projection
#print axioms readback
#print axioms Predicts
#print axioms predicts
#print axioms causal
#print axioms agrees
#print axioms agrees_iff
#print axioms compareOps
#print axioms test
#print axioms Moves
#print axioms scan_moves
#print axioms compare_scan
#print axioms test_moves
#print axioms test_iff
#print axioms prior
#print axioms run
#print axioms resumed
#print axioms old_run
#print axioms checked
#print axioms public_trace
#print axioms retained
#print axioms ledger
#print axioms no_start
#print axioms rejected
#print axioms population
#print axioms stopped
#print axioms with_depot
#print axioms suffix
#print axioms suffix_eq
#print axioms initialLog
#print axioms all_tables
#print axioms generated
#print axioms segment
#print axioms physical_account
#print axioms compatibility
#print axioms observedLog
#print axioms laneCounts
#print axioms middle
#print axioms matched_log
#print axioms previous
#print axioms previous_eq
#print axioms verdict
#print axioms verdict_eq
#print axioms Compared
#print axioms compare_received
#print axioms registered
#print axioms Budget.compile
#print axioms Budget.family
#print axioms Budget.actual_jobs
#print axioms Budget.selected
#print axioms Budget.anywhere
#print axioms Budget.selected_eq
#print axioms Budget.anywhere_eq
#print axioms Budget.coded
#print axioms Budget.representative
#print axioms Budget.withLedger
#print axioms Budget.units209
#print axioms cutPolicy
#print axioms silent
#print axioms cut_log
#print axioms interrupted
#print axioms interruption
#print axioms partial_stream
#print axioms strict_moves
#print axioms online
#print axioms conflict
#print axioms active_moves
#print axioms active_prefix
#print axioms catalog
#print axioms catalog_length
#print axioms catalog_at
#print axioms keys_of_counts
#print axioms same_cells
#print axioms probe_domain
#print axioms substitute_bill
#print axioms registered_mass

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCausalSchedule
