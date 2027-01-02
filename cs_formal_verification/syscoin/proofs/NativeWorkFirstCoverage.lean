import NativeWorkFirstChronology
import NativeWorkFirstJoint
import NativeWorkAppDenseFirstPopulation
import NativeWorkAppDenseRetainedPrior
import NativeWorkAppDenseMinimum
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseFifthDelivery
import NativeWorkDispatchRecord
import NativeWorkSourceReadback

/-!
FF09 v33, pin 7eda3f0f8f344af48acf363a8bbe32857a44739f.

Fix the original command archive, the dispatch alternatives and the two
policy interpreters before the joint experiment. A route names a position
in this archive, even when the command there never replays successfully.
Each route describes ONE choice. There is no one-choice-per-command rule.

The execution record is separate. Its source is evaluated even if the
registration is absent, the dispatch disagrees, or a policy was supplied
directly. The raw check compares all job data and both policy codes. The
codes have meaning only for execution by the fixed interpreters. A caller
with no such execution rule is represented by a literal source.

A second, table-local argument can cover an unlisted source by the same
offer for the same jobs. For the retained sender we derive this equality
across fifth schedules from the actual return path. This transports the
receipt label only. The full physical journals remain separate.

Neither a complete pre-work plan nor provenance of runtime records follows
from these checks. All probabilities below use the restricted classical
joint population of NativeWorkFirstJoint.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3600000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstCoverage

open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf)
open Blocks.Concrete
open V33.Guest (Buf)
open GuestPublication (Command)
open DenseDispatch (Oracle)
open DenseBatchPosting (Setup Selector Header Returns)
open DenseFirstChronology (Source Choose Selection clearing exceptional combined)
open DenseFirstPopulation (Receipt Label label)
open DenseFirstJoint (Population chance sample)
open DenseDomain (oracle)
open DenseVisitLabels (Offer)

attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete Fintype.card
attribute [local irreducible] DenseMix.run DenseLaunch.gkr DenseDepot.build DenseSerialFFT.columns
attribute [local irreducible] DenseWhir.replay DenseWhir.front DenseContest.search
attribute [local irreducible] DenseMixing.mix DenseWorkerCharge.losses DenseJournal.search
attribute [local irreducible] GuestPublication.replay FixedExecution.driver

variable {U B A : Type} {m : Nat}

/-! ## Finite record comparison, before any receipt classification -/

@[instance_reducible] private def stripeEq : DecidableEq Masks.Stripe := by
  intro a b
  cases a with
  | fill x =>
    cases b with
    | fill y => exact decidable_of_iff (x = y) (by rw [Masks.Stripe.fill.injEq])
    | literal _ => exact isFalse (by intro e; cases e)
  | literal x =>
    cases b with
    | fill _ => exact isFalse (by intro e; cases e)
    | literal y => exact decidable_of_iff (x = y) (by rw [Masks.Stripe.literal.injEq])

attribute [local instance] stripeEq

@[instance_reducible] private def jobEq : DecidableEq Masks.Job := by
  rintro ⟨h,n,c⟩ ⟨h',n',c'⟩
  exact decidable_of_iff (h = h' ∧ n = n' ∧ c = c') (by rw [Masks.Job.mk.injEq])

attribute [local instance] jobEq

@[instance_reducible] private def jobsEq : DecidableEq Masks.Jobs := fun a b =>
  decidable_of_iff (∀ i : Cells.Slot, a i = b i) ⟨fun h => funext h,fun h i => congrFun h i⟩

attribute [local instance] jobsEq

/-- A scheduler can depend on the entire mixed history. A named sender
can depend on the depot, seed and history. None requests the frozen
fourth-report construction below, with no free sender function. -/
structure Fields where
  jobs : Masks.Jobs
  base : View
  extra : Words
  scheduler : Nat
  sender : Option Nat
  deriving DecidableEq

structure Recipe where
  fields : Fields
  top : fields.base.tops.length = 8
  width : fields.extra.length = 42

def prepare (d : Fields) : Option Recipe :=
  if h : d.base.tops.length = 8 ∧ d.extra.length = 42 then
    some ⟨d,h.1,h.2⟩
  else none

theorem prepare_fields (d : Fields) (r : Recipe) :
    prepare d = some r ↔ d = r.fields := by
  cases r with
  | mk f top width =>
    change prepare d = some ⟨f,top,width⟩ ↔ d = f
    constructor
    · unfold prepare
      split
      · intro eq
        exact congrArg Recipe.fields (Option.some.inj eq)
      · intro eq
        contradiction
    · rintro rfl
      unfold prepare
      rw [dite_eq_left (And.intro top width)]

theorem prepare_none (d : Fields) :
    prepare d = none ↔ d.base.tops.length ≠ 8 ∨ d.extra.length ≠ 42 := by
  unfold prepare
  split
  · rename_i h
    simp [h.1,h.2]
  · exact iff_of_true rfl (by omega)

/-- Position in the original registration stream and ordinal in that
dispatch. The request fields are independent of the returned counts. -/
structure Stamp where
  slot : Nat
  scope : Nat
  ordinal : Nat
  id : BitVec 64
  machine : Word
  bin : ByteArray
  text : ByteArray
  tape : Buf
  deriving DecidableEq

def issued (slot scope ordinal : Nat) (u : FixedExecution.Call) : Stamp :=
  ⟨slot,scope,ordinal,u.id,DispatchRecord.tag u.machine,u.program.bin,u.program.text,bytesOf u.nd⟩

def observed (slot scope ordinal : Nat) (frame : Buf) (s : DispatchRecord.Snapshot) :
    Option Stamp := do
  let id ← SourceReadback.frameId frame
  let machine ← s.header[2]?
  return ⟨slot,scope,ordinal,id,machine,s.bin,s.text,s.tape⟩

/-- The snapshot tag and buffers come from the request at this exact
position. The number comes separately from the launch frame. -/
theorem snapshot {app : FixedExecution.App U} {f : FixedExecution.Fsv B}
    {rows : List (FixedExecution.Row B)} {frames : List Buf}
    {snaps : List DispatchRecord.Snapshot} {i : Nat} {r : FixedExecution.Row B}
    (slot : Nat) (ok : DispatchRecord.checkRows app f rows frames snaps = true)
    (atRow : rows[i]? = some r) :
    ∃ frame s, frames[i]? = some frame ∧ snaps[i]? = some s ∧
      observed slot app.scope i frame s =
        some (issued slot app.scope i (FixedExecution.request app f r.task)) := by
  obtain ⟨left,right,_,_⟩ := DispatchRecord.occurrence ok atRow
  refine ⟨_,_,left,right,?_⟩
  unfold observed
  rw [SourceReadback.fixed_id]
  unfold issued
  exact (congrArg (fun n : BitVec 64 => some (Stamp.mk slot app.scope i n
    (DispatchRecord.tag (FixedExecution.request app f r.task).machine)
    (FixedExecution.request app f r.task).program.bin
    (FixedExecution.request app f r.task).program.text
    (bytesOf (FixedExecution.request app f r.task).nd)))
    (FixedExecution.request_id app f r.task).symm)

/-- The application fields are read from the registration itself.
For subsequent calls the plan has to specify each additional buffer.
The ordinal of a subsequent call is one plus its zero-based offset. -/
inductive Target where
  | app
  | later (offset : Nat) (kind : FixedExecution.Machine)
      (bin text : ByteArray) (tape : Buf)

def expected (slot : Nat) (q : Command U) : Target → Stamp
  | .app => ⟨slot,q.scope,0,q.id,DispatchRecord.tag .unrolledFullUnsigned,
      q.loaded.bin,q.loaded.text,q.sample.tape⟩
  | .later n kind bin text tape =>
      ⟨slot,q.scope,n+1,q.id,DispatchRecord.tag kind,bin,text,tape⟩

structure Route where
  slot : Nat
  target : Target
  data : Fields

structure Plan (U : Type) where
  archive : List (Command U)
  routes : List Route

def resolve (qs : List (Command U)) (d : Route) : Option (Stamp × Recipe) := do
  let q ← qs[d.slot]?
  let r ← prepare d.data
  return (expected d.slot q d.target,r)

def entries (p : Plan U) : List (Stamp × Recipe) := p.routes.filterMap (resolve p.archive)

/-- Invalid plan positions and malformed arguments remain inspectable.
There is no success or stop field in this projection. -/
def rejected (p : Plan U) : List Route :=
  p.routes.filter fun z => (resolve p.archive z).isNone

theorem route_count (p : Plan U) :
    (entries p).length + (rejected p).length = p.routes.length := by
  have count (zs : List Route) :
      (zs.filterMap (resolve p.archive)).length +
        (zs.filter fun z => (resolve p.archive z).isNone).length = zs.length := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      cases h : resolve p.archive z <;> simp [h] <;> omega
  exact count p.routes

theorem rejected_iff (p : Plan U) (z : Route) :
    z ∈ rejected p ↔ z ∈ p.routes ∧
      (p.archive[z.slot]? = none ∨ z.data.base.tops.length ≠ 8 ∨ z.data.extra.length ≠ 42) := by
  rw [rejected,List.mem_filter,← prepare_none]
  unfold resolve
  cases p.archive[z.slot]? with
  | none => simp
  | some q => cases prepare z.data <;> simp

def matchesRow (s : Stamp) (d : Fields) (e : Stamp × Recipe) :=
  decide (s = e.1 ∧ d = e.2.fields)

def check (p : Plan U) (s : Stamp) (d : Fields) : Bool :=
  (entries p).any (matchesRow s d)

theorem resolve_iff (qs : List (Command U)) (z : Route) (s : Stamp) (r : Recipe) :
    resolve qs z = some (s,r) ↔
      ∃ q, qs[z.slot]? = some q ∧ s = expected z.slot q z.target ∧ z.data = r.fields := by
  unfold resolve
  constructor
  · intro h
    obtain ⟨q,atQ,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,ok,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj (Option.some.inj h)
    subst a
    exact ⟨q,atQ,eq₁.symm,(prepare_fields _ _).mp ok⟩
  · rintro ⟨q,atQ,rfl,data⟩
    exact Option.bind_eq_some_iff.mpr ⟨q,atQ,Option.bind_eq_some_iff.mpr
      ⟨r,(prepare_fields _ _).mpr data,rfl⟩⟩

theorem check_iff (p : Plan U) (s : Stamp) (r : Recipe) :
    check p s r.fields = true ↔
      ∃ z ∈ p.routes, ∃ q, p.archive[z.slot]? = some q ∧
        s = expected z.slot q z.target ∧ z.data = r.fields := by
  unfold check
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨t,a⟩,mem,hit⟩
    obtain ⟨z,atZ,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨q,atQ,stamp,data⟩ := (resolve_iff ..).mp eq
    unfold matchesRow at hit
    obtain ⟨st,fields⟩ := of_decide_eq_true hit
    exact ⟨z,atZ,q,atQ,st.trans stamp,data.trans fields.symm⟩
  · rintro ⟨z,atZ,q,atQ,stamp,data⟩
    refine ⟨(s,r),List.mem_filterMap.mpr ⟨z,atZ,?_⟩,?_⟩
    · exact (resolve_iff ..).mpr ⟨q,atQ,stamp,data⟩
    · unfold matchesRow
      exact decide_eq_true ⟨rfl,rfl⟩

/-- A genuine assignment from the existing independent reader suffices
for the application stamp. This specialization uses the original index.
The main coverage test below needs no guest replay or positive result. -/
theorem application [DecidableEq U] {qs : List (Command U)}
    {b : FixedExecution.Bound U} {e : ReleaseIndependent.Entry U} {a : HistoryRead.Runtime}
    (f : FixedExecution.Fsv B) (cmd : SubmissionBinding.commandAt qs b = some e)
    (input : SubmissionBinding.dispatchOK b e.cmd a = true)
    (batch : HistoryRead.batchOK b.guest a (FixedExecution.selection b).batch = true)
    (proofId : a.proofId = e.cmd.id) :
    ∃ j, SubmissionBinding.index qs b.app.scope = some j ∧ qs[j]? = some e.cmd ∧
      issued j b.app.scope 0 (FixedExecution.request b.app f .app) = expected j e.cmd .app := by
  obtain ⟨j,pos,atQ⟩ := SubmissionBinding.command_iff.mp cmd
  obtain ⟨_,_,assigned,_⟩ := SubmissionBinding.assignment cmd input batch proofId
  obtain ⟨app,_,_⟩ := (ReleaseIndependent.assigned_iff ..).mp assigned
  have raw : bytesOf e.run.guest.tape = e.cmd.sample.tape :=
    (NC4.Sparse.bytes_words e.run.guest.decoded).trans (GuestPublication.source e.ok).2.2.2.2.1
  refine ⟨j,(SubmissionBinding.index_iff ..).mpr pos,atQ,?_⟩
  rw [app]
  change (⟨j,e.cmd.scope,0,e.cmd.id,DispatchRecord.tag .unrolledFullUnsigned,
    e.cmd.loaded.bin,e.cmd.loaded.text,bytesOf e.run.guest.tape⟩ : Stamp) = _
  exact congrArg (fun bs => Stamp.mk j e.cmd.scope 0 e.cmd.id
    (DispatchRecord.tag .unrolledFullUnsigned) e.cmd.loaded.bin e.cmd.loaded.text bs) raw

/-! ## Dispatch and the unassigned ledger -/

structure Programs where
  schedule : Nat → Selector
  send : Nat → Choose

/-- A direct caller may have arbitrary functions. No comparison of
function names or tags assigns a direct caller to a registered row. -/
inductive Invocation where
  | coded (args : Recipe)
  | direct (source : Source)

/-- Keep the entire original record in payload. Missing work, missing
dispatch information and missing receipts are independent possibilities.
In particular a stopped, failed or discarded attempt still occupies its
own position, and may still have an associated receipt. -/
structure Attempt (A : Type) where
  payload : A
  stamp : Option Stamp
  work : Option Invocation
  receipt : Option Receipt

def assigned (p : Plan U) (a : Attempt A) : Bool :=
  match a.stamp,a.work with
  | some s,some (.coded r) => check p s r.fields
  | _,_ => false

def unassigned (p : Plan U) (xs : List (Attempt A)) :=
  xs.filter fun a => !(assigned p a)

/-- The entire test, including its negative cases, can be read off
raw positions. Missing data and literal invocations cannot pass. -/
theorem assigned_iff (p : Plan U) (a : Attempt A) :
    assigned p a = true ↔
      ∃ s r, a.stamp = some s ∧ a.work = some (.coded r) ∧
        ∃ z ∈ p.routes, ∃ q, p.archive[z.slot]? = some q ∧
          s = expected z.slot q z.target ∧ z.data = r.fields := by
  constructor
  · intro ok
    unfold assigned at ok
    cases hs : a.stamp with
    | none => simp [hs] at ok
    | some s =>
      cases hw : a.work with
      | none => simp [hs,hw] at ok
      | some i =>
        cases i with
        | direct _ => simp [hs,hw] at ok
        | coded r =>
          exact ⟨s,r,rfl,rfl,(check_iff p s r).mp (by simpa only [hs,hw] using ok)⟩
  · rintro ⟨s,r,stamp,work,raw⟩
    unfold assigned
    rw [stamp,work]
    exact (check_iff p s r).mpr raw

def audit (p : Plan U) (xs : List (Attempt A)) := xs.all (assigned p)

/-- Neither leaving a receipt out nor changing an exit can affect
the dispatch test. -/
theorem exit_independent (p : Plan U) (a : Attempt A) (y : B) (r : Option Receipt) :
    assigned p (⟨y,a.stamp,a.work,r⟩ : Attempt B) = assigned p a := rfl

theorem mem_unassigned (p : Plan U) (xs : List (Attempt A)) (a : Attempt A) :
    a ∈ unassigned p xs ↔ a ∈ xs ∧ assigned p a = false := by
  simp [unassigned]

theorem audit_iff (p : Plan U) (xs : List (Attempt A)) :
    audit p xs = true ↔ unassigned p xs = [] := by
  rw [audit,List.all_eq_true]
  constructor
  · intro all
    cases h : unassigned p xs with
    | nil => rfl
    | cons a ys =>
      have mem : a ∈ unassigned p xs := by simp [h]
      obtain ⟨ha,miss⟩ := (mem_unassigned p xs a).mp mem
      have impossible := (all a ha).symm.trans miss
      contradiction
  · intro nil a mem
    cases h : assigned p a with
    | true => rfl
    | false =>
      have bad := (mem_unassigned p xs a).mpr ⟨mem,h⟩
      rw [nil] at bad
      contradiction

theorem ledger_size (p : Plan U) (xs : List (Attempt A)) :
    (unassigned p xs).length + (xs.filter (assigned p)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold unassigned at *
    cases ok : assigned p a <;> simp [ok] <;> omega

/-- A lossless locator for any particular missed occurrence. Sections
on either side retain all their earlier and later misses, in order. -/
theorem occurrence (p : Plan U) (xs ys : List (Attempt A)) (a : Attempt A)
    (miss : assigned p a = false) :
    unassigned p (xs ++ a :: ys) = unassigned p xs ++ a :: unassigned p ys := by
  simp [unassigned,miss]

theorem repeat_check (p : Plan U) (xs ys : List (Attempt A)) :
    audit p (xs ++ ys) = (audit p xs && audit p ys) := by
  unfold audit
  rw [List.all_append]

noncomputable section

/-- Read the fourth report of the public history. A missing snapshot
leaves an empty prefix for propose. It never suppresses the execution.
The actual fifth nonce still comes from DenseMixChoice.choose. -/
def retained (jobs : Masks.Jobs) (v : View) (e : Words) : Choose :=
  fun img seed hs =>
    let u := DenseBaseCall.input v img
    let b : Setup := ⟨jobs 6,u,e,seed,false⟩
    let saved := DenseRetainedPrior.readFour b (DenseRetainedPrior.freeze hs)
    ⟨jobs,u,e,(saved.map (·.words)).getD []⟩

def execute (g : Programs) (r : Recipe) : Source :=
  let d := r.fields
  let sender := match d.sender with
    | none => retained d.jobs d.base d.extra
    | some i => g.send i
  ⟨d.jobs,d.base,d.extra,g.schedule d.scheduler,sender,r.top,r.width⟩

def actual (g : Programs) : Invocation → Source
  | .coded r => execute g r
  | .direct a => a

def declared (g : Programs) (p : Plan U) : List Source :=
  (entries p).map fun e => execute g e.2

theorem declared_length (g : Programs) (p : Plan U) :
    (declared g p).length = (p.routes.filterMap (resolve p.archive)).length := by
  unfold declared entries
  rw [List.length_map]

theorem declared_le (g : Programs) (p : Plan U) :
    (declared g p).length ≤ p.routes.length := by
  rw [declared_length]
  have count : (p.routes.filterMap (resolve p.archive)).length +
      (rejected p).length = p.routes.length := route_count p
  omega

/-- No equality test on the source type. Compare the whole raw entry
instead, then use the fact that both sides execute the same program. -/
theorem checked_mem (g : Programs) (p : Plan U) (s : Stamp) (r : Recipe)
    (ok : check p s r.fields = true) : execute g r ∈ declared g p := by
  obtain ⟨z,atZ,q,atQ,stamp,data⟩ := (check_iff p s r).mp ok
  have hit : resolve p.archive z = some (s,r) :=
    (resolve_iff ..).mpr ⟨q,atQ,stamp,data⟩
  exact List.mem_map.mpr ⟨(s,r),List.mem_filterMap.mpr ⟨z,atZ,hit⟩,rfl⟩

theorem dispatch_mem (g : Programs) (p : Plan U) {a : Attempt A} {i : Invocation}
    (run : a.work = some i) (ok : assigned p a = true) :
    actual g i ∈ declared g p := by
  obtain ⟨s,r,_,work,raw⟩ := (assigned_iff p a).mp ok
  have eq : i = .coded r := Option.some.inj (run.symm.trans work)
  rw [eq]
  exact checked_mem g p s r ((check_iff p s r).mpr raw)

/-- Expand an independently fixed menu at every original position.
A menu can be empty and may repeat both dispatches and field choices.
In particular expansion is upstream of every replay and receipt. -/
def expand (qs : List (Command U)) (menu : Nat → List (Target × Fields)) : Plan U :=
  ⟨qs,(List.range qs.length).flatMap fun j =>
    (menu j).map fun item => ⟨j,item.1,item.2⟩⟩

/-- The rule for a recorded menu ordinal. Neither the registration nor
the menu has been filtered by replays. This includes aborted executions. -/
theorem by_position (g : Programs) (qs : List (Command U))
    (menu : Nat → List (Target × Fields)) {j k : Nat} {q : Command U}
    {target : Target} {d : Fields} {r : Recipe} (atQ : qs[j]? = some q)
    (atChoice : (menu j)[k]? = some (target,d)) (args : prepare d = some r) :
    check (expand qs menu) (expected j q target) r.fields = true ∧
    execute g r ∈ declared g (expand qs menu) := by
  have lt : j < qs.length := by
    by_contra bad
    rw [List.getElem?_eq_none (Nat.le_of_not_gt bad)] at atQ
    contradiction
  have ok : check (expand qs menu) (expected j q target) r.fields = true := by
    apply (check_iff (expand qs menu) (expected j q target) r).mpr
    refine ⟨⟨j,target,d⟩,?_,q,atQ,rfl,(prepare_fields ..).mp args⟩
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr lt,
      List.mem_map.mpr ⟨(target,d),List.mem_of_getElem? atChoice,rfl⟩⟩
  exact ⟨ok,checked_mem g (expand qs menu) (expected j q target) r ok⟩

/-- Compose the independent command check, the interpreter's first
request and the raw observed frame with the recorded dispatch ordinal.
This uses no equality of sources or of submitted offers. -/
theorem registered_application [DecidableEq U] (g : Programs) {qs : List (Command U)}
    {b : FixedExecution.Bound U} {e : ReleaseIndependent.Entry U} {a : HistoryRead.Runtime}
    {f : FixedExecution.Fsv B} {rows : List (FixedExecution.Row B)} {frames : List Buf}
    {snaps : List DispatchRecord.Snapshot} {row : FixedExecution.Row B}
    (menu : Nat → List (Target × Fields)) {k : Nat} {d : Fields} {r : Recipe}
    (cmd : SubmissionBinding.commandAt qs b = some e)
    (input : SubmissionBinding.dispatchOK b e.cmd a = true)
    (batch : HistoryRead.batchOK b.guest a (FixedExecution.selection b).batch = true)
    (proofId : a.proofId = e.cmd.id)
    (ok : DispatchRecord.checkRows b.app f rows frames snaps = true)
    (first : rows[0]? = some row) (app : row.task = .app)
    (atChoice : ((SubmissionBinding.index qs b.app.scope).bind
      fun j => (menu j)[k]?) = some (.app,d)) (args : prepare d = some r) :
    ∃ j frame s key, SubmissionBinding.index qs b.app.scope = some j ∧
      frames[0]? = some frame ∧ snaps[0]? = some s ∧
      observed j b.app.scope 0 frame s = some key ∧
      check (expand qs menu) key r.fields = true ∧
      execute g r ∈ declared g (expand qs menu) := by
  obtain ⟨j,idx,atQ,stamp⟩ := application f cmd input batch proofId
  obtain ⟨frame,s,atF,atS,seen⟩ := snapshot j ok first
  rw [app,stamp] at seen
  rw [idx,Option.bind_some] at atChoice
  exact ⟨j,frame,s,_,idx,atF,atS,seen,by_position g qs menu atQ atChoice args⟩

/-! ## The actual adaptive selection is independent of the audit -/

structure Trace (A : Type) where
  rows : List (Attempt A)
  focus : Option Nat

def chosen (z : Trace A) : Option (Attempt A) := z.focus.bind fun i => z.rows[i]?

def submission (g : Programs) (a : Attempt A) : Option (Source × Receipt) := do
  let i ← a.work
  let r ← a.receipt
  return (actual g i,r)

abbrev History (m : Nat) (A : Type) := Population m → Trace A

def pick (g : Programs) (h : History m A) : Selection m :=
  fun x => (chosen (h x)).bind (submission g)

theorem submitted (g : Programs) (h : History m A) (x : Population m)
    (s : Source) (r : Receipt) :
    pick g h x = some (s,r) ↔
      ∃ j a i, (h x).focus = some j ∧ (h x).rows[j]? = some a ∧
        a.work = some i ∧ a.receipt = some r ∧ s = actual g i := by
  unfold pick chosen submission
  constructor
  · intro eq
    obtain ⟨a,choice,sub⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨j,focus,here⟩ := Option.bind_eq_some_iff.mp choice
    obtain ⟨i,work,sub⟩ := Option.bind_eq_some_iff.mp sub
    obtain ⟨t,recpt,sub⟩ := Option.bind_eq_some_iff.mp sub
    obtain ⟨same,eq⟩ := Prod.mk.inj (Option.some.inj sub)
    exact ⟨j,a,i,focus,here,work,recpt.trans (congrArg some eq),same.symm⟩
  · rintro ⟨j,a,i,focus,here,work,recpt,rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨a,Option.bind_eq_some_iff.mpr ⟨j,focus,here⟩,
      Option.bind_eq_some_iff.mpr ⟨i,work,Option.bind_eq_some_iff.mpr ⟨r,recpt,rfl⟩⟩⟩

theorem selected_mem (g : Programs) (p : Plan U) (h : History m A) {x : Population m}
    {s : Source} {r : Receipt} (sel : pick g h x = some (s,r))
    (ok : audit p (h x).rows = true) : s ∈ declared g p := by
  obtain ⟨_,a,i,_,here,work,_,rfl⟩ := (submitted ..).mp sel
  exact dispatch_mem g p work (List.all_eq_true.mp ok a (List.mem_of_getElem? here))

/-- All selections, including arbitrary unmodeled functions, have a
lossless representation. Missing instrumentation cannot force a smaller
event by requiring an execution through a registered route. -/
def literal (sel : Selection m) : History m Unit := fun x =>
  match sel x with
  | none => ⟨[],none⟩
  | some (a,r) => ⟨[⟨(),none,some (.direct a),some r⟩],some 0⟩

theorem literal_pick (g : Programs) (sel : Selection m) : pick g (literal sel) = sel := by
  funext x
  unfold pick literal
  cases sel x with
  | none => rfl
  | some z => cases z; rfl

/-! ## Reuse of a registered offer at the real mixed join -/

/-- Keep the original resumption for every execution, including an
absent join and a rejected fifth digest. The sender makes no log edits. -/
theorem full_log (a : Source) (m : Nat) (H : Oracle) :
    let y := DenseBatchPosting.publicRun m a.jobs a.base a.extra a.select H
    (DenseRetainedPrior.run m DenseBatchPosting.budget a.jobs a.base a.extra a.select H).log =
      (a.caller m H).log ++ (DenseFifthDelivery.resume m 31 y.value H).log := by
  intro y
  unfold DenseFirstChronology.Source.caller
  rw [DenseFirstChronology.publicLog]
  exact DenseRetainedPrior.ledger m DenseBatchPosting.budget a.jobs a.base a.extra a.select H

def retainedPair (m : Nat) (b : Setup) (H : Oracle) (sel : Selector) :=
  let y := DenseRetainedPrior.joinedRun m DenseBatchPosting.budget b sel H
  ((DenseRetainedPrior.readFour b (DenseRetainedPrior.freeze y.value.history)).map (·.words),
    DenseWorkerOffer.nonce {state := y.value.cursor, reason := .fuel})

/-- The same fourth posting and the same fifth minimum, including the
exhaustion case. The two exposure lists need not agree. -/
theorem retainedAgreement {H : Oracle} {b : Setup} {r : DenseBatchPosting.Receipt}
    (hdr : Header b H) (w : Returns b H r) (space : 192 ≤ m+10)
    (charged : b.inlineCap = false) (a d : Selector) :
    retainedPair m b H a = retainedPair m b H d := by
  obtain ⟨f,ks,path,read,_,fixed⟩ := DenseRetainedPrior.arrival hdr w space (by simp [charged])
  let c := DenseParallelFifth.spec (DenseBatchPosting.output b H r).2
  have one (s : Selector) : ∃ es n,
      retainedPair m b H s = (some (DenseRetainedPrior.projected b H r).words,n) ∧
      DenseMinimum.ResultOK H c es n := by
    obtain ⟨ns,os,es,i,z,_,ran,_,best⟩ := DenseBatchPosting.handoff path w s
    refine ⟨es,z.best,?_,best⟩
    let g := DenseParallelFifth.closed c (DenseParallelFifth.opening f c) ns os i z
    have cut : DenseRetainedPrior.freeze g.history = f.history := by
      have h := DenseRetainedPrior.stable path.time.count
        (.worker (.join z.best) :: ((ns.map DenseMix.publicSignal).reverse ++ [.worker (.launch c)]))
      rw [List.cons_append,List.append_assoc,List.singleton_append,fixed] at h
      exact h
    dsimp only [retainedPair,DenseRetainedPrior.joinedRun]
    rw [ran]
    change ((DenseRetainedPrior.readFour b (DenseRetainedPrior.freeze g.history)).map (·.words),
      z.best) = _
    rw [cut,read,Option.map_some]
  obtain ⟨_,_,ea,ha⟩ := one a
  obtain ⟨_,_,ed,hd⟩ := one d
  rw [ea,ed,DenseMinimum.unique ha hd]

def pairOffer (jobs : Masks.Jobs) (v : View) (e : Words) (pair : Option Words × Nat) : Offer :=
  ⟨jobs,v,e,(pair.1.getD []).take 9452 ++ [DenseDispatch.low pair.2,DenseDispatch.high pair.2]⟩

theorem caller_pair (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (s : Selector) (H : Oracle) :
    let b := DenseBatchPosting.config jobs v e false H
    (DenseFirstChronology.publicOffer m jobs v e s (retained jobs v e) H).value =
      pairOffer jobs b.v e (retainedPair m b H s) := rfl

theorem same_offer {jobs : Masks.Jobs} {v : View} {e : Words} {H : Oracle}
    {r : DenseBatchPosting.Receipt} (top : v.tops.length = 8)
    (w : Returns (DenseBatchPosting.config jobs v e false H) H r)
    (space : 192 ≤ m+10) (s t : Selector) :
    (DenseFirstChronology.publicOffer m jobs v e s (retained jobs v e) H).value =
      (DenseFirstChronology.publicOffer m jobs v e t (retained jobs v e) H).value := by
  let b := DenseBatchPosting.config jobs v e false H
  have header : Header b H := ⟨rfl,DenseGkrPosted.lead_size jobs v H top⟩
  exact (caller_pair m jobs v e s H).trans
    ((congrArg (pairOffer jobs b.v e) (retainedAgreement header w space rfl s t)).trans
      (caller_pair m jobs v e t H).symm)

/-- A representative only substitutes for the two arguments of the
receipt test. It cannot substitute for the physical worker trace. -/
def represented (as : List Source) (m : Nat) (H : Oracle) (a : Source) : Prop :=
  ∃ b ∈ as, b.jobs = a.jobs ∧ (b.caller m H).value = (a.caller m H).value

theorem listed {as : List Source} {a : Source} (mem : a ∈ as) (m : Nat) (H : Oracle) :
    represented as m H a := ⟨a,mem,rfl,rfl⟩

/-- A single predeclared schedule suffices for any retained sender with
the same raw inputs on this branch. The other scheduler can even be a
literal function chosen after the table draw. No fifth pass is assumed. -/
theorem retained_cover (g : Programs) (p : Plan U) (key : Stamp)
    {jobs : Masks.Jobs} {v : View} {e : Words} {H : Oracle}
    {r : DenseBatchPosting.Receipt} {code : Nat}
    (top : v.tops.length = 8) (width : e.length = 42)
    (ok : check p key ⟨jobs,v,e,code,none⟩ = true)
    (w : Returns (DenseBatchPosting.config jobs v e false H) H r)
    (space : 192 ≤ m+10) (s : Selector) :
    represented (declared g p) m H
      ⟨jobs,v,e,s,retained jobs v e,top,width⟩ := by
  let args : Recipe := ⟨⟨jobs,v,e,code,none⟩,top,width⟩
  exact ⟨execute g args,checked_mem g p key args ok,rfl,
    same_offer top w space (g.schedule code) s⟩

/-- A finite comparison of evaluated values. In the joint experiment
the table and caller evaluations themselves are mathematical objects.
The earlier raw audit does not need to evaluate either one. -/
@[instance_reducible] private def offerEq : DecidableEq Offer := by
  rintro ⟨j,v,e,t⟩ ⟨j',v',e',t'⟩
  exact decidable_of_iff (j = j' ∧ v = v' ∧ e = e' ∧ t = t') (by rw [DenseVisitLabels.Offer.mk.injEq])

attribute [local instance] offerEq

def compareAt (as : List Source) (m : Nat) (H : Oracle) (a : Source) : Bool :=
  as.any fun b => decide (b.jobs = a.jobs ∧ (b.caller m H).value = (a.caller m H).value)

theorem compareAt_iff (as : List Source) (m : Nat) (H : Oracle) (a : Source) :
    compareAt as m H a = true ↔ represented as m H a := by
  simp only [compareAt,List.any_eq_true,decide_eq_true_eq,represented]

/-- The only dependence of the label on the caller is the offer
compared against this receipt on this table. -/
theorem same_label {a b : Source} {t : Blocks.Table m} (r : Receipt)
    (jobs : b.jobs = a.jobs) (offer : (b.caller m (oracle t)).value =
      (a.caller m (oracle t)).value) :
    label b.jobs (b.caller m) t r = label a.jobs (a.caller m) t r := by
  have same : DenseFirstPopulation.aligned b.jobs (b.caller m) t r =
      DenseFirstPopulation.aligned a.jobs (a.caller m) t r := by
    unfold DenseFirstPopulation.aligned
    rw [jobs,offer]
  unfold label
  rw [same,jobs]

/-! ## Exact exceptions and the original joint experiment -/

open Finset
open scoped Classical
attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite

/-- All cases are subsets of the original event. There is no resampling
of the table after the caller, receipt, or execution index is selected. -/
def onClear (sel : Selection m) (P : Population m → Source → Receipt → Prop)
    (x : Population m) :=
  ∃ a r, sel x = some (a,r) ∧ DenseKeptTransfer.clears r.session a.jobs ∧ P x a r

def missed (as : List Source) (sel : Selection m) :=
  onClear sel fun _ a _ => a ∉ as

def listedOther (as : List Source) (sel : Selection m) :=
  onClear sel fun x a r => a ∈ as ∧ label a.jobs (a.caller m) (sample x) r ≠ .sample

def seen (as : List Source) (x : Population m) (a : Source) :=
  represented as m (oracle (sample x)) a

def unresolved (as : List Source) (sel : Selection m) :=
  onClear sel fun x a _ => ¬ seen as x a

def recovered (as : List Source) (sel : Selection m) :=
  onClear sel fun x a _ => a ∉ as ∧ seen as x a

def remaining (as : List Source) (sel : Selection m) :=
  onClear sel fun x a r => seen as x a ∧ label a.jobs (a.caller m) (sample x) r ≠ .sample

def classified (as : List Source) (sel : Selection m) (l : Label) :=
  onClear sel fun x a r => seen as x a ∧ label a.jobs (a.caller m) (sample x) r = l

theorem onClear_some {sel : Selection m} {x : Population m} {a : Source} {r : Receipt}
    (atX : sel x = some (a,r)) (P : Population m → Source → Receipt → Prop) :
    onClear sel P x ↔ DenseKeptTransfer.clears r.session a.jobs ∧ P x a r := by
  constructor
  · rintro ⟨b,t,eq,ok,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (atX.symm.trans eq))
    exact ⟨ok,h⟩
  · rintro ⟨ok,h⟩
    exact ⟨a,r,atX,ok,h⟩

private theorem plus (p q u : Population m → Prop)
    (union : ∀ x, p x ↔ q x ∨ u x) (apart : ∀ x, q x → u x → False) :
    chance p = chance q + chance u := by
  unfold chance Blocks.WorkQuantum.Bounded.Poly.avg
  rw [← add_div,← sum_add_distrib]
  refine congrArg (fun y : ℚ => y / (Fintype.card (Population m) : ℚ)) ?_
  apply sum_congr rfl
  intro x _
  by_cases h : q x
  · have off : ¬ u x := apart x h
    simp [union x,h,off]
  · simp [union x,h]

private theorem onClear_split (sel : Selection m)
    (P Q R : Population m → Source → Receipt → Prop)
    (casesHere : ∀ x a r, P x a r ↔ Q x a r ∨ R x a r)
    (apart : ∀ x a r, Q x a r → R x a r → False) :
    chance (onClear sel P) = chance (onClear sel Q) + chance (onClear sel R) := by
  apply plus
  · intro x
    constructor
    · rintro ⟨a,r,atX,clear,h⟩
      rcases (casesHere x a r).mp h with q | u
      · exact Or.inl ⟨a,r,atX,clear,q⟩
      · exact Or.inr ⟨a,r,atX,clear,u⟩
    · rintro (⟨a,r,atX,clear,q⟩ | ⟨a,r,atX,clear,u⟩)
      · exact ⟨a,r,atX,clear,(casesHere x a r).mpr (.inl q)⟩
      · exact ⟨a,r,atX,clear,(casesHere x a r).mpr (.inr u)⟩
  · rintro x ⟨a,r,atX,_,q⟩ u
    exact apart x a r q ((onClear_some atX R).mp u).2

/-- Exactly the first disjunct of the pinned exceptional event, even
if the same missed receipt also fails one of the other tests. -/
theorem original_split (as : List Source) (sel : Selection m) :
    chance (exceptional as sel) = chance (missed as sel) + chance (listedOther as sel) := by
  unfold exceptional missed listedOther
  refine onClear_split sel
    (fun x a r => a ∉ as ∨ label a.jobs (a.caller m) (sample x) r ≠ .sample)
    (fun _ a _ => a ∉ as)
    (fun x a r => a ∈ as ∧ label a.jobs (a.caller m) (sample x) r ≠ .sample) ?_ ?_
  · intro x a r
    by_cases mem : a ∈ as <;> simp [mem]
  · exact fun _ _ _ no yes => no yes.1

theorem missed_split (as : List Source) (sel : Selection m) :
    chance (missed as sel) = chance (unresolved as sel) + chance (recovered as sel) := by
  unfold missed unresolved recovered
  apply onClear_split
  · intro x a r
    by_cases h : seen as x a
    · simp [h]
    · have no : a ∉ as := fun e => h (listed e m (oracle (sample x)))
      simp [h,no]
  · exact fun _ _ _ no yes => no yes.2

theorem original_bound (as : List Source) (sel : Selection m) (space : 192 ≤ m+10) :
    chance (clearing sel) ≤ chance (missed as sel) + chance (listedOther as sel) +
      ((as.length : ℚ) * (729 * 2^64 + 1485) + 2) / 2^256 := by
  rw [← original_split as sel]
  exact DenseFirstChronology.withRemainder as sel space

/-- Every literal source miss comes from the selected occurrence of the
unassigned ledger. The converse need not hold. A duplicate or another
route can still supply that source. -/
theorem missed_ledger (g : Programs) (p : Plan U) (h : History m A) (x : Population m) :
    missed (declared g p) (pick g h) x ↔
      ∃ j a i r, (h x).focus = some j ∧ (h x).rows[j]? = some a ∧
        a ∈ unassigned p (h x).rows ∧ a.work = some i ∧ a.receipt = some r ∧
        DenseKeptTransfer.clears r.session (actual g i).jobs ∧
        actual g i ∉ declared g p := by
  constructor
  · rintro ⟨s,r,atX,clear,miss⟩
    obtain ⟨j,a,i,focus,atA,work,recpt,rfl⟩ := (submitted ..).mp atX
    have off : assigned p a = false := by
      cases ok : assigned p a with
      | false => rfl
      | true => exact (miss (dispatch_mem g p work ok)).elim
    exact ⟨j,a,i,r,focus,atA,(mem_unassigned ..).mpr ⟨List.mem_of_getElem? atA,off⟩,
      work,recpt,clear,miss⟩
  · rintro ⟨j,a,i,r,focus,atA,_,work,recpt,clear,miss⟩
    exact ⟨actual g i,r,(submitted ..).mpr ⟨j,a,i,focus,atA,work,recpt,rfl⟩,clear,miss⟩

/-- After reuse, the remaining source exception has an exact test on
the selected ledger row. No inequality test between functions occurs. -/
theorem unresolved_ledger (g : Programs) (p : Plan U) (h : History m A) (x : Population m) :
    unresolved (declared g p) (pick g h) x ↔
      ∃ j a i r, (h x).focus = some j ∧ (h x).rows[j]? = some a ∧
        a ∈ unassigned p (h x).rows ∧ a.work = some i ∧ a.receipt = some r ∧
        DenseKeptTransfer.clears r.session (actual g i).jobs ∧
        compareAt (declared g p) m (oracle (sample x)) (actual g i) = false := by
  constructor
  · rintro ⟨s,r,atX,clear,off⟩
    obtain ⟨j,a,i,focus,atA,work,recpt,rfl⟩ := (submitted ..).mp atX
    have miss : assigned p a = false := by
      cases ok : assigned p a with
      | false => rfl
      | true => exact (off (listed (dispatch_mem g p work ok) m (oracle (sample x)))).elim
    refine ⟨j,a,i,r,focus,atA,(mem_unassigned ..).mpr ⟨List.mem_of_getElem? atA,miss⟩,
      work,recpt,clear,?_⟩
    cases eq : compareAt (declared g p) m (oracle (sample x)) (actual g i) with
    | false => rfl
    | true => exact (off ((compareAt_iff ..).mp eq)).elim
  · rintro ⟨j,a,i,r,focus,atA,_,work,recpt,clear,no⟩
    refine ⟨actual g i,r,(submitted ..).mpr ⟨j,a,i,focus,atA,work,recpt,rfl⟩,clear,?_⟩
    intro yes
    have hit := (compareAt_iff (declared g p) m (oracle (sample x)) (actual g i)).mpr yes
    rw [no] at hit
    contradiction

theorem checked_excludes (g : Programs) (p : Plan U) (h : History m A) (x : Population m)
    (ok : audit p (h x).rows = true) :
    ¬ missed (declared g p) (pick g h) x ∧ ¬ unresolved (declared g p) (pick g h) x := by
  constructor
  · rintro ⟨a,r,atX,_,miss⟩
    exact miss (selected_mem g p h atX ok)
  · rintro ⟨a,r,atX,_,off⟩
    exact off (listed (selected_mem g p h atX ok) m (oracle (sample x)))

/-- Precise classification after recovering equivalent offers. -/
theorem receipt_cases (as : List Source) (sel : Selection m) (x : Population m) :
    remaining as sel x ↔ classified as sel .chain x ∨ classified as sel .cap x ∨
      classified as sel .auth x ∨ classified as sel .unmatched x := by
  cases eq : sel x with
  | none => simp [remaining,classified,onClear,eq]
  | some z =>
    obtain ⟨a,r⟩ := z
    simp only [remaining,classified,onClear_some eq]
    cases label a.jobs (a.caller m) (sample x) r <;> simp

theorem separate (as : List Source) (sel : Selection m) {l k : Label} (ne : l ≠ k)
    (x : Population m) (left : classified as sel l x) (right : classified as sel k x) : False := by
  obtain ⟨a,r,atX,_,_,tag⟩ := left
  obtain ⟨b,s,atY,_,_,other⟩ := right
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (atX.symm.trans atY))
  exact ne (tag.symm.trans other)

def covered (as : List Source) (sel : Selection m) :=
  onClear sel fun x a _ => seen as x a

theorem partition (as : List Source) (sel : Selection m) :
    chance (clearing sel) = chance (unresolved as sel) + chance (remaining as sel) +
      chance (classified as sel .sample) := by
  have left : chance (clearing sel) =
      chance (unresolved as sel) + chance (covered as sel) := by
    apply plus
    · intro x
      constructor
      · rintro ⟨a,r,atX,ok⟩
        by_cases h : seen as x a
        · exact Or.inr ⟨a,r,atX,ok,h⟩
        · exact Or.inl ⟨a,r,atX,ok,h⟩
      · rintro (⟨a,r,atX,ok,_⟩ | ⟨a,r,atX,ok,_⟩) <;> exact ⟨a,r,atX,ok⟩
    · rintro x ⟨a,r,atX,_,off⟩ ⟨b,t,atY,_,yes⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (atX.symm.trans atY))
      exact off yes
  have right : chance (covered as sel) =
      chance (remaining as sel) + chance (classified as sel .sample) := by
    unfold covered remaining classified
    apply onClear_split
    · intro x a r
      by_cases t : label a.jobs (a.caller m) (sample x) r = .sample <;> simp [t]
    · exact fun _ _ _ no yes => no.2 yes.2
  rw [left,right,add_assoc]

/-- Recover a member of the ORIGINAL table union. In particular no
fresh direct work comparison is incurred for a recovered source. -/
theorem charge (as : List Source) (x : Population m) {a : Source} {r : Receipt}
    (clear : DenseKeptTransfer.clears r.session a.jobs) (rep : seen as x a)
    (tag : label a.jobs (a.caller m) (sample x) r = .sample) :
    sample x ∈ combined m as := by
  obtain ⟨b,mem,jobs,offer⟩ := rep
  have ok : DenseKeptTransfer.clears r.session b.jobs := by
    rw [jobs]
    exact clear
  have eq := same_label (a := a) (b := b) (t := sample x) r jobs offer
  exact DenseFirstChronology.inUnion as (fun _ => some (b,r)) x
    ⟨b,r,rfl,ok,mem,eq.trans tag⟩

def cost (as : List Source) : ℚ :=
  ((as.length : ℚ) * (729 * 2^64 + 1485) + 2) / 2^256

theorem price (as : List Source) (sel : Selection m) (space : 192 ≤ m+10) :
    chance (classified as sel .sample) ≤ cost as := by
  have sub : ∀ x, classified as sel .sample x → sample x ∈ combined m as := by
    rintro x ⟨a,r,_,clear,rep,tag⟩
    exact charge as x (a := a) (r := r) clear rep tag
  have h := DenseFirstJoint.transfer _ _ sub _ (DenseFirstChronology.combinedBound as space)
  unfold cost
  norm_num at h ⊢
  exact h

theorem withLedger (g : Programs) (p : Plan U) (h : History m A) (space : 192 ≤ m+10) :
    let as := declared g p
    let sel := pick g h
    chance (clearing sel) ≤ chance (unresolved as sel) + chance (remaining as sel) +
      cost as := by
  intro as sel
  rw [partition as sel]
  exact add_le_add_right (price as sel space) _

/-- The numerical premise is checked against the expanded list itself,
with its repetitions. The number of CPU components is irrelevant. -/
theorem units209 (g : Programs) (p : Plan U) (h : History m A) (space : 192 ≤ m+10)
    (small : (entries p).length ≤ 4095) :
    let as := declared g p
    let sel := pick g h
    chance (clearing sel) ≤ chance (unresolved as sel) + chance (remaining as sel) +
      (DenseFirstJoint.units as.length : ℚ) / 2^209 := by
  intro as sel
  have bound : as.length ≤ 4095 := by
    change (declared g p).length ≤ 4095
    unfold declared
    rw [List.length_map]
    exact small
  exact (withLedger g p h space).trans (add_le_add_right (DenseFirstJoint.rounds_up _ bound) _)

/-! ## Any number of possibly overlapping, repeated observations -/

/-- Evaluate an event at every original occurrence. A focus and even
a final submission decision are unnecessary for this larger event. -/
def anywhere (g : Programs) (h : History m A)
    (P : Population m → Source → Receipt → Prop) (x : Population m) :=
  ∃ a ∈ (h x).rows, ∃ i r, a.work = some i ∧ a.receipt = some r ∧
    DenseKeptTransfer.clears r.session (actual g i).jobs ∧ P x (actual g i) r

def anyClear (g : Programs) (h : History m A) :=
  anywhere g h fun _ _ _ => True

def anyMiss (g : Programs) (p : Plan U) (h : History m A) (x : Population m) :=
  ∃ a ∈ unassigned p (h x).rows, ∃ i r, a.work = some i ∧ a.receipt = some r ∧
    DenseKeptTransfer.clears r.session (actual g i).jobs ∧
    ¬ seen (declared g p) x (actual g i)

def anyOther (g : Programs) (p : Plan U) (h : History m A) :=
  anywhere g h fun x a r => seen (declared g p) x a ∧
    label a.jobs (a.caller m) (sample x) r ≠ .sample

theorem selected_sub (g : Programs) (h : History m A) (x : Population m)
    (yes : clearing (pick g h) x) : anyClear g h x := by
  obtain ⟨a,r,atX,ok⟩ := yes
  obtain ⟨_,b,i,_,atB,work,recpt,rfl⟩ := (submitted ..).mp atX
  exact ⟨b,List.mem_of_getElem? atB,i,r,work,recpt,ok,trivial⟩

/-- On each pair, prioritize a source miss, then any remaining receipt
exception. Only the rest enters the one union charge. This ordering
avoids counting a pair twice when different attempts have different
exceptions. No hypothesis bounds the number of attempts. -/
theorem all_attempts (g : Programs) (p : Plan U) (h : History m A) (space : 192 ≤ m+10) :
    chance (anyClear g h) ≤ chance (anyMiss g p h) +
      chance (fun x => ¬ anyMiss g p h x ∧ anyOther g p h x) + cost (declared g p) := by
  let bad := anyMiss g p h
  let other := anyOther g p h
  let rest := fun x => ¬ bad x ∧ anyClear g h x
  let pay := fun x => rest x ∧ ¬ other x
  have first : chance (anyClear g h) = chance bad + chance rest := by
    apply plus
    · intro x
      constructor
      · intro hx
        by_cases e : bad x
        · exact .inl e
        · exact .inr ⟨e,hx⟩
      · rintro (⟨a,ha,i,r,w,t,ok,_⟩ | ⟨_,hx⟩)
        · exact ⟨a,((mem_unassigned ..).mp ha).1,i,r,w,t,ok,trivial⟩
        · exact hx
    · exact fun _ e y => y.1 e
  have second : chance rest = chance (fun x => ¬ bad x ∧ other x) + chance pay := by
    apply plus
    · intro x
      constructor
      · intro hx
        by_cases e : other x
        · exact .inl ⟨hx.1,e⟩
        · exact .inr ⟨hx,e⟩
      · rintro (⟨no,a,ha,i,r,w,t,ok,_⟩ | ⟨hx,_⟩)
        · exact ⟨no,a,ha,i,r,w,t,ok,trivial⟩
        · exact hx
    · exact fun _ e y => y.2 e.2
  have sub : ∀ x, pay x → sample x ∈ combined m (declared g p) := by
    rintro x ⟨⟨no,a,ha,i,r,w,t,ok,_⟩,good⟩
    have rep : seen (declared g p) x (actual g i) := by
      by_contra off
      have miss : assigned p a = false := by
        cases eq : assigned p a with
        | false => rfl
        | true => exact (off (listed (dispatch_mem g p w eq) m (oracle (sample x)))).elim
      exact no ⟨a,(mem_unassigned ..).mpr ⟨ha,miss⟩,i,r,w,t,ok,off⟩
    apply charge (declared g p) x (a := actual g i) (r := r) ok rep
    by_contra tag
    exact good ⟨a,ha,i,r,w,t,ok,rep,tag⟩
  have paid : chance pay ≤ cost (declared g p) := by
    have priceAll := DenseFirstJoint.transfer _ _ sub _
      (DenseFirstChronology.combinedBound (declared g p) space)
    unfold cost
    norm_num at priceAll ⊢
    exact priceAll
  rw [first,second,← add_assoc]
  exact add_le_add_right paid _

/-! ## What is left for a different fifth scheduler? -/

open DenseParallelFifth (reports)

/-- Before report four the routed policies make exactly the same moves.
The induction is on the real run and includes stopped frames. -/
theorem before_four (p q : DenseMix.Policy m) (H : Oracle)
    (same : ∀ hs, reports hs < 4 → q hs = p hs) (n : Nat) (f : DenseMix.Frame)
    (few : reports (DenseMix.run p n f H).value.history < 4) :
    reports f.history < 4 ∧ DenseMix.run q n f H = DenseMix.run p n f H := by
  induction n generalizing f with
  | zero =>
    rw [DenseMix.run] at few
    exact ⟨few,by rw [DenseMix.run,DenseMix.run]⟩
  | succ n ih =>
    by_cases go : DenseMix.proceed f = true
    · rw [DenseMixedRetry.next_frame p f H n go] at few
      obtain ⟨early,tail⟩ := ih (DenseMix.advance f (p f.history) H).value few
      have lt := Nat.lt_of_le_of_lt (DenseBatchPosting.grow m f (p f.history) H).2 early
      refine ⟨lt,?_⟩
      rw [DenseMixedRetry.next_frame q f H n go,DenseMixedRetry.next_frame p f H n go,
        same f.history lt,tail]
    · rw [DenseMix.run,ite_eq_right go] at few
      exact ⟨few,by rw [DenseMix.run,DenseMix.run,ite_eq_right go,ite_eq_right go]⟩

/-- This case does not need the retained sender. Any fixed Choose sees
the identical depot, header and early frame, including an abort. -/
theorem early_offer_at (fuel : Nat) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (s t : Selector) (send : Choose) (H : Oracle)
    (few : reports (DenseBatchPosting.publicWith fuel m jobs v e s H).value.history < 4) :
    (DenseFirstChronology.publicAt fuel m jobs v e t send H).value =
      (DenseFirstChronology.publicAt fuel m jobs v e s send H).value := by
  let b := DenseBatchPosting.config jobs v e false H
  let p := (DenseBatchPosting.route m b s).policy
  let q := (DenseBatchPosting.route m b t).policy
  have same (hs : List DenseMix.Notice) (lt : reports hs < 4) : q hs = p hs := by
    simp only [q,p,DenseParallelFifth.Route.policy,DenseBatchPosting.route,
      ite_eq_right (Nat.ne_of_lt lt)]
  have eq := (before_four p q H same fuel DenseMix.boot few).2
  let img := DenseRetainedPrior.image jobs H
  exact congrArg (fun z : DenseJournal.Entry DenseMix.Frame =>
    DenseMixChoice.choose (send img b.start) z.value) eq

theorem early_offer (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (s t : Selector) (send : Choose) (H : Oracle)
    (few : reports (DenseBatchPosting.publicRun m jobs v e s H).value.history < 4) :
    (DenseFirstChronology.publicOffer m jobs v e t send H).value =
      (DenseFirstChronology.publicOffer m jobs v e s send H).value :=
  early_offer_at DenseBatchPosting.budget m jobs v e s t send H few

/-- A necessary condition for an unresolved source with a registered
retained template. The scheduler is arbitrary. An early stop is already
covered. If the independent executable launch returns a seed, emitted
supplies the four returns and the fifth minimum transfers, even without
a passing fifth digest. Keep the intersection below unpriced. -/
theorem residual_cut (g : Programs) (p : Plan U) (key : Stamp)
    (sel : Selection m) (x : Population m) {jobs : Masks.Jobs} {v : View} {e : Words}
    {code : Nat} (s : Selector) (top : v.tops.length = 8) (width : e.length = 42)
    (ok : check p key ⟨jobs,v,e,code,none⟩ = true) (space : 192 ≤ m+10)
    {r : Receipt} (atX : sel x = some (⟨jobs,v,e,s,retained jobs v e,top,width⟩,r))
    (miss : unresolved (declared g p) sel x) :
    let H := oracle (sample x)
    4 ≤ reports (DenseBatchPosting.publicRun m jobs v e s H).value.history ∧
      DenseQueryCall.launch (jobs 6)
        (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs v H) e H).value = none := by
  intro H
  let a : Source := ⟨jobs,v,e,s,retained jobs v e,top,width⟩
  have off : ¬ represented (declared g p) m H a :=
    ((onClear_some atX (fun y b _ => ¬ seen (declared g p) y b)).mp miss).2
  constructor
  · apply Nat.le_of_not_gt
    intro few
    let args : Recipe := ⟨⟨jobs,v,e,code,none⟩,top,width⟩
    exact off ⟨execute g args,checked_mem g p key args ok,rfl,
      early_offer m jobs v e s (g.schedule code) (retained jobs v e) H few⟩
  · cases hit : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs v H) e H).value with
    | none => rfl
    | some d =>
      obtain ⟨u,w,_⟩ := DenseBatchPosting.emitted
        (b := DenseBatchPosting.config jobs v e false H) (H := H) hit
      exact (off (retained_cover g p key top width ok w space s)).elim

#print axioms stripeEq
#print axioms jobEq
#print axioms jobsEq
#print axioms Fields
#print axioms Recipe
#print axioms prepare
#print axioms prepare_fields
#print axioms prepare_none
#print axioms Stamp
#print axioms issued
#print axioms observed
#print axioms snapshot
#print axioms Target
#print axioms expected
#print axioms Route
#print axioms Plan
#print axioms resolve
#print axioms entries
#print axioms rejected
#print axioms route_count
#print axioms rejected_iff
#print axioms matchesRow
#print axioms check
#print axioms resolve_iff
#print axioms check_iff
#print axioms application
#print axioms Programs
#print axioms Invocation
#print axioms Attempt
#print axioms assigned
#print axioms unassigned
#print axioms assigned_iff
#print axioms audit
#print axioms exit_independent
#print axioms mem_unassigned
#print axioms audit_iff
#print axioms ledger_size
#print axioms occurrence
#print axioms repeat_check
#print axioms retained
#print axioms execute
#print axioms actual
#print axioms declared
#print axioms declared_length
#print axioms declared_le
#print axioms checked_mem
#print axioms dispatch_mem
#print axioms expand
#print axioms by_position
#print axioms registered_application
#print axioms Trace
#print axioms chosen
#print axioms submission
#print axioms History
#print axioms pick
#print axioms submitted
#print axioms selected_mem
#print axioms literal
#print axioms literal_pick
#print axioms full_log
#print axioms retainedPair
#print axioms retainedAgreement
#print axioms pairOffer
#print axioms caller_pair
#print axioms same_offer
#print axioms represented
#print axioms listed
#print axioms retained_cover
#print axioms offerEq
#print axioms compareAt
#print axioms compareAt_iff
#print axioms same_label
#print axioms onClear
#print axioms missed
#print axioms listedOther
#print axioms seen
#print axioms unresolved
#print axioms recovered
#print axioms remaining
#print axioms classified
#print axioms onClear_some
#print axioms plus
#print axioms onClear_split
#print axioms original_split
#print axioms missed_split
#print axioms original_bound
#print axioms missed_ledger
#print axioms unresolved_ledger
#print axioms checked_excludes
#print axioms receipt_cases
#print axioms separate
#print axioms covered
#print axioms partition
#print axioms charge
#print axioms cost
#print axioms price
#print axioms withLedger
#print axioms units209
#print axioms anywhere
#print axioms anyClear
#print axioms anyMiss
#print axioms anyOther
#print axioms selected_sub
#print axioms all_attempts
#print axioms before_four
#print axioms early_offer_at
#print axioms early_offer
#print axioms residual_cut

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstCoverage
