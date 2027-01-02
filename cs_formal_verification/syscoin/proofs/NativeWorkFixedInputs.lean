import NativeWorkLaunchSequence
import NativeWorkPublicMass
import NativeWorkHistoryFrames

/-!
Fixed external inputs for the sequential CPU caller. A retry can change
the search, the worker journal and the candidate proof. It cannot install
a different index, parent context, guest batch, request ID, reference or
guest. The modeled index decision and a published result are distinct.
The former still uses the original ticket at a failed stop. Such a stop
does not supply a capture or waive any table-side transfer charges.

The caller uses the existing quota, launch policy, projection and full
stopped log. No claim about the frequency of fixed hash outputs is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.FixedInputs
open Finset WorkView WorkStops.CPU NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open WorkStops.CPU.Bridge
open Integrated (quota)
open V33.Guest (key)
open GuestInput (Data)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open scoped Classical
attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Fintype.card
  ReleaseReadback.model RetainedEpilogue.Unified.Statement.hash

variable {W S K α C L : Type}

/-- Chosen before running the policy. The reference may itself name an
immutable witness snapshot. Its authentication belongs to the caller. -/
structure Selection (W : Type) where
  db : V33.NativeRoute.Index
  ctx : V33.NativeRoute.Context
  batch : V33.Guest.Batch
  batchId : BitVec 64
  reference : W
  guest : Data

/-- This is the entire output authority granted to dynamic proof construction. -/
structure ProofData (K : Type) where
  wire : V33.Guest.Buf
  projected : Projection K
  root : K
  localCheck : NativeChain.Stage → Layer → Option Receipt → Digest → Prop

def install (i : Selection W) (p : ProofData K) : Input K :=
  ⟨i.db,i.ctx,i.batch,p.wire,p.projected,p.root,p.localCheck⟩

inductive Exit where
  | retry | rejected | truncated | aborted | candidate
  deriving DecidableEq, Repr

/-- Construct this program once from the selection and the external coin.
The selector consumes completed segments, including their failed journals.
The reducer sees every visible read, even inside an unfinished segment. -/
structure Program (S K α : Type) where
  book : Seed → Sequence.Physical.Work α
  select : Sequence.Physical.Select
  count : Nat
  rows : Request → NativeSampler.Memory.Trace
  extra : Log Request → Bool
  initial : S
  update : S → Seen Request → Request × Visible → S
  close : S → Seen Request → Exit × ProofData K

structure Frame (W S : Type) where
  chosen : Selection W
  state : S
  seen : Seen Request

variable (i : Selection W) (p : Program S K α)

def advance (a : Frame W S) (x : Request × Visible) : Frame W S :=
  {a with state := p.update a.state a.seen x, seen := x :: a.seen}

/-- Seen lists are newest first. Consume the older part before its head. -/
def replay : Seen Request → Frame W S
  | [] => ⟨i,p.initial,[]⟩
  | x :: h => advance p (replay h) x

theorem retained (h : Seen Request) :
    (replay i p h).chosen = i ∧ (replay i p h).seen = h := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons x h ih =>
    rw [replay]
    exact ⟨ih.1,congrArg (List.cons x) ih.2⟩

/-- A stopped prefix is consumed exactly once. Appending chronological
events resumes the reducer without reinitializing its state. -/
theorem resume (older : Seen Request) (more : List (Request × Visible)) :
    replay i p (more.reverse ++ older) =
      more.foldl (advance p) (replay i p older) := by
  induction more generalizing older with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih,List.foldl_cons,replay]

theorem chronological (rs : List (Chronology.Record Request)) :
    replay i p (Chronology.seen rs) =
      rs.foldl (fun a r => advance p a r.read.pair) ⟨i,p.initial,[]⟩ := by
  have eq := resume i p [] ((rs.map Chronology.Record.read).map HashRead.Entry.pair)
  rw [List.append_nil,List.foldl_map,List.foldl_map] at eq
  exact eq

def finish (h : Seen Request) : Input K :=
  let a := replay i p h
  install a.chosen (p.close a.state a.seen).2

def status (h : Seen Request) : Exit :=
  let a := replay i p h
  (p.close a.state a.seen).1

theorem finish_eq (h : Seen Request) :
    finish i p h = install i (p.close (replay i p h).state h).2 := by
  unfold finish
  dsimp only
  rw [(retained i p h).1,(retained i p h).2]

/-- A candidate is only eligible for checking. A failed stop cannot
claim a candidate, even when the model's public index test succeeds. -/
def candidate (h : Seen Request) : Option (Input K) :=
  if status i p h = .candidate then some (finish i p h) else none

theorem candidate_iff (h : Seen Request) (x : Input K) :
    candidate i p h = some x ↔ status i p h = .candidate ∧
      install i (p.close (replay i p h).state h).2 = x := by
  simp only [candidate,finish_eq]
  split <;> simp_all

def policy := Sequence.Physical.policy p.book p.select
def plan := Sequence.plan (policy p) p.count

/-- Physical.model supplies all tests, request keys and memory rows.
Sequence.scenario supplies next and fuel. The template's finish is the
only part that depends on the private reduction. -/
def template : Scenario Request K where
  req := id
  test := fun _ => .lookup .unified_reduced_machine [] (Nat.zero_le _)
  trace := p.rows
  next := fun _ => none
  fuel := 0
  finish := finish i p
  executes := fun _ => GuestInput.runs i.guest
  extra := p.extra

noncomputable def game :=
  Sequence.scenario (Sequence.Physical.model (template i p) p.book) (policy p) p.count

noncomputable def stopped := gated quota (plan p) (game i p)

theorem unique : Function.Injective (game i p).req := fun _ _ h => h

theorem histories :
    let t := stopped i p
    Histories t.test t.trace t.req (ask t) t.fuel workers 54 54 5 :=
  Sequence.Physical.histories (template i p) p.book p.select p.count

/-- Joined is the CPU condition on zero-issue tails, independent of any
ticket invariant. Only the empty-tail tree constructor needs it here. -/
noncomputable def invariant (join : Sequence.Joined (policy p) p.count []) :
    Adaptive.Invariant (stopped i p) workers (plan p) (fun _ => []) :=
  Sequence.Physical.prepareInput (template i p) p.book p.select p.count join i.guest

theorem same (h g : Seen Request) :
    PublicMass.SamePublic ((game i p).finish h) ((game i p).finish g) := by
  change PublicMass.SamePublic (finish i p h) (finish i p g)
  rw [finish_eq,finish_eq]
  exact ⟨rfl,rfl,rfl⟩

/-- A different finalizer cannot affect the actual stopped log. Compare
against a plain gated launch sequence, even with a different root type.
This equality is on the full log, before visible projection. -/
noncomputable def launches {B : Type} (base : Scenario Request B) :=
  gated quota (plan p)
    (Sequence.scenario (Sequence.Physical.model base p.book) (policy p) p.count)

theorem trace_eq {B : Type} (base : Scenario Request B) (f : VectorTable Request) :
    Bridge.trace (stopped i p) f = Bridge.trace (launches p base) f := by
  have eq : mode (stopped i p) = mode (launches p base) := by
    funext j
    change modeOf ((p.book j.1).test ((p.book j.1).rows (p.rows j) j.2) j.2) =
      modeOf ((p.book j.1).test ((p.book j.1).rows (base.trace j) j.2) j.2)
    cases p.book j.1 <;> rfl
  unfold Bridge.trace ask
  rw [eq]
  rfl

theorem observe_log {B Y : Type} (base : Scenario Request B) (f : VectorTable Request)
    (inspect : Log Request → Y) :
    inspect (Bridge.trace (stopped i p) f) = inspect (Bridge.trace (launches p base) f) :=
  congrArg inspect (trace_eq i p base f)

/-- For the shared-stream table use precisely the replies of Blocks.run.
Padding is arbitrary. It is not read back from a projected history. -/
theorem table_log {e : Nat} (t : Table e) (z : Request → Raw) :
    let s := stopped i p
    let f := answers (mode s) (fun j => observe (mode s j) (s.req j) t (z j))
    Bridge.trace s f = run s.req (mode s) (ask s) s.fuel t z ∧
    (replay i p (visible s (Bridge.trace s f))).seen = DecisionTransfer.tablePlay e s t ∧
    (replay i p (visible s (Bridge.trace s f))).chosen = i := by
  intro s f
  refine ⟨rfl,((retained i p _).2).trans ?_,(retained i p _).1⟩
  exact WorkView.shared (mode s) s.next s.req s.fuel t z

/-- Public class and selection precede any oracle call. Different external
coins in a class may construct different programs, with the same guest. -/
structure Family (C L W S K α : Type) where
  tag : C → L
  pick : L → Selection W
  build : C → Selection W → Program S K α

namespace Family
variable (a : Family C L W S K α)
def input (l : L) := (a.pick l).guest
def selected (c : C) := a.pick (a.tag c)
def program (c : C) := a.build c (a.selected c)
noncomputable def caller (c : C) := game (a.selected c) (a.program c)
def plans (c : C) := plan (a.program c)

theorem at_stop (c : C) :
    GuestInput.gatedGame a.caller a.tag a.input quota a.plans c =
      stopped (a.selected c) (a.program c) := rfl

noncomputable def treeInput (c : C)
    (join : Sequence.Joined (policy (a.program c)) (a.program c).count []) :
    Adaptive.Invariant (GuestInput.gatedGame a.caller a.tag a.input quota a.plans c)
      workers (a.plans c) (fun _ => []) :=
  invariant (a.selected c) (a.program c) join

variable (v : Release) (addr : Boundary.Hash)

theorem public_eq (c : C) (h g : Seen Request) :
    OptimalSwitch.publicAt v addr a.caller a.plans a.tag c h =
      OptimalSwitch.publicAt v addr a.caller a.plans a.tag c g :=
  PublicMass.public_congr v addr a.caller a.plans a.tag c h g
    (same (a.selected c) (a.program c) h g)

theorem pointwise (c : C) (e : Nat) (f : Table e) :
    OptimalSwitch.fixedAt v addr a.caller a.plans a.tag c =
      OptimalSwitch.idealAt e v addr a.caller a.plans a.tag c f :=
  a.public_eq v addr c _ _

theorem shortfall_zero (coins : Finset C) (e : Nat) :
    DecisionTransfer.shortfall
      (SwitchCoupling.fixedTicket coins e v addr a.caller a.plans a.tag)
      (SwitchCoupling.tableTicket coins e v addr a.caller a.plans a.tag) = 0 :=
  PublicMass.frozen v addr a.caller a.plans a.tag coins e
    (fun c _ h => same (a.selected c) (a.program c) h [])

open ReleaseCertificate (Prepared Capture observation)
variable {bits r₁ r₂ d : Nat} {fallback : Adapter.Reader}

/-- Discharge request injectivity, comparison construction and the walk
limit. In particular the independent base test survives zero shortfall. -/
theorem receipt_140 (valid : Digest → Prop) (width : 32 ≤ bits)
    (coins : Finset C) (live : coins.Nonempty)
    (logs : C → List (Chronology.Record Request))
    (result : C → Option (Digest × Digest)) (exception : C → Prop) (e : Nat)
    (ideal : ∀ c ∈ coins, Prepared (stopped (a.selected c) (a.program c))
      (a.plans c) valid bits fallback r₁ r₂ d)
    (covered : ∀ c ∈ coins, ¬ exception c → result c ≠ none →
      Capture (a.caller c) (a.plans c) bits fallback (logs c) (result c))
    (base : r₁ + r₂ + d +
      ReleaseCertificate.cost (coins.filter fun c => result c ≠ none ∧ exception c).card
        coins.card ≤ 30084127145704030207) :
    0 < coins.card ∧ (coins.filter fun c => wrong (ReleaseReadback.model valid)
      (observation (a.input (a.tag c)) (result c))).card * 2^140 ≤ coins.card := by
  refine JointBound.receipt_140 valid width coins live a.caller a.plans logs result
    exception e a.tag a.input (fun c _ => unique (a.selected c) (a.program c))
    ideal (OptimalSwitch.walk _ _) covered base ?_
  rw [(OptimalSwitch.attained _ _).2.2,a.shortfall_zero]
  exact Nat.zero_le _
end Family

section Returns
open ReleaseCertificate (Capture)
open V33.NativeRoute.Finalized (Provider guestBatch)
variable {β : Type} {bits : Nat} {fallback : Adapter.Reader}
  {rs : List (Chronology.Record Request)} {z : Option (Digest × Digest)}

/-- On a covered return the actual chronology is the visible fixed stop.
This conclusion uses both the read audit and the successful reservation. -/
theorem captured_stop (cap : Capture (game i p) (plan p) bits fallback rs z) :
    Chronology.seen rs = fixed (stopped i p) := by
  obtain ⟨_,_,_,_,events,scope,member⟩ := cap.reserved
  obtain ⟨ev,len,stop,_,eq⟩ :=
    ReadCheck.checked _ _ cap.audit events scope member
  exact (full_play _ _ (HashRead.complete_log ev len stop)).trans eq.symm

/-- The exact full raw log behind the pinned visible replay, suitable
for stopped-log observers. The auxiliary padding is not authenticated
by a visible prefix. No matching WHIR comparison is assumed here. -/
noncomputable def fixedVector (e : Nat) (padding : Request → Raw) : VectorTable Request :=
  let s := stopped i p
  answers (mode s) fun j => observe (mode s j) (s.req j)
    (pin e RetainedEpilogue.Unified.Statement.hash) (padding j)

theorem captured_trace (cap : Capture (game i p) (plan p) bits fallback rs z)
    (e : Nat) (padding : Request → Raw) :
    let s := stopped i p
    let log := Bridge.trace s (fixedVector i p e padding)
    log = blakeLog s.req s.test (ask s) s.fuel e padding ∧
    visible s log = Chronology.seen rs ∧
    replay i p (visible s log) =
      rs.foldl (fun a r => advance p a r.read.pair) ⟨i,p.initial,[]⟩ := by
  intro s log
  have eq : visible s log = Chronology.seen rs :=
    (WorkView.blake s.next s.req s.fuel s.test (e := e) padding).trans
      (captured_stop i p cap).symm
  exact ⟨rfl,eq,(congrArg (replay i p) eq).trans (chronological i p rs)⟩

/-- A checked return equals the public pair at *any* stopped view of
this same selection. It does not follow that those views also publish. -/
theorem captured_ticket (valid : Digest → Prop) (width : 32 ≤ bits)
    (cap : Capture (game i p) (plan p) bits fallback rs z) (h : Seen Request) :
    z = (DecisionTransfer.model (ReleaseReadback.model valid) key (stopped i p) h).result := by
  let x := (game i p).finish (Chronology.seen rs)
  obtain ⟨a,dump,carrier,ok,stream,active,entry,eq⟩ := cap.capture
  obtain ⟨rb,pair,_⟩ :=
    ReleaseReadback.readback valid (x := x) width ok stream active entry
  have yes : hit (ReleaseReadback.model valid) key x :=
    (V33.NativeRoute.verify_iff ..).mpr
      ⟨rb.nonzero,(V33.NativeRoute.echo_iff _ _ _ _ rb.nonzero).mp rb.echo⟩
  have first : z = (outcome (ReleaseReadback.model valid) key x
      (GuestInput.runs i.guest)).result := by
    simp only [outcome,ite_eq_left yes]
    exact eq.trans pair
  refine first.trans ?_
  change (outcome _ _ (finish i p (Chronology.seen rs)) _).result =
    (outcome _ _ (finish i p h) (GuestInput.runs i.guest)).result
  rw [finish_eq,finish_eq]
  rfl

/-- Check the preselected ID in addition to the existing runtime and
launch checks. Require the exact caller to be at a candidate, including
the case where the model would have a hit on an unsuccessful branch. -/
noncomputable def checkReturn (rs : List (Chronology.Record Request)) (r : Provider)
    (o : HistoryRead.Observation β) :=
  if o.call.requestId = i.batchId ∧ status i p (Chronology.seen rs) = .candidate
  then HistoryRead.check (game i p) (plan p) rs i.guest r o
  else none

variable {r : Provider} {o : HistoryRead.Observation β}
  {t : Reservation.Output β} {h : ReleaseStream.History} {d : ReleaseStream.Report}

theorem checked (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : checkReturn i p rs r o = some (t,h,d)) :
    status i p (fixed (stopped i p)) = .candidate ∧
    o.call.requestId = i.batchId ∧ o.call.workId = i.batchId ∧
    o.call.proofId = i.batchId ∧ o.call.pending.number = i.batchId ∧
    o.call.tapeLE = i.guest.raw ∧ i.batch = guestBatch o.call.old o.call.pending ∧
    List.Forall₂ (HistoryRead.Launched i.batchId) o.frames.reverse
      (t.layers.zip t.runs.reverse) ∧
    Capture (game i p) (plan p) bits fallback rs (HistoryRead.fromCore o.call.core) := by
  unfold checkReturn at ok
  split at ok
  · rename_i gate
    obtain ⟨id,cand⟩ := gate
    have cap := HistoryRead.capture width fallback ok
    obtain ⟨_,_,bo,_⟩ := HistoryRead.checks ok
    obtain ⟨work,proof,num,_,tape,_,_,_,_,_,batch⟩ := HistoryRead.batch bo
    change (finish i p (Chronology.seen rs)).batch = _ at batch
    rw [finish_eq] at batch
    have number := num.symm.trans id
    rw [captured_stop i p cap] at cand
    refine ⟨cand,id,work.trans id,proof.trans id,number,tape,batch,?_,cap⟩
    rw [← number]
    exact (HistoryRead.launches ok).2.2.1
  contradiction

/-- Feed this to Family.receipt_140.covered for actual nonexceptional
return bytes. The external result is supplied, never synthesized by the
model and never replaced with none on a checker failure. -/
theorem cover (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : checkReturn i p rs r o = some (t,h,d))
    (bytes : z.map (fun v => Boundary.payload v.1 v.2) = some o.call.core) :
    Capture (game i p) (plan p) bits fallback rs z := by
  rw [HistoryRead.paired bytes]
  exact (checked i p width fallback ok).2.2.2.2.2.2.2.2
end Returns

/-- A selector made of issuing searches, ordinary checks and indexed
rereads needs no induction over response histories at the use site.
This stronger local condition is optional. Joined also permits some
zero-issue stages. -/
theorem joined_of_issuing
    (now : ∀ pre d, policy p pre = some d → d.part.call [] ≠ none) :
    Sequence.Joined (policy p) p.count [] := by
  suffices all : ∀ n pre, Sequence.Joined (policy p) n pre from all _ _
  intro n
  induction n with
  | zero => intro pre; trivial
  | succ n ih =>
    intro pre
    rw [Sequence.Joined]
    cases next : policy p pre with
    | none => trivial
    | some d => exact ⟨fun h => (now pre d next h).elim,fun _ => ih _⟩

/-! Optional typed interface for policies with no initial empty search.
A search carries one fact about its initial schedule, before any answer.
Checks and reuses issue by construction. Erasure does not filter, reorder
or replace a launch, even when the stage later aborts. -/
namespace Issuing
open Sequence Sequence.Physical

structure Step (book : Seed → Work α) (keys : List Request) where
  choice : Choice keys
  first : (part book choice).part.call [] ≠ none

abbrev Selector (book : Seed → Work α) :=
  (pre : List (Finished Request)) → Option (Step book (pastKeys pre))

variable {book : Seed → Work α} {keys : List Request}

def search (u : Seed) (w : Fin workers) (det : Bool) (sched : Worker.Events.Schedule)
    (now : Worker.Events.next (config book u w det) sched [] ≠ none) : Step book keys :=
  ⟨.search u w det sched,now⟩

def check (request : Request) (depth : Read) : Step book keys :=
  ⟨.check request depth,Option.some_ne_none _⟩

def reuse (idx : Fin keys.length) (depth : Read) : Step book keys :=
  ⟨.reuse idx depth,Option.some_ne_none _⟩

def erase (sel : Selector book) : Select := fun pre => (sel pre).map Step.choice

theorem joined (sel : Selector p.book) (eq : p.select = erase sel) :
    Joined (FixedInputs.policy p) p.count [] := by
  apply joined_of_issuing
  intro pre d h
  rw [FixedInputs.policy,eq,Physical.policy,erase] at h
  obtain ⟨choice,chosen,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp chosen
  exact a.first
end Issuing

namespace Retry
open Sequence Sequence.Physical
open Worker (encode)
open PublicMass.Serial (secondary turns)

/-- A bounded serial lookup. Only the first seed is from the secondary
fixture. The retry policy and table controls are synthetic. -/
def first : Seed := RetainedEpilogue.Unified.Statement.digest secondary
def other : Seed := CertificateChecks.Example.seed

def catalog (_ : Seed) : Work Unit :=
  .lookup .blake2_with_extended_control (fun _ => []) (fun _ => Nat.zero_le _)

private theorem issues (u : Seed) :
    (launch (config catalog u ⟨0,by decide⟩ false) turns).call [] ≠ none := by
  change Worker.Events.next _ _ [] ≠ none
  rw [Worker.Events.next,Worker.Events.boundary,Worker.Events.settle]
  have quiet : Worker.Events.quiet (config catalog u ⟨0,by decide⟩ false) turns
      (Worker.Events.initial (config catalog u ⟨0,by decide⟩ false)) = none := rfl
  rw [quiet]
  exact Option.some_ne_none _

def search {keys : List Request} (u : Seed) : Issuing.Step catalog keys :=
  Issuing.search u ⟨0,by decide⟩ false turns (issues u)

/-- The completed first job has no full reply on a miss. Try a second
seed in that case only. A success stops after its own verifier and draw. -/
def select : Issuing.Selector catalog
  | [] => some (search first)
  | [x] => if x.replies.isEmpty then some (search other) else none
  | _ :: _ :: _ => none

def report : Seen Request → Exit
  | [] => .aborted
  | (_, .lookup _) :: _ => .candidate
  | [(_, .word w)] => if w < 2^29 then .truncated else .retry
  | [(_, .word w),(_, .word z)] =>
    if w < 2^29 ∨ z < 2^29 then .truncated else .rejected
  | _ => .truncated

/-- A mock private payload records the number of visible reads. It can
vary even though the selection cannot. No accepted wire is claimed. -/
def payload (n : Nat) : ProofData Unit :=
  ⟨NC4.Sparse.bytesOf [BitVec.ofNat 32 n],CertificateChecks.Example.inactive.projected,
   (),fun _ _ _ _ => False⟩

def program : Program Nat Unit Unit where
  book := catalog
  select := Issuing.erase select
  count := 2
  rows := fun _ => ⟨0,0,Nat.zero_le _,Nat.zero_le _⟩
  extra := fun _ => false
  initial := 0
  update := fun n _ _ => n+1
  close := fun n h => (report h,payload n)

theorem joined : Joined (FixedInputs.policy program) program.count [] :=
  Issuing.joined program select rfl

noncomputable def ready : Adaptive.Invariant (stopped i program) workers
    (FixedInputs.plan program) (fun _ => []) := invariant i program joined

/-- Execute precisely the lookup specialization of the quota-gated
sequence. Keeping the projections separate avoids having to manufacture
an approved guest image or evaluate the memory trace model. -/
def next (h : Seen Request) :=
  let q := FixedInputs.plan program
  if check quota (q h ++ issued q h)
  then (chain (FixedInputs.policy program) program.count []).call h else none

def playTable (f : Table 0) :=
  play next (atHash id (fun _ => false) (NativeSampler.DrawLayout.Paired.tableHash f))
    (program.count * 2^64) []

theorem actual (f : Table 0) :
    DecisionTransfer.tablePlay 0 (stopped i program) f = playTable f := rfl

theorem final_state (h : Seen Request) :
    status i program h = report h ∧ (replay i program h).state = h.length := by
  constructor
  · change report (replay i program h).seen = _
    rw [(retained i program h).2]
  · induction h with
    | nil => rfl
    | cons x h ih =>
      rw [replay,List.length_cons]
      exact congrArg Nat.succ ih

def failAt (u : Seed) : TableMass.Patch 0 :=
  [(NativeSampler.DrawLayout.Paired.root 0 u (encode 0),
    fun _ => ⟨2^29,by unfold NativeSampler.limit; decide⟩)]

def pass := TableMass.fill (e := 0) []
def retryWin := TableMass.fill (failAt first)
def fail := TableMass.fill (failAt first ++ failAt other)

def describe (h : Seen Request) := (report h,h.length,(issued (FixedInputs.plan program) h).length)

theorem branches :
    describe (playTable pass) = (.candidate,3,1) ∧
    describe (playTable retryWin) = (.candidate,4,2) ∧
    describe (playTable fail) = (.rejected,2,2) := by
  decide +kernel

theorem failed :
    let h := DecisionTransfer.tablePlay 0 (stopped i program) fail
    candidate i program h = none ∧ (replay i program h).chosen = i ∧
    (replay i program h).state = 2 ∧ issued (FixedInputs.plan program) h = [.lookup,.lookup] ∧
    h.map Prod.fst = [(other,encode 0),(first,encode 0)] := by
  dsimp only
  rw [actual]
  have bad : report (playTable fail) = .rejected := by decide +kernel
  have size : (playTable fail).length = 2 := by decide +kernel
  refine ⟨?_,(retained i program _).1,(final_state i _).2.trans size,?_⟩
  · simp only [candidate,(final_state i _).1,bad,reduceCtorEq,ite_false]
  · decide +kernel

theorem controls :
    report [] = .aborted ∧
    report [((first,encode 0),.word (2^29))] = .retry ∧
    report [((first,encode 0),.word 0)] = .truncated ∧
    next [((first,encode 0),.word (2^29))] = some ((other,encode 0),.probe) ∧
    next [((first,encode 0),.word 0)] = some ((first,encode 0),.probe) ∧
    next (playTable fail) = none ∧ next (playTable pass) = none ∧
    next (playTable retryWin) = none := by
  decide +kernel

open RetainedEpilogue.Unified
open NativeSampler.DrawLayout (lookup)

def probes : Seen Request :=
  [((first,encode 0),.word 382661363),((first,encode 0),.word 382661363)]

/-- The same caller on the fixed ten-round implementation. Only the
secondary seed and nonce-zero work word come from the historical test.
No production scheduler or publication is inferred from this execution. -/
theorem secondary_run :
    let q := lookup (Statement.result secondary 0 0)
    fixed (stopped i program) =
      ((first,encode 0),Visible.lookup (382661363,q)) :: probes := by
  intro q
  let read := atHash (J := Request) id (fun _ => false) Statement.hash
  let k : Request := (first,encode 0)
  have a : read k .probe = .word 382661363 :=
    congrArg Visible.word PublicMass.Serial.secondary_word
  have b : read k .full = .lookup (382661363,q) :=
    congrArg (fun w => Visible.lookup (w,q)) PublicMass.Serial.secondary_word
  have start : next [] = some (k,.probe) := by decide +kernel
  have verify : next [(k,.word 382661363)] = some (k,.probe) := by decide +kernel
  have draw : next probes = some (k,.full) := by decide +kernel
  have halt : next ((k,Visible.lookup (382661363,q)) :: probes) = none := by
    decide +kernel
  have step {h : Seen Request} {dep : Read} {n : Nat} (eq : next h = some (k,dep)) :
      play next read (n+1) h = play next read n ((k,read k dep) :: h) := by
    rw [play,eq]
  change play next read (2 * 2^64) [] = _
  rw [show (2 * 2^64 : Nat) = (2 * 2^64 - 4) + 1 + 1 + 1 + 1 by decide,
    step start,a,step verify,a]
  change play next read _ probes = _
  rw [step draw,b,play,halt]

def client : Family Unit Unit W Nat Unit Unit :=
  ⟨id,fun _ => i,fun _ _ => program⟩

/-- Different terminal states, different private wires, different
candidate availability. The tagged modeled result stays identical. -/
theorem different_stops (v : Release) (addr : Boundary.Hash) :
    let a := client i
    let s := stopped i program
    let h := fixed s
    let g := DecisionTransfer.tablePlay 0 s fail
    candidate i program h ≠ none ∧ candidate i program g = none ∧
    (finish i program h).wire ≠ (finish i program g).wire ∧
    OptimalSwitch.fixedAt v addr a.caller a.plans a.tag () =
      OptimalSwitch.idealAt 0 v addr a.caller a.plans a.tag () fail := by
  intro a s h g
  have win : report h = .candidate ∧ h.length = 3 := by
    unfold h s
    rw [secondary_run]
    exact ⟨rfl,rfl⟩
  have bad := failed i
  refine ⟨?_,bad.1,?_,(client i).pointwise v addr () 0 fail⟩
  · rw [candidate,(final_state i h).1,win.1,ite_eq_left rfl]
    exact Option.some_ne_none _
  · rw [finish_eq,finish_eq,(final_state i h).2,win.2,bad.2.2.1]
    change (payload 3).wire ≠ (payload 2).wire
    decide +kernel

end Retry

#print axioms Selection
#print axioms ProofData
#print axioms install
#print axioms Exit
#print axioms Program
#print axioms Frame
#print axioms advance
#print axioms replay
#print axioms retained
#print axioms resume
#print axioms chronological
#print axioms finish
#print axioms status
#print axioms finish_eq
#print axioms candidate
#print axioms candidate_iff
#print axioms policy
#print axioms plan
#print axioms template
#print axioms game
#print axioms stopped
#print axioms unique
#print axioms histories
#print axioms invariant
#print axioms same
#print axioms launches
#print axioms trace_eq
#print axioms observe_log
#print axioms table_log
#print axioms Family
#print axioms Family.input
#print axioms Family.selected
#print axioms Family.program
#print axioms Family.caller
#print axioms Family.plans
#print axioms Family.at_stop
#print axioms Family.treeInput
#print axioms Family.public_eq
#print axioms Family.pointwise
#print axioms Family.shortfall_zero
#print axioms Family.receipt_140
#print axioms captured_stop
#print axioms fixedVector
#print axioms captured_trace
#print axioms captured_ticket
#print axioms checkReturn
#print axioms checked
#print axioms cover
#print axioms joined_of_issuing
#print axioms Issuing.Step
#print axioms Issuing.Selector
#print axioms Issuing.search
#print axioms Issuing.check
#print axioms Issuing.reuse
#print axioms Issuing.erase
#print axioms Issuing.joined
#print axioms Retry.first
#print axioms Retry.other
#print axioms Retry.catalog
#print axioms Retry.search
#print axioms Retry.select
#print axioms Retry.report
#print axioms Retry.payload
#print axioms Retry.program
#print axioms Retry.joined
#print axioms Retry.ready
#print axioms Retry.next
#print axioms Retry.playTable
#print axioms Retry.actual
#print axioms Retry.final_state
#print axioms Retry.failAt
#print axioms Retry.pass
#print axioms Retry.retryWin
#print axioms Retry.fail
#print axioms Retry.describe
#print axioms Retry.branches
#print axioms Retry.failed
#print axioms Retry.controls
#print axioms Retry.probes
#print axioms Retry.secondary_run
#print axioms Retry.client
#print axioms Retry.different_stops
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.FixedInputs
