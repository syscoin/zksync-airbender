import NativeWorkFixedInputs
import NativeWorkObservedSequence

/-!
Selection and handoff for one fresh audited FF09 CPU request.

Source map (round9/dev, line numbers in that snapshot).

* tools/cli/src/main.rs:338–393,488–519,741–748. Use the resolved
  configuration and decoded Vec<u32>. Absence means empty only when
  actually observed. No missing witness is defaulted by this checker.
* tools/cli/src/work_audit.rs:23–81. Validate CPU, spend the directory
  at create_dir, then load inside once. The work file precedes the
  proof file. Visibility at rename precedes the final marker sync.
* prover_pipeline/src/lib.rs:180–200,336–344,440–469,1108–1146,2395–2419.
  Bind the loaded, unpadded program bytes, never just a pathname.
  Lines 1356–1423 move the tape into App. Lines 880–1036 use fsv_input
  of the last proof and setups in Unrolled, Bridge and each Unified.
  Lines 1043–1048 record inherited registers before chain replacement.
* lib.rs:1171–1240,1263–1302,1486–1509,1822–1898 and work_history.rs:
  62–100,108–173. Verify the same artifact, retain every frame before
  deduplication, reject nested history and check inventory and widths.
* tools/cli/src/native_export.rs:43–51,62–100 is a separate invocation.
  Its expected statement and recursion identity must be independently
  bound to the approved batch and deployment.

The machine models the control and data dependencies at these sites.
Rust, storage durability, backend mathematics, guest execution and the
origin of supplied observations are not proved by this projection.
In particular the CLI does not select the settlement parent and database.
For correspondence, bind one protected scope to the exact source, tape,
resolved configuration, batch ID, old and pending settlement records,
database and parent context before work. Keep the same executable rule
for every possible prefix, including failure, and authenticate the
published artifact used by native_export separately. A successful
run alone is not a counterfactual scheduling or input-selection proof.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.FixedExecution
open WorkView WorkStops.CPU NativeChain
open WorkStops.CPU.Bridge
open V33.NativeRoute.Finalized (Stored Pending Provider guestBatch)
open NC4.Sidecar (Words Word)
open NC4.Sparse (bytesOf)
open V33.Guest (Buf key outputStatement regs)
open Integrated (quota)
open scoped Classical
attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Fintype.card
  ReleaseReadback.model RetainedEpilogue.Unified.Statement.hash V33.Guest.keccak
variable {K α β C L : Type}

/-- A post-parse observation. Decode errors and missing evidence differ
from a witnessed absent CLI input. JSON bytes are after base64 decoding.
Hex words have already been parsed in groups of eight hex digits. -/
inductive Tape where
  | absent
  | hex (ws : Words)
  | json (bytes : Buf)
  | unknown

def Tape.words : Tape → Option Words
  | .absent => some []
  | .hex ws => some ws
  | .json bs => ReleaseStream.le32 bs
  | .unknown => none

theorem json_exact (bs : Buf) (ws : Words) :
    (Tape.json bs).words = some ws ↔ bs = bytesOf ws := by
  rw [Tape.words,ReleaseStream.le32_eq]
  exact ⟨fun h => (NC4.Sparse.bytes_words h).symm,fun h => h.symm ▸ NC4.Sparse.words_bytes ws⟩

/-- The booleans are the comparisons at the validation sites. Keep
the rest of the resolved configuration as an opaque external value. -/
structure Config (T : Type) where
  cpu : Bool
  unified : Bool
  ethproofs : Bool
  plain : Bool
  rest : T

def Config.ok (c : Config C) := c.cpu && c.unified && c.ethproofs && c.plain

structure Image where
  bin : ByteArray
  text : ByteArray

/-- A scope names one durable assignment. The whole decoded vector is
the private input reference, independent of the ID and guest path. -/
structure App (T : Type) where
  scope : Nat
  config : Config T
  id : BitVec 64
  loaded : Image
  nd : Words

structure Settlement where
  db : V33.NativeRoute.Index
  ctx : V33.NativeRoute.Context
  old : Stored
  pending : Pending
  budget : Nat

structure Bound (T : Type) where
  app : App T
  site : Settlement
  guest : GuestInput.Data
  profile : app.config.ok = true
  number : app.id = site.pending.number
  consecutive : site.old.number.toNat + 1 = app.id.toNat
  binary : guest.image = app.loaded.bin
  text : guest.text = app.loaded.text
  limit : guest.budget = site.budget
  tape : guest.tape = app.nd

/-- An admission check for the analysis. The extra settlement checks
are not assertions about what the CLI checks. Supplied ID is the actual
batch_id argument, not input_batch or a number inferred from a proof. -/
def bind (s : Settlement) (scope : Nat) (cfg : Config C) (id : BitVec 64)
    (loaded : Image) (input : Tape) : Option (Bound C) := do
  let ws ← input.words
  if h : cfg.ok = true ∧ id = s.pending.number ∧ s.old.number.toNat + 1 = id.toNat then
    match ok : ReleaseChecks.load loaded.bin loaded.text s.budget (bytesOf ws) with
    | none => none
    | some g =>
      let b := ReleaseChecks.load_binding ok
      have same : g.val.tape = ws := by
        have eq := congrArg NC4.Sparse.wordsOf b.2.2.2.2
        rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes] at eq
        exact Option.some.inj eq
      return ⟨⟨scope,cfg,id,loaded,ws⟩,s,g.val,h.1,h.2.1,h.2.2,b.1,b.2.1,b.2.2.1,same⟩
  else none

variable (b : Bound C)

def selection : FixedInputs.Selection (App C) :=
  ⟨b.site.db,b.site.ctx,guestBatch b.site.old b.site.pending,b.app.id,b.app,b.guest⟩

theorem admission {s : Settlement} {scope : Nat} {cfg : Config C} {id : BitVec 64}
    {loaded : Image} {input : Tape} (ok : bind s scope cfg id loaded input = some b) :
    input.words = some b.app.nd ∧ b.app = ⟨scope,cfg,id,loaded,b.guest.tape⟩ ∧
    b.site = s ∧ b.guest.raw = bytesOf b.app.nd ∧
    (selection b).batchId = s.pending.number ∧ (selection b).batch = guestBatch s.old s.pending := by
  have raw : b.guest.raw = bytesOf b.app.nd := by
    rw [← b.tape,NC4.Sparse.bytes_words b.guest.decoded]
  have num : (selection b).batchId = b.site.pending.number := b.number
  rw [b.tape]
  unfold bind at ok
  obtain ⟨ws,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · split at ok
    · contradiction
    · cases Option.some.inj ok
      exact ⟨read,rfl,rfl,raw,num,rfl⟩
  contradiction

/-- Full domain of the entry checker. The static inventory check is
necessary here but does not authenticate the files, prove a guest halt,
or establish that the supplied tape realizes the settlement statement. -/
theorem bind_iff (s : Settlement) (scope : Nat) (cfg : Config C) (id : BitVec 64)
    (loaded : Image) (input : Tape) :
    (bind s scope cfg id loaded input).isSome = true ↔
      input.words.isSome = true ∧ cfg.ok = true ∧ id = s.pending.number ∧
      s.old.number.toNat + 1 = id.toNat ∧
      V33.Group4.Guest.accepts loaded.bin loaded.text = true := by
  constructor
  · intro h
    obtain ⟨j,ok⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨got,app,site,_⟩ := admission j ok
    have prof := j.profile
    have num := j.number
    have seq := j.consecutive
    have inv := j.guest.inventory
    rw [j.binary,j.text,app] at inv
    rw [app] at prof
    rw [app,site] at num seq
    exact ⟨Option.isSome_iff_exists.mpr ⟨_,got⟩,prof,num,seq,inv⟩
  · rintro ⟨given,cpu,num,seq,inv⟩
    obtain ⟨ws,got⟩ := Option.isSome_iff_exists.mp given
    have enc : (ReleaseChecks.load loaded.bin loaded.text s.budget (bytesOf ws)).isSome =
        true := (ReleaseChecks.load_iff ..).mpr ⟨inv,by rw [NC4.Sparse.words_bytes]; rfl⟩
    unfold bind
    rw [got]
    simp only [Option.bind_eq_bind,Option.bind_some, dite_eq_left
      (show cfg.ok = true ∧ id = s.pending.number ∧ s.old.number.toNat + 1 = id.toNat from
        ⟨cpu,num,seq⟩)]
    split
    · rename_i miss
      rw [miss] at enc
      contradiction
    · rfl

/-- Only App consumes the user tape. A recursive invocation names its
direct producer. At lib.rs:909–921,949–957,985–999, inherited is observed
BEFORE set_recursion_chain and body denotes the proof AFTER that update
together with its setups. The external backend must realize that pairing.
Shape counts are the totals over the two proof maps at lines 1000–1024. -/
structure Product (B : Type) where
  body : B
  machines : Nat
  delegations : Nat
  inherited : Fin 4 → Word

inductive Task (B : Type) where
  | app
  | unrolled (child : B)
  | bridge (child : B)
  | loop (round : Nat) (before : Option (Nat × Nat)) (child : B)

def Task.stage : Task β → NativeChain.Stage
  | .app => .app
  | .unrolled _ => .unrolled
  | .bridge _ => .bridge
  | .loop n .. => .loop n

/-- Images and fsv_input are supplied by the concrete guest loader and
backend. The interpreter supplies
the stage, the ID and the immediately preceding proof/setup argument. -/
structure Fsv (B : Type) where
  image : NativeChain.Stage → Image
  input : NativeChain.Stage → B → Words

inductive Machine where
  | unrolledFullUnsigned | unrolledReduced | unifiedReduced
  deriving DecidableEq

structure Call where
  id : BitVec 64
  program : Image
  machine : Machine
  nd : Words

def request (app : App C) (fsv : Fsv β) (t : Task β) : Call :=
  match t with
  | .app => ⟨app.id,app.loaded,.unrolledFullUnsigned,app.nd⟩
  | .unrolled u => ⟨app.id,fsv.image .unrolled,.unrolledReduced,fsv.input .unrolled u⟩
  | .bridge u => ⟨app.id,fsv.image .bridge,.unifiedReduced,fsv.input .bridge u⟩
  | .loop _ _ u => ⟨app.id,fsv.image (.loop 0),.unifiedReduced,fsv.input (.loop 0) u⟩

theorem request_id (a : App C) (fsv : Fsv β) (t : Task β) :
    (request a fsv t).id = a.id := by cases t <;> rfl

theorem app_request (fsv : Fsv β) :
    let x := request b.app fsv .app
    x.id = b.site.pending.number ∧ x.program.bin = b.guest.image ∧
    x.program.text = b.guest.text ∧ x.nd = b.guest.tape ∧
    bytesOf x.nd = b.guest.raw ∧ x.machine = .unrolledFullUnsigned := by
  refine ⟨b.number,b.binary.symm,b.text.symm,b.tape.symm,?_,rfl⟩
  change bytesOf b.app.nd = _
  rw [← b.tape,NC4.Sparse.bytes_words b.guest.decoded]

structure Row (B : Type) where
  task : Task B
  product : Product B
  endpoint : Digest

/-- One pre-deduplication finish. The tagged prior belongs to the
dispatched proof before set_recursion_chain. -/
def Row.frame (id : BitVec 64) (r : Row β) : Buf :=
  let header := [BitVec.ofNat 32 id.toNat,BitVec.ofNat 32 (id.toNat / 2^32)]
  let prior := match r.task with
    | .app => []
    | _ => List.ofFn r.product.inherited
  bytesOf (header ++ List.ofFn r.endpoint ++ prior)

inductive Failure where
  | abort | rejected | truncated
  deriving DecidableEq

inductive Phase (B : Type) where
  | claimed
  | pending
  | loaded
  | proving (task : Task B)
  | recorded (task : Task B) (out : Product B)
  | artifact (body : B)
  | verifying (body : B)
  | verified (body : B)
  | inventoried (body : B)
  | checked (body : B)
  | workWritten (body : B)
  | proofWritten (body : B)
  | flushed (body : B)
  | renamed (body : B)
  | complete (body : B)
  | uncertain (body : B)
  | closed (reason : Failure)

inductive Event (B : Type) where
  | pending
  | load
  | enter (nested : Bool)
  | dispatch (product : Product B)
  | finish (endpoint : Digest)
  | verify
  | verified
  | inventory
  | checked
  | writeWork
  | writeProof
  | flush
  | rename
  | sync
  | fail (reason : Failure)
  | reenter (otherId : BitVec 64) (otherTape : Words)

structure State (B : Type) where
  phase : Phase B
  frames : List (Row B)

def after (r : Row β) : Phase β :=
  let y := r.product
  match r.task with
  | .app => .proving (.unrolled y.body)
  | .unrolled _ => .proving (.bridge y.body)
  | .bridge _ => .proving (.loop 0 none y.body)
  | .loop n prev _ =>
    if y.machines = 1 ∧ y.delegations = 1 then .artifact y.body
    else if prev.all (fun z => decide (y.machines < z.1 ∨
        y.machines = z.1 ∧ y.delegations < z.2)) then
      .proving (.loop (n+1) (some (y.machines,y.delegations)) y.body)
    else .closed .rejected

def Failure.exit : Failure → FixedInputs.Exit
  | .abort => .aborted
  | .rejected => .rejected
  | .truncated => .truncated

/-- No new operation can change an already published pair. At the
rename boundary the files may be visible even on a failed final sync.
Invalid operation order before publication fails closed. -/
def move : Phase β → Event β → Phase β
  | q, .reenter .. => q
  | .complete x, _ => .complete x
  | .uncertain x, _ => .uncertain x
  | .renamed x, .sync => .complete x
  | .renamed x, _ => .uncertain x
  | .closed e, _ => .closed e
  | _, .fail e => .closed e
  | .claimed, .pending => .pending
  | .pending, .load => .loaded
  | .loaded, .enter false => .proving .app
  | .proving t, .dispatch y => .recorded t y
  | .recorded t y, .finish d => after ⟨t,y,d⟩
  | .artifact x, .verify => .verifying x
  | .verifying x, .verified => .verified x
  | .verified x, .inventory => .inventoried x
  | .inventoried x, .checked => .checked x
  | .checked x, .writeWork => .workWritten x
  | .workWritten x, .writeProof => .proofWritten x
  | .proofWritten x, .flush => .flushed x
  | .flushed x, .rename => .renamed x
  | _, _ => .closed .rejected

def step (s : State β) (e : Event β) : State β :=
  ⟨move s.phase e,match s.phase,e with
    | .recorded t y,.finish d => ⟨t,y,d⟩ :: s.frames
    | _,_ => s.frames⟩

/-- Begins just after exclusive marker creation. An existing marker
denies the entire invocation before any program can be loaded. -/
def initial : State β := ⟨.claimed,[]⟩
def drive (s : State β) (es : List (Event β)) := es.foldl step s
def once (used : Bool) (es : List (Event β)) : Option (State β) :=
  if used then none else some (drive initial es)

theorem spent (es : List (Event β)) : once true es = none := rfl

theorem reentry (s : State β) (x y : List (Event β)) (id : BitVec 64) (w : Words) :
    drive s (x ++ .reenter id w :: y) = drive s (x ++ y) := by
  have eq (z : State β) : step z (.reenter id w) = z := by
    cases z with | mk q fs => cases q <;> rfl
  simp only [drive,List.foldl_append,List.foldl_cons,eq]

def Phase.active : Phase β → Bool
  | .proving _ | .verifying _ => true
  | _ => false

def Phase.visible : Phase β → Option β
  | .renamed x | .complete x | .uncertain x => some x
  | _ => none

def Phase.exit : Phase β → FixedInputs.Exit
  | .renamed _ | .complete _ | .uncertain _ => .candidate
  | .closed e => e.exit
  | _ => .truncated

theorem failed (e : Failure) (fs : List (Row β)) (es : List (Event β)) :
    drive ⟨.closed e,fs⟩ es = ⟨.closed e,fs⟩ := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    have stay : step ⟨.closed e,fs⟩ x = ⟨.closed e,fs⟩ := by cases x <;> rfl
    rw [drive,List.foldl_cons,stay]
    exact ih

/-- The newest completed dispatch determines what can be issued next.
Closed states keep the full prefix, including aborted jobs. -/
def frontier : List (Row β) → Phase β
  | [] => .proving .app
  | r :: _ => after r

inductive Chain : List (Row β) → Prop where
  | nil : Chain []
  | cons {rs : List (Row β)} {r : Row β} (old : Chain rs)
      (edge : frontier rs = .proving r.task) : Chain (r :: rs)

def agrees (rs : List (Row β)) : Phase β → Prop
  | .claimed | .pending | .loaded => rs = []
  | .proving t | .recorded t _ => frontier rs = .proving t
  | .artifact x | .verifying x | .verified x | .inventoried x | .checked x
  | .workWritten x | .proofWritten x | .flushed x | .renamed x
  | .complete x | .uncertain x => frontier rs = .artifact x
  | .closed _ => True

def Safe (s : State β) := Chain s.frames ∧ agrees s.frames s.phase

theorem start : Safe (initial (β := β)) := ⟨.nil,rfl⟩

private theorem finished {t : Task β} {y : Product β} {d : Digest} {rs : List (Row β)}
    (old : Chain rs) (edge : frontier rs = .proving t) :
    Safe ⟨after ⟨t,y,d⟩,⟨t,y,d⟩ :: rs⟩ := by
  refine ⟨.cons old edge,?_⟩
  change agrees (⟨t,y,d⟩ :: rs) (after ⟨t,y,d⟩)
  cases t with
  | app | unrolled | bridge => rfl
  | loop =>
    simp only [after]
    split
    · next hit => simp only [agrees,frontier,after,ite_eq_left hit]
    · next no =>
      split
      · next less => simp only [agrees,frontier,after,ite_eq_right no,ite_eq_left less]
      · trivial

theorem step_safe {s : State β} (ok : Safe s) (e : Event β) : Safe (step s e) := by
  obtain ⟨q,rs⟩ := s
  change Chain rs ∧ agrees rs q at ok
  obtain ⟨old,pre⟩ := ok
  cases q <;> cases e <;>
    try first | exact ⟨old,pre⟩
              | exact ⟨old,True.intro⟩
              | exact finished old pre
  rename_i nested
  change rs = [] at pre
  subst rs
  cases nested
  · exact ⟨old,rfl⟩
  · exact ⟨old,True.intro⟩

theorem drive_safe {s : State β} (ok : Safe s) (es : List (Event β)) :
    Safe (drive s es) := by
  induction es generalizing s with
  | nil => exact ok
  | cons e es ih => exact ih (step_safe ok e)

theorem source {s : State β} {x : β} (ok : Safe s) (vis : s.phase.visible = some x) :
    ∃ r rs, s.frames = r :: rs ∧ Chain rs ∧ frontier rs = .proving r.task ∧
      ∃ n prev child, r.task = .loop n prev child ∧ r.product.body = x ∧
        r.product.machines = 1 ∧ r.product.delegations = 1 := by
  obtain ⟨q,fs⟩ := s
  have endAt : frontier fs = .artifact x := by
    change q.visible = _ at vis
    cases q <;> simp only [Phase.visible,reduceCtorEq,Option.some.injEq] at vis
    all_goals subst x; exact ok.2
  have all : Chain fs := ok.1
  cases all with
  | nil => contradiction
  | @cons rs r old edge =>
    refine ⟨r,rs,rfl,old,edge,?_⟩
    rw [frontier,after] at endAt
    split at endAt <;> try contradiction
    split at endAt
    · rename_i n prev child eq hit
      exact ⟨n,prev,child,eq,Phase.artifact.inj endAt,hit⟩
    · split at endAt <;> contradiction

abbrev Past := List (Sequence.Finished Request)

/-- A program of local operations between consecutive CPU segments.
Both functions see only the completed prefix. The immutable App and
backend may be captured once at construction. The count bounds segments,
not reads, nonce trials or loops. Stopping with an active stage does not
invent a dispatch or flush pending work. -/
structure Driver (B K A : Type) where
  book : Seed → Sequence.Physical.Work A
  rows : Request → NativeSampler.Memory.Trace
  extra : Log Request → Bool
  count : Nat
  block : State B → Past → List (Event B)
  work : Phase B → FixedInputs.Issuing.Selector book
  materialize : Option B → FixedInputs.ProofData K

variable (d : Driver β K α)

def journal : Past → State β
  | [] => drive initial (d.block initial [])
  | x :: xs => drive (journal xs) (d.block (journal xs) (x :: xs))

theorem journal_safe (pre : Past) : Safe (journal d pre) := by
  induction pre with
  | nil => exact drive_safe start _
  | cons x xs ih => exact drive_safe ih _

def choose : FixedInputs.Issuing.Selector d.book := fun pre =>
  if (journal d pre).phase.active then d.work (journal d pre).phase pre else none

def nextStage :=
  Sequence.Physical.policy d.book (FixedInputs.Issuing.erase (choose d))

theorem inactive (pre : Past) (done : (journal d pre).phase.active = false) :
    nextStage d pre = none := by
  simp only [nextStage,Sequence.Physical.policy,FixedInputs.Issuing.erase,choose,done,
    Bool.false_eq_true,ite_false,Option.map_none]

structure Point (B : Type) where
  state : State B
  read : Option (Request × Read)
  starts : List Start

/-- Locate a stop by the actual boundaries of the CPU segments. A left
cut either still requests an answer, or completes the segment immediately
before the next batch. A right cut consumes the completed segment exactly
once. No suffix can replace the older journal. -/
def inspect : Nat → Past → Seen Request → Point β
  | 0,pre,_ => ⟨journal d pre,none,[]⟩
  | n+1,pre,h =>
    match nextStage d pre with
    | none => ⟨journal d pre,none,[]⟩
    | some a =>
      match Sequence.cut a.part h with
      | .right u v => inspect n (a.close u :: pre) v
      | .left u =>
        match a.part.call u with
        | some q => ⟨journal d pre,some q,a.part.plan u⟩
        | none =>
          let z := inspect n (a.close u :: pre) []
          ⟨z.state,z.read,a.part.last u ++ z.starts⟩

theorem refine_chain (n : Nat) (pre : Past) (h : Seen Request) :
    let z := inspect d n pre h
    let cpu := Sequence.chain (nextStage d) n pre
    z.read = cpu.call h ∧ z.starts = cpu.plan h ∧ Safe z.state := by
  induction n generalizing pre h with
  | zero => exact ⟨rfl,rfl,journal_safe d _⟩
  | succ n ih =>
    dsimp only
    rw [inspect,Sequence.chain]
    cases c : nextStage d pre with
    | none => exact ⟨rfl,rfl,journal_safe d _⟩
    | some a =>
      simp only [Sequence.link]
      cases cut : Sequence.cut a.part h with
      | right u v => exact ih _ _
      | left u =>
        simp only [Sequence.dispatch]
        cases pick : a.part.call u with
        | some q => exact ⟨rfl,rfl,journal_safe d _⟩
        | none =>
          obtain ⟨read,bill,safe⟩ := ih (a.close u :: pre) []
          exact ⟨read,congrArg (a.part.last u ++ ·) bill,safe⟩

def atView (h : Seen Request) := inspect d d.count [] h
def bill (h : Seen Request) := (atView d h).starts

def askNext (h : Seen Request) :=
  if check quota (bill d h ++ issued (bill d) h) then (atView d h).read else none

/-- A step reads the single supplied answer function at the exact
requested depth. It never resamples on a recheck. -/
def execute (answer : Request → Read → Visible) : Nat → Seen Request → Seen Request
  | 0,h => h
  | n+1,h =>
    match askNext d h with
    | none => h
    | some (j,r) => execute answer n ((j,answer j r) :: h)

def close (s : State β) := (s.phase.exit,d.materialize s.phase.visible)

def compile : FixedInputs.Program (State β) K α where
  book := d.book
  rows := d.rows
  extra := d.extra
  select := FixedInputs.Issuing.erase (choose d)
  count := d.count
  initial := (atView d []).state
  update := fun _ h x => (atView d (x :: h)).state
  close := fun s _ => close d s

noncomputable def stopped := FixedInputs.stopped (selection b) (compile d)

noncomputable def ready : Adaptive.Invariant (stopped b d) workers
    (FixedInputs.plan (compile d)) (fun _ => []) :=
  FixedInputs.invariant _ _ (FixedInputs.Issuing.joined (compile d) (choose d) rfl)

theorem bill_eq : bill d = FixedInputs.plan (compile d) :=
  funext fun h => (refine_chain d d.count [] h).2.1

theorem ask_eq (h : Seen Request) : askNext d h = (stopped b d).next h := by
  rw [askNext,bill_eq]
  have eq := (refine_chain d d.count [] h).1
  unfold atView
  rw [eq]
  rfl

theorem run_eq (answer : Request → Read → Visible) (n : Nat) (h : Seen Request) :
    execute d answer n h = play (stopped b d).next answer n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [execute,play,ask_eq b]
    cases (stopped b d).next h with
    | none => rfl
    | some q => exact ih _

theorem simulation (h : Seen Request) :
    FixedInputs.replay (selection b) (compile d) h =
      ⟨selection b,(atView d h).state,h⟩ := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    rw [FixedInputs.replay,ih]
    rfl

theorem handoff (h : Seen Request) :
    let z := (atView d h).state
    Safe z ∧ FixedInputs.status (selection b) (compile d) h = z.phase.exit ∧
    (stopped b d).finish h = FixedInputs.install (selection b)
      (d.materialize z.phase.visible) := by
  refine ⟨(refine_chain d d.count [] h).2.2,?_,?_⟩
  · rw [FixedInputs.status,simulation]; rfl
  · change FixedInputs.finish (selection b) (compile d) h = _
    rw [FixedInputs.finish,simulation]; rfl

/-- The same theorem works for every raw shared table, including a
rejected or quota-truncated prefix. Padding and log remain explicit. -/
theorem all_tables {e : Nat} (t : Table e) (pad : Request → Raw) :
    let s := stopped b d
    let answer := atHash s.req (mode s) (NativeSampler.DrawLayout.Paired.tableHash t)
    let h := execute d answer (d.count * 2^64) []
    let f := answers (mode s) (fun j => observe (mode s j) (s.req j) t (pad j))
    let log := Bridge.trace s f
    h = DecisionTransfer.tablePlay e s t ∧
    log = run s.req (mode s) (ask s) s.fuel t pad ∧ visible s log = h ∧
    FixedInputs.replay (selection b) (compile d) (visible s log) =
      ⟨selection b,(atView d h).state,h⟩ ∧
    Safe (atView d h).state ∧
    (s.finish h).batch = guestBatch b.site.old b.site.pending ∧
    (s.finish h).db = b.site.db ∧ (s.finish h).ctx = b.site.ctx := by
  intro s answer h f log
  have eq : h = DecisionTransfer.tablePlay e s t := run_eq b d answer _ []
  have proj : visible s log = h :=
    (WorkView.shared (mode s) s.next s.req s.fuel t pad).trans eq.symm
  have out := handoff b d h
  refine ⟨eq,rfl,proj,?_,out.1,?_⟩
  · rw [proj,simulation]
  · unfold s
    rw [out.2.2]
    exact ⟨rfl,rfl,rfl⟩

/-- The handoff contains the original program reference and ID, and only
the final proof/setup payload. These projections model in-process identity,
not a claim that the artifact serializes the witness. -/
structure Artifact (B : Type) where
  id : BitVec 64
  loaded : Image
  body : B

def finalize (a : App C) (x : β) : Artifact β := ⟨a.id,a.loaded,x⟩

/-- The only instruction which can create a proof is prove. It has no
argument for an ID, witness, parent, setup or program. Stage completion
and verification consume the actual return of the configured backend. -/
inductive Op where
  | pending | load | enter (nested : Bool)
  | prove | verify | verified | inventory | checked
  | writeWork | writeProof | flush | rename | sync
  | fail (why : Failure)
  | reenter (id : BitVec 64) (tape : Words)

inductive Active (B : Type) where
  | issue (call : Call)
  | replay (artifact : Artifact B)

/-- All backend actions depend on the fixed configuration and completed
segments. None has an argument for a table. The result event pair
models record_work followed by finish, including the App exit check.
Success flags represent outcomes of the indicated operations, not
certificates that the backend is correct. -/
structure Engine (B K A : Type) where
  fsv : Fsv B
  prove : Past → Call → Option (Product B × Option Digest)
  verify : Past → Artifact B → Bool
  inventory : Past → Bool
  history : Past → Bool
  book : Seed → Sequence.Physical.Work A
  rows : Request → NativeSampler.Memory.Trace
  extra : Log Request → Bool
  count : Nat
  code : Past → List Op
  work : Active B → FixedInputs.Issuing.Selector book
  exportProof : Option (Artifact B) → FixedInputs.ProofData K

variable (a : App C) (m : Engine β K α)

def emit (pre : Past) (q : Phase β) : Op → List (Event β)
  | .pending => [.pending]
  | .load => [.load]
  | .enter n => [.enter n]
  | .prove =>
    match q with
    | .proving t =>
      match m.prove pre (request a m.fsv t) with
      | none => [.fail .abort]
      | some (out,none) => [.dispatch out,.fail .rejected]
      | some (out,some endpoint) => [.dispatch out,.finish endpoint]
    | _ => [.fail .rejected]
  | .verify => [.verify]
  | .verified =>
    match q with
    | .verifying x =>
      if m.verify pre (finalize a x) then [.verified] else [.fail .rejected]
    | _ => [.fail .rejected]
  | .inventory => if m.inventory pre then [.inventory] else [.fail .rejected]
  | .checked => if m.history pre then [.checked] else [.fail .rejected]
  | .writeWork => [.writeWork]
  | .writeProof => [.writeProof]
  | .flush => [.flush]
  | .rename => [.rename]
  | .sync => [.sync]
  | .fail e => [.fail e]
  | .reenter id tape => [.reenter id tape]

def interpret (pre : Past) : State β → List Op → State β
  | s,[] => s
  | s,o :: ops => interpret pre (drive s (emit a m pre s.phase o)) ops

def lower (pre : Past) : State β → List Op → List (Event β)
  | _,[] => []
  | s,o :: ops =>
    let es := emit a m pre s.phase o
    es ++ lower pre (drive s es) ops

theorem lower_correct (pre : Past) (s : State β) (ops : List Op) :
    drive s (lower a m pre s ops) = interpret a m pre s ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons o ops ih =>
    rw [lower,interpret]
    exact (List.foldl_append ..).trans (ih _)

def driver : Driver β K α where
  book := m.book
  rows := m.rows
  extra := m.extra
  count := m.count
  block := fun s pre => lower a m pre s (m.code pre)
  work := fun q =>
    match q with
    | .proving t => m.work (.issue (request a m.fsv t))
    | .verifying x => m.work (.replay (finalize a x))
    | _ => fun _ => none
  materialize := fun body => m.exportProof (body.map (finalize a))

def pipeline : Past → State β
  | [] => interpret a m [] initial (m.code [])
  | x :: xs => interpret a m (x :: xs) (pipeline xs) (m.code (x :: xs))

theorem pipeline_eq (pre : Past) : journal (driver a m) pre = pipeline a m pre := by
  induction pre with
  | nil => exact lower_correct a m [] initial _
  | cons x xs ih =>
    rw [journal,ih,pipeline]
    exact lower_correct _ _ _ _ _

theorem app_dispatch (pre : Past) (r : Product β) (endpoint : Digest)
    (got : m.prove pre (request a m.fsv .app) = some (r,some endpoint)) :
    interpret a m pre ⟨.proving .app,[]⟩ [.prove] =
      ⟨.proving (.unrolled r.body),[⟨.app,r,endpoint⟩]⟩ := by
  rw [interpret,emit]
  simp only [got]
  rfl

/-- A second invocation cannot enter between issue and completion, even
when carrying a different batch and input. This includes denied re-entry
in a verifier or while the directory is awaiting publication. -/
theorem deny (pre : Past) (s : State β) (more : List Op) (id : BitVec 64) (w : Words) :
    interpret a m pre s (.reenter id w :: more) = interpret a m pre s more := by
  rw [interpret,emit]
  have eq := reentry s [] [] id w
  exact congrArg (fun x => interpret a m pre x more) eq

/-- Shared public labels need the same external selection. The external
coin may independently determine the host code and scheduling rules. -/
def family {I : Type} (labels : I → L) (jobs : L → Bound C)
    (build : I → App C → Engine β K α) :
    FixedInputs.Family I L (App C) (State β) K α :=
  ⟨labels,fun l => selection (jobs l),fun c i => compile (driver i.reference (build c i.reference))⟩

theorem zero {I : Type} (labels : I → L) (jobs : L → Bound C)
    (build : I → App C → Engine β K α) (coins : Finset I) (e : Nat)
    (valid : Digest → Prop) :
    let f := family labels jobs build
    let v := ReleaseReadback.model valid
    DecisionTransfer.shortfall
      (SwitchCoupling.fixedTicket coins e v key f.caller f.plans f.tag)
      (SwitchCoupling.tableTicket coins e v key f.caller f.plans f.tag) = 0 :=
  (family labels jobs build).shortfall_zero _ _ coins e

theorem visible_iff (q : Phase β) :
    q.exit = .candidate ↔ ∃ x, q.visible = some x := by
  cases q <;> simp [Phase.exit,Phase.visible]
  rename_i e
  cases e <;> simp [Failure.exit]

/-- Trace any candidate to an actual converged loop result, and the
wire constructor applied to that result and this session's program.
There is no candidate constructor for a supplied arbitrary artifact. -/
theorem candidate (v : Seen Request)
    (yes : FixedInputs.status (selection b) (compile (driver b.app m)) v = .candidate) :
    let d := driver b.app m
    let z := (atView d v).state
    ∃ r rs n before child,
      z.frames = r :: rs ∧ Chain rs ∧ frontier rs = .proving r.task ∧
      r.task = .loop n before child ∧
      r.product.machines = 1 ∧ r.product.delegations = 1 ∧
      z.phase.visible = some r.product.body ∧
      (stopped b d).finish v = FixedInputs.install (selection b)
        (m.exportProof (some (finalize b.app r.product.body))) := by
  intro u z
  obtain ⟨safe,h,out⟩ := handoff b u v
  obtain ⟨x,seen⟩ := (visible_iff z.phase).mp (h.symm.trans yes)
  obtain ⟨r,rs,frames,legal,prior,n,prev,child,task,body,shape⟩ := source safe seen
  subst x
  refine ⟨r,rs,n,prev,child,frames,legal,prior,task,shape.1,shape.2,seen,?_⟩
  rw [out,seen]
  rfl

/-- The separate export comparison consumes the native register byte
order, statement first. This theorem derives it from the checked receipt,
without inferring a private tape from a returned statement. -/
theorem export_order {wire : Buf} {f : ReleaseStream.Files} {batch : V33.Guest.Batch}
    {report : ReleaseStream.Report} {widthBits : Nat} (width : 32 ≤ widthBits)
    (fallback : Adapter.Reader) (ok : ReleaseStream.validate wire f batch = some report) :
    f.registers = List.ofFn (outputStatement batch) ++ List.ofFn key ∧
    report.value = List.ofFn key ++ List.ofFn (outputStatement batch) := by
  have inspect := (ReleaseStream.inspect_stream width fallback ok).1
  obtain ⟨_,_,_,_,layout,_⟩ := ReleaseReadback.layout inspect
  have pass := (ReleaseStream.validate_iff.mp ok).1
  have bytes := (ReleaseStream.verified pass).parsed.output
  have eq : f.registers = List.ofFn (outputStatement batch) ++ List.ofFn key := by
    rw [← NC4.Sparse.bytes_words bytes,layout]
    exact V33.Guest.abi_input _ _
  refine ⟨eq,?_⟩
  rw [(ReleaseStream.layout pass).2.1,eq,List.drop_left' List.length_ofFn,
    List.take_left' List.length_ofFn]

/-- An additional local check ties the completed dispatch frames to the
actual HistoryRead observation. Frames are stored newest first here and
in dispatch order on disk. No frame or failed attempt is filtered out. -/
def sameFrames (v : Seen Request) (frames : List Buf) :=
  decide (frames = (atView d v).state.frames.reverse.map (Row.frame b.app.id))

section Return
variable {δ : Type} {rs : List (Chronology.Record Request)}
  {provider : Provider} {o : HistoryRead.Observation δ} {ticket : Reservation.Output δ}
  {hist : ReleaseStream.History} {report : ReleaseStream.Report} {bits : Nat}

/-- Feed the external outcome, never a synthesized replacement, to the
receipt interface. The work and proof labels, App tape and both register
orders are derived. Real data provenance still belongs to the exporter. -/
theorem covered (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : FixedInputs.checkReturn (selection b) (compile (driver b.app m)) rs provider o =
      some (ticket,hist,report))
    (frames : sameFrames b (driver b.app m) (Chronology.seen rs) o.frames = true) :
    let u := driver b.app m
    let v := fixed (stopped b u)
    let p := guestBatch b.site.old b.site.pending
    let z := (atView u v).state
    Chronology.seen rs = v ∧
    o.call.requestId = b.site.pending.number ∧ o.call.proofId = b.app.id ∧
    o.call.workId = b.app.id ∧ o.call.tapeLE = bytesOf b.app.nd ∧
    o.frames = z.frames.reverse.map (Row.frame b.app.id) ∧
    List.Forall₂ (HistoryRead.Launched b.app.id) o.frames.reverse
      (ticket.layers.zip ticket.runs.reverse) ∧
    o.files.registers = List.ofFn (outputStatement p) ++ List.ofFn key ∧
    o.call.core = List.ofFn key ++ List.ofFn (outputStatement p) ∧
    (∃ x, z.phase.visible = some x ∧
      ((stopped b u).finish v).wire = (m.exportProof (some (finalize b.app x))).wire) ∧
    ReleaseCertificate.Capture (FixedInputs.game (selection b) (compile u))
      (FixedInputs.plan (compile u)) bits fallback rs (HistoryRead.fromCore o.call.core) := by
  intro u v p z
  obtain ⟨yes,id,work,proof,_,tape,_,launches,cap⟩ :=
    FixedInputs.checked _ _ width fallback ok
  have stop : Chronology.seen rs = v := FixedInputs.captured_stop _ _ cap
  obtain ⟨row,_,_,_,_,_,_,_,_,_,_,found,out⟩ := candidate b m v yes
  have raw : b.guest.raw = bytesOf b.app.nd := by
    rw [← b.tape,NC4.Sparse.bytes_words b.guest.decoded]
  rw [stop] at frames
  refine ⟨stop,id.trans b.number,proof,work,tape.trans raw,of_decide_eq_true frames,
    launches,?_,?_,⟨row.product.body,found,congrArg NativeReceiptBudget.Machine.Input.wire out⟩,cap⟩
  all_goals
    unfold FixedInputs.checkReturn at ok
    split at ok
    · obtain ⟨_,cpu,_,_,_,_,_,_,_,core,_⟩ := HistoryRead.correspondence width fallback ok
      have accepted := (ReleaseStream.cpu_checked cpu).1
      change ReleaseStream.validate _ o.files (FixedInputs.finish (selection b)
        (compile u) (Chronology.seen rs)).batch = some report at accepted
      rw [FixedInputs.finish_eq] at accepted
      have eq := export_order width fallback accepted
      first | exact eq.1 | exact core.trans eq.2
    · contradiction
end Return

namespace CPU

/-- Compare request, depth and the ordered start batch before every
*observed* read. No equality off that finite path is an input. -/
def scan (other : Sequence.Segment Request) : Seen Request → Bool
  | [] => true
  | _ :: past =>
    decide (askNext d past = other.call past ∧ bill d past = other.plan past) &&
      scan other past

def segment (fs : List (Sequence.Observed.Frame Request)) :=
  Sequence.chain (Sequence.Observed.policy fs) fs.length []

def aligned (fs : List (Sequence.Observed.Frame Request)) :=
  let v := Sequence.Observed.views fs
  scan d (segment fs) v && (askNext d v).isNone && decide (v.length ≤ d.count * 2^64)

private theorem transfer (s : Scenario Request K) (other : Sequence.Segment Request)
    (n : Nat) (v : Seen Request) (calls : (stopped b d).req = s.req)
    (tests : (stopped b d).test = s.test)
    (auth : authentic (other.game s n) v) (ok : scan d other v = true) :
    authentic (stopped b d) v ∧
    Sequence.chronological (bill d) v = Sequence.chronological other.plan v := by
  induction v with
  | nil => exact ⟨trivial,rfl⟩
  | cons x xs ih =>
    obtain ⟨j,y⟩ := x
    obtain ⟨old,k,pick,read⟩ := auth
    obtain ⟨h,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ask,batch⟩ := of_decide_eq_true h
    obtain ⟨before,same⟩ := ih old tail
    refine ⟨⟨before,k,?_,?_⟩,?_⟩
    · rw [← ask_eq,ask]; exact pick
    · rw [calls,mode,tests]; exact read
    · rw [Sequence.chronological,Sequence.chronological,same,batch]

noncomputable def base :=
  Sequence.Physical.model (FixedInputs.template (selection b) (compile d)) d.book

/-- The CPU checker proves authenticity and accounting on its recorded
path. The finite scan checks it against this adaptive program. Neither
caller is required to use the observed turns on alternative tables. -/
theorem measured {det : Bool} {hs : List (Sequence.Observed.Hint Request)}
    {t : Sequence.Observed.Capture} {fs : List (Sequence.Observed.Frame Request)}
    (keys : ∀ j, Sequence.Observed.Hint.search j ∈ hs →
      Worker.Binding j.c (base b d) workers)
    (cpu : Sequence.Observed.validate det hs t = some fs)
    (agree : aligned d fs = true) :
    let u := Sequence.Observed.views fs
    u = fixed (stopped b d) ∧
    Sequence.chronological (bill d) u = Sequence.Observed.bills hs ∧
    t.starts.length = (Sequence.Observed.bills hs).length ∧
    FixedInputs.replay (selection b) (compile d) u =
      ⟨selection b,(atView d u).state,u⟩ := by
  intro u
  have ev := Sequence.Observed.validated keys cpu
  obtain ⟨valid,paid⟩ := ev.observed.compose
  obtain ⟨⟨seen,halt⟩,size⟩ := (by
    simp only [aligned,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at agree
    exact agree : (scan d (segment fs) u = true ∧ askNext d u = none) ∧
      u.length ≤ d.count * 2^64)
  obtain ⟨auth,batches⟩ := transfer b d (base b d) (segment fs) (fs.length * 2^64)
    u rfl rfl valid.1 seen
  have empty : (segment fs).last u = [] :=
    Sequence.closed _ _ ev.clean u valid.2.2
  change Sequence.chronological (segment fs).plan u ++ (segment fs).last u = _ at paid
  rw [empty,List.append_nil] at paid
  rw [ask_eq b] at halt
  exact ⟨full_play _ _ ⟨auth,size,halt⟩,batches.trans paid,ev.exactStarts,simulation b d u⟩

end CPU

namespace Control
open FixedInputs (Exit)
open FixedInputs.Retry (catalog select pass retryWin fail payload)

/-- Small dependency test, not a guest certificate. Incrementing a word
stands for a proof/setup handle. It makes the five successive requests
and the use of the last result directly observable. The worker policy
is the two-search control from FixedInputs. -/
def image : Image := ⟨ByteArray.empty,ByteArray.empty⟩
def job : App Unit := ⟨7,⟨true,true,true,true,()⟩,41,image,[10]⟩
def boot : List Op := [.pending,.load,.enter false]

def publish : List Op :=
  [.prove,.prove,.prove,.prove,.prove,.verify,.verified,.inventory,.checked,
   .writeWork,.writeProof,.flush,.rename]

def code : Past → List Op
  | [] => boot
  | [x] => if x.replies.isEmpty then [.reenter 77 [123]] else publish ++ [.sync]
  | x :: _ :: _ => if x.replies.isEmpty then [.fail .rejected] else publish ++ [.sync]

def engine : Engine Word Unit Unit where
  fsv := ⟨fun _ => image,fun _ x => [x]⟩
  prove := fun _ call =>
    match call.nd with
    | [x] => if call.id = 41 then
        some (⟨x+1,if x = 14 then 1 else 2,1,fun _ => x⟩,some (fun _ => x))
      else none
    | _ => none
  verify := fun _ x => decide (x.id = 41 ∧ x.body = 15)
  inventory := fun _ => true
  history := fun _ => true
  book := catalog
  rows := fun _ => ⟨0,0,Nat.zero_le _,Nat.zero_le _⟩
  extra := fun _ => false
  count := 2
  code := code
  work := fun _ => select
  exportProof := fun x => payload ((x.map (fun a => a.body.toNat)).getD 0)

def test := driver job engine

def playApp (app : App C) (t : Table 0) :=
  let d := driver app engine
  execute d (atHash id (fun _ => false) (NativeSampler.DrawLayout.Paired.tableHash t))
    (d.count * 2^64) []

def log := playApp job

def result (t : Table 0) :=
  let v := log t
  let s := (atView test v).state
  (s.phase.exit,v.length,(issued (bill test) v).length,s.phase.visible.map BitVec.toNat)

def calls (s : State Word) :=
  s.frames.reverse.map fun r =>
    let c := request job engine.fsv r.task
    (c.id.toNat,c.machine,c.nd.map BitVec.toNat,(r.frame job.id).length)

theorem five :
    let s := interpret job engine [] initial (boot ++ publish ++ [.sync])
    calls s = [(41,.unrolledFullUnsigned,[10],40),(41,.unrolledReduced,[11],56),
      (41,.unifiedReduced,[12],56),(41,.unifiedReduced,[13],56),
      (41,.unifiedReduced,[14],56)] ∧ s.phase.visible = some 15 := by
  decide +kernel

theorem branches :
    result pass = (.candidate,3,1,some 15) ∧
    result retryWin = (.candidate,4,2,some 15) ∧
    result fail = (.rejected,2,2,none) ∧
    (atView test (log fail)).state.frames.length = 0 := by
  decide +kernel

def terminal (ops : List Op) := (interpret job engine [] initial ops).phase.visible

theorem controls :
    Tape.unknown.words = none ∧ Tape.absent.words = some [] ∧
    (Tape.json [1,2,3]).words = none ∧ (Tape.json [1,2,3,4]).words = some [0x04030201] ∧
    terminal ([.pending,.load,.enter true] ++ publish) = none ∧
    terminal (boot ++ [.fail .abort,.reenter 42 [10]] ++ boot ++ publish) = none ∧
    terminal (boot ++ [.fail .truncated] ++ publish) = none ∧
    terminal (boot ++ publish.dropLast ++ [.fail .abort,.rename]) = none ∧
    terminal (boot ++ publish ++ [.fail .abort]) = some 15 ∧
    terminal (boot ++ publish ++ [.reenter 42 [0],.sync]) = some 15 := by
  decide +kernel

/-- All oracle tables, independently of these concrete controls. The
guest is a parameter, since the mock image cannot justify admission. -/
theorem actual (t : Table 0) :
    DecisionTransfer.tablePlay 0 (stopped b (driver b.app engine)) t = playApp b.app t :=
  (run_eq b (driver b.app engine) _ (engine.count * 2^64) []).symm

end Control

/-- Reachability at completed segment boundaries. A continuation can
only be entered after the current segment stops with this local view. -/
inductive Reached (d : Driver β K α) : Past → Prop where
  | start : Reached d []
  | next {pre : Past} {stage : Sequence.Stage Request} {u : Seen Request}
      (old : Reached d pre) (pick : nextStage d pre = some stage)
      (halt : stage.part.call u = none) : Reached d (stage.close u :: pre)

private theorem past_cut (stage : Sequence.Segment Request) (h u v : Seen Request)
    (eq : Sequence.cut stage h = .right u v) : stage.call u = none := by
  induction h generalizing v with
  | nil => contradiction
  | cons x xs ih =>
    rw [Sequence.cut] at eq
    cases cut : Sequence.cut stage xs with
    | left w =>
      rw [cut] at eq
      cases c : stage.call w with
      | some => simp [c] at eq
      | none =>
        simp only [c,Sequence.Cut.right.injEq] at eq
        exact eq.1 ▸ c
    | right w tail =>
      rw [cut] at eq
      obtain ⟨rfl,_⟩ := Sequence.Cut.right.inj eq
      exact ih _ cut

theorem reached (n : Nat) (pre : Past) (h : Seen Request) (ok : Reached d pre) :
    ∃ q, Reached d q ∧ (inspect d n pre h).state = journal d q := by
  induction n generalizing pre h with
  | zero => exact ⟨pre,ok,rfl⟩
  | succ n ih =>
    rw [inspect]
    cases pick : nextStage d pre with
    | none => exact ⟨pre,ok,rfl⟩
    | some stage =>
      dsimp only
      cases cut : Sequence.cut stage.part h with
      | right u v => exact ih _ v (.next ok pick (past_cut _ _ _ _ cut))
      | left u =>
        dsimp only
        cases read : stage.part.call u with
        | some => exact ⟨pre,ok,rfl⟩
        | none => exact ih _ [] (.next ok pick read)

/-- End-to-end interpreter specialization. The same input actually
drives the request constructor, handler, verifier and proof export. The
realized prefix is derived here, never supplied by an all-table witness. -/
theorem execution {e : Nat} (t : Table e) :
    let d := driver b.app m
    let s := stopped b d
    let f := atHash s.req (mode s) (NativeSampler.DrawLayout.Paired.tableHash t)
    let h := execute d f (m.count * 2^64) []
    h = DecisionTransfer.tablePlay e s t ∧
    ∃ pre, Reached d pre ∧
      let z := pipeline b.app m pre
      Safe z ∧
      FixedInputs.replay (selection b) (compile d) h = ⟨selection b,z,h⟩ ∧
      FixedInputs.status (selection b) (compile d) h = z.phase.exit ∧
      s.finish h = FixedInputs.install (selection b)
        (m.exportProof (z.phase.visible.map (finalize b.app))) ∧
      ∀ r ∈ z.frames, (request b.app m.fsv r.task).id = b.site.pending.number := by
  intro u s f h
  obtain ⟨pre,path,eq⟩ := reached u u.count [] h .start
  have done : (atView u h).state = pipeline b.app m pre :=
    eq.trans (pipeline_eq _ _ _)
  obtain ⟨safe,status,wire⟩ := handoff b u h
  refine ⟨run_eq b u f _ [],pre,path,?_⟩
  dsimp only
  rw [← done]
  exact ⟨safe,simulation _ _ _,status,wire,fun r _ => (request_id _ _ r.task).trans b.number⟩

/-- Concatenate actual local actions only to identify the spent scope.
The answers that led to these actions remain in the original log. -/
def events : Past → List (Event β)
  | [] => d.block initial []
  | x :: xs => events xs ++ d.block (journal d xs) (x :: xs)

theorem one_scope (pre : Past) :
    once false (events d pre) = some (journal d pre) ∧ once true (events d pre) = none := by
  suffices eq : drive initial (events d pre) = journal d pre from
    ⟨congrArg some eq,spent _⟩
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    rw [events,journal]
    unfold drive at ih ⊢
    rw [List.foldl_append,ih]

/-- Exact proof handoff is stable even if marker sync fails after rename.
This is about a potentially visible pair, not a successful CLI exit. -/
theorem published {s : State β} {x : β} (vis : s.phase.visible = some x)
    (es : List (Event β)) : (drive s es).phase.visible = some x := by
  induction es generalizing s with
  | nil => exact vis
  | cons e es ih =>
    apply ih (s := step s e)
    cases s with
    | mk q fs =>
      change q.visible = some x at vis
      cases q <;> simp only [Phase.visible,reduceCtorEq,Option.some.injEq] at vis
      all_goals subst x; cases e <;> rfl

/-- Link an independently established RV segment on this exact App tape.
Inventory alone does not establish this segment or its instruction bound. -/
theorem guest_run {j : V33.Guest.Exit.Job}
    (program : V33.NativeRoute.Execution.Program b.app.loaded.bin b.app.loaded.text)
    (x : V33.NativeRoute.Execution.Segment b.app.loaded.bin j)
    (input : x.tape = b.app.nd)
    (batch : j.batch = guestBatch b.site.old b.site.pending)
    (limit : V33.Guest.Boot.initSteps + x.n + 31 ≤ b.site.budget) :
    GuestInput.runs b.guest (regs (outputStatement (selection b).batch)) := by
  have run : GuestInput.runs b.guest (regs (outputStatement j.batch)) := by
    have conv (image text : ByteArray) (hi : b.guest.image = image)
        (ht : b.guest.text = text) (pr : V33.NativeRoute.Execution.Program image text)
        (seg : V33.NativeRoute.Execution.Segment image j)
        (tape : seg.tape = b.app.nd)
        (size : V33.Guest.Boot.initSteps + seg.n + 31 ≤ b.site.budget) :
        GuestInput.runs b.guest (regs (outputStatement j.batch)) := by
      subst image text
      apply GuestInput.of_segment b.guest pr seg
      · rw [tape,← b.tape,NC4.Sparse.bytes_words b.guest.decoded]
      · rw [b.limit]; exact size
    exact conv _ _ b.binary b.text program x input limit
  rw [batch] at run
  exact run

theorem CPU.catalog {hs : List (Sequence.Observed.Hint Request)}
    (config : ∀ j, Sequence.Observed.Hint.search j ∈ hs →
      ∃ u w det, j.c = Sequence.Physical.config d.book u w det) :
    ∀ j, Sequence.Observed.Hint.search j ∈ hs → Worker.Binding j.c (CPU.base b d) workers := by
  intro j mem
  obtain ⟨u,w,det,eq⟩ := config j mem
  rw [eq]
  exact Sequence.Physical.binding _ _ _ _ _

#print axioms Tape
#print axioms Tape.words
#print axioms json_exact
#print axioms Config
#print axioms Config.ok
#print axioms Image
#print axioms App
#print axioms Settlement
#print axioms Bound
#print axioms bind
#print axioms selection
#print axioms admission
#print axioms bind_iff
#print axioms Product
#print axioms Task
#print axioms Task.stage
#print axioms Fsv
#print axioms Machine
#print axioms Call
#print axioms request
#print axioms request_id
#print axioms app_request
#print axioms Row
#print axioms Row.frame
#print axioms Failure
#print axioms Phase
#print axioms Event
#print axioms State
#print axioms after
#print axioms Failure.exit
#print axioms move
#print axioms step
#print axioms initial
#print axioms drive
#print axioms once
#print axioms spent
#print axioms reentry
#print axioms Phase.active
#print axioms Phase.visible
#print axioms Phase.exit
#print axioms failed
#print axioms frontier
#print axioms Chain
#print axioms agrees
#print axioms Safe
#print axioms start
#print axioms step_safe
#print axioms drive_safe
#print axioms source
#print axioms Past
#print axioms Driver
#print axioms journal
#print axioms journal_safe
#print axioms choose
#print axioms nextStage
#print axioms inactive
#print axioms Point
#print axioms inspect
#print axioms refine_chain
#print axioms atView
#print axioms bill
#print axioms askNext
#print axioms execute
#print axioms close
#print axioms compile
#print axioms stopped
#print axioms ready
#print axioms bill_eq
#print axioms ask_eq
#print axioms run_eq
#print axioms simulation
#print axioms handoff
#print axioms all_tables
#print axioms Artifact
#print axioms finalize
#print axioms Op
#print axioms Active
#print axioms Engine
#print axioms emit
#print axioms interpret
#print axioms lower
#print axioms lower_correct
#print axioms driver
#print axioms pipeline
#print axioms pipeline_eq
#print axioms app_dispatch
#print axioms deny
#print axioms family
#print axioms zero
#print axioms visible_iff
#print axioms candidate
#print axioms export_order
#print axioms sameFrames
#print axioms covered
#print axioms CPU.scan
#print axioms CPU.segment
#print axioms CPU.aligned
#print axioms CPU.base
#print axioms CPU.measured
#print axioms Control.image
#print axioms Control.job
#print axioms Control.boot
#print axioms Control.publish
#print axioms Control.code
#print axioms Control.engine
#print axioms Control.test
#print axioms Control.playApp
#print axioms Control.log
#print axioms Control.result
#print axioms Control.calls
#print axioms Control.five
#print axioms Control.branches
#print axioms Control.terminal
#print axioms Control.controls
#print axioms Control.actual
#print axioms Reached
#print axioms reached
#print axioms execution
#print axioms events
#print axioms one_scope
#print axioms published
#print axioms guest_run
#print axioms CPU.catalog
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.FixedExecution
