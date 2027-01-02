import NativeWorkReducedLog
import NativeWorkAppDensePhysicalStream
import NativeWorkAppWitness
import NativeWorkActionReadback
import NativeWorkReducedContinuation
import NativeWorkAppDenseWhir

/-!
FF09 v33. Replay of a recorded standalone component, Lean 4.35.0.
Source revision bf7d2f0e91e5486c64325828ecd23bf735b0e6df.

cpu_execution_prover/src/jobs/baby_bear/standalone_replay.rs
  input, Reader, check, prove_component and verify_component.
verifier_common/src/gkr/mod.rs and lib.rs
  make_initial_transcript and verify_impl.
verifier/src/generated/inits_and_teardowns/native140/{mod,constants,gkr}.rs
  eight tops, one memory cap, no setup or witness, two permutation products.
full_statement_verifier/src/{program_proof,unrolled_proof_statement}.rs
  ordered concatenation, charged regions and the separate I/T count.

There are three different indices. The fixture's product and cap index is
6 in the eleven application entries. Its standalone sequence number is 0.
A reduced reader's absolute component ordinal is the number of preceding
machine calls plus the local sequence. We compute it from the parent.

The plain replay needs no host, policy, submission or CPU return witness.
Parent replay consumes the four machine regions up to the I/T count and
all its calls, leaving the actual suffix untouched. The optional complete
reader comparison uses separately supplied frames and CPU inventory.
Any auxiliary packets in that comparison are deterministic replay values.
They must never be submitted as observations of a guest or host process.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.Recorded

open NativeChain
open NC4.Sidecar (Words Word Walk stream run_complete)
open NC4.Sparse (wordsOf bytesOf)
open V33.Guest (Buf)
open V33.NativeRoute.Settlement (cache)
open RetainedEpilogue (atWord requireOK)
open RetainedEpilogue.Counted (Call explicit_stream)
open RetainedEpilogue.Unified
open Ledger.NativeAdaptiveOracle.WorkStops
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open OpeningTrace (Frame)
open LogReadback (Files payload)

attribute [local irreducible] Blake.hashes Statement.hash V33.Pinned.digest
  V33.Pinned.imageHash V33.Pinned.Unrolled.words V33.Pinned.Bridge.words
  V33.Pinned.Unified.words

/-! ### Per-directory check

Slot is the independently supplied producer input. There is no proof
length, successful return, component ordinal, offset or log oracle here.
Files is exactly the six raw buffers plus the observed completion file.
A caller must keep non-returning attempts, including absent files.
-/

structure Slot where
  seq : Nat
  challenges : Words
  tops : Words
  memory : Words
  products : Words

structure Item where
  slot : Slot
  files : Files

def Slot.answer (s : Slot) : Piece := factors s.tops s.memory s.products

/-- Each request has an absolute word cursor within this component,
a weight flag, a claim and a possibly zero weight. DenseWhir checks
the actual requests. These additional checks follow the Rust recorder. -/
def requestsOK (cs : Words) : Bool :=
  decide (cs.length = (342+23)*14 ∧ cs[0]? = some 330 ∧ cs[342*14]? = some 9296) &&
  (List.range (342+23)).all fun i =>
    decide (cs[14*i+1]? = some (if i < 342 then 1 else 0)) &&
    if i = 0 then true else
      match cs[14*(i-1)]?, cs[14*i]? with
      | some a, some b => decide (a.toNat < b.toNat)
      | _, _ => false

def select (i : Nat) (a : Item) : Option Standalone :=
  if a.slot.seq = i ∧ a.files.complete = some [] then LogReadback.extract a.files else none

def table (xs : List Item) (i : Nat) : Option Standalone :=
  xs[i]?.bind (select i)

def reader (xs : List Item) : Code := Continuation.code (table xs)

/-- No source padding or trailing-byte recovery. The input to this
test can be the parent's actual slice, independently of proof.le32. -/
def agrees (a : Item) (e ws : Words) : Prop :=
  a.files.proof = bytesOf ws ∧ a.slot.challenges = e ∧
  e.length = 42 ∧ e.all canonical = true ∧
  a.slot.tops = ws.take 8 ∧ a.slot.tops.length = 8 ∧
  a.slot.memory = (ws.drop 8).take 128 ∧ a.slot.memory.length = 128 ∧
  a.slot.products = itEvals ws ∧ a.slot.products.length = 192 ∧
  a.slot.products.all canonical = true

instance agreesDecidable (a : Item) (e ws : Words) : Decidable (agrees a e ws) := by
  unfold agrees
  infer_instance

structure Checked where
  log : Standalone
  fold : DenseWhir.Fold

def verify (i : Nat) (a : Item) (e ws : Words) : Option Checked := do
  let z ← select i a
  if agrees a e ws ∧ requestsOK z.calls = true then
    let f ← replayIT z e ws
    if DenseWhir.finished f.s && DenseWhir.matchEvents f.s a.files.starts a.files.events
    then some ⟨z,f⟩ else none
  else none

def component (i : Nat) (a : Item) : Option (Words × Checked) := do
  let ws ← ReleaseStream.le32 a.files.proof
  let result ← verify i a a.slot.challenges ws
  return (ws,result)

structure Valid (i : Nat) (a : Item) (e ws : Words) (v : Checked) : Prop where
  seq : a.slot.seq = i
  complete : a.files.complete = some []
  decoded : LogReadback.extract a.files = some v.log
  agreement : agrees a e ws
  requests : requestsOK v.log.calls = true
  replay : replayIT v.log e ws = some v.fold
  finished : DenseWhir.finished v.fold.s = true
  events : DenseWhir.matchEvents v.fold.s a.files.starts a.files.events = true

variable {i j h : Nat} {a : Item} {xs : List Item} {e ws hdr : Words} {v : Checked}

theorem select_iff {z : Standalone} : select i a = some z ↔
    a.slot.seq = i ∧ a.files.complete = some [] ∧ LogReadback.extract a.files = some z := by
  simp only [select,Option.ite_none_right_eq_some,and_assoc]

theorem verify_iff : verify i a e ws = some v ↔ Valid i a e ws v := by
  unfold verify
  constructor
  · intro ok
    obtain ⟨z,got,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨seq,completion,raw⟩ := select_iff.mp got
    split at next
    · rename_i yes
      obtain ⟨f,run,test⟩ := Option.bind_eq_some_iff.mp next
      split at test
      · rename_i both
        cases Option.some.inj test
        exact ⟨seq,completion,raw,yes.1,yes.2,run,
          (Bool.and_eq_true_iff.mp both).1,(Bool.and_eq_true_iff.mp both).2⟩
      · contradiction
    · contradiction
  · intro p
    refine Option.bind_eq_some_iff.mpr
      ⟨v.log,select_iff.mpr ⟨p.seq,p.complete,p.decoded⟩,?_⟩
    rw [ite_eq_left (show agrees a e ws ∧ requestsOK v.log.calls = true from
      ⟨p.agreement,p.requests⟩)]
    refine Option.bind_eq_some_iff.mpr ⟨v.fold,p.replay,?_⟩
    exact ite_eq_left (Bool.and_eq_true_iff.mpr ⟨p.finished,p.events⟩)

theorem component_iff : component i a = some (ws,v) ↔ Valid i a a.slot.challenges ws v := by
  unfold component
  constructor
  · intro ok
    obtain ⟨t,_,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,pass,eq⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact verify_iff.mp pass
  · intro p
    refine Option.bind_eq_some_iff.mpr ⟨ws,?_,?_⟩
    · rw [p.agreement.1,ReleaseStream.le32_eq,NC4.Sparse.words_bytes]
    exact Option.bind_eq_some_iff.mpr ⟨v,verify_iff.mpr p,rfl⟩

theorem Valid.buffers (p : Valid i a e ws v) :
    v.log.size = ws.length ∧ a.files.requests = bytesOf v.log.calls ∧
    a.files.reads = bytesOf v.log.reads ∧ a.files.actions = bytesOf v.log.actions := by
  obtain ⟨t,proof,size,rest⟩ := LogReadback.extract_iff.mp p.decoded
  have same := congrArg wordsOf (proof.symm.trans p.agreement.1)
  rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes,Option.some.injEq] at same
  subst t
  exact ⟨size,rest⟩

theorem Valid.accepted (p : Valid i a e ws v) :
    DenseWhir.accepted (itView ws) e (itEvals ws) ws v.log.calls v.log.reads v.log.actions
      a.files.starts a.files.events = true := by
  have rep := p.replay
  unfold replayIT at rep
  rw [DenseWhir.accepted,rep]
  exact Bool.and_eq_true_iff.mpr ⟨p.finished,p.events⟩

/-- The checkpoints are derived from the raw request and transcript
checks. Work rows are indexed by occurrence, even for repeated inputs.
No worker observation stream is needed for this part. -/
theorem Valid.layout (p : Valid i a e ws v) :
    v.log.calls.length = 5110 ∧ v.log.calls[0]? = some 330 ∧
    v.log.calls[4788]? = some 9296 ∧
    (∀ n : Nat, n < 365 → v.log.calls[14*n+1]? = some (if n < 342 then 1 else 0)) ∧
    ∃ g rs es, DenseWhir.front (itView ws) e (itEvals ws) ws
        v.log.calls v.log.reads v.log.actions = some g ∧
      g.rest.pos = 9294 ∧ g.rest.tape = ws.drop 9294 ∧
      g.rest.calls = v.log.calls.drop 4788 ∧
      CPU.Bridge.Sequence.EventWire.checkPair a.files.starts a.files.events = some (rs,es) ∧
      rs.length = 36 ∧ es.length = 72 ∧
      ∀ n w, v.fold.s.history.reverse[n]? = some w →
        ∃ r x y, rs[n]? = some r ∧ es[2*n]? = some x ∧ es[2*n+1]? = some y ∧
          DenseWhir.recordOK (w,r,x,y) n = true := by
  have req := p.requests
  unfold requestsOK at req
  obtain ⟨head,steps⟩ := Bool.and_eq_true_iff.mp req
  obtain ⟨len,start,whir⟩ := of_decide_eq_true head
  obtain ⟨g,f,rs,es,front,pos,tape,cs,rep,_,_,_,_,_,_,wire,nr,ne,order⟩ :=
    DenseWhir.coverage p.accepted
  have same : f = v.fold := Option.some.inj (rep.symm.trans p.replay)
  subst f
  refine ⟨len,start,whir,?_,g,rs,es,front,pos,tape,cs,wire,nr,ne,order⟩
  intro n lt
  have step := List.all_eq_true.mp steps n (List.mem_range.mpr lt)
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp step).1

theorem Valid.returned (p : Valid i a e ws v) :
    a.slot.answer = factors (itView ws).tops (itView ws).init (itEvals ws) := by
  obtain ⟨_,_,_,_,tops,_,mem,_,ref,_⟩ := p.agreement
  rw [Slot.answer,tops,mem,ref,itView]

theorem Valid.logged (p : Valid i a e ws v) (loc : xs[i]? = some a) :
    table xs i = some v.log := by
  rw [table,loc,Option.bind_some]
  exact select_iff.mpr ⟨p.seq,p.complete,p.decoded⟩

theorem Valid.walk (p : Valid i a e ws v) (loc : xs[i]? = some a)
    (ext : externalWords hdr = e) :
    Walk cache (itReader (reader xs) hdr i) (ws.map NC4.Sidecar.Event.explicit)
      a.slot.answer := by
  have ok : itOK v.log e ws = true := by rw [itOK,p.replay]; exact p.finished
  have entry : (reader xs).standaloneAt i = some v.log := p.logged loc
  simp only [itReader,entry]
  apply RetainedEpilogue.Unified.read_iff.mpr
  refine ⟨ws,[],p.buffers.1.symm,by rw [List.append_nil],?_⟩
  rw [ext,requireOK,ite_eq_left ok,p.returned]
  exact .done _

/-- In particular, the actual recording for sequence zero can be
checked on its own. No witness for a successful Walk is an input. -/
theorem single (ok : component 0 a = some (ws,v)) :
    (∀ hdr, externalWords hdr = a.slot.challenges → ∀ tail,
      NC4.Sidecar.run cache true (itReader (reader [a]) hdr 0) (ws ++ tail) =
        some ⟨a.slot.answer,ws.map NC4.Sidecar.Event.explicit,tail⟩) ∧
    (∀ i, 1 ≤ i → table [a] i = none) ∧
    v.fold.s.c.tape = [] ∧ v.fold.s.c.calls = [] ∧
    v.fold.s.c.reads = [] ∧ v.fold.s.c.actions = [] ∧
    v.fold.s.c.prior = 173 ∧
    v.fold.s.history.reverse.map DenseWhir.Work.bits = DenseWhir.widths := by
  have p := component_iff.mp ok
  refine ⟨?_,?_,?_⟩
  · intro h he tail
    have run := run_complete (p.walk (xs := [a]) rfl he) true tail
    rw [explicit_stream] at run
    exact run
  · intro k pos
    rw [table,List.getElem?_eq_none (show [a].length ≤ k from pos),Option.bind_none]
  · have done := p.finished
    simp only [DenseWhir.finished,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at done
    obtain ⟨⟨⟨⟨⟨t,c⟩,r⟩,s⟩,n⟩,b⟩ := done
    exact ⟨t,c,r,s,n,b⟩

theorem refused : component i a = none ↔
    ¬ ∃ tape z, Valid i a a.slot.challenges tape z := by
  constructor
  · rintro bad ⟨t,z,ok⟩
    have yes := component_iff.mpr ok
    rw [bad] at yes
    contradiction
  · intro no
    cases eq : component i a with
    | none => rfl
    | some result =>
      obtain ⟨t,z⟩ := result
      exact (no ⟨t,z,component_iff.mp eq⟩).elim


/-! ### The actual isolated recorder input

The memory run has its own starts and events. The product table and
flat cap file are the independent producer inputs used by the recorder.
Only this adapter has the application-specific index 6 and 32-window
bound. No parent call or reduced position is inferred here. -/

structure Producer where
  complete : Option Buf
  owner : Buf
  caps : Buf
  starts : Buf
  events : Buf
  challenge : Buf
  products : Buf

def load (u : Producer) (b : Files) : Option Item := do
  let owner ← ReleaseStream.le32 u.owner
  let caps ← ReleaseStream.le32 u.caps
  let ch ← ReleaseStream.le32 u.challenge
  let products ← ReleaseStream.le32 u.products
  let view ← App.decode owner
  let r ← App.readRun u.starts u.events
  if u.complete.isSome = true ∧ products.length = 11*192 ∧
     Witness.check owner caps = true ∧ Masks.TopOK view.tops = true ∧
     Masks.distinct view.tops = true ∧ App.checkedDraw (App.seed view) r u.starts u.events ch = true
  then some ⟨⟨0,ch,view.tops,Witness.flat caps 6,(products.drop (192*6)).take 192⟩,b⟩
  else none

structure Origin (u : Producer) (b : Files) (a : Item) : Prop where
  files : a.files = b
  completion : u.complete.isSome = true
  seq : a.slot.seq = 0
  challenges : u.challenge = bytesOf a.slot.challenges
  width : a.slot.challenges.length = 42
  fields : a.slot.challenges.all canonical = true
  top : Masks.TopOK a.slot.tops = true
  distinct : Masks.distinct a.slot.tops = true
  products : ∃ ps : Words, u.products = bytesOf ps ∧ ps.length = 2112 ∧
    a.slot.products = (ps.drop (192*6)).take 192
  memory : ∃ owner caps view run, u.owner = bytesOf owner ∧ u.caps = bytesOf caps ∧
    App.decode owner = some view ∧ Witness.check owner caps = true ∧
    caps.length = 3085 ∧ Witness.owner caps = owner ∧
    view.tops = a.slot.tops ∧ view.init = a.slot.memory ∧ a.slot.memory = Witness.flat caps 6 ∧
    App.readRun u.starts u.events = some run ∧
    App.checkedDraw (App.seed view) run u.starts u.events a.slot.challenges = true ∧
    Blake.hashes.hash (Witness.fresh (Witness.flat caps) view.tops) = App.seed view

variable {u : Producer} {b : Files}

theorem loaded (ok : load u b = some a) : Origin u b a := by
  simp only [load,ReleaseStream.le32_eq,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨ow,ho,cs,hc,ch,he,ps,hp,view,dec,r,read,test⟩ := ok
  split at test
  · rename_i good
    obtain ⟨flag,len,wit,top,diff,draw⟩ := good
    cases Option.some.inj test
    obtain ⟨size,_,tail,_⟩ := Witness.exact_file wit
    have init : view.init = Witness.flat cs 6 :=
      congrArg View.init (Witness.slots wit dec)
    obtain ⟨width,fields,_⟩ := App.tower_words draw
    exact ⟨rfl,flag,rfl,(NC4.Sparse.bytes_words he).symm,width,fields,top,diff,
      ⟨ps,(NC4.Sparse.bytes_words hp).symm,len,rfl⟩,
      ow,cs,view,r,(NC4.Sparse.bytes_words ho).symm,(NC4.Sparse.bytes_words hc).symm,
      dec,wit,size,tail,rfl,init,rfl,read,draw,(Witness.recovered wit dec).1⟩
  · contradiction

def fixture (u : Producer) (b : Files) : Option (Item × Words × Checked) := do
  let a ← load u b
  let res ← component 0 a
  return (a,res)

theorem fixture_iff : fixture u b = some (a,ws,v) ↔
    load u b = some a ∧ component 0 a = some (ws,v) := by
  unfold fixture
  constructor
  · intro ok
    obtain ⟨x,source,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨p,read,eq⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨source,read⟩
  · rintro ⟨source,pass⟩
    refine Option.bind_eq_some_iff.mpr ⟨a,source,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨(ws,v),pass,rfl⟩

/-- The stripped view has the same two fields used by the generated
standalone replay. No equality of unrelated machine views is needed. -/
private theorem stripped (x : View) (e ref t cs rs acts : Words) :
    DenseWhir.replay (⟨x.tops,x.init,[],[],[]⟩ : View) e ref t cs rs acts =
    DenseWhir.replay x e ref t cs rs acts := rfl

theorem recorded (ok : fixture u b = some (a,ws,v)) :
    Origin u b a ∧ Valid 0 a a.slot.challenges ws v ∧
    (∀ hdr, externalWords hdr = a.slot.challenges → ∀ suffix,
      NC4.Sidecar.run cache true (itReader (reader [a]) hdr 0) (ws ++ suffix) =
        some ⟨a.slot.answer,ws.map NC4.Sidecar.Event.explicit,suffix⟩) ∧
    ∃ owner view run, u.owner = bytesOf owner ∧ App.decode owner = some view ∧
      App.readRun u.starts u.events = some run ∧
      App.checkedDraw (App.seed view) run u.starts u.events a.slot.challenges = true ∧
      DenseWhir.replay view a.slot.challenges a.slot.products ws
        v.log.calls v.log.reads v.log.actions = some v.fold ∧
      DenseWhir.registered owner a.slot.challenges a.slot.products ws
        v.log.calls v.log.reads v.log.actions u.starts u.events b.starts b.events = true := by
  obtain ⟨src,cmp⟩ := fixture_iff.mp ok
  have origin := loaded src
  have valid := component_iff.mp cmp
  obtain ⟨ow,_,view,r,ho,_,dec,_,_,_,top,mem,_,read,draw,_⟩ := origin.memory
  obtain ⟨_,_,_,_,ht,_,hm,_,hp,_⟩ := valid.agreement
  have rep := valid.replay
  rw [replayIT,itView,← ht,← hm,← hp,← top,← mem,stripped] at rep
  refine ⟨origin,valid,(single cmp).1,ow,view,r,ho,dec,read,draw,rep,?_⟩
  have high := origin.top
  rw [← top] at high
  have linked := valid.events
  rw [origin.files] at linked
  rw [DenseWhir.registered,dec,read]
  simp only [Bool.and_eq_true,DenseWhir.accepted,rep]
  exact ⟨⟨high,draw⟩,valid.finished,linked⟩

/-! ### A variable-length reduced input up to the end of I/T

The trusted producer bank consists of setup caps, registers and the
earlier external challenge. No RV state or exit record is constructed.
This path can run even when later delegation and return evidence is absent.
-/

structure Bank where
  caps : Words
  registers : Words
  challenges : Words

def Bank.words (k : Bank) := k.caps ++ k.registers ++ k.challenges
def Bank.bankHeader (k : Bank) := k.caps.drop 384 ++ k.registers ++ k.challenges

def Bank.valid (k : Bank) : Prop :=
  k.caps.length = 512 ∧ k.registers.length = 99 ∧
  V33.Pinned.Anchors.endWords (atWord k.registers 96) k.caps = OpeningTrace.target 0 ∧
  atWord k.registers 0 = 0 ∧ k.challenges.length = 42 ∧ k.challenges.all canonical = true

instance bankDecidable (k : Bank) : Decidable k.valid := by
  unfold Bank.valid
  infer_instance

variable {k : Bank}

theorem Bank.external (p : k.valid) : externalWords k.bankHeader = k.challenges := by
  have len : (k.caps.drop 384 ++ k.registers).length = 227 := by
    rw [List.length_append,List.length_drop,p.1,p.2.1]
  rw [externalWords,Bank.bankHeader,List.drop_left' len]
  exact List.take_of_length_le p.2.2.2.2.1.le

def Bank.machineAt (k : Bank) (xs : List Item) (kind : Kind) (n : Nat) :
    RetainedEpilogue.Counted.Step Piece :=
  fun _ _ => machine (reader xs) k.bankHeader kind ((k.caps.drop (128*n)).take 128)

def Bank.standalone (k : Bank) (xs : List Item) : RetainedEpilogue.Counted.Step Piece :=
  fun n _ => itReader (reader xs) k.bankHeader n

structure Portion where
  add : Calls
  jump : Calls
  shift : Calls
  mem : Calls
  it : Calls
  rest : Words

def Portion.machines (p : Portion) := p.add.length + p.jump.length + p.shift.length + p.mem.length
def Portion.ordered (p : Portion) := p.add ++ p.jump ++ p.shift ++ p.mem ++ p.it

def lead (k : Bank) (p : Portion) : Words :=
  k.words ++ OpeningTrace.block (blocks p.add) ++ OpeningTrace.block (blocks p.jump) ++
    OpeningTrace.block (blocks p.shift) ++ OpeningTrace.block (blocks p.mem) ++
    [BitVec.ofNat 32 p.it.length]

def before (k : Bank) (p : Portion) (i : Nat) : Words :=
  lead k p ++ ((blocks p.it).take i).flatten

def later (p : Portion) (i : Nat) : Words :=
  ((blocks p.it).drop (i+1)).flatten ++ p.rest

def cursor (k : Bank) (p : Portion) (i : Nat) := (bytesOf (before k p i)).length

/-- Four generated variable-length continuations, then the native
counted I/T reader. In particular no caller-supplied cursor is used. -/
def consume (k : Bank) (xs : List Item) (ws : Words) : Option Portion := do
  let a ← region (k.machineAt xs .add_sub_lui_auipc_mop 0) false 0 ws
  let j ← region (k.machineAt xs .jump_branch_slt 1) false a.total a.rest
  let s ← region (k.machineAt xs .shift_binop 2) false j.total j.rest
  let m ← region (k.machineAt xs .mem_word_only 3) false s.total s.rest
  let t ← region (k.standalone xs) true m.total m.rest
  return ⟨a.calls,j.calls,s.calls,m.calls,t.calls,t.rest⟩

def increasing (cs : Calls) : Bool :=
  let ts := cs.flatMap fun x => x.after.tops
  decide (ts.Pairwise (fun a b => a.toNat < b.toNat)) &&
    ts.all (fun x => decide (x.toNat < 64))

def line (xs : List Item) (e : Words) (cs : Calls) (i : Nat) : Bool :=
  match xs[i]?, cs[i]? with
  | some a, some x => (verify i a e (payload x)).isSome
  | _, _ => false

def rows (xs : List Item) (e : Words) (cs : Calls) :=
  decide (xs.length = cs.length) && increasing cs &&
    (List.range cs.length).all (line xs e cs)

def parent (k : Bank) (xs : List Item) (raw : Buf) : Option Portion := do
  let ws ← ReleaseStream.le32 raw
  if k.valid ∧ ws.take k.words.length = k.words then
    let p ← consume k xs (ws.drop k.words.length)
    if rows xs k.challenges p.it then some p else none
  else none


variable {p : Portion} {raw : Buf} {x : Call Piece} {cs : Calls}

structure Regions (k : Bank) (xs : List Item) (p : Portion) : Prop where
  add : Walks (k.machineAt xs .add_sub_lui_auipc_mop 0) p.add
  jump : Walks (k.machineAt xs .jump_branch_slt 1) p.jump
  shift : Walks (k.machineAt xs .shift_binop 2) p.shift
  mem : Walks (k.machineAt xs .mem_word_only 3) p.mem
  it : Walks (k.standalone xs) p.it
  count : 0 < p.it.length ∧ p.it.length ≤ 8
  charged : p.machines + p.it.length ≤ 4095

theorem consumed (ok : consume k xs ws = some p) :
    Regions k xs p ∧ k.words ++ ws = lead k p ++ ((blocks p.it).flatten ++ p.rest) := by
  unfold consume at ok
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨j,hj,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨s,hs,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨m,hm,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨t,ht,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj ret
  have A := region_sound ha
  have J := region_sound hj
  have S := region_sound hs
  have M := region_sound hm
  have T := region_sound ht
  refine ⟨⟨A.series,J.series,S.series,M.series,T.series,T.windows rfl,?_⟩,?_⟩
  · have bound := T.bound
    rw [T.count,M.count,S.count,J.count,A.count,Nat.zero_add] at bound
    exact bound
  · have n : (blocks t.calls).length = t.calls.length := by rw [blocks,List.length_map]
    simp only [lead,A.source,J.source,S.source,M.source,T.source,OpeningTrace.block,
      n,List.append_assoc,List.cons_append,List.nil_append]

structure BatchOK (xs : List Item) (e : Words) (cs : Calls) : Prop where
  count : xs.length = cs.length
  sorted : (cs.flatMap fun x => x.after.tops).Pairwise (fun a b => a.toNat < b.toNat)
  bounds : ∀ w ∈ (cs.flatMap fun x => x.after.tops), w.toNat < 64
  every : ∀ (i : Nat) x, cs[i]? = some x →
    ∃ a v, xs[i]? = some a ∧ Valid i a e (payload x) v

theorem rows_iff : rows xs e cs = true ↔ BatchOK xs e cs := by
  simp only [rows,increasing,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨⟨size,sorted,upper⟩,all⟩
    refine ⟨size,sorted,upper,?_⟩
    intro n x loc
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp loc
    have pass := all n lt
    have atN : n < xs.length := by omega
    rw [line,List.getElem?_eq_getElem atN,loc] at pass
    obtain ⟨v,verified⟩ := Option.isSome_iff_exists.mp pass
    exact ⟨_,v,List.getElem?_eq_getElem atN,verify_iff.mp verified⟩
  · intro b
    refine ⟨⟨b.count,b.sorted,b.bounds⟩,?_⟩
    intro n lt
    have loc := List.getElem?_eq_getElem lt
    obtain ⟨a,v,atA,valid⟩ := b.every n _ loc
    rw [line,atA,loc]
    exact Option.isSome_iff_exists.mpr ⟨v,verify_iff.mpr valid⟩

theorem BatchOK.at_item (b : BatchOK xs e cs) (loc : xs[i]? = some a) :
    a.slot.seq = i ∧ ∃ x v, cs[i]? = some x ∧ Valid i a e (payload x) v ∧
      component i a = some (payload x,v) ∧ table xs i = some v.log := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp loc
  rw [b.count] at lt
  have get := List.getElem?_eq_getElem lt
  obtain ⟨y,z,pos,valid⟩ := b.every i _ get
  have eq := Option.some.inj (pos.symm.trans loc)
  subst y
  refine ⟨valid.seq,_,z,get,valid,component_iff.mpr ?_,valid.logged loc⟩
  rw [valid.agreement.2.1]
  exact valid

theorem BatchOK.exact_domain (b : BatchOK xs e cs) (i : Nat) :
    (∃ z, table xs i = some z) ↔ i < cs.length := by
  constructor
  · rintro ⟨z,got⟩
    obtain ⟨a,atA,_⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp atA
    rwa [b.count] at lt
  · intro lt
    obtain ⟨_,v,loc,p⟩ := b.every i _ (List.getElem?_eq_getElem lt)
    exact ⟨v.log,p.logged loc⟩

structure ParsedPrefix (k : Bank) (xs : List Item) (raw : Buf) (p : Portion) : Prop where
  bank : k.valid
  regions : Regions k xs p
  batch : BatchOK xs k.challenges p.it
  bytes : raw = bytesOf (lead k p ++ ((blocks p.it).flatten ++ p.rest))

theorem parsed (ok : parent k xs raw = some p) : ParsedPrefix k xs raw p := by
  unfold parent at ok
  obtain ⟨ws,dec,more⟩ := Option.bind_eq_some_iff.mp ok
  split at more
  · rename_i pass
    obtain ⟨out,step,last⟩ := Option.bind_eq_some_iff.mp more
    split at last
    · rename_i yes
      cases Option.some.inj last
      obtain ⟨reg,eq⟩ := consumed step
      have whole : k.words ++ ws.drop k.words.length = ws :=
        (congrArg (fun t : Words => t ++ ws.drop k.words.length) pass.2.symm).trans
          (List.take_append_drop k.words.length ws)
      rw [whole] at eq
      rw [ReleaseStream.le32_eq] at dec
      exact ⟨pass.1,reg,rows_iff.mp yes,(NC4.Sparse.bytes_words dec).symm.trans
        (congrArg bytesOf eq)⟩
    · contradiction
  · contradiction

private theorem concat (l r : Words) : bytesOf (l ++ r) = bytesOf l ++ bytesOf r :=
  List.flatMap_append

private theorem width (t : Words) : (bytesOf t).length = 4*t.length := by
  induction t with
  | nil => rfl
  | cons w t ih =>
    change (NC4.Sparse.le w ++ bytesOf t).length = _
    rw [List.length_append,show (NC4.Sparse.le w).length = 4 from rfl,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem partition (ok : ParsedPrefix k xs raw p) (loc : p.it[i]? = some x) :
    raw = bytesOf (before k p i) ++ (bytesOf (payload x) ++ bytesOf (later p i)) ∧
    cursor k p (i+1) = cursor k p i + (bytesOf (payload x)).length ∧
    p.ordered[p.machines+i]? = some x := by
  have hit : (blocks p.it)[i]? = some (payload x) := by
    rw [blocks,List.getElem?_map,loc,Option.map_some,payload]
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have decomp : blocks p.it =
      (blocks p.it).take i ++ payload x :: (blocks p.it).drop (i+1) := by
    rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have flat := congrArg List.flatten decomp
  rw [List.flatten_append,List.flatten_cons] at flat
  have cut : lead k p ++ ((blocks p.it).flatten ++ p.rest) =
      before k p i ++ (payload x ++ later p i) := by
    rw [flat]
    simp only [before,later,List.append_assoc]
  have next : before k p (i+1) = before k p i ++ payload x := by
    rw [before,before,List.take_add_one,hit,Option.toList_some,List.flatten_append,
      List.flatten_singleton,List.append_assoc]
  refine ⟨?_,?_,?_⟩
  · rw [ok.bytes,cut,concat,concat (payload x)]
  · rw [cursor,cursor,next,concat (before k p i),List.length_append]
  · let m := p.add ++ p.jump ++ p.shift ++ p.mem
    have n : m.length = p.machines := by simp only [m,Portion.machines,List.length_append]
    change (m ++ p.it)[p.machines+i]? = _
    rw [List.getElem?_append_right (by omega),n,Nat.add_sub_cancel_left,loc]

/-- Determinism equates both the result and the complete event sequence.
It does not identify the physical emitter of either byte string. -/
theorem same_call (valid : Valid i a e (payload x) v) (loc : xs[i]? = some a)
    (ext : externalWords hdr = e)
    (walk : Walk cache (itReader (reader xs) hdr i) x.events x.after) :
    x.after = a.slot.answer ∧ x.events = (payload x).map NC4.Sidecar.Event.explicit := by
  have first := run_complete walk true []
  have second := run_complete (valid.walk loc ext) true []
  rw [explicit_stream] at second
  have eq := Option.some.inj (first.symm.trans second)
  exact ⟨congrArg (fun r : NC4.Sidecar.Receipt Piece => r.answer) eq,congrArg (fun r : NC4.Sidecar.Receipt Piece => r.events) eq⟩

/-- This conclusion uses original parent bytes, not a supplied marker
or a substring search. It includes the exact suffix in the run result. -/
structure ReadAt (k : Bank) (xs : List Item) (raw : Buf) (p : Portion)
    (i : Nat) (a : Item) (x : Call Piece) (v : Checked) : Prop where
  item : xs[i]? = some a
  call : p.it[i]? = some x
  slot : p.ordered[p.machines+i]? = some x
  index : x.index = i
  checked : Valid i a k.challenges (payload x) v
  isolated : component i a = some (payload x,v)
  bytes : raw = bytesOf (before k p i) ++ (a.files.proof ++ bytesOf (later p i))
  atCursor : (raw.drop (cursor k p i)).take a.files.proof.length = a.files.proof
  next : cursor k p (i+1) = cursor k p i + a.files.proof.length
  size : a.files.proof.length = 4*v.log.size
  positive : cursor k p i < cursor k p (i+1)
  result : x.after = a.slot.answer
  events : x.events = (payload x).map NC4.Sidecar.Event.explicit
  step : NC4.Sidecar.run cache true (itReader (reader xs) k.bankHeader i)
    (payload x ++ later p i) = some ⟨a.slot.answer,x.events,later p i⟩

theorem read_at (ok : ParsedPrefix k xs raw p) (loc : p.it[i]? = some x) :
    ∃ a v, ReadAt k xs raw p i a x v := by
  obtain ⟨a,v,found,valid⟩ := ok.batch.every i x loc
  obtain ⟨bs,next,slot⟩ := partition ok loc
  obtain ⟨_,seq⟩ := ok.regions.it
  obtain ⟨idx,walk⟩ := call_index seq loc
  rw [Nat.zero_add] at idx
  rw [idx] at walk
  have w : Walk cache (itReader (reader xs) k.bankHeader i) x.events x.after := walk
  obtain ⟨out,events⟩ := same_call valid found (Bank.external ok.bank) w
  have proof := valid.agreement.1
  have size : a.files.proof.length = 4*v.log.size := by
    rw [proof,width,valid.buffers.1]
  have n : ((payload x).take 8).length = 8 := by
    rw [← valid.agreement.2.2.2.2.1]
    exact valid.agreement.2.2.2.2.2.1
  rw [List.length_take] at n
  rw [← proof] at bs next
  refine ⟨a,v,found,loc,slot,idx,valid,component_iff.mpr ?_,bs,?_,next,size,?_,out,events,?_⟩
  · rw [valid.agreement.2.1]
    exact valid
  · rw [bs,cursor,List.drop_left,List.take_left]
  · have extent := valid.buffers.1
    omega
  · have run := run_complete w true (later p i)
    rw [out] at run
    exact run

/-- Specialization for a single recorded directory. Extra I/T entries
in the parent cannot be silently skipped. -/
theorem one (ok : parent k [a] raw = some p) :
    p.it.length = 1 ∧ ∃ x v, ReadAt k [a] raw p 0 a x v := by
  have pr := parsed ok
  have len : p.it.length = 1 := pr.batch.count.symm
  have lt : 0 < p.it.length := by omega
  obtain ⟨b,v,hit⟩ := read_at pr (List.getElem?_eq_getElem lt)
  have eq : a = b := Option.some.inj hit.item
  subst b
  exact ⟨len,_,v,hit⟩


/-! ### Extension to the existing full reader

This paragraph concerns an actual supplied Frame. Its call, image and
delivery still have to be obtained independently. A successful parse
exhibits the suffix at which the first delegation count was reached.
-/

variable {f g : Frame} {q : Readout} {d : CPU.Matches.Capture Words}

def bankOf (g : Frame) (e : Words) : Bank :=
  ⟨g.call.result.caps,g.call.result.registers,e⟩

def portionOf (q : Readout) (tail : Words) : Portion :=
  ⟨q.body.add,q.body.jump,q.body.shift,q.body.mem,q.body.it,tail⟩

theorem aligned_cursor (g : Frame) (q : Readout) (tail : Words) (i : Nat) :
    cursor (bankOf g q.ext) (portionOf q tail) i = LogReadback.offset g q i := by
  simp only [cursor,before,lead,portionOf,bankOf,Bank.words,LogReadback.offset,
    LogReadback.beforeWords,LogReadback.preceding,Readout.cuts,blocks,List.length_map]

theorem extension (rd : parse (reader xs) g ws = some q)
    (good : rows xs q.ext q.body.it = true) :
    ∃ tail, parent (bankOf g q.ext) xs (bytesOf ws) = some (portionOf q tail) ∧
      tail = LogReadback.following q := by
  unfold parse at rd
  obtain ⟨⟨e,rest⟩,head,mid⟩ := Option.bind_eq_some_iff.mp rd
  obtain ⟨⟨body,afterBody⟩,sixOK,last⟩ := Option.bind_eq_some_iff.mp mid
  obtain ⟨z,endOK,ret⟩ := Option.bind_eq_some_iff.mp last
  cases Option.some.inj ret
  change six (reader xs) g e rest = some (body,afterBody) at sixOK
  have H := begin_sound head
  have bank : (bankOf g e).valid :=
    ⟨H.caps,H.bank,H.programWords,H.zero,H.width,H.fields⟩
  have decomp : ws = (bankOf g e).words ++ rest := by
    change ws = (g.call.result.caps ++ g.call.result.registers ++ e) ++ rest
    rw [List.append_assoc]
    exact H.tape
  unfold six at sixOK
  obtain ⟨a,ha,more⟩ := Option.bind_eq_some_iff.mp sixOK
  obtain ⟨j,hj,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨s,hs,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨m,hm,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨t,ht,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨b,hb,eq⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨eb,er⟩ := Prod.mk.inj (Option.some.inj eq)
  subst body
  subst afterBody
  let out : Readout := ⟨e,⟨a.calls,j.calls,s.calls,m.calls,t.calls,b.calls⟩,z⟩
  have first : consume (bankOf g e) xs rest = some (portionOf out t.rest) := by
    unfold consume
    refine Option.bind_eq_some_iff.mpr ⟨a,ha,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨j,hj,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨s,hs,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨m,hm,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨t,ht,rfl⟩
  refine ⟨t.rest,?_,?_⟩
  · change parent (bankOf g e) xs (bytesOf ws) = some (portionOf out t.rest)
    unfold parent
    refine Option.bind_eq_some_iff.mpr
      ⟨ws,by rw [ReleaseStream.le32_eq,NC4.Sparse.words_bytes],?_⟩
    have test : (bankOf g e).valid ∧ ws.take (bankOf g e).words.length = (bankOf g e).words :=
      ⟨bank,by rw [decomp,List.take_left]⟩
    rw [ite_eq_left test,decomp,List.drop_left]
    refine Option.bind_eq_some_iff.mpr ⟨_,first,?_⟩
    exact ite_eq_left good
  · have suffix := (region_sound hb).source
    have finish : b.rest = z.source := (ending_sound endOK).1
    rw [finish] at suffix
    exact suffix

/-- The only additional comparison at this stage uses the existing
CPU result table, cap sequences and nonce for each occurrence. -/
def producerRow (q : Readout) (d : CPU.Matches.Capture Words) (i : Nat) : Bool :=
  match q.body.it[i]? with
  | none => false
  | some x =>
    decide (d.dispatch.caps.standalone[i]? = some (LogReadback.cosets x.after.memory)) &&
    LogReadback.nonceOK d i (payload x)

def producerOK (q : Readout) (d : CPU.Matches.Capture Words) :=
  LogReadback.inventory q d && (List.range q.body.it.length).all (producerRow q d)

/-! The following annotations are *only* the projected successful
reader steps. The arbitrary label h is deliberately parametric. Even
passing the comparison for every h cannot establish a host identity.
No Host, Capture or execution status is manufactured for inspect. -/

def projection (g : Frame) (q : Readout) (h i : Nat) (a : Item) : LogReadback.Packet :=
  ⟨⟨h,i,q.body.machines+i,LogReadback.offset g q i⟩,a.files,
    ⟨h,i,LogReadback.offset g q (i+1),.returned,some (LogReadback.output a.slot.answer)⟩⟩

def annotations (g : Frame) (q : Readout) (h : Nat) :
    Nat → List Item → List LogReadback.Mark
  | _,[] => []
  | n,a::xs =>
    let r := projection g q h n a
    .enter r.first :: .trace a.files :: .leave r.last :: annotations g q h (n+1) xs

theorem annotations_size (g : Frame) (q : Readout) (h n : Nat) (xs : List Item) :
    (annotations g q h n xs).length = 3*xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    change (annotations g q h (n+1) xs).length + 3 = 3 * (xs.length+1)
    rw [ih,Nat.mul_succ]

theorem annotations_at (g : Frame) (q : Readout) (h n : Nat) (loc : xs[i]? = some a) :
    LogReadback.packetAt (annotations g q h n xs) i = some (projection g q h (n+i) a) := by
  induction xs generalizing n i with
  | nil => simp at loc
  | cons b bs ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at loc
      subst b
      rfl
    | succ i =>
      have tail : bs[i]? = some a := loc
      have rest := ih (n := n+1) (i := i) tail
      rw [show n+i.succ = n+1+i by omega]
      apply LogReadback.packet_iff.mpr
      rw [Nat.mul_succ]
      exact LogReadback.packet_iff.mp rest

theorem projected_at (g : Frame) (q : Readout) (h : Nat) (loc : xs[i]? = some a) :
    LogReadback.packetAt (annotations g q h 0 xs) i = some (projection g q h i a) := by
  have pos := annotations_at g q h 0 loc
  rw [Nat.zero_add] at pos
  exact pos

private theorem live (g : Frame) (q : Readout) (h : Nat) (p : Valid i a e ws v) :
    LogReadback.ready h i (projection g q h i a) :=
  ⟨rfl,rfl,rfl,rfl,rfl,p.complete,rfl⟩

theorem projected_lookup (g : Frame) (q : Readout) (h : Nat)
    (b : BatchOK xs e cs) :
    LogReadback.lookup (annotations g q h 0 xs) h = table xs := by
  funext n
  by_cases lt : n < xs.length
  · have loc := List.getElem?_eq_getElem lt
    obtain ⟨_,_,v,_,valid,_,got⟩ := b.at_item loc
    rw [got]
    exact LogReadback.lookup_iff.mpr ⟨_,projected_at g q h loc,live g q h valid,valid.decoded⟩
  · have le := Nat.le_of_not_lt lt
    rw [table,List.getElem?_eq_none le,Option.bind_none]
    exact LogReadback.outside (annotations_size g q h 0 xs) le

theorem projected_scan (ev : Evidence (reader xs) f g q)
    (b : BatchOK xs q.ext q.body.it) (cpu : producerOK q d = true) (h : Nat) :
    LogReadback.Scanned g q d (annotations g q h 0 xs) h := by
  obtain ⟨inv,all⟩ := Bool.and_eq_true_iff.mp cpu
  refine ⟨by rw [annotations_size,b.count],inv,?_⟩
  intro n lt
  have loc := List.getElem?_eq_getElem lt
  obtain ⟨item,v,atItem,valid⟩ := b.every n _ loc
  have prod := List.all_eq_true.mp all n (List.mem_range.mpr lt)
  rw [producerRow,loc] at prod
  obtain ⟨capOK,nonce⟩ := Bool.and_eq_true_iff.mp prod
  obtain ⟨_,seq⟩ := ev.split.loops.it
  obtain ⟨idx,walk⟩ := call_index seq loc
  rw [Nat.zero_add] at idx
  rw [idx] at walk
  have answer := (same_call valid atItem
    (header_external ev.split.caps ev.split.bank ev.split.width) walk).1
  have trace : LogReadback.verifyFiles q.ext (payload q.body.it[n])
      (projection g q h n item) = true := by
    simp only [LogReadback.verifyFiles,projection,valid.decoded]
    exact valid.accepted
  rw [LogReadback.row,loc,projected_at g q h atItem]
  change LogReadback.linked g q d h n q.body.it[n] (projection g q h n item) = true
  simp only [LogReadback.linked,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨live g q h valid,rfl,rfl,rfl,valid.agreement.1,?_,of_decide_eq_true capOK⟩,
    nonce⟩,trace⟩
  exact congrArg (fun y : Piece => some (LogReadback.output y)) answer.symm

def complete (f g : Frame) (xs : List Item) (d : CPU.Matches.Capture Words) :
    Option Readout := do
  let q ← ReducedReader.check (reader xs) f g
  if rows xs q.ext q.body.it && producerOK q d then some q else none

theorem reduced (rom : Loaded f) (ok : complete f g xs d = some q) :
    Evidence (reader xs) f g q ∧ Continuation.AllMachines (table xs) g q ∧
    parent (bankOf g q.ext) xs f.call.input.tape =
      some (portionOf q (LogReadback.following q)) ∧
    (∀ h, LogReadback.scan g q d (annotations g q h 0 xs) h = true ∧
      LogReadback.lookup (annotations g q h 0 xs) h = table xs ∧
      ∀ (i : Nat) x, q.body.it[i]? = some x →
        ∃ packet z, LogReadback.Occurrence f g q d (annotations g q h 0 xs) h i x packet z) ∧
    (CPU.Matches.stageOK d = true → ∀ l,
      CPU.dispatchOK d.dispatch (CPU.Matches.results d) l = true →
      ∀ (i : Nat) x, q.body.it[i]? = some x → LogReadback.WinnerAt d i x) := by
  unfold complete at ok
  obtain ⟨u,check,last⟩ := Option.bind_eq_some_iff.mp ok
  split at last
  · rename_i test
    have eq := Option.some.inj last
    subst u
    obtain ⟨good,cpu⟩ := Bool.and_eq_true_iff.mp test
    have b := rows_iff.mp good
    have ev := ReducedReader.sound rom check
    have scans := projected_scan ev b cpu
    have localEvents (h : Nat) (i : Nat) (x : Call Piece) (hit : q.body.it[i]? = some x) :
        ∃ p z, LogReadback.Occurrence f g q d (annotations g q h 0 xs) h i x p z := by
      refine LogReadback.occurrence ?_ (scans h) hit
      rw [projected_lookup g q h b]
      exact ev
    refine ⟨ev,Continuation.all_machines ev.split,?_,?_,?_⟩
    · obtain ⟨tail,pr,eq⟩ := extension (parse_iff.mpr ev.split) good
      rw [ev.bytes,← eq]
      exact pr
    · exact fun h => ⟨LogReadback.scan_iff.mpr (scans h),projected_lookup g q h b,
        localEvents h⟩
    · intro stage l dispatch i x hit
      obtain ⟨_,_,obs⟩ := localEvents 0 i x hit
      exact LogReadback.worker obs.observed stage dispatch
  · contradiction


/-- Uniqueness against a *separate* accepted channel. No equality of
log tables, packets, source directories or host observations is a premise.
Only the endpoints and proof bytes are determined here. The independently
recorded requests, reads, actions and work reports still need their checks. -/
theorem forced_endpoints {ms : List LogReadback.Mark}
    (ev : Evidence (reader xs) f g q)
    (batch : BatchOK xs q.ext q.body.it)
    (other : LogReadback.scan g q d ms h = true)
    (hit : q.body.it[i]? = some x) :
    ∃ a packet, xs[i]? = some a ∧ LogReadback.packetAt ms i = some packet ∧
      packet.first = (projection g q h i a).first ∧
      packet.last = (projection g q h i a).last ∧
      packet.files.proof = a.files.proof := by
  obtain ⟨a,v,atA,valid⟩ := batch.every i x hit
  obtain ⟨packet,atP,ok⟩ := LogReadback.present (LogReadback.scan_iff.mp other) hit
  have m := LogReadback.matched ok
  obtain ⟨left,right,enter,leave,status,_,_⟩ := m.live
  obtain ⟨_,series⟩ := ev.split.loops.it
  obtain ⟨index,walk⟩ := call_index series hit
  rw [Nat.zero_add] at index
  rw [index] at walk
  have answer := (same_call valid atA
    (header_external ev.split.caps ev.split.bank ev.split.width) walk).1
  refine ⟨a,packet,atA,atP,?_,?_,m.proof.trans valid.agreement.1.symm⟩
  · change LogReadback.BeginCall.mk packet.first.host packet.first.index
      packet.first.slot packet.first.pos =
      LogReadback.BeginCall.mk h i (q.body.machines+i) (LogReadback.offset g q i)
    rw [left,enter,m.position,m.start]
  · change LogReadback.EndCall.mk packet.last.host packet.last.index packet.last.pos
      packet.last.status packet.last.value =
      LogReadback.EndCall.mk h i (LogReadback.offset g q (i+1))
        .returned (some (LogReadback.output a.slot.answer))
    rw [right,leave,m.stop,status,m.returned,answer]

/-! ### Worker bytes of the same component

Use only ActionReadback's streaming cursor transitions, without its
fixed fixture sizes. No arbitration choice enters the worker check.
All explicit workers, including losers, remain in the decoded stream.
-/

open CPU.Bridge.Sequence
open DenseWorkers (Job)

def measure (a : Item) (ws : Words) (v : Checked) (advances : Buf)
    (chunks : List Buf) : Option ActionReadback.Cursor := do
  let words ← ReleaseStream.le32 advances
  let (js,_) ← DenseJobClock.check v.fold ws a.files.starts a.files.events words
  let out ← chunks.foldlM ActionReadback.push (ActionReadback.boot js)
  if ActionReadback.closed out then some out else none

structure Physical (a : Item) (ws : Words) (v : Checked) (advances bs : Buf)
    (c : ActionReadback.Cursor) (js : List Job) (adv : DenseDrawOrder.Advances)
    (os : List CPU.Bridge.Sequence.Observed.Observation) (job : Job) : Prop where
  wire : ObservationWire.decode bs = some os
  consumed : os.foldlM DenseWorkers.advance (DensePhysicalStream.boot js) = some c.worker
  eof : ObservationWire.finish c.wire = true
  done : DenseWorkers.done c.worker c.wire.count = true
  count : js.length = 36
  keys : js.map Job.key = v.fold.s.history.reverse
  cost : DenseJobClock.total js = c.wire.count
  issued : c.worker.issued = (DenseWorkers.tickets 0 os).length
  allFinished : ((DenseWorkers.tickets 0 os).map Prod.fst).Perm (os.flatMap DenseWorkers.finishedAt)
  noReuse : (os.flatMap DenseWorkers.finishedAt).Nodup
  bytes : advances = bytesOf (adv.flatMap DenseDrawWire.frame)
  draws : adv.length = 77
  timing : adv.map Prod.fst = DenseJobClock.offsets js
  prefixCut : DensePhysicalStream.Cut js job (os.take (DensePhysicalStream.base js 4))
    (DensePhysicalStream.selectOps js 4 job os)
  join : os.take (DensePhysicalStream.joinCount js 4 job) =
    DensePhysicalPrefix.throughJoin (os.take (DensePhysicalStream.base js 4))
      (DensePhysicalStream.selectOps js 4 job os)
  joinTick : DenseDrawReceipt.tick (DenseJobClock.stamps 0 js) 8 =
    DensePhysicalStream.joinCount js 4 job
  reportTick : DenseDrawReceipt.tick (DenseJobClock.stamps 0 js) 9 =
    DensePhysicalStream.joinCount js 4 job + 2
  decisions : DensePhysicalStream.decisions (DensePhysicalStream.boot js) os =
    DensePhysicalStream.decisions (DensePhysicalStream.boot js)
      (os.take (DensePhysicalStream.joinCount js 4 job))
  beforeJoin : DenseDrawOrder.before (DensePhysicalStream.joinCount js 4 job) adv = adv.take 24
  actual : DenseParallelFifth.Physical js os job (os.take (DensePhysicalStream.base js 4))
    (DensePhysicalStream.selectOps js 4 job os) (DenseFramePath.pre (itView ws) a.slot.challenges ws)
  key : DenseDispatch.key (DenseDispatch.input job) (DenseWinners.winner job) =
    DenseFramePath.request (itView ws) a.slot.challenges ws
  low : job.key.lo = ws[9452]?.getD 0
  high : job.key.hi = ws[9453]?.getD 0
  report : ∃ rs es, EventWire.checkPair a.files.starts a.files.events = some (rs,es) ∧
    DenseFrameRecord.Report (itView ws) a.slot.challenges ws rs es job
  policies : ∀ arb : DensePhysicalPrefix.Arbiter, ∃ audit,
    DensePhysicalStream.Trace arb js bs c.wire audit ∧ audit.worker = c.worker

variable {advances : Buf} {chunks : List Buf} {c : ActionReadback.Cursor}

theorem physical (read : component i a = some (ws,v))
    (obs : measure a ws v advances chunks = some c) :
    ∃ js adv os job, Physical a ws v advances chunks.flatten c js adv os job := by
  have rep := (component_iff.mp read).replay
  unfold replayIT at rep
  unfold measure at obs
  obtain ⟨words,raw,more⟩ := Option.bind_eq_some_iff.mp obs
  obtain ⟨⟨js,adv⟩,plan,tail⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨u,run,last⟩ := Option.bind_eq_some_iff.mp tail
  split at last
  · rename_i yes
    have eq := Option.some.inj last
    subst u
    obtain ⟨eof,done⟩ := Bool.and_eq_true_iff.mp yes
    have first : DenseWorkers.Segments js []
        (ActionReadback.boot js).wire (ActionReadback.boot js).worker :=
      DenseWorkers.Segments.start
    have seg := ActionReadback.streamed first run
    rw [List.nil_append] at seg
    obtain ⟨_,keys,len,total,os,dec,clock,_,count,wire⟩ :=
      DenseJobClock.checked plan seg eof done
    obtain ⟨ys,dec',steps,_,issued,_,completeJobs,unique⟩ :=
      DenseWorkers.exact_stream seg eof done
    have same := Option.some.inj (dec'.symm.trans dec)
    subst ys
    change os.foldlM DenseWorkers.advance (DensePhysicalStream.boot js) = some c.worker at steps
    obtain ⟨inputs,_,offsets⟩ := DensePhysicalStream.plan_of_check plan
    obtain ⟨_,verified⟩ := DenseReceived.extract rep
    obtain ⟨job,pre,ops,actual,key,lo,hi,report,_⟩ :=
      DenseParallelFifth.received verified inputs steps done
    obtain ⟨front,body,_⟩ := DensePhysicalStream.canonical steps actual
    have late : 4 < c.worker.sid := by rw [(DenseWorkers.closed done).2.2.1]; decide
    obtain ⟨cut,slice,join,tick,ds,_⟩ := DensePhysicalStream.fifth steps late actual.pos clock
    have beforeJoin := DenseDrawReceipt.earlier clock offsets
    rw [join] at beforeJoin
    rw [ReleaseStream.le32_eq] at raw
    refine ⟨js,adv,os,job,dec,steps,eof,done,len,keys,total,issued,completeJobs,unique,
      ?_,count,offsets,cut,slice,join,tick,ds,beforeJoin,?_,key,lo,hi,report,?_⟩
    · rw [← wire,NC4.Sparse.bytes_words raw]
    · rw [front,body]
      exact actual
    · exact fun arb => DensePhysicalStream.lift_segments arb seg
  · contradiction

/-- The worker check uses the tape selected by the parent, with no
extra job list, component proof, column proof or scheduler argument. -/
def workersAt (k : Bank) (xs : List Item) (raw : Buf) (i : Nat)
    (advances : Buf) (chunks : List Buf) : Option ActionReadback.Cursor := do
  let p ← parent k xs raw
  let a ← xs[i]?
  let x ← p.it[i]?
  let v ← verify i a k.challenges (payload x)
  measure a (payload x) v advances chunks

theorem workers_at (ok : workersAt k xs raw i advances chunks = some c) :
    ∃ p a x v, parent k xs raw = some p ∧ ReadAt k xs raw p i a x v ∧
      ∃ js adv os job, Physical a (payload x) v advances chunks.flatten c js adv os job := by
  unfold workersAt at ok
  obtain ⟨p,pass,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,atA,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨x,atX,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨v,verified,obs⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨b,z,hit⟩ := read_at (parsed pass) atX
  have ea := Option.some.inj (hit.item.symm.trans atA)
  subst b
  have ez := Option.some.inj ((verify_iff.mpr hit.checked).symm.trans verified)
  subst z
  exact ⟨p,a,x,v,pass,hit,physical hit.isolated obs⟩

/-! ### Rejections and unfiltered input lists -/

theorem wrong_slot (loc : xs[i]? = some a)
    (bad : a.slot.seq ≠ i ∨ a.files.complete ≠ some [] ∨
      LogReadback.extract a.files = none ∨ component i a = none) :
    parent k xs raw = none := by
  cases ok : parent k xs raw with
  | none => rfl
  | some p =>
    obtain ⟨seq,x,z,_,valid,cmp,_⟩ := (parsed ok).batch.at_item loc
    rcases bad with no | no | no | no
    · exact (no seq).elim
    · exact (no valid.complete).elim
    · have dec := valid.decoded
      rw [no] at dec
      contradiction
    · rw [no] at cmp
      contradiction

theorem duplicate_slot {a' : Item} (left : xs[i]? = some a) (right : xs[j]? = some a')
    (same : a.slot.seq = a'.slot.seq) (diff : i ≠ j) :
    parent k xs raw = none := by
  cases ok : parent k xs raw with
  | none => rfl
  | some p =>
    have batch := (parsed ok).batch
    exact (diff ((batch.at_item left).1.symm.trans (same.trans (batch.at_item right).1))).elim

theorem excess_or_missing (ran : consume k xs (ws.drop k.words.length) = some p)
    (bytes : ReleaseStream.le32 raw = some ws) (bad : xs.length ≠ p.it.length) :
    parent k xs raw = none := by
  unfold parent
  simp only [Bind.bind,bytes,Option.bind_some]
  split
  · simp only [ran,Option.bind_some]
    exact ite_eq_right (fun good => bad (rows_iff.mp good).count)
  · rfl

theorem refused_step {src : Words} {n : Nat} {prior : Piece}
    (missing : table xs i = none ∨
      ∃ z, table xs i = some z ∧
        (src.length < z.size ∨ itOK z (externalWords k.bankHeader) (src.take z.size) = false)) :
    many (k.standalone xs) (n+1) i prior src = none := by
  apply failed_step
  change NC4.Sidecar.run cache true (itReader (reader xs) k.bankHeader i) src = none
  rcases missing with no | ⟨z,hit,bad⟩
  · have absent : (reader xs).standaloneAt i = none := no
    simp only [itReader,absent,NC4.Sidecar.run]
  · cases t : NC4.Sidecar.run cache true (itReader (reader xs) k.bankHeader i) src with
    | none => rfl
    | some r =>
      obtain ⟨walk,tape⟩ := NC4.Sidecar.run_sound t
      have atZ : (reader xs).standaloneAt i = some z := hit
      simp only [itReader,atZ] at walk
      obtain ⟨w,_,len,es,rest⟩ := RetainedEpilogue.splitRead walk
      have checked := (RetainedEpilogue.splitGuard rest).1
      rw [← NC4.Sidecar.stream_eq,es,stream_cat,explicit_stream,List.append_assoc] at tape
      rcases bad with short | reject
      · rw [tape,List.length_append] at short
        omega
      · rw [tape,List.take_left' len,checked] at reject
        contradiction

/-- Missing, malformed, aborted and repeated records keep their original
indices. None means a missing certificate and carries no verdict about
the physical process. -/
def retain (x : Option (Bank × List Item × Buf)) :=
  (x,x.bind fun t => parent t.1 t.2.1 t.2.2)

theorem retained (xs : List (Option (Bank × List Item × Buf))) (n : Nat) :
    (xs.map retain).map Prod.fst = xs ∧
    (xs.map retain)[n]? = (xs[n]?).map retain ∧ (xs.map retain).length = xs.length := by
  refine ⟨?_,by rw [List.getElem?_map],by rw [List.length_map]⟩
  rw [List.map_map]
  change xs.map id = xs
  exact List.map_id xs


/-! ### Test the actual isolated slot at a reduced parent

This is a conditional *comparison*. The recorder files only pin the
first standalone sequence of the isolated application. The remaining
directories, if any, stay in their supplied order. A different parent
challenge already rules out using this directory at that occurrence.
-/

def compareFirst (u : Producer) (b : Files) (k : Bank) (raw : Buf)
    (others : List Item) : Option (Item × Portion) := do
  let first ← load u b
  let pr ← parent k (first :: others) raw
  return (first,pr)

theorem compared (ok : compareFirst u b k raw xs = some (a,p)) :
    Origin u b a ∧ parent k (a::xs) raw = some p ∧
    a.slot.challenges = k.challenges ∧ p.it.length = xs.length+1 ∧
    ∃ x v, ReadAt k (a::xs) raw p 0 a x v ∧
      fixture u b = some (a,payload x,v) ∧
      p.ordered[p.machines]? = some x ∧
      (raw.drop (cursor k p 0)).take b.proof.length = b.proof ∧
      x.after.rd = Gkr.rangeProduct a.slot.products 0 ∧
      x.after.wr = Gkr.rangeProduct a.slot.products 16 := by
  unfold compareFirst at ok
  obtain ⟨first,ld,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨pr,yes,eq⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨ef,ep⟩ := Prod.mk.inj (Option.some.inj eq)
  subst first
  subst pr
  have origin := loaded ld
  have pass := parsed yes
  have atZero : (a::xs)[0]? = some a := rfl
  obtain ⟨_,x,_,hit,_⟩ := pass.batch.at_item atZero
  obtain ⟨a',v,read⟩ := read_at pass hit
  have same := Option.some.inj (read.item.symm.trans atZero)
  subst a'
  refine ⟨origin,yes,read.checked.agreement.2.1,pass.batch.count.symm,x,v,read,
    fixture_iff.mpr ⟨ld,read.isolated⟩,read.slot,?_,?_,?_⟩
  · rw [← origin.files]
    exact read.atCursor
  · exact congrArg Piece.rd read.result
  · exact congrArg Piece.wr read.result

theorem different_challenge (bad : u.challenge ≠ bytesOf k.challenges) :
    compareFirst u b k raw xs = none := by
  cases ok : compareFirst u b k raw xs with
  | none => rfl
  | some z =>
    obtain ⟨a,p⟩ := z
    obtain ⟨origin,_,eq,_⟩ := compared ok
    exact (bad (origin.challenges.trans (congrArg bytesOf eq))).elim

#print axioms verify_iff
#print axioms component_iff
#print axioms Valid.buffers
#print axioms Valid.accepted
#print axioms Valid.layout
#print axioms Valid.walk
#print axioms single
#print axioms refused
#print axioms loaded
#print axioms fixture_iff
#print axioms recorded
#print axioms consumed
#print axioms rows_iff
#print axioms BatchOK.at_item
#print axioms BatchOK.exact_domain
#print axioms parsed
#print axioms partition
#print axioms same_call
#print axioms read_at
#print axioms one
#print axioms aligned_cursor
#print axioms extension
#print axioms annotations_at
#print axioms projected_lookup
#print axioms projected_scan
#print axioms reduced
#print axioms forced_endpoints
#print axioms physical
#print axioms workers_at
#print axioms wrong_slot
#print axioms duplicate_slot
#print axioms excess_or_missing
#print axioms refused_step
#print axioms retained
#print axioms compared
#print axioms different_challenge

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.Recorded
