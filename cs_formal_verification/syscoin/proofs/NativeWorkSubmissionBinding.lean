import NativeWorkOuterSource
import NativeWorkReleaseIndependent

/-!
FF09. A physical command, persisted head and separate submission return.

The source position is computed before filtering the command archive. The
reader below accepts no candidate pair as input. A negative flag ignores
stale bytes, whereas a malformed positive record fails the observation
check. Neither kind of failure erases an independently reported result.

This is a refinement between Lean readers and a check on supplied data.
Fidelity of the recordings to the actual processes and canonical chain
remains external.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.SubmissionBinding

open NativeChain (Digest Receipt)
open NativeChain.Boundary (typed payload)
open V33.Guest (Buf key regs keccak outputStatement outputBytes inputBytes receiptId)
open V33.NativeRoute (raw copyOut prior start Available)
open V33.NativeRoute.Finalized (guestBatch packedOutput)
open NC4.Sparse (bytesOf)
open BudgetProjection (Result Evidence serialize)
open GuestPublication (Command Publication)
open FixedExecution (App Bound Engine selection driver)
open OuterSource (BlockRead)
open OuterDelivery (inputAt)
open WorkStops.CPU
open ReleaseIndependent (Readback Entry native prepare atSlot flagOK wireOK owner)
open Finset

attribute [local irreducible] GuestPublication.replay GuestPublication.publication
  GuestPublication.selectSite V33.Pinned.digest V33.Guest.keccak V33.Guest.out
  V33.Guest.inputBytes ReleaseStream.check ReleaseStream.readWire
  V33.NativeRoute.Release.output ReleaseReadback.model

variable {U B C T K A D : Type} {bits : Nat} {bad : Adapter.Reader}
  {w : Buf} {r : Readback} {z : Result}

/-! ## Total reference for the external record -/

/-- Replay from the NC4 bytes, using the fast setup and the original NC1
status guard. The ABI counters do not belong to the register dump. -/
def readNative (wire : Buf) : Option Receipt := do
  let tr ← ReleaseStream.readWire wire
  let (s, _) ← NC1.decode tr.answer.wire
  if s.unrolled = 0 ∧ 0 < s.unified ∧ s.compression = 0 ∧ s.word = 3 then
    some tr.answer
  else none

def pair (a : Receipt) : Digest × Digest := (a.digest,a.statement)
def bank (a : Receipt) : Buf := bytesOf (raw a)
def core (a : Receipt) : Buf := copyOut (raw a)

theorem order (a : Receipt) :
    bank a = native (pair a) ∧ (bank a).length = 64 ∧
    core a = (bank a).drop 32 ++ (bank a).take 32 ∧
    core a = payload (pair a).1 (pair a).2 := by
  obtain ⟨_,length,_,swap⟩ := V33.NativeRoute.copy_halves a
  exact ⟨rfl,length,swap,V33.NativeRoute.copy_exact a⟩

/-- Keep the failure cases of both the NC4 read and the NC1 decode. -/
theorem native_reference (width : 32 ≤ bits) (fallback : Adapter.Reader) (wire : Buf) :
    (readNative wire).map core = V33.NativeRoute.Release.output bits fallback wire := by
  rw [V33.NativeRoute.Release.all_outputs width,V33.NativeRoute.Release.evidence,
    readNative,ReleaseStream.fast_reader,RetainedEpilogue.Entry.check,
    NC4.Sparse.ManyPilot.verify_exact]
  cases NC4.Wire.verify V33.NativeRoute.Settlement.cache
      V33.NativeRoute.Release.plan wire with
  | none => rfl
  | some tr =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases NC1.decode tr.answer.wire with
    | none => rfl
    | some p =>
      obtain ⟨s,_⟩ := p
      simp only [Option.bind_some]
      by_cases good : s.unrolled = 0 ∧ 0 < s.unified ∧ s.compression = 0 ∧ s.word = 3
      · simp only [ite_eq_left good,Option.map_some]
        exact congrArg some (V33.NativeRoute.copy_exact tr.answer)
      · simp only [ite_eq_right good,Option.map_none]

theorem native_project (width : 32 ≤ bits) (fallback : Adapter.Reader) (wire : Buf) :
    (readNative wire).map pair = OuterDelivery.project bits fallback wire := by
  rw [OuterDelivery.project,← native_reference width]
  cases readNative wire with
  | none => rfl
  | some a =>
    change some (a.digest,a.statement) = HistoryRead.fromCore (core a)
    rw [core,V33.NativeRoute.copy_exact]
    exact (OuterDelivery.decode_payload _ _).symm

/-- This is the verifier return only. The C++ tag test is separate. -/
def answer (sent : Option Buf) : Result := (sent.bind readNative).map pair

def emitted (sent : Option Buf) : Option Buf := (sent.bind readNative).map bank

def recorded (r : Readback) : Option Buf :=
  if r.returned then some r.registers else none

theorem answer_bytes (width : 32 ≤ bits) (fallback : Adapter.Reader) (sent : Option Buf) :
    serialize (answer sent) = sent.bind (V33.NativeRoute.Release.output bits fallback) := by
  cases sent with
  | none => rfl
  | some wire =>
    change serialize ((readNative wire).map pair) = V33.NativeRoute.Release.output bits fallback wire
    rw [native_project width fallback]
    exact OuterDelivery.project_exact width fallback wire

theorem emission (sent : Option Buf) :
    (answer sent).map native = emitted sent := by
  unfold answer emitted
  cases sent.bind readNative <;> rfl

theorem wire_exact (width : 32 ≤ bits) (fallback : Adapter.Reader) (sent : Option Buf)
    (v : Result) :
    wireOK bits fallback sent v = true ↔ v = answer sent := by
  rw [ReleaseIndependent.wireOK,decide_eq_true_eq,← answer_bytes width fallback sent]
  exact AcceptedClasses.serialized_iff _ _

/-- Outer none is a malformed positive record. Inner none is the
recorded negative return. No supplied outcome and no guest are read. -/
def recover (r : Readback) : Option Result :=
  if r.returned then (ReleaseReadback.project r.registers).map some else some none

theorem recover_iff (r : Readback) (v : Result) :
    recover r = some v ↔ flagOK r v = true := by
  rw [ReleaseIndependent.flag_iff]
  unfold recover
  cases r.returned with
  | false => cases v <;> simp
  | true =>
    cases v with
    | none => cases ReleaseReadback.project r.registers <;> simp
    | some p => simp [Option.map_eq_some_iff]

def matchesRead (r : Readback) : Bool := decide (emitted r.sent = recorded r)

/-- The deployed comparison reads the Core order, the independently
returned flag and the complete register file, including length. -/
def swap (bs : Buf) : Buf := bs.drop 32 ++ bs.take 32

theorem involution {bs : Buf} (size : bs.length = 64) : swap (swap bs) = bs := by
  have half : (bs.drop 32).length = 32 := by rw [List.length_drop,size]
  rw [swap,swap,List.drop_left' half,List.take_left' half,List.take_append_drop]

theorem bank_iff (a : Receipt) (bs : Buf) :
    bank a = bs ↔ bs.length = 64 ∧ core a = swap bs := by
  obtain ⟨_,size,layout,_⟩ := order a
  change core a = swap (bank a) at layout
  constructor
  · rintro rfl
    exact ⟨size,layout⟩
  · rintro ⟨len,eq⟩
    have h := congrArg swap (layout.symm.trans eq)
    rwa [involution size,involution len] at h

def reference (bits : Nat) (bad : Adapter.Reader) (r : Readback) : Bool :=
  match r.sent.bind (V33.NativeRoute.Release.output bits bad) with
  | none => !r.returned
  | some bs => r.returned && decide (r.registers.length = 64 ∧ bs = swap r.registers)

/-- Equality as Booleans on all supplied inputs, not just success. -/
theorem reference_eq (width : 32 ≤ bits) (fallback : Adapter.Reader) (r : Readback) :
    matchesRead r = reference bits fallback r := by
  have eq : r.sent.bind (V33.NativeRoute.Release.output bits fallback) =
      (r.sent.bind readNative).map core := by
    cases r.sent with
    | none => rfl
    | some wire => exact (native_reference width fallback wire).symm
  rw [matchesRead,emitted,recorded,reference,eq]
  cases r.sent.bind readNative with
  | none => cases r.returned <;> simp
  | some a =>
    cases r.returned with
    | false => simp
    | true =>
      apply Bool.eq_iff_iff.mpr
      simp [bank_iff]

theorem matches_iff (r : Readback) :
    matchesRead r = true ↔ recover r = some (answer r.sent) := by
  rw [matchesRead,decide_eq_true_eq,recover_iff,ReleaseIndependent.flagOK,
    decide_eq_true_eq,emission]
  rfl

/-- This reader fails closed on an inconsistent recording. Its caller must
retain the original external observation on that exit. -/
def resolve (r : Readback) : Option Result :=
  if matchesRead r then recover r else none

theorem resolve_iff (width : 32 ≤ bits) (fallback : Adapter.Reader) (r : Readback)
    (v : Result) :
    resolve r = some v ↔ flagOK r v = true ∧ wireOK bits fallback r.sent v = true := by
  rw [wire_exact width,← recover_iff]
  unfold resolve
  constructor
  · split
    · rename_i yes
      intro eq
      exact ⟨eq,Option.some.inj (eq.symm.trans ((matches_iff r).mp yes))⟩
    · intro h
      contradiction
  · rintro ⟨eq,rfl⟩
    rw [ite_eq_left ((matches_iff r).mpr eq)]
    exact eq

theorem malformed (r : Readback) (flag : r.returned = true)
    (size : r.registers.length ≠ 64) : recover r = none ∧ resolve r = none := by
  have fail : ReleaseReadback.project r.registers = none := by
    cases h : ReleaseReadback.project r.registers with
    | none => rfl
    | some p =>
      obtain ⟨id,claim⟩ := p
      exact (size (ReleaseReadback.project_iff.mp h).1).elim
  have no : recover r = none := by simp [recover,flag,fail]
  exact ⟨no,by simp [resolve,no]⟩

theorem negative (r : Readback) :
    resolve r = some none ↔ r.returned = false ∧
      (r.sent = none ∨ ∃ wire, r.sent = some wire ∧ readNative wire = none) := by
  rw [resolve_iff (bits := 32) le_rfl (fun _ => 0),ReleaseIndependent.flag_iff,
    wire_exact (bits := 32) le_rfl]
  cases r.sent with
  | none => simp [answer]
  | some wire => cases h : readNative wire <;> simp [answer,h]

theorem positive (r : Readback) (p : Digest × Digest) :
    resolve r = some (some p) ↔
      r.returned = true ∧ r.registers = native p ∧
      ∃ wire a, r.sent = some wire ∧ readNative wire = some a ∧ pair a = p := by
  rw [resolve_iff (bits := 32) le_rfl (fun _ => 0),ReleaseIndependent.flag_iff,
    wire_exact (bits := 32) le_rfl]
  have reg := ReleaseIndependent.native_iff p r.registers
  have out : some p = answer r.sent ↔
      ∃ wire a, r.sent = some wire ∧ readNative wire = some a ∧ pair a = p := by
    rw [eq_comm,answer,Option.map_eq_some_iff]
    constructor
    · rintro ⟨a,read,eq⟩
      obtain ⟨wire,sent,ok⟩ := Option.bind_eq_some_iff.mp read
      exact ⟨wire,a,sent,ok,eq⟩
    · rintro ⟨wire,a,sent,ok,eq⟩
      exact ⟨a,Option.bind_eq_some_iff.mpr ⟨wire,sent,ok⟩,eq⟩
  rw [out]
  constructor
  · rintro ⟨no | ⟨flag,p',eq,bytes⟩,found⟩
    · exact (Option.some_ne_none _ no.2).elim
    · cases Option.some.inj eq
      exact ⟨flag,(reg.mpr bytes).symm,found⟩
  · rintro ⟨flag,bytes,found⟩
    exact ⟨Or.inr ⟨flag,p,rfl,reg.mp bytes.symm⟩,found⟩

/-! ## Locate the assignment before looking at any outcome -/

variable {qs : List (Command U)} {b : Bound U} {e : Entry U}
  {m : Engine B K A} {ev : Evidence D} {o : HistoryRead.Observation D}
  {a : HistoryRead.Runtime}

/-- FixedExecution.App.scope names a durable assignment. Count rejected
and repeated commands too. A repeated scope needs more external evidence. -/
def positions (qs : List (Command U)) (scope : Nat) : List Nat :=
  (List.range qs.length).filter fun j =>
    decide ((qs[j]?).map GuestPublication.Command.scope = some scope)

def index (qs : List (Command U)) (scope : Nat) : Option Nat :=
  match positions qs scope with
  | [j] => some j
  | _ => none

theorem positions_iff (qs : List (Command U)) (scope j : Nat) :
    j ∈ positions qs scope ↔ ∃ q, qs[j]? = some q ∧ q.scope = scope := by
  rw [positions,List.mem_filter,List.mem_range,decide_eq_true_eq,Option.map_eq_some_iff]
  exact ⟨fun h => h.2,fun ⟨q,h,s⟩ =>
    ⟨(List.getElem?_eq_some_iff.mp h).choose,q,h,s⟩⟩

theorem index_iff (qs : List (Command U)) (scope j : Nat) :
    index qs scope = some j ↔ positions qs scope = [j] := by
  constructor
  · unfold index
    split
    · rename_i i found
      intro eq
      cases Option.some.inj eq
      exact found
    · intro h
      contradiction
  · intro h
    rw [index,h]

theorem unique_index {scope j : Nat} (one : index qs scope = some j) :
    (∃ q, qs[j]? = some q ∧ q.scope = scope) ∧
    ∀ i q, qs[i]? = some q → q.scope = scope → i = j := by
  have hits := (index_iff ..).mp one
  refine ⟨(positions_iff ..).mp (by rw [hits]; exact List.mem_singleton_self _),?_⟩
  intro i q atQ eq
  have mem := (positions_iff qs scope i).mpr ⟨q,atQ,eq⟩
  rw [hits,List.mem_singleton] at mem
  exact mem

/-- Execute only the one designated command. Its index refers to the
unchanged command history, including any earlier replay failures. -/
def commandAt (qs : List (Command U)) (b : Bound U) : Option (Entry U) :=
  (index qs b.app.scope).bind fun j => qs[j]?.bind ReleaseIndependent.read

theorem command_eq (qs : List (Command U)) (b : Bound U) :
    commandAt qs b = atSlot (prepare qs) (index qs b.app.scope) := by
  unfold commandAt ReleaseIndependent.atSlot ReleaseIndependent.prepare
  cases index qs b.app.scope with
  | none => rfl
  | some j =>
    simp only [Option.bind_some,List.getElem?_map]
    cases qs[j]? <;> rfl

theorem command_iff :
    commandAt qs b = some e ↔
      ∃ j, positions qs b.app.scope = [j] ∧ qs[j]? = some e.cmd := by
  simp only [command_eq,ReleaseIndependent.slot_iff,index_iff]

theorem command_scope (ok : commandAt qs b = some e) : e.cmd.scope = b.app.scope := by
  obtain ⟨j,pos,atQ⟩ := command_iff.mp ok
  obtain ⟨q,found,eq⟩ := (unique_index ((index_iff ..).mpr pos)).1
  rw [← Option.some.inj (found.symm.trans atQ)]
  exact eq

theorem rejected_slot {j : Nat} {q : Command U}
    (one : index qs b.app.scope = some j) (atQ : qs[j]? = some q)
    (no : GuestPublication.replay q = none) : commandAt qs b = none := by
  cases h : commandAt qs b with
  | none => rfl
  | some x =>
    obtain ⟨i,pos,orig⟩ := command_iff.mp h
    have ij := Option.some.inj (((index_iff ..).mpr pos).symm.trans one)
    subst i
    have cmd : q = x.cmd := Option.some.inj (atQ.symm.trans orig)
    rw [cmd,x.ok] at no
    contradiction

theorem config_eq {c d : FixedExecution.Config U} (left : c.ok = true)
    (right : d.ok = true) (rest : c.rest = d.rest) : c = d := by
  simp only [FixedExecution.Config.ok,Bool.and_eq_true] at left right
  obtain ⟨⟨⟨c₁,c₂⟩,c₃⟩,c₄⟩ := left
  obtain ⟨⟨⟨d₁,d₂⟩,d₃⟩,d₄⟩ := right
  cases c
  cases d
  rw [FixedExecution.Config.mk.injEq]
  exact ⟨c₁.trans d₁.symm,c₂.trans d₂.symm,c₃.trans d₃.symm,c₄.trans d₄.symm,rest⟩

/-- The command sample is compared to the recorded runtime, not a
claimed guest result. The original batch and tape come through batchOK. -/
def dispatchOK [DecidableEq U] (b : Bound U) (q : Command U) (a : HistoryRead.Runtime) : Bool :=
  decide (a.pending.number = b.site.pending.number ∧
    a.tapeLE = q.sample.tape ∧
    inputBytes (guestBatch a.old a.pending) = q.sample.preimage ∧
    packedOutput a.pending = q.sample.fields ∧
    b.app.loaded.bin.data = q.loaded.bin.data ∧ b.app.loaded.text.data = q.loaded.text.data ∧
    b.app.config.rest = q.config.rest ∧ b.site.budget = q.limit)

variable [DecidableEq U]

/-- No index, rebind, application equality, ticket pair, or command
success for another slot is supplied to this implication. -/
theorem assignment (cmd : commandAt qs b = some e)
    (input : dispatchOK b e.cmd a = true)
    (batch : HistoryRead.batchOK b.guest a (selection b).batch = true)
    (label : a.proofId = e.cmd.id) :
    a.requestId = b.app.id ∧ e.cmd.id = a.pending.number ∧
    ReleaseIndependent.assigned b.app b.site.budget (selection b).batch e = true ∧
    owner b (prepare qs) (index qs b.app.scope) = true := by
  unfold dispatchOK at input
  obtain ⟨num,tape,pre,fields,im,txt,rest,cap⟩ := of_decide_eq_true input
  obtain ⟨_,proof,req,_,raw,_,_,_,_,_,shape⟩ := HistoryRead.batch batch
  have id := (req.trans num).trans b.number.symm
  have equal := proof.symm.trans label
  obtain ⟨cfg,_,_,_,source,_,_⟩ := GuestPublication.source e.ok
  have config := config_eq b.profile cfg rest
  have img : b.app.loaded = e.cmd.loaded := by
    have ext (p q : FixedExecution.Image) (bin : p.bin = q.bin) (text : p.text = q.text) :
        p = q := by
      cases p
      cases q
      rw [FixedExecution.Image.mk.injEq]
      exact ⟨bin,text⟩
    exact ext _ _ (GuestCoverage.bytes_equal im) (GuestCoverage.bytes_equal txt)
  have sameRaw : b.guest.raw = e.run.guest.raw :=
    raw.symm.trans (tape.trans source.symm)
  have words := b.guest.decoded
  rw [sameRaw,e.run.guest.decoded] at words
  have nd : b.app.nd = e.run.guest.tape :=
    b.tape.symm.trans (Option.some.inj words).symm
  have job : b.app.id = e.cmd.id := id.symm.trans equal
  have app : b.app = ⟨e.cmd.scope,e.cmd.config,e.cmd.id,e.cmd.loaded,e.run.guest.tape⟩ := by
    rw [command_scope cmd,← config,← job,← img,← nd]
  have result : e.run.result.b = (selection b).batch := by
    rw [shape]
    exact GuestSample.unique (GuestPublication.sample e.ok).1 _ pre
      ((V33.NativeRoute.Finalized.output_fields a.old a.pending).1.symm.trans fields)
  have assigned := (ReleaseIndependent.assigned_iff b.app b.site.budget (selection b).batch e).mpr
    ⟨app,cap.symm,result⟩
  refine ⟨id,equal.symm.trans req,assigned,?_⟩
  unfold ReleaseIndependent.owner
  rw [command_eq] at cmd
  rw [cmd]
  exact assigned

/-- The original database and context are used directly. The settlement
decoder can normalize a missing upgrade to an explicit zero hash. Only
selection equality, not equality of the two pending records, is required. -/
def site (b : Bound U) (a : HistoryRead.Runtime) : GuestPublication.Site :=
  ⟨b.site.db,b.site.ctx,a.addresses,a.calldata⟩

theorem selection_recovered (cmd : commandAt qs b = some e)
    (input : dispatchOK b e.cmd a = true)
    (batch : HistoryRead.batchOK b.guest a (selection b).batch = true)
    (label : a.proofId = e.cmd.id) :
    ∃ u, GuestPublication.selectSite e.cmd e.run (site b a) = some u ∧
      selection u = selection b ∧ ReleaseIndependent.rebind b e.cmd = some b := by
  obtain ⟨_,id,assigned,own⟩ := assignment cmd input batch label
  obtain ⟨app,_,result⟩ := (ReleaseIndependent.assigned_iff ..).mp assigned
  obtain ⟨_,_,_,_,_,_,eligible,encoded,_,_,shape⟩ := HistoryRead.batch batch
  obtain ⟨_,pre,packed,_⟩ := GuestPublication.sample e.ok
  have chosen := (GuestPublication.site_iff (s := site b a) e.ok).mpr
    ⟨a.old,a.pending,id,eligible,encoded,by rw [← shape,← result,pre],
      by rw [← shape,← result,packed]⟩
  obtain ⟨u,sel⟩ := Option.isSome_iff_exists.mp chosen
  have link := GuestPublication.binding e.ok sel
  obtain ⟨_,_,other,atOther,guest,_⟩ := ReleaseIndependent.owner_execution own
  rw [command_eq] at cmd
  have eq : other = e := Option.some.inj (atOther.symm.trans cmd)
  subst other
  have sameApp : u.app = b.app := link.app.trans app.symm
  have sameGuest : u.guest = b.guest := link.guest.trans guest.symm
  have sameFields : guestBatch u.site.old u.site.pending = guestBatch b.site.old b.site.pending :=
    link.fields.trans result
  refine ⟨u,sel,?_,((ReleaseIndependent.original_iff b e).mp assigned).1⟩
  have db : u.site.db = b.site.db := link.database
  have ctx : u.site.ctx = b.site.ctx := link.context
  unfold selection
  rw [db,ctx,sameFields,sameApp,sameGuest]

/-! ## A fresh parent needs only the observed cells at this height -/

open Ledger.NativeReceiptBudget.Machine (Input)

structure Source where
  previous : V33.NativeRoute.History.State
  older : List V33.NativeRoute.History.Carrier
  block : BlockRead
  cycles : BitVec 64
  wire : Buf

variable {env : V33.NativeRoute.History.Policy} {src : Source} {x : Input K}
  {d : ReleaseStream.Report} {f : ReleaseStream.Files} {msg : Buf}

/-- External provenance, deliberately independent of the submitted
outcome. The complete list of attached inputs precedes key deduplication. -/
structure Authentic (bits : Nat) (env : V33.NativeRoute.History.Policy)
    (src : Source) : Prop where
  old : V33.NativeRoute.History.Trace (V33.NativeRoute.Release.policy bits env)
    src.previous src.older
  link : V33.NativeRoute.History.Extends (V33.NativeRoute.Release.policy bits env)
    src.previous src.block.block
  attached : ∀ u ∈ src.block.inputs,
    env.attached src.block.block u.wire (typed u.id)

/-- Compare a coherent snapshot with the fresh transition. No total
equality of index functions or assumption about a seek iterator. -/
def cells (src : Source) (x : Input K) (tag : Buf) : Bool :=
  let c := src.block.block
  let st := V33.NativeRoute.History.advance src.previous c
  decide (x.ctx.active = true ∧ x.ctx.number = c.height + 1 ∧ x.ctx.parent = c.nevm ∧
    x.db.head = st.head ∧ x.db.floor = st.floor ∧ x.db.canonical c.height = c.nevm ∧
    x.db.journal c.height = c.row ∧ x.db.live tag = st.live tag)

/-- A full persisted transition as used in OuterSource is sufficient for
the local cell test. The converse is not needed. -/
theorem persisted_cells
    (s : OuterSource.Backed bits env src.previous src.older x src.block)
    (tag : NativeChain.Boundary.Hash) : cells src x (typed tag) = true := by
  let c := src.block.block
  have top : c.height = x.db.head := s.link.next.trans s.stored.head.symm
  have floor : x.db.floor ≤ c.height := by
    have base := (V33.NativeRoute.History.retained_window s.old).1
    have old : src.previous.floor ≤ src.previous.head := by
      unfold start at base
      split at base <;> omega
    rw [s.stored.floor]
    change V33.NativeRoute.History.nextFloor src.previous.floor (src.previous.head+1) ≤
      src.block.block.height
    rw [s.link.next]
    unfold V33.NativeRoute.History.nextFloor
    split <;> omega
  have canon : x.db.canonical c.height = c.nevm := by
    rw [s.stored.canonical _ floor top.le]
    change (if c.height = src.previous.head+1 then c.nevm else
      src.previous.canonical c.height) = c.nevm
    exact ite_eq_left s.link.next
  have journal : x.db.journal c.height = c.row := by
    rw [s.stored.rows _ floor top.le]
    change V33.NativeRoute.History.write src.previous.journal
      (src.previous.head+1) c.row c.height = c.row
    exact ite_eq_left s.link.next
  have height : x.ctx.number - 1 = c.height :=
    congrArg V33.NativeRoute.View.height s.view
  have pos : 0 < c.height := by change 0 < src.block.block.height; rw [s.link.next]; omega
  have number : x.ctx.number = c.height + 1 := by omega
  have parent : x.ctx.parent = c.nevm := congrArg V33.NativeRoute.View.block s.view
  unfold cells
  exact decide_eq_true ⟨s.active,number,parent,s.stored.head,s.stored.floor,canon,journal,
    s.stored.refs tag⟩

/-- The typed reference was incremented by the actual committed row.
The old live count may have decreased at expiry. -/
theorem fresh_origin (width : 32 ≤ bits) (auth : Authentic bits env src)
    (e : OuterSource.BoundBytes x.wire f msg x.batch d)
    (pick : OuterSource.picked src.block x.wire f.carrier = true)
    (all : OuterSource.blockOK bits env.bad src.block x.wire f.carrier = true)
    (saved : cells src x f.carrier = true) :
    OuterSource.Origin bits env src.older x src.block x.wire f.carrier := by
  have cert := OuterSource.block_checked (env := env) (l := src.block) width e all auth.attached
  have run := V33.NativeRoute.History.Trace.fresh auth.old auth.link cert
  unfold cells at saved
  dsimp only at saved
  obtain ⟨active,number,parent,head,floor,canon,row,refs⟩ := of_decide_eq_true saved
  unfold OuterSource.picked at pick
  split at pick
  · contradiction
  rename_i u atIndex
  obtain ⟨same,tag⟩ := of_decide_eq_true pick
  have id : u.id = receiptId x.batch := OuterSource.tag_eq (tag.trans e.tag)
  have inKeys := (cert.keys _).mpr ⟨u,List.mem_iff_getElem?.mpr ⟨src.block.ordinal,atIndex⟩,id⟩
  have mem := (V33.NativeRoute.History.typed_row _ _).mpr inKeys
  have live : 0 < x.db.live f.carrier := by
    rw [refs,e.tag]
    change 0 < _ + src.block.block.row.count (typed (receiptId x.batch))
    exact Nat.lt_of_lt_of_le (List.count_pos_iff.mpr mem) (Nat.le_add_left _ _)
  have top : src.block.block.height = x.db.head := auth.link.next.trans head.symm
  have kept : x.db.floor ≤ start x.db.head := by
    rw [floor,head]
    exact (V33.NativeRoute.History.retained_window run).1
  have view : prior x.ctx = ⟨src.block.block.height,src.block.block.nevm⟩ := by
    rw [prior,number,parent,Nat.add_sub_cancel]
  have available : Available x.db (prior x.ctx) := by
    rw [view]
    refine ⟨auth.link.nonzero,canon,top.le,?_⟩
    change x.db.floor ≤ start src.block.block.height
    rwa [top]
  have height : (prior x.ctx).height = x.db.head := by rw [view]; exact top
  have hit : V33.NativeRoute.readAt x.db (prior x.ctx) f.carrier = some true := by
    have nn : ¬ ¬ Available x.db (prior x.ctx) := fun no => no available
    rw [V33.NativeRoute.readAt,ite_eq_right nn,ite_eq_left height,decide_eq_true live]
  have pos : 0 < src.block.block.height := by rw [auth.link.next]; omega
  have early : src.block.block.height < x.ctx.number := by omega
  have age : x.ctx.number - src.block.block.height ≤ 50001 := by omega
  have logged : typed (receiptId x.batch) ∈ x.db.journal src.block.block.height := by
    rw [row]
    exact mem
  refine ⟨⟨u,⟨rfl,auth.link.auth,pos,early,age,canon.symm,logged,cert,atIndex,id⟩,same⟩,
    by omega,active,live,hit,?_⟩
  rw [e.tag] at hit
  exact (V33.NativeRoute.verify_iff ..).mpr ⟨e.nonzero,active,hit⟩

/-! ## The original observation, never a filled-in capture -/

/-- Only the extra measured cycle count and the exported NC4 bytes come
from Source. All other fields are projections of the supplied capture. -/
def publication (src : Source) (o : HistoryRead.Observation D) : Publication D :=
  ⟨⟨o.call.proofId,o.call.workId,src.cycles⟩,src.wire,o.used,o.attempts,o.frames,
    o.files,o.pipeline,o.call.adapterInput,o.call.adapterReply,o.call.core⟩

/-- This projection is only for the executable cell comparisons. -/
def atHistory (b : Bound U) (m : Engine B K A) (ev : Evidence D) : Input K :=
  FixedInputs.finish (selection b) (OuterSource.program b m) (Chronology.seen ev.journal)

/-- A different sent wire is allowed if its own independent execution
provides exactly the recorded register dump. On the identical wire the
already checked NC4 read suffices. No independent return is constructed. -/
def readOK (src : Source) (f : ReleaseStream.Files) (r : Readback) : Bool :=
  decide (recorded r = some f.registers) &&
    (decide (r.sent = some src.wire) || matchesRead r)

theorem checked_wire (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : ReleaseStream.check w f = some d) :
    answer (some w) = some d.pair ∧ emitted (some w) = some f.registers := by
  have eq : answer (some w) = some d.pair := by
    rw [answer,Option.bind_some,native_project width fallback]
    exact OuterDelivery.checked_pair width fallback (ReleaseStream.verified ok).source
  have reg := (ReleaseIndependent.native_iff d.pair f.registers).mpr
    (ReleaseStream.layout ok).1
  exact ⟨eq,by rw [← emission,eq,Option.map_some,reg]⟩

theorem read_bound (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : ReleaseStream.check src.wire f = some d) (seen : readOK src f r = true) :
    r.returned = true ∧ r.registers = f.registers ∧
    resolve r = some (some d.pair) ∧
    answer r.sent = some d.pair ∧
    r.sent.bind (V33.NativeRoute.Release.output bits fallback) = some d.value := by
  rw [readOK,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,decide_eq_true_eq] at seen
  obtain ⟨dump,sent⟩ := seen
  have flag : r.returned = true ∧ r.registers = f.registers := by
    unfold recorded at dump
    split at dump
    · exact ⟨by assumption,Option.some.inj dump⟩
    · contradiction
  have agree : emitted r.sent = recorded r := by
    rcases sent with same | tested
    · rw [same,dump]
      exact (checked_wire width fallback ok).2
    · exact of_decide_eq_true tested
  have eq : answer r.sent = some d.pair := by
    apply (ReleaseIndependent.native_exact ..).mp
    rw [emission,agree,dump,Option.map_some,
      (ReleaseIndependent.native_iff d.pair _).mpr (ReleaseStream.layout ok).1]
  have yes : matchesRead r = true := decide_eq_true agree
  refine ⟨flag.1,flag.2,?_,eq,?_⟩
  · rw [resolve,ite_eq_left yes,(matches_iff r).mp yes,eq]
  · rw [← answer_bytes width fallback r.sent,eq,ReleaseStream.Report.value,
      V33.NativeRoute.copy_exact]
    rfl

/-- Each field is read, including the original captured observation. -/
structure Row (U D : Type) where
  command : Entry U
  observed : HistoryRead.Observation D
  report : ReleaseStream.Report
  ticket : Reservation.Output D
  history : ReleaseStream.History

variable {v : Row U D}

/-- Check a supplied delivery. A miss here is an evidence failure, not
a negative verifier return. No external pair, slot, chosen Bound, or
replacement journal is an input to the checker. The selected authority
b is the one already fixed by the experiment. -/
def examine (bits : Nat) (bad : Adapter.Reader) (qs : List (Command U)) (b : Bound U)
    (m : Engine B K A) (ev : Evidence D) (src : Source) (r : Readback) :
    Option (Row U D) := do
  let e ← commandAt qs b
  let o ← ev.capture
  let d ← OuterSource.entry bits bad src.block src.wire o.files o.call.adapterInput
    e.cmd.sample.registers o.call.core
  let (t,h) ← OuterSource.cpuSide (selection b) (OuterSource.program b m) ev.journal ev.provider o d
  if GuestPublication.publication e.cmd e.run b m ev.journal (publication src o) = true ∧
      HistoryRead.batchOK b.guest o.call (selection b).batch = true ∧
      dispatchOK b e.cmd o.call = true ∧
      cells src (atHistory b m ev) o.files.carrier = true ∧
      readOK src o.files r = true then
    some ⟨e,o,d,t,h⟩
  else none

structure Parts (bits : Nat) (bad : Adapter.Reader) (qs : List (Command U)) (b : Bound U)
    (m : Engine B K A) (ev : Evidence D) (src : Source) (r : Readback) (v : Row U D) : Prop where
  cmd : commandAt qs b = some v.command
  capture : ev.capture = some v.observed
  entry : OuterSource.entry bits bad src.block src.wire v.observed.files
    v.observed.call.adapterInput v.command.cmd.sample.registers v.observed.call.core =
      some v.report
  cpu : OuterSource.cpuSide (selection b) (OuterSource.program b m) ev.journal ev.provider
    v.observed v.report = some (v.ticket,v.history)
  published : GuestPublication.publication v.command.cmd v.command.run b m ev.journal
    (publication src v.observed) = true
  batch : HistoryRead.batchOK b.guest v.observed.call (selection b).batch = true
  dispatch : dispatchOK b v.command.cmd v.observed.call = true
  persisted : cells src (atHistory b m ev) v.observed.files.carrier = true
  recorded : readOK src v.observed.files r = true

theorem examine_parts (ok : examine bits bad qs b m ev src r = some v) :
    Parts bits bad qs b m ev src r v := by
  unfold examine at ok
  obtain ⟨e,cmd,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨o,cap,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨d,entry,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨t,h⟩,cpu,test⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at test
  split at test
  · rename_i yes
    obtain ⟨pub,batch,dispatch,stored,read⟩ := yes
    cases Option.some.inj test
    exact ⟨cmd,cap,entry,cpu,pub,batch,dispatch,stored,read⟩
  · contradiction

theorem label (p : Parts bits bad qs b m ev src r v) :
    v.observed.call.proofId = v.command.cmd.id :=
  (GuestPublication.cycles v.command.ok (GuestPublication.published p.published).1).1

theorem original (ok : examine bits bad qs b m ev src r = some v) :
    (∃ j, index qs b.app.scope = some j ∧ qs[j]? = some v.command.cmd ∧
      ∀ i q, qs[i]? = some q → q.scope = b.app.scope → i = j) ∧
    owner b (prepare qs) (index qs b.app.scope) = true ∧
    ∃ u, GuestPublication.selectSite v.command.cmd v.command.run
      (site b v.observed.call) = some u ∧ selection u = selection b ∧
      ReleaseIndependent.rebind b v.command.cmd = some b := by
  have p := examine_parts ok
  obtain ⟨j,pos,atQ⟩ := command_iff.mp p.cmd
  have idx := (index_iff ..).mpr pos
  exact ⟨⟨j,idx,atQ,(unique_index idx).2⟩,
    (assignment p.cmd p.dispatch p.batch (label p)).2.2.2,
    selection_recovered p.cmd p.dispatch p.batch (label p)⟩

/-- The register sample used by entry is the statement for the original
fixed batch. No supplied selectSite result or CPU outcome is needed. -/
theorem publication_fields (p : Parts bits bad qs b m ev src r v) :
    let i := selection b
    let prog := OuterSource.program b m
    v.observed.call.requestId = i.batchId ∧
    FixedInputs.status i prog (Chronology.seen ev.journal) = .candidate ∧
    (inputAt i prog ev.journal).wire = src.wire ∧
    v.command.cmd.sample.registers = outputBytes (inputAt i prog ev.journal).batch := by
  intro i prog
  obtain ⟨req,_,assigned,_⟩ := assignment p.cmd p.dispatch p.batch (label p)
  obtain ⟨_,_,_,phase,_,wire⟩ := GuestPublication.published p.published
  have status := (FixedExecution.handoff b (driver b.app m) (Chronology.seen ev.journal)).2.1
  rw [phase] at status
  obtain ⟨_,_,result⟩ := (ReleaseIndependent.assigned_iff ..).mp assigned
  obtain ⟨_,_,_,host,reg,_⟩ := GuestPublication.sample v.command.ok
  refine ⟨req,status,wire,?_⟩
  rw [OuterSource.batch_at]
  exact reg.trans (host.symm.trans (congrArg outputBytes result))

theorem source_front (width : 32 ≤ bits) (auth : Authentic bits env src)
    (ok : examine bits env.bad qs b m ev src r = some v) :
    let i := selection b
    let prog := OuterSource.program b m
    let x := inputAt i prog ev.journal
    OuterSource.Origin bits env src.older x src.block x.wire v.observed.files.carrier ∧
    OuterDelivery.Front i prog ev.journal ev.provider v.observed v.ticket v.history v.report ∧
    OuterDelivery.copied v.observed ∧ ¬ OuterDelivery.clash x v.report := by
  intro i prog x
  have p := examine_parts ok
  obtain ⟨req,candidate,wire,reg⟩ := publication_fields p
  have test := p.entry
  rw [← wire,reg] at test
  obtain ⟨seen,pick,all⟩ := OuterSource.entry_parts test
  obtain ⟨rel,up,copy⟩ := OuterSource.inspect_iff.mp seen
  have e := OuterSource.bind_bytes rel up
  have loc := fresh_origin (x := x) width auth e pick all p.persisted
  have batch : HistoryRead.batchOK i.guest v.observed.call x.batch = true := by
    change HistoryRead.batchOK i.guest v.observed.call (inputAt i prog ev.journal).batch = true
    rw [OuterSource.batch_at]
    exact p.batch
  exact ⟨loc,OuterSource.make_front (i := i) (p := prog) (o := v.observed)
    req candidate batch e loc copy p.cpu,(OuterSource.copy_bytes e copy).2.1,
    OuterSource.no_clash e⟩

/-- Derive verification and the actual stopped occurrence on the original
capture, independently of any external result variable. -/
theorem verified (width : 32 ≤ bits) (auth : Authentic bits env src)
    (ok : examine bits env.bad qs b m ev src r = some v) :
    let i := selection b
    let prog := OuterSource.program b m
    BudgetProjection.verify i prog ev.journal ev.provider v.observed =
      some (v.ticket,v.history,v.report) ∧
    Chronology.seen ev.journal = fixed (FixedInputs.stopped i prog) ∧
    V33.NativeRoute.Release.output bits env.bad src.wire = some v.observed.call.core ∧
    HistoryRead.fromCore v.observed.call.core = some v.report.pair := by
  intro i prog
  obtain ⟨_,front,copy,clean⟩ := source_front width auth ok
  have verify := OuterDelivery.verify_of_front front copy clean
  have casesHere := (OuterDelivery.return_cases (fun _ => False) width env.bad front).2
  obtain ⟨_,stop,bytes,pairEq,_⟩ :=
    (casesHere.resolve_left (fun no => no copy)).resolve_left clean
  rw [(publication_fields (examine_parts ok)).2.2.1] at bytes
  exact ⟨verify,stop,bytes,pairEq⟩

theorem independent (width : 32 ≤ bits)
    (ok : examine bits bad qs b m ev src r = some v) :
    r.returned = true ∧ r.registers = v.observed.files.registers ∧
    resolve r = some (some v.report.pair) ∧ answer r.sent = some v.report.pair ∧
    r.sent.bind (V33.NativeRoute.Release.output bits bad) = some v.observed.call.core ∧
    v.report.pair = (regs key,regs (outputStatement (selection b).batch)) := by
  have p := examine_parts ok
  have test := p.entry
  have reg := (publication_fields p).2.2.2
  rw [OuterSource.batch_at] at reg
  rw [reg] at test
  obtain ⟨seen,_,_⟩ := OuterSource.entry_parts test
  obtain ⟨rel,up,copy⟩ := OuterSource.inspect_iff.mp seen
  have e := OuterSource.bind_bytes rel up
  obtain ⟨flag,dump,actual,answerEq,out⟩ := read_bound width bad e.reader p.recorded
  exact ⟨flag,dump,actual,answerEq,out.trans (congrArg some (OuterSource.copy_bytes e copy).1.symm),
    Prod.ext e.high e.low⟩

theorem dump (width : 32 ≤ bits) (auth : Authentic bits env src)
    (ok : examine bits env.bad qs b m ev src r = some v) :
    ReleaseIndependent.checkedDump (selection b) (OuterSource.program b m) ev = some r.registers ∧
    BudgetProjection.replayed (selection b) (OuterSource.program b m) ev.journal ev.provider ev.capture =
      some v.report.pair := by
  have captured := (examine_parts ok).capture
  have pass := (verified width auth ok).1
  have reg := (independent width ok).2.1
  have bytes : ReleaseIndependent.checkedDump (selection b) (OuterSource.program b m) ev =
      some r.registers := by
    rw [ReleaseIndependent.checkedDump,captured,Option.bind_some,GuestPublication.return_exact,
      ← BudgetProjection.verify_eq,pass,Option.map_some,reg]
  refine ⟨bytes,?_⟩
  have decoder := ((resolve_iff width env.bad r _).mp (independent width ok).2.2.1).1
  rw [ReleaseIndependent.flagOK,decide_eq_true_eq,ite_eq_left (independent width ok).1] at decoder
  apply (ReleaseIndependent.native_exact ..).mp
  rw [← ReleaseIndependent.dump_eq,bytes,decoder]

/-- The independent submission is itself accepted at the recorded typed
key. It need not be the CPU wire. Identify the traces only via equality
of full word streams, never by the equality of their decoded results. -/
theorem sent_selection (valid : Digest → Prop) (width : 32 ≤ bits)
    (auth : Authentic bits env src)
    (ok : examine bits env.bad qs b m ev src r = some v) :
    let x := inputAt (selection b) (OuterSource.program b m) ev.journal
    ∃ wire tr, r.sent = some wire ∧
      V33.NativeRoute.Release.accepts bits env.bad wire v.observed.files.carrier = true ∧
      OuterDelivery.Selected valid bits env.bad (OuterDelivery.atWire x wire) tr ∧
      OuterDelivery.pair tr = v.report.pair ∧
      (tr.full = v.report.a.stream ↔ wire = x.wire ∧ tr = v.report.tr) := by
  intro x
  obtain ⟨loc,front,_⟩ := source_front width auth ok
  have parts := examine_parts ok
  have pass := (Option.filter_eq_some_iff.mp
    (OuterSource.inspect_iff.mp (OuterSource.entry_parts parts.entry).1).1).1
  have output := (read_bound width env.bad pass parts.recorded).2.2.2.2
  obtain ⟨wire,sent,ret⟩ := Option.bind_eq_some_iff.mp output
  have tag := front.tag.symm.trans (ReleaseStream.layout front.stream).2.2.1
  obtain ⟨tr,sel,_,dec⟩ := OuterDelivery.select_bytes valid width
    (x := OuterDelivery.atWire x wire) (fallback := env.bad) loc.yes ret tag
  refine ⟨wire,tr,sent,?_,sel,Option.some.inj (dec.symm.trans
    (HistoryRead.core_order front.stream)),OuterDelivery.same_stream sel front.stream⟩
  rw [front.tag]
  exact (V33.NativeRoute.Release.accepts_iff width env.bad _ _).mpr ⟨tr,sel.source⟩

/-! ## Exact link to the independent verdict -/

def verdict (bits : Nat) (bad : Adapter.Reader) (qs : List (Command U))
    (b : Bound U) (m : Engine B K A) (ev : Evidence D) (r : Readback) (z : Result) :=
  ReleaseIndependent.inspect b (OuterSource.program b m) ev (prepare qs) (index qs b.app.scope)
    bits bad r z

/-- On this source path every interpretation of the independent flag
and dump gives the same result. This does not assume any interpretation. -/
theorem recorded_iff (width : 32 ≤ bits)
    (ok : examine bits bad qs b m ev src r = some v) (z : Result) :
    flagOK r z = true ↔ z = some v.report.pair := by
  obtain ⟨_,_,resolved,_⟩ := independent width ok
  have read := ((resolve_iff width bad r _).mp resolved).1
  rw [← recover_iff] at read ⊢
  rw [read,Option.some.injEq,eq_comm]

theorem covered_iff (width : 32 ≤ bits) (auth : Authentic bits env src)
    (ok : examine bits env.bad qs b m ev src r = some v) (z : Result) :
    (verdict bits env.bad qs b m ev r z).covered = true ↔ flagOK r z = true := by
  have own := (original ok).2.1
  have read := (independent width ok).2.2.1
  have both := (resolve_iff width env.bad r _).mp read
  have same := (dump width auth ok).2
  unfold verdict
  rw [ReleaseIndependent.Verdict.covered]
  simp only [Bool.and_eq_true]
  constructor
  · intro h
    exact h.2.2.2.1
  · intro flag
    have eq := (recorded_iff width ok z).mp flag
    subst z
    refine ⟨rfl,?_,own,both⟩
    change (!decide ((some v.report.pair).map native ≠
      ReleaseIndependent.checkedDump (selection b) (OuterSource.program b m) ev)) = true
    rw [ReleaseIndependent.dump_eq,same]
    simp

/-- Exact characterization for an arbitrary external result, even one
that disagrees with all the supplied evidence. -/
theorem review_iff (width : 32 ≤ bits) (auth : Authentic bits env src)
    (ok : examine bits env.bad qs b m ev src r = some v) (z : Result) :
    (verdict bits env.bad qs b m ev r z).review = true ↔
      z ≠ none ∧ flagOK r z ≠ true := by
  have hit := (ReleaseIndependent.owner_execution (original ok).2.1).1
  have same := (dump width auth ok).2
  change (z.isSome && (decide (z.map native ≠
    ReleaseIndependent.checkedDump (selection b) (OuterSource.program b m) ev) ||
    decide (¬ AcceptedClasses.hit (ReleaseIndependent.cache (prepare qs)) (selection b) = true))) =
      true ↔ _
  have neq : (flagOK r z ≠ true) ↔ z ≠ some v.report.pair :=
    not_congr (recorded_iff width ok z)
  rw [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    Option.isSome_iff_ne_none,ReleaseIndependent.dump_eq,same,neq]
  exact and_congr_right fun _ =>
    ⟨fun h => (not_congr (ReleaseIndependent.native_exact _ _)).mp
      (h.resolve_right (fun no => no hit)),
      fun h => Or.inl ((not_congr (ReleaseIndependent.native_exact _ _)).mpr h)⟩

/-- No externally chosen outcome is an argument of this theorem. -/
theorem recovered (width : 32 ≤ bits) (auth : Authentic bits env src)
    (ok : examine bits env.bad qs b m ev src r = some v) :
    let z := answer r.sent
    recover r = some z ∧ resolve r = some z ∧
    z = some (regs key,regs (outputStatement (selection b).batch)) ∧
    z = BudgetProjection.replayed (selection b) (OuterSource.program b m)
      ev.journal ev.provider ev.capture ∧
    (verdict bits env.bad qs b m ev r z).covered = true ∧
    (verdict bits env.bad qs b m ev r z).review ≠ true ∧
    r.registers = v.command.cmd.sample.registers ++ List.ofFn key ∧
    GuestInput.runs b.guest v.report.pair.2 := by
  intro z
  obtain ⟨flag,_,resolved,answerEq,_,expected⟩ := independent width ok
  have recordedFlag := (recorded_iff width ok z).mpr answerEq
  obtain ⟨_,_,_,_,_,_,_,_,runs⟩ :=
    ReleaseIndependent.owner_execution (original ok).2.1
  have p := examine_parts ok
  obtain ⟨_,_,assigned,_⟩ := assignment p.cmd p.dispatch p.batch (label p)
  have batch := ((ReleaseIndependent.assigned_iff ..).mp assigned).2.2
  have bytes : r.registers = ReleaseIndependent.reference v.command := by
    have read := ((resolve_iff width env.bad r _).mp resolved).1
    rw [ReleaseIndependent.flagOK,decide_eq_true_eq,ite_eq_left flag,
      Option.map_some,Option.some.injEq] at read
    rw [← read,ReleaseIndependent.reference_eq,batch,expected]
  refine ⟨(recover_iff ..).mpr recordedFlag,resolved.trans (congrArg some answerEq.symm),
    answerEq.trans (congrArg some expected),answerEq.trans (dump width auth ok).2.symm,
    (covered_iff width auth ok z).mpr recordedFlag,?_,bytes,?_⟩
  · exact fun h => ((review_iff width auth ok z).mp h).2 recordedFlag
  · rw [expected]
    exact runs

/-! ## Original external population, with all missing evidence retained -/

/-- Only a successfully checked occurrence can use the cheaper comparison.
The fallback is the existing verdict on the unchanged evidence. -/
def review (bits : Nat) (bad : Adapter.Reader) (qs : List (Command U))
    (b : Bound U) (m : Engine B K A) (ev : Evidence D) (src : Source) (r : Readback)
    (z : Result) : Bool :=
  if (examine bits bad qs b m ev src r).isSome then z.isSome && !(flagOK r z)
  else (verdict bits bad qs b m ev r z).review

theorem review_exact (width : 32 ≤ bits) (z : Result)
    (external : (examine bits env.bad qs b m ev src r).isSome = true →
      Authentic bits env src) :
    review bits env.bad qs b m ev src r z = true ↔
      (verdict bits env.bad qs b m ev r z).review = true := by
  unfold review
  split
  · rename_i yes
    obtain ⟨v,ok⟩ := Option.isSome_iff_exists.mp yes
    rw [review_iff width (external yes) ok z,Bool.and_eq_true,Option.isSome_iff_ne_none]
    exact and_congr_right fun _ => by cases flagOK r z <;> decide
  · rfl

section Population

variable (labels : C → T) (jobs : T → Bound U)
  (build : C → App U → Engine B K A) (obs : C → Evidence D)
  (commands : List (Command U)) (sources : C → Source)
  (records : C → Readback) (result : C → Result) (cs : Finset C)

local notation "fam" => FixedExecution.family labels jobs build
local notation "jobAt" => fun c => jobs (labels c)



/-- External provenance is required only for entries actually used by
the source shortcut. There is no premise requiring the shortcut to pass. -/
def Provenance (bits : Nat) (env : V33.NativeRoute.History.Policy) : Prop :=
  ∀ c ∈ cs, (examine bits env.bad commands ((jobAt) c) (build c (jobs (labels c)).app)
    (obs c) (sources c) (records c)).isSome = true → Authentic bits env (sources c)

def pending (bits : Nat) (bad : Adapter.Reader) : Finset C :=
  cs.filter fun c =>
    review bits bad commands ((jobAt) c) (build c (jobs (labels c)).app) (obs c) (sources c)
      (records c) (result c) = true

theorem audit_eq (width : 32 ≤ bits)
    (physical : Provenance labels jobs build obs commands sources records cs bits env) :
    pending labels jobs build obs commands sources records result cs bits env.bad =
      AcceptedClasses.audit fam obs cs (AcceptedClasses.collect commands) result := by
  rw [← ReleaseIndependent.audit_eq labels jobs build obs (fun c => index commands (jobs (labels c)).app.scope) bits env.bad records result
    commands cs]
  ext c
  rw [pending,mem_filter,mem_filter]
  exact and_congr_right fun hc => review_exact width (result c) (physical c hc)

theorem count_eq (width : 32 ≤ bits)
    (physical : Provenance labels jobs build obs commands sources records cs bits env) :
    (pending labels jobs build obs commands sources records result cs bits env.bad).card =
      BudgetProjection.errors fam obs cs result +
        (AcceptedClasses.guestGap fam obs cs (AcceptedClasses.collect commands) result).card := by
  rw [audit_eq labels jobs build obs commands sources records result cs width physical,
    AcceptedClasses.audit_exact,AcceptedClasses.outstanding_card]

theorem fits_iff (width : 32 ≤ bits)
    (physical : Provenance labels jobs build obs commands sources records cs bits env)
    (spent : Nat) :
    ReleaseIndependent.fits cs.card
      (pending labels jobs build obs commands sources records result cs bits env.bad).card
        spent = true ↔
    ReceiptCoverage.countsFit cs.card
      (AcceptedClasses.audit fam obs cs (AcceptedClasses.collect commands) result).card spent := by
  rw [audit_eq labels jobs build obs commands sources records result cs width physical,
    ReleaseIndependent.fits,decide_eq_true_eq,ReceiptCoverage.countsFit]

end Population

#print axioms readNative
#print axioms pair
#print axioms bank
#print axioms core
#print axioms order
#print axioms native_reference
#print axioms native_project
#print axioms answer
#print axioms emitted
#print axioms recorded
#print axioms answer_bytes
#print axioms emission
#print axioms wire_exact
#print axioms recover
#print axioms recover_iff
#print axioms matchesRead
#print axioms swap
#print axioms involution
#print axioms bank_iff
#print axioms reference
#print axioms reference_eq
#print axioms matches_iff
#print axioms resolve
#print axioms resolve_iff
#print axioms malformed
#print axioms negative
#print axioms positive
#print axioms positions
#print axioms index
#print axioms positions_iff
#print axioms index_iff
#print axioms unique_index
#print axioms commandAt
#print axioms command_eq
#print axioms command_iff
#print axioms command_scope
#print axioms rejected_slot
#print axioms config_eq
#print axioms dispatchOK
#print axioms assignment
#print axioms site
#print axioms selection_recovered
#print axioms Source
#print axioms Authentic
#print axioms cells
#print axioms persisted_cells
#print axioms fresh_origin
#print axioms publication
#print axioms atHistory
#print axioms readOK
#print axioms checked_wire
#print axioms read_bound
#print axioms Row
#print axioms examine
#print axioms Parts
#print axioms examine_parts
#print axioms label
#print axioms original
#print axioms publication_fields
#print axioms source_front
#print axioms verified
#print axioms independent
#print axioms dump
#print axioms sent_selection
#print axioms verdict
#print axioms recorded_iff
#print axioms covered_iff
#print axioms review_iff
#print axioms recovered
#print axioms review
#print axioms review_exact
#print axioms Provenance
#print axioms pending
#print axioms audit_eq
#print axioms count_eq
#print axioms fits_iff

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.SubmissionBinding
