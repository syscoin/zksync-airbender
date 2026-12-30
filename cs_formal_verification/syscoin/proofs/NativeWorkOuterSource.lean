import NativeWorkOuterDelivery
import NativeWorkGuestPublication
import NativeWorkTerminalChecks
import NativeRouteHistoryRetention

/-!
FF09 v33. Read the statement from the eight explicit LE32 input slots,
before comparing any verifier output to the batch. Decode the actual ABI
call and compare its scalar with the independent guest observation.
A separate check binds an input ordinal in the authenticated Core block.

The public archive has a fixed transcript shape. Only the optional archive
entry point requires that shape. Neither a computed carrier nor an old
identity is evidence of settlement.
-/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 16384

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.OuterSource
open NativeChain NativeChain.Boundary NativeReceiptBudget NativeReceiptBudget.Machine
open WorkStops.CPU
open Integrated (quota)
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf wordsOf le)
open RetainedEpilogue
open RetainedEpilogue.Unified.Statement (iterations)
open V33.Guest (Buf Batch key regs keccak outputStatement outputBytes receiptId queryBytes)
open V33.NativeRoute (prior uint uint_bytes zero copy_exact Available start)
open V33.NativeRoute.Finalized (Provider scalar word direct boolWord wide guestBatch
  intoStored runtime keyMaterial)
open ReleaseStream (Files Report)
open GuestPublication (Command Run Publication)
open FixedExecution (Engine Bound selection driver)
open BudgetProjection (Journal)
open OuterDelivery (inputAt)
attribute [local irreducible] V33.Pinned.digest V33.Guest.keccak
  GuestPublication.replay GuestPublication.selectSite GuestPublication.publication
  TerminalChecks.validate ReleaseStream.check

variable {K A B C D W S : Type} {bits : Nat} {bad : Adapter.Reader}
  {wire : Buf} {files : Files} {d : Report} {x : Input K}
  {b : Batch} {message sample core : Buf}

/-! ## Input bytes and adapter calldata -/

def slot (i : Fin 8) := 128 + 3 * (10 + i.val)

def loads (full : Buf) : Buf :=
  (List.ofFn fun i : Fin 8 => (full.drop (4 * slot i)).take 4).flatten

theorem read_le {ws : Words} {n : Nat} {w : Word} (atWord : ws[n]? = some w) :
    ((bytesOf ws).drop (4*n)).take 4 = le w := by
  induction n generalizing ws with
  | zero =>
    cases ws with
    | nil => simp at atWord
    | cons a rest =>
      have h : a = w := Option.some.inj atWord
      change ((le a ++ bytesOf rest).drop 0).take 4 = _
      change (le a ++ bytesOf rest).take (le a).length = _
      rw [List.take_left,h]
  | succ n ih =>
    cases ws with
    | nil => simp at atWord
    | cons a rest =>
      rw [List.getElem?_cons_succ] at atWord
      change ((le a ++ bytesOf rest).drop (4 * (n+1))).take 4 = _
      rw [show 4 * (n+1) = (le a).length + 4*n by
            have size : (le a).length = 4 := rfl
            omega,← List.drop_drop,List.drop_left]
      exact ih atWord

/-- The raw offsets are 632, 644, ..., 716. The two timestamp limbs
between values are skipped. This equality uses no output-register dump. -/
theorem loads_exact {tr : ReleaseStream.Trace} {tag : Buf}
    (src : checked V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan keccak wire tag tr) :
    loads (bytesOf tr.full) = bytesOf (List.ofFn tr.answer.statement) := by
  -- Only setup and carrierHash are projected. This use proves no guest predicate.
  have slots := ReturnBridge.statement_slots
    (v := ReleaseReadback.model (fun _ => False)) (it := iterations)
    (FinalImage.to_checked (g := Counted.components iterations)
      (c := ReturnBridge.outer) (digest := V33.Pinned.digest) src)
  unfold loads
  change _ = (List.ofFn tr.answer.statement).flatMap le
  rw [List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  exact read_le (slots i)

theorem file_loads (pass : ReleaseStream.check wire files = some d) :
    loads files.full = bytesOf (List.ofFn d.tr.answer.statement) := by
  obtain ⟨_,_,_,full,_⟩ := ReleaseStream.expansion pass
  rw [← full]
  exact loads_exact (ReleaseStream.verified pass).source

/-- The only decoded shape used here is the direct singleton with empty
proof. The adapter scalar is big endian. Do not reverse bytes within it. -/
def argument (bs : Buf) : Option Buf :=
  match V33.NativeRoute.Finalized.decode bs with
  | some ([u],[]) => some (scalar u)
  | _ => none

theorem argument_iff {s : Boundary.Hash} :
    argument message = some (List.ofFn s) ↔ message = direct s := by
  constructor
  · intro ok
    unfold argument at ok
    split at ok
    · rename_i u dec
      have data : scalar u = scalar (uint s) :=
        (Option.some.inj ok).trans (uint_bytes s).symm
      have same : u = uint s := V33.Guest.be_inj (n := 32) data
      rw [same] at dec
      exact (V33.NativeRoute.Finalized.decode_iff.mp dec).2
    · contradiction
  · rintro rfl
    rw [argument,(V33.NativeRoute.Finalized.direct_shape s).2.2]
    exact congrArg some (uint_bytes s)

/-- Compare three upstream sources. No digest of the expected return and
no digest of the received return is used in the statement comparison. -/
def upstream (f : Files) (message sample : Buf) : Bool :=
  decide (argument message = some sample ∧ loads f.full = sample ∧
    f.carrier ≠ typed zero)

/-- Independent Core observation. This check never reads registers.bin. -/
def coreBytes (f : Files) (core : Buf) : Bool :=
  decide (core.take 32 = List.ofFn key ∧ core.drop 32 = loads f.full)

structure BoundBytes (wire : Buf) (f : Files) (message : Buf) (b : Batch)
    (d : Report) : Prop where
  release : ReleaseStream.release wire f = some d
  reader : ReleaseStream.check wire f = some d
  call : message = direct (outputStatement b)
  high : d.tr.answer.digest = regs key
  low : d.tr.answer.statement = regs (outputStatement b)
  value : d.value = queryBytes b
  tag : f.carrier = typed (receiptId b)
  nonzero : receiptId b ≠ zero
  validate : ReleaseStream.validate wire f b = some d

theorem bind_bytes (rel : ReleaseStream.release wire files = some d)
    (src : upstream files message (outputBytes b) = true) :
    BoundBytes wire files message b d := by
  obtain ⟨pass,reg⟩ := Option.filter_eq_some_iff.mp rel
  have high := (ReleaseStream.registered_iff d).mp reg
  unfold upstream at src
  obtain ⟨arg,read,nz⟩ := of_decide_eq_true src
  rw [V33.Guest.outputBytes_eq] at arg read
  have low : d.tr.answer.statement = regs (outputStatement b) := by
    have e := (file_loads pass).symm.trans read
    rw [← V33.Guest.regs_bytes (outputStatement b)] at e
    have dec := congrArg wordsOf e
    rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes] at dec
    exact Boundary.ofFn_eq (Option.some.inj dec)
  have v : d.value = queryBytes b := by
    rw [ReleaseStream.Report.value,copy_exact,high,low]
    exact V33.Guest.abi_input _ _
  have tag : files.carrier = typed (receiptId b) := by
    have h := (ReleaseStream.layout pass).2.2.1
    rw [v] at h
    exact h
  refine ⟨rel,pass,argument_iff.mp arg,high,low,v,tag,
    fun e => nz (tag.trans (congrArg typed e)),?_⟩
  refine ReleaseStream.validate_iff.mpr ⟨pass,high,?_,nz⟩
  rw [v,queryBytes,List.drop_left' List.length_ofFn,V33.Guest.outputBytes_eq]

theorem copy_bytes (e : BoundBytes wire files message b d)
    (seen : coreBytes files core = true) :
    core = d.value ∧ core = files.registers.drop 32 ++ files.registers.take 32 ∧
      HistoryRead.fromCore core = some d.pair := by
  unfold coreBytes at seen
  obtain ⟨hi,lo⟩ := of_decide_eq_true seen
  rw [file_loads e.reader,e.low,V33.Guest.regs_bytes] at lo
  have eq : core = d.value := by
    rw [e.value,queryBytes,← hi,← lo,List.take_append_drop]
  exact ⟨eq,eq.trans (ReleaseStream.layout e.reader).2.1,
    by rw [eq,HistoryRead.core_order e.reader]⟩

/-- An executable check for an ordinary registered NC4 read. The sample
is an independent guest observation, not an assumed output of this reader. -/
def inspect (wire : Buf) (f : Files) (message sample core : Buf) : Option Report := do
  let d ← ReleaseStream.release wire f
  if upstream f message sample && coreBytes f core then some d else none

theorem inspect_iff :
    inspect wire files message sample core = some d ↔
      ReleaseStream.release wire files = some d ∧
      upstream files message sample = true ∧ coreBytes files core = true := by
  constructor
  · intro ok
    unfold inspect at ok
    obtain ⟨u,rel,test⟩ := Option.bind_eq_some_iff.mp ok
    split at test
    · rename_i yes
      cases Option.some.inj test
      exact ⟨rel,Bool.and_eq_true_iff.mp yes⟩
    · contradiction
  · rintro ⟨rel,up,copy⟩
    unfold inspect
    exact Option.bind_eq_some_iff.mpr ⟨d,rel,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨up,copy⟩)⟩

/-! ## Executable archive specialization -/

structure Archive where
  reads : ByteArray
  steps : ByteArray

/-- The shape-specific archive entry point uses the original two readers
on exactly the same read log and the original report. It does not replace
the generic release entry point for receipts of other shapes. -/
def inspectArchive (wire : Buf) (f : Files) (message sample core : Buf) (a : Archive) :
    Option TerminalChecks.Result := do
  let x ← TerminalChecks.validate true wire f a.reads a.steps
  let _ ← ArchiveReader.decode a.reads
  if upstream f message sample && coreBytes f core then some x else none

theorem archive_source {a : Archive} {z : TerminalChecks.Result}
    (ok : inspectArchive wire files message sample core a = some z) :
    inspect wire files message sample core = some z.cert.report ∧
    TerminalChecks.validate true wire files a.reads a.steps = some z ∧
    (∃ es mem, ArchiveReader.decode a.reads = some (es,mem) ∧ es.length = 67 ∧
      ArchiveReader.bytes a.reads = VerifierReads.wire es mem) ∧
    ArchiveReader.bytes a.reads =
      bytesOf (z.cert.actions.flatMap TranscriptSteps.Action.read) ∧
    ArchiveReader.bytes a.steps =
      bytesOf (TranscriptSteps.steps 0 z.cert.actions) ∧
    TranscriptSteps.run z.cert.report.a.stream 0 [] z.cert.actions = some z.cert.last := by
  unfold inspectArchive at ok
  obtain ⟨u,term,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨es,mem⟩,seen,test⟩ := Option.bind_eq_some_iff.mp rest
  split at test
  · rename_i yes
    cases Option.some.inj test
    obtain ⟨_,_,_,_,_,rs,ss,last⟩ :=
      TranscriptCertificate.return_and_actions (TerminalChecks.accepted term).1
    exact ⟨inspect_iff.mpr ⟨TerminalChecks.registered term,Bool.and_eq_true_iff.mp yes⟩,
      term,⟨es,mem,seen,ArchiveReader.wire_exact seen⟩,rs,ss,last⟩
  · contradiction


/-- A mismatched upper bank rules out registered archive use regardless
of the supplied carrier, proof counts, guest bytes or action files. -/
theorem archive_identity {a : Archive} {z : TerminalChecks.Result}
    (ok : inspectArchive wire files message sample core a = some z) :
    files.registers.drop 32 = List.ofFn key ∧
    z.cert.report.a.expected = V33.Pinned.imageHash V33.Pinned.approved ∧
    files.registers.length = 64 ∧ files.counts.length = 16 ∧
    files.full.length = 4 * z.cert.report.a.stream.length := by
  have rel := (inspect_iff.mp (archive_source ok).1).1
  obtain ⟨pass,reg⟩ := Option.filter_eq_some_iff.mp rel
  obtain ⟨n,r,c⟩ := ReleaseStream.byte_sizes (ReleaseStream.verified pass).parsed
  have hi : z.cert.report.value.take 32 = List.ofFn key := of_decide_eq_true reg
  have half : (files.registers.drop 32).length = 32 := by rw [List.length_drop,r]
  rw [(ReleaseStream.layout pass).2.1,List.take_left' half] at hi
  exact ⟨hi,(ReleaseStream.release_layout rel).2.1,r,c,n⟩

theorem archive_reject (a : Archive) (other : files.registers.drop 32 ≠ List.ofFn key) :
    inspectArchive wire files message sample core a = none := by
  cases h : inspectArchive wire files message sample core a with
  | none => rfl
  | some z => exact (other (archive_identity h).1).elim

/-! ## The actual input list, before commitment deduplication -/

structure BlockRead where
  block : V33.NativeRoute.History.Carrier
  inputs : List V33.NativeRoute.History.Input
  ordinal : Nat

/-- Verify the other input pairs with the unmodified release predicate.
Only exact copies of the checked (wire,typed id) may reuse that result. -/
def blockOK (bits : Nat) (bad : Adapter.Reader) (l : BlockRead)
    (wire tag : Buf) : Bool :=
  decide (l.block.keys.map typed).Nodup &&
    (l.block.keys.all fun k => decide (typed k ∈ l.inputs.map fun u => typed u.id)) &&
    (l.inputs.all fun u => decide (typed u.id ∈ l.block.keys.map typed) &&
      (decide (u.wire = wire ∧ typed u.id = tag) ||
        V33.NativeRoute.Release.accepts bits bad u.wire (typed u.id)))

def picked (l : BlockRead) (wire tag : Buf) : Bool :=
  match l.inputs[l.ordinal]? with
  | none => false
  | some u => decide (u.wire = wire ∧ typed u.id = tag)

def entry (bits : Nat) (bad : Adapter.Reader) (l : BlockRead) (wire : Buf)
    (f : Files) (message sample core : Buf) : Option Report := do
  let d ← inspect wire f message sample core
  if picked l wire f.carrier && blockOK bits bad l wire f.carrier then some d else none

variable {l : BlockRead} {env : V33.NativeRoute.History.Policy} {st : V33.NativeRoute.History.State}
  {archive : List V33.NativeRoute.History.Carrier}

theorem entry_parts (ok : entry bits bad l wire files message sample core = some d) :
    inspect wire files message sample core = some d ∧
    picked l wire files.carrier = true ∧ blockOK bits bad l wire files.carrier = true := by
  unfold entry at ok
  obtain ⟨u,read,test⟩ := Option.bind_eq_some_iff.mp ok
  split at test
  · rename_i both
    cases Option.some.inj test
    exact ⟨read,Bool.and_eq_true_iff.mp both⟩
  · contradiction

theorem tag_eq {a b : Boundary.Hash} (same : typed a = typed b) : a = b :=
  Boundary.ofFn_eq (List.cons.inj same).2

theorem distinct (xs : List Boundary.Hash) (ok : (xs.map typed).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons k xs ih =>
    rw [List.map_cons,List.nodup_cons] at ok
    exact List.nodup_cons.mpr ⟨fun h => ok.1 (List.mem_map.mpr ⟨k,h,rfl⟩),ih ok.2⟩

theorem block_checked (width : 32 ≤ bits) (e : BoundBytes wire files message b d)
    (all : blockOK bits env.bad l wire files.carrier = true)
    (attached : ∀ u ∈ l.inputs, env.attached l.block u.wire (typed u.id)) :
    V33.NativeRoute.History.Checked (V33.NativeRoute.Release.policy bits env) l.block l.inputs := by
  unfold blockOK at all
  obtain ⟨pair,pass⟩ := Bool.and_eq_true_iff.mp all
  obtain ⟨nd,cover⟩ := Bool.and_eq_true_iff.mp pair
  have row := List.all_eq_true.mp pass
  refine ⟨distinct _ (of_decide_eq_true nd),?_,?_⟩
  · intro k
    constructor
    · intro hk
      obtain ⟨u,hu,id⟩ := List.mem_map.mp
        (of_decide_eq_true (List.all_eq_true.mp cover k hk))
      exact ⟨u,hu,tag_eq id⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨k,hk,id⟩ := List.mem_map.mp
        (of_decide_eq_true (Bool.and_eq_true_iff.mp (row u hu)).1)
      exact (tag_eq id) ▸ hk
  · intro u hu
    refine ⟨attached u hu,?_⟩
    change V33.NativeRoute.Release.accepts bits env.bad u.wire (typed u.id) = true
    have either := (Bool.and_eq_true_iff.mp (row u hu)).2
    rw [Bool.or_eq_true] at either
    rcases either with same | ok
    · obtain ⟨hw,ht⟩ := of_decide_eq_true same
      rw [hw,ht]
      exact (V33.NativeRoute.Release.accepts_iff width env.bad _ _).mpr
        ⟨d.tr,(ReleaseStream.verified e.reader).source⟩
    · exact ok

/-- External facts about the fresh commit and the actual selected view.
There is no assumption about a query hit, live count, reader output or
membership of the expected receipt id in the persisted journal. -/
structure Backed (bits : Nat) (env : V33.NativeRoute.History.Policy) (st : V33.NativeRoute.History.State)
    (archive : List V33.NativeRoute.History.Carrier) (x : Input K) (l : BlockRead) : Prop where
  old : V33.NativeRoute.History.Trace (V33.NativeRoute.Release.policy bits env) st archive
  link : V33.NativeRoute.History.Extends (V33.NativeRoute.Release.policy bits env) st l.block
  attached : ∀ u ∈ l.inputs, env.attached l.block u.wire (typed u.id)
  stored : V33.NativeRoute.History.Persisted (V33.NativeRoute.History.advance st l.block) x.db
  view : prior x.ctx = ⟨l.block.height,l.block.nevm⟩
  active : x.ctx.active = true

structure Origin (bits : Nat) (env : V33.NativeRoute.History.Policy) (archive : List V33.NativeRoute.History.Carrier)
    (x : Input K) (l : BlockRead) (wire tag : Buf) : Prop where
  position : ∃ u, OuterDelivery.Located bits env (l.block :: archive) x
    ⟨l.block,0,l.inputs,l.ordinal,u⟩ ∧ u.wire = wire
  positive : 0 < x.ctx.number
  active : x.ctx.active = true
  live : 0 < x.db.live tag
  hit : V33.NativeRoute.readAt x.db (prior x.ctx) tag = some true
  yes : OuterDelivery.parent x

theorem origin (width : 32 ≤ bits) (s : Backed bits env st archive x l)
    (e : BoundBytes wire files message x.batch d)
    (pick : picked l wire files.carrier = true)
    (all : blockOK bits env.bad l wire files.carrier = true) :
    Origin bits env archive x l wire files.carrier := by
  have cert := block_checked (env := env) (l := l) width e all s.attached
  have run := V33.NativeRoute.History.Trace.fresh s.old s.link cert
  unfold picked at pick
  split at pick
  · contradiction
  rename_i u atIndex
  obtain ⟨same,tag⟩ := of_decide_eq_true pick
  have id : u.id = receiptId x.batch := tag_eq (tag.trans e.tag)
  have keyIn := (cert.keys _).mpr ⟨u,List.mem_iff_getElem?.mpr ⟨l.ordinal,atIndex⟩,id⟩
  have top : l.block.height = x.db.head := s.link.next.trans s.stored.head.symm
  have floor : x.db.floor ≤ start x.db.head := by
    rw [s.stored.floor,s.stored.head]
    exact (V33.NativeRoute.History.retained_window run).1
  have window : start x.db.head ≤ l.block.height := by
    rw [top]
    unfold start
    split <;> omega
  have lo := floor.trans window
  have canon : x.db.canonical l.block.height = l.block.nevm := by
    rw [s.stored.canonical _ lo top.le]
    change (if l.block.height = st.head+1 then l.block.nevm else
      st.canonical l.block.height) = l.block.nevm
    exact ite_eq_left s.link.next
  have mem : typed (receiptId x.batch) ∈ x.db.journal l.block.height := by
    rw [s.stored.rows _ lo top.le]
    change _ ∈ V33.NativeRoute.History.write st.journal (st.head+1) l.block.row l.block.height
    rw [V33.NativeRoute.History.write,ite_eq_left s.link.next]
    exact (V33.NativeRoute.History.typed_row _ _).mpr keyIn
  have live := (V33.NativeRoute.History.live_iff run s.stored (receiptId x.batch)).mpr
    ⟨l.block.height,window,top.le,mem⟩
  have avail : Available x.db ⟨l.block.height,l.block.nevm⟩ :=
    ⟨s.link.nonzero,canon,top.le,by
      change x.db.floor ≤ start l.block.height
      rwa [top]⟩
  have hit : V33.NativeRoute.readAt x.db (prior x.ctx) (typed (receiptId x.batch)) = some true := by
    have ready : ¬ ¬Available x.db ⟨l.block.height,l.block.nevm⟩ := fun no => no avail
    rw [s.view,V33.NativeRoute.readAt,ite_eq_right ready]
    have h : (⟨l.block.height,l.block.nevm⟩ : V33.NativeRoute.View).height = x.db.head := top
    rw [ite_eq_left h,decide_eq_true live]
  have prev : x.ctx.number - 1 = l.block.height :=
    congrArg V33.NativeRoute.View.height s.view
  have pos : 0 < l.block.height := by rw [s.link.next]; omega
  have early : l.block.height < x.ctx.number := by omega
  have age : x.ctx.number - l.block.height ≤ 50001 := by omega
  exact ⟨⟨u,⟨rfl,s.link.auth,pos,early,age,canon.symm,mem,cert,atIndex,id⟩,same⟩,
    by omega,s.active,by rw [e.tag]; exact live,by rw [e.tag]; exact hit,
    (V33.NativeRoute.verify_iff ..).mpr ⟨e.nonzero,s.active,hit⟩⟩

/-- The storage key is typed. The 0x67 argument is a selector followed by
the untyped digest. The recorded 64 Core bytes are its actual preimage. -/
theorem observed_query (e : BoundBytes x.wire files message x.batch d)
    (loc : Origin bits env archive x l x.wire files.carrier)
    (seen : coreBytes files core = true) :
    typed (keccak core) = files.carrier ∧ 0 < x.db.live (typed (keccak core)) ∧
    (V33.NativeRoute.query (keccak core)).length = 36 ∧
    V33.NativeRoute.invoke x.db (prior x.ctx) x.ctx.active 0x67
      (V33.NativeRoute.query (keccak core)) = some (List.ofFn (keccak core)) := by
  have same : typed (keccak core) = files.carrier := by
    rw [(copy_bytes e seen).1,e.value]
    exact e.tag.symm
  have nz : keccak core ≠ zero := by
    rw [(copy_bytes e seen).1,e.value]
    exact e.nonzero
  refine ⟨same,by rw [same]; exact loc.live,(V33.NativeRoute.query_bytes _).1,?_⟩
  apply (V33.NativeRoute.echo_iff _ _ _ _ nz).mpr
  rw [same]
  exact ⟨loc.active,loc.hit⟩

theorem no_clash (e : BoundBytes wire files message b d) :
    ¬ Different keccak d.tr.answer (regs key) (regs (outputStatement b)) := by
  intro diff
  apply diff.1
  rw [e.high,e.low]

/-- Original NC4 consumption, actual terminal answer, four independent
counter words and the exact ordinal in the newly supplied input list. -/
theorem at_entry (valid : Digest → Prop) (width : 32 ≤ bits)
    (s : Backed bits env st archive x l)
    (ok : entry bits env.bad l x.wire files message (outputBytes x.batch) core = some d) :
    Origin bits env archive x l x.wire files.carrier ∧
    OuterDelivery.Selected valid bits env.bad x d.tr ∧
    ReturnBridge.Readback iterations (ReleaseReadback.model valid) key bits env.bad x d.a ∧
    d.tr.rest = [] ∧ d.a.meter = NC1.encoded ⟨0,d.rounds,0,3⟩ d.components ∧
    0 < d.rounds ∧ 4 ≤ d.rounds + 3 ∧ d.rounds + 3 ≤ 10 ∧
    d.rounds + 3 ≤ d.components ∧ d.components ≤ 4095 ∧
    V33.NativeRoute.Release.output bits env.bad x.wire = some core ∧
    HistoryRead.fromCore core = some d.pair ∧
    d.pair = (regs key,regs (outputStatement x.batch)) := by
  obtain ⟨read,pick,all⟩ := entry_parts ok
  obtain ⟨rel,raw,copy⟩ := inspect_iff.mp read
  have e := bind_bytes rel raw
  have whereAt := origin width s e pick all
  have src := (ReleaseStream.verified e.reader).source
  rw [e.tag] at src
  have sel := OuterDelivery.select valid width (fallback := env.bad) whereAt.yes src
  have rb := ReleaseStream.readback (x := x) valid width env.bad e.validate whereAt.active whereAt.hit
  obtain ⟨_,_,_,meter,pos,lo,hi,n,cap⟩ := ReleaseStream.counts e.reader
  obtain ⟨same,_,pair⟩ := copy_bytes e copy
  refine ⟨whereAt,sel,rb.1,sel.exhausted,meter,pos,lo,hi,n,cap,?_,pair,Prod.ext e.high e.low⟩
  rw [sel.bytes,same,ReleaseStream.Report.value,copy_exact]

/-! ## The command, indexed adapter query and CPU publication -/

open V33.NativeRoute.Finalized (openCall projection)
variable {q : Command C} {g : Run} {s : GuestPublication.Site} {u : Bound C}
  {m : Engine B K A} {rs : Journal} {y : Publication D} {r : Provider}
  {t : Reservation.Output D} {h : ReleaseStream.History}
  {i : FixedInputs.Selection W} {p : FixedInputs.Program S K A}
  {o : HistoryRead.Observation D}

def program (u : Bound C) (m : Engine B K A) := FixedExecution.compile (driver u.app m)

/-- The independent physical publication predicate follows without a CPU
reservation or any assumption about the selected chain. In particular,
GuestPublication.exported_run now applies to these raw observations. -/
theorem exported (run : GuestPublication.replay q = some g)
    (labels : GuestPublication.matchesLabels q g y.labels = true)
    (seen : inspect y.wire y.files y.adapterInput q.sample.registers y.core = some d) :
    GuestPublication.exported q g y = some d := by
  obtain ⟨_,_,_,host,reg,_⟩ := GuestPublication.sample run
  rw [reg,← host] at seen
  obtain ⟨rel,up,copy⟩ := inspect_iff.mp seen
  have e := bind_bytes rel up
  have eq := (copy_bytes e copy).1.symm
  simp only [GuestPublication.exported,labels,↓reduceIte,e.validate,Option.bind_eq_bind,
    Option.bind_some,eq]

theorem batch_at (i : FixedInputs.Selection W) (p : FixedInputs.Program S K A)
    (rs : Journal) : (inputAt i p rs).batch = i.batch := by
  change (FixedInputs.finish i p (Chronology.seen rs)).batch = i.batch
  exact congrArg (fun z : Input K => z.batch) (FixedInputs.finish_eq i p (Chronology.seen rs))

theorem fields (run : GuestPublication.replay q = some g)
    (choose : GuestPublication.selectSite q g s = some u)
    (pub : GuestPublication.publication q g u m rs y = true) :
    let i := selection u
    let p := program u m
    let x := inputAt i p rs
    let a := (GuestPublication.observe q s u y).call
    a.requestId = i.batchId ∧ FixedInputs.status i p (Chronology.seen rs) = .candidate ∧
    x.wire = y.wire ∧ x.batch = g.result.b ∧ q.sample.registers = outputBytes x.batch ∧
    HistoryRead.batchOK i.guest a x.batch = true := by
  intro i p x a
  have bind := GuestPublication.binding run choose
  obtain ⟨labels,_,_,phase,_,wireEq⟩ := GuestPublication.published pub
  obtain ⟨proof,work,_⟩ := GuestPublication.cycles run labels
  have id : q.id = u.app.id := by rw [bind.app]
  have job : q.id = u.site.pending.number := id.trans u.number
  have status := (FixedExecution.handoff u (driver u.app m) (Chronology.seen rs)).2.1
  rw [phase] at status
  have shape : x.batch = guestBatch u.site.old u.site.pending := batch_at i p rs
  have batch : x.batch = g.result.b := shape.trans bind.fields
  obtain ⟨_,_,_,host,reg,_⟩ := GuestPublication.sample run
  refine ⟨id,status,wireEq,batch,by rw [batch,host,reg],?_⟩
  obtain ⟨_,_,_,_,raw,_,_⟩ := GuestPublication.source run
  have tape : ReleaseStream.le32 q.sample.tape = some u.guest.tape := by
    rw [ReleaseStream.le32_eq,← raw,← bind.guest]
    exact u.guest.decoded
  have op : openCall s.addresses.diamond (wide u.site.pending.number)
      (wide u.site.pending.number) s.calldata =
      some (projection u.site.old (intoStored u.site.pending)) := by
    rw [bind.call]
    exact V33.NativeRoute.Finalized.call_projection _ _ _
  rw [shape]
  change HistoryRead.batchOK u.guest (GuestPublication.observe q s u y).call _ = true
  simp only [HistoryRead.batchOK,GuestPublication.observe,op]
  exact decide_eq_true ⟨proof.symm,work.trans proof.symm,job,u.consecutive.trans
    (congrArg (fun n : BitVec 64 => n.toNat) id.symm),tape,bind.eligible.1,bind.call,rfl,rfl,
    (V33.NativeRoute.Finalized.output_fields u.site.old u.site.pending).1.symm⟩

/-- These checks read the selected provider and the observed ABI reply.
Compute the reply expected from the observed Core preimage and the live
reference count. No positive return is required by this byte comparison. -/
def providerOK (r : Provider) (x : Input K) (a : HistoryRead.Runtime) : Bool :=
  let v := V33.NativeRoute.selected x.ctx
  decide (r.view v a.addresses.diamond [0x34,0x08,0xe4,0x70] = some (word 5757) ∧
    r.view v a.addresses.diamond [0x46,0x65,0x7f,0xe9] = some (word a.addresses.adapter.toNat) ∧
    r.code v a.addresses.adapter = some (runtime key) ∧
    r.view v a.addresses.adapter [0x9e,0x89,0x45,0xd2] =
      some (List.ofFn (keccak (keyMaterial key))) ∧
    a.adapterReply = boolWord (decide (0 < x.db.live (typed (keccak a.core)))))

open V33.NativeRoute.Finalized (arguments)

private theorem call_result {db : V33.NativeRoute.Index} {v : V33.NativeRoute.View}
    {active : Bool} {bs : Buf} {xs proof : V33.NativeRoute.Finalized.Scalars}
    (parsed : V33.NativeRoute.Finalized.decode bs = some (xs,proof))
    (hit : arguments keccak db v active key xs proof = some true) :
    V33.NativeRoute.Finalized.contract keccak db v active key bs =
      some (boolWord true) := by
  rw [V33.NativeRoute.Finalized.contract,parsed]
  simp only [Option.bind_eq_bind,Option.bind_some,hit,Option.map_some]

theorem site {a : HistoryRead.Runtime} {guest : GuestInput.Data}
    (e : BoundBytes x.wire files a.adapterInput x.batch d)
    (loc : Origin bits env archive x l x.wire files.carrier)
    (seen : coreBytes files a.core = true)
    (ok : providerOK r x a = true) (batch : HistoryRead.batchOK guest a x.batch = true) :
    OuterDelivery.Site r x a := by
  unfold providerOK at ok
  dsimp only at ok
  obtain ⟨chain,target,code,vk,reply⟩ := of_decide_eq_true ok
  have live := (observed_query e loc seen).2.1
  rw [decide_eq_true live] at reply
  obtain ⟨_,_,_,_,_,_,_,encoded,_,_,shape⟩ := HistoryRead.batch batch
  refine ⟨loc.positive,chain,target,code,vk,?_,?_,?_⟩
  · exact (congrArg (V33.NativeRoute.Finalized.eraCall a.addresses.diamond
        (wide a.pending.number) (wide a.pending.number)) encoded).trans
      ((V33.NativeRoute.Finalized.era_calldata _ _ _).trans
        (congrArg some ((congrArg (fun b => direct (outputStatement b)) shape.symm).trans e.call.symm)))
  · rw [e.call,reply]
    exact call_result (V33.NativeRoute.Finalized.direct_shape _).2.2
      ((V33.NativeRoute.Finalized.response_iff ..).mpr loc.yes)
  · rw [reply]
    exact (V33.NativeRoute.Finalized.bool_roundtrip true).2

/-- The remaining independent tests. The trace, reservation and launches
are read without assuming a return. The tuple uses the first actual ticket
and the actual history decoder. This routine does not run the NC4 verifier. -/
def cpuSide (i : FixedInputs.Selection W) (p : FixedInputs.Program S K A)
    (rs : Journal) (r : Provider) (o : HistoryRead.Observation D) (d : Report) :
    Option (Reservation.Output D × ReleaseStream.History) := do
  let t ← (Reservation.returned o.attempts).head?
  let h ← HistoryRead.read o.pipeline
  if GuestPublication.auditAt i p rs = true ∧
      Chronology.events rs = Reservation.observed o.attempts ∧
      providerOK r (FixedInputs.finish i p (Chronology.seen rs)) o.call = true ∧
      Reservation.replay quota o.used o.attempts = true ∧
      HistoryRead.aligns o.pipeline d t = true ∧
      HistoryRead.framesOK o.call.requestId o.frames.reverse t.layers t.runs.reverse = true
  then some (t,h) else none

theorem make_front (req : o.call.requestId = i.batchId)
    (cand : FixedInputs.status i p (Chronology.seen rs) = .candidate)
    (batch : HistoryRead.batchOK i.guest o.call (inputAt i p rs).batch = true)
    (e : BoundBytes (inputAt i p rs).wire o.files o.call.adapterInput (inputAt i p rs).batch d)
    (loc : Origin bits env archive (inputAt i p rs) l (inputAt i p rs).wire o.files.carrier)
    (copy : coreBytes o.files o.call.core = true)
    (cpu : cpuSide i p rs r o d = some (t,h)) :
    OuterDelivery.Front i p rs r o t h d := by
  unfold cpuSide at cpu
  obtain ⟨t',first,rest⟩ := Option.bind_eq_some_iff.mp cpu
  obtain ⟨h',read,test⟩ := Option.bind_eq_some_iff.mp rest
  split at test
  · rename_i guardOK
    obtain ⟨audit,events,views,reserved,aligned,frames⟩ := guardOK
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj test)
    rw [GuestPublication.audit_exact,← BudgetProjection.audit_eq] at audit
    exact ⟨req,cand,audit,events,batch,site e loc copy views batch,first,reserved,read,e.reader,
      aligned,frames,e.tag⟩
  · contradiction

/-- No supplied Front, batchOK, readAt, copied, no-clash, output equality,
routeOK or checkReturn premise. The command and exported observation
are used verbatim, including the CPU journal before the selected return. -/
theorem publication_front (width : 32 ≤ bits)
    (run : GuestPublication.replay q = some g)
    (choose : GuestPublication.selectSite q g s = some u)
    (pub : GuestPublication.publication q g u m rs y = true)
    (base : Backed bits env st archive (inputAt (selection u) (program u m) rs) l)
    (check : entry bits env.bad l y.wire y.files y.adapterInput q.sample.registers y.core = some d)
    (cpu : cpuSide (selection u) (program u m) rs r (GuestPublication.observe q s u y) d =
      some (t,h)) :
    let i := selection u
    let p := program u m
    let x := inputAt i p rs
    let o := GuestPublication.observe q s u y
    OuterDelivery.Front i p rs r o t h d ∧ OuterDelivery.copied o ∧
    ¬ OuterDelivery.clash x d := by
  intro i p x o
  obtain ⟨id,cand,wireEq,_,reg,batch⟩ := fields run choose pub
  rw [← wireEq,reg] at check
  obtain ⟨seen,pick,all⟩ := entry_parts check
  obtain ⟨rel,raw,copy⟩ := inspect_iff.mp seen
  have e := bind_bytes rel raw
  have loc := origin width base e pick all
  exact ⟨make_front (i := selection u) (p := program u m) (o := GuestPublication.observe q s u y)
    id cand batch e loc copy cpu,(copy_bytes e copy).2.1,no_clash e⟩

theorem verify_publication (width : 32 ≤ bits)
    (run : GuestPublication.replay q = some g)
    (choose : GuestPublication.selectSite q g s = some u)
    (pub : GuestPublication.publication q g u m rs y = true)
    (base : Backed bits env st archive (inputAt (selection u) (program u m) rs) l)
    (check : entry bits env.bad l y.wire y.files y.adapterInput q.sample.registers y.core = some d)
    (cpu : cpuSide (selection u) (program u m) rs r (GuestPublication.observe q s u y) d =
      some (t,h)) :
    BudgetProjection.verify (selection u) (program u m) rs r (GuestPublication.observe q s u y) =
      some (t,h,d) ∧
    GuestPublication.validate q s m rs r y = some (g,u,t,h,d) := by
  have yes := OuterDelivery.verify_iff.mpr (publication_front width run choose pub base check cpu)
  refine ⟨yes,?_⟩
  rw [BudgetProjection.verify_eq] at yes
  unfold program at yes
  rw [GuestPublication.validate_exact]
  simp only [GuestPublication.check,run,Option.bind_eq_bind,Option.bind_some,choose,pub,
    ↓reduceIte,yes]

theorem return_publication (valid : Digest → Prop) (width : 32 ≤ bits)
    (run : GuestPublication.replay q = some g)
    (choose : GuestPublication.selectSite q g s = some u)
    (pub : GuestPublication.publication q g u m rs y = true)
    (base : Backed bits env st archive (inputAt (selection u) (program u m) rs) l)
    (check : entry bits env.bad l y.wire y.files y.adapterInput q.sample.registers y.core = some d)
    (cpu : cpuSide (selection u) (program u m) rs r (GuestPublication.observe q s u y) d =
      some (t,h)) :
    let i := selection u
    let p := program u m
    let x := inputAt i p rs
    OuterDelivery.Selected valid bits env.bad x d.tr ∧
    Chronology.seen rs = fixed (FixedInputs.stopped i p) ∧
    V33.NativeRoute.Release.output bits env.bad x.wire = some y.core ∧
    HistoryRead.fromCore y.core = some d.pair ∧
    ReleaseCertificate.Capture (FixedInputs.game i p) (FixedInputs.plan p) bits env.bad rs
      (some d.pair) ∧
    Certificates.Returned iterations (FixedInputs.game i p) (FixedInputs.plan p)
      (ReleaseReadback.model valid) key bits env.bad i.guest rs
      (ReleaseCertificate.observation i.guest (some d.pair)) d.pair.1 d.pair.2 := by
  intro i p x
  obtain ⟨front,copied,clean⟩ := publication_front width run choose pub base check cpu
  obtain ⟨sel,exit⟩ := OuterDelivery.return_cases valid width env.bad front
  exact ⟨sel,((exit.resolve_left (fun no => no copied)).resolve_left clean).2⟩

/-! ## Registered archive and selected occurrence -/

def archiveEntry (bits : Nat) (bad : Adapter.Reader) (l : BlockRead) (q : Command C)
    (y : Publication D) (a : Archive) : Option TerminalChecks.Result := do
  let z ← inspectArchive y.wire y.files y.adapterInput q.sample.registers y.core a
  if picked l y.wire y.files.carrier && blockOK bits bad l y.wire y.files.carrier
  then some z else none

theorem archive_entry {a : Archive} {z : TerminalChecks.Result}
    (ok : archiveEntry bits bad l q y a = some z) :
    entry bits bad l y.wire y.files y.adapterInput q.sample.registers y.core = some z.cert.report ∧
    inspectArchive y.wire y.files y.adapterInput q.sample.registers y.core a = some z ∧
    (∃ site : GkrOrigin.Site z.cert.report.tr.events 0,
      GkrDigestSteps.Bound z.cert.report (ArchiveReader.bytes a.reads)
        (ArchiveReader.bytes a.steps) z.calls site) ∧
    ∃ u v w k, WhirLocal.Continuation.Aligned z.cert.report z.phases u v w k
      (ArchiveReader.bytes a.reads) := by
  unfold archiveEntry at ok
  obtain ⟨x,read,test⟩ := Option.bind_eq_some_iff.mp ok
  split at test
  · rename_i good
    cases Option.some.inj test
    have found := archive_source read
    refine ⟨?_,read,TerminalChecks.aligned found.2.1⟩
    unfold entry
    exact Option.bind_eq_some_iff.mpr ⟨_,found.1,ite_eq_left good⟩
  · contradiction

/-- One and the same archive record, guest, CPU return, and input ordinal.
The release test cannot be bypassed by recomputing a historical carrier. -/
theorem archive_return {a : Archive} {z : TerminalChecks.Result}
    (valid : Digest → Prop) (width : 32 ≤ bits)
    (run : GuestPublication.replay q = some g)
    (choose : GuestPublication.selectSite q g s = some u)
    (pub : GuestPublication.publication q g u m rs y = true)
    (base : Backed bits env st archive (inputAt (selection u) (program u m) rs) l)
    (check : archiveEntry bits env.bad l q y a = some z)
    (cpu : cpuSide (selection u) (program u m) rs r (GuestPublication.observe q s u y)
      z.cert.report = some (t,h)) :
    let i := selection u
    let p := program u m
    let x := inputAt i p rs
    let report := z.cert.report
    (∃ item, OuterDelivery.Located bits env (l.block :: archive) x
      ⟨l.block,0,l.inputs,l.ordinal,item⟩ ∧ item.wire = y.wire) ∧
    GuestPublication.validate q s m rs r y = some (g,u,t,h,report) ∧
    OuterDelivery.Selected valid bits env.bad x report.tr ∧
    ReturnBridge.Readback iterations (ReleaseReadback.model valid) key bits env.bad x report.a ∧
    V33.NativeRoute.Release.output bits env.bad y.wire = some y.core ∧
    HistoryRead.fromCore y.core = some report.pair ∧
    report.pair = (regs key,regs (outputStatement g.result.b)) ∧
    ReleaseCertificate.Capture (FixedInputs.game i p) (FixedInputs.plan p) bits env.bad rs
      (some report.pair) ∧
    Certificates.Returned iterations (FixedInputs.game i p) (FixedInputs.plan p)
      (ReleaseReadback.model valid) key bits env.bad i.guest rs
      (ReleaseCertificate.observation i.guest (some report.pair)) report.pair.1 report.pair.2 := by
  intro i p x report
  have test := (archive_entry check).1
  have audit := (verify_publication width run choose pub base test cpu).2
  obtain ⟨sel,_,bytes,recovered,cap,ret⟩ :=
    return_publication valid width run choose pub base test cpu
  obtain ⟨_,_,hw,hb,reg,_⟩ := fields run choose pub
  rw [← hw,reg] at test
  obtain ⟨loc,_,rb,_,_,_,_,_,_,_,_,_,pair⟩ := at_entry valid width base test
  have pos := loc.position
  rw [hw] at pos bytes
  rw [hb] at pair
  exact ⟨pos,audit,sel,rb,bytes,recovered,pair,cap,ret⟩

/-! ## Independent wires on the original population -/

noncomputable section
open scoped Classical
open OuterDelivery (stopInput onWires Ready)
variable {L : Type}

structure Source where
  previous : V33.NativeRoute.History.State
  older : List V33.NativeRoute.History.Carrier
  block : BlockRead
  files : Files
  message : Buf
  core : Buf

/-- In this version the expected preimage comes directly from the public
batch of the fixed stop. No identification of the two wires is required. -/
def Supplied (bits : Nat) (env : V33.NativeRoute.History.Policy)
    (x : Input K) (w : Buf) (a : Source) : Prop :=
  Backed bits env a.previous a.older x a.block ∧
  (entry bits env.bad a.block w a.files a.message (outputBytes x.batch) a.core).isSome = true

theorem supplied (width : 32 ≤ bits) {a : Source}
    (ok : Supplied bits env x wire a) :
    (∃ pos, OuterDelivery.Located bits env (a.block.block :: a.older) x pos ∧
      pos.item.wire = wire ∧ pos.inputIndex = a.block.ordinal ∧ pos.archiveIndex = 0) ∧
    (∀ tr : ReleaseStream.Trace, checked V33.NativeRoute.Settlement.cache
      V33.NativeRoute.Release.plan keccak wire (typed (receiptId x.batch)) tr →
      ¬ Different keccak tr.answer (regs key) (regs (outputStatement x.batch))) := by
  obtain ⟨base,read⟩ := ok
  obtain ⟨d,pass⟩ := Option.isSome_iff_exists.mp read
  obtain ⟨test,pick,all⟩ := entry_parts pass
  obtain ⟨rel,raw,_⟩ := inspect_iff.mp test
  have e := bind_bytes rel raw
  obtain ⟨u,loc,same⟩ := (origin width base e pick all).position
  refine ⟨⟨⟨a.block.block,0,a.block.inputs,a.block.ordinal,u⟩,loc,same,rfl,rfl⟩,?_⟩
  intro tr src
  have sameTrace := Option.some.inj (src.1.symm.trans (ReleaseStream.verified e.reader).source.1)
  subst tr
  exact no_clash e

/-- The old typed-preimage exit is eliminated for source-checked deliveries.
All other coins stay in cs. A supply proof for actual deliveries, and any
numerical bound on missing CPU evidence, are independent obligations. -/
theorem published_exact (family : FixedInputs.Family C L W S K A)
    (obs : C → BudgetProjection.Evidence D) (width : 32 ≤ bits)
    (env : V33.NativeRoute.History.Policy) (cs : Finset C) (sent : C → Option Buf)
    (a : C → Source)
    (supply : ∀ c ∈ cs, ∀ w, sent c = some w →
      Supplied bits env (stopInput family c) w (a c)) :
    BudgetProjection.errors family obs cs (onWires bits env.bad sent) =
      (cs.filter fun c => sent c ≠ none ∧ ¬ Ready family obs c).card := by
  have positions : ∀ c ∈ cs, ∀ w, sent c = some w →
      ∃ p, OuterDelivery.Located bits env ((a c).block.block :: (a c).older)
        (stopInput family c) p ∧ p.item.wire = w := by
    intro c hc w hw
    obtain ⟨p,loc,eq,_⟩ := (supplied width (supply c hc w hw)).1
    exact ⟨p,loc,eq⟩
  rw [OuterDelivery.published_exact family obs width env cs sent
    (fun c => (a c).block.block :: (a c).older) positions]
  congr 1
  ext c
  rw [Finset.mem_filter,Finset.mem_filter]
  constructor
  · rintro ⟨hc,present,missing | diff⟩
    · exact ⟨hc,present,missing⟩
    · obtain ⟨w,tr,hw,src,clash⟩ := diff
      exact ((supplied width (supply c hc w hw)).2 tr src clash).elim
  · rintro ⟨hc,present,missing⟩
    exact ⟨hc,present,Or.inl missing⟩

end

#print axioms slot
#print axioms loads
#print axioms read_le
#print axioms loads_exact
#print axioms file_loads
#print axioms argument
#print axioms argument_iff
#print axioms upstream
#print axioms coreBytes
#print axioms BoundBytes
#print axioms bind_bytes
#print axioms copy_bytes
#print axioms inspect
#print axioms inspect_iff
#print axioms Archive
#print axioms inspectArchive
#print axioms archive_source
#print axioms archive_identity
#print axioms archive_reject
#print axioms BlockRead
#print axioms blockOK
#print axioms picked
#print axioms entry
#print axioms entry_parts
#print axioms tag_eq
#print axioms distinct
#print axioms block_checked
#print axioms Backed
#print axioms Origin
#print axioms origin
#print axioms observed_query
#print axioms no_clash
#print axioms at_entry
#print axioms program
#print axioms exported
#print axioms batch_at
#print axioms fields
#print axioms providerOK
#print axioms site
#print axioms cpuSide
#print axioms make_front
#print axioms publication_front
#print axioms verify_publication
#print axioms return_publication
#print axioms archiveEntry
#print axioms archive_entry
#print axioms archive_return
#print axioms Source
#print axioms Supplied
#print axioms supplied
#print axioms published_exact

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.OuterSource
