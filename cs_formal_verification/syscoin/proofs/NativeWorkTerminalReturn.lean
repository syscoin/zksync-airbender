import NativeWorkReducedLimits
import NativeWorkReducedCapture
import NativeWorkWorkerRecords
import NativeWorkSuffixWire
import NativeWorkSuffixProjection
import NativeWorkOpeningTrace
import NativeWorkTranscriptSteps
import NativeWorkTranscriptCertificate
import NativeWorkReleaseStream
import NativeWorkReleaseBinding
import NativeWorkReleaseDebits
import NativeWorkReadCheck
import NativeWorkReleaseCertificate
import NativeWorkDispatch
import NativeWorkDispatchExit
import NativeWorkMatches
import NativeWorkSlots
import NativeWorkCoreReceiptControl
import NativeWorkHistoryRead
import NativeWorkHistoryFrames
import NativeWorkReservation

/-!
FF09 v33, 4461103b5b799cf6a41533d315f070e03de73e2e.
Private ff09_terminal.rs after parent_capture_test and reduced_source_test.
Reviewed terminal_capture_test.patch at 849000e, SHA-256
79fcc5f6e26433ebd9af714ac909d3011951ef6444fabfc812a43ca81622c0fd.
Rust sites include work_dispatch.rs (header, checked, check_artifact),
prover_pipeline/src/lib.rs and program_proof.rs (unified flattening).
No modification of F9PC-1. Sizes below are in bytes unless named otherwise.

The four named inputs are separate from capture.le32 and observations.le32.
The sparse wire and typed receipt must be supplied independently. The history
meter and frames are projections of the original history, before comparison.
The test tap is scoped to a single non-base RecursionUnified verification
in EthproofsSoundnessCalc mode. File content cannot prove that the tap ran,
that the directory was published atomically or that all attempts were logged.
The current transcript verifier supports a particular geometry. Out-of-profile,
missing, interrupted and unpublished outcomes remain in the input population.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.TerminalReturn

open NativeChain hiding record
open NativeChain.Boundary NativeReceiptBudget NativeReceiptBudget.Machine
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf wordsOf bytes_words words_bytes)
open V33.Guest (Buf Batch key regs keccak outputBytes receiptId)
open V33.NativeRoute (prior)
open V33.NativeRoute.Finalized (Provider)
open Ledger.NativeAdaptiveOracle.WorkStops
open CPU CPU.Bridge.Sequence
open ReducedReader.BankReadback
open ReducedReader.BankReadback.ParentCapture
open TranscriptCertificate (Certificate)
open TranscriptSteps (Action)

attribute [local irreducible] ReleaseStream.check ReleaseStream.readWire
  TranscriptCertificate.validate TranscriptSteps.check V33.Guest.keccak V33.Pinned.digest
  ParentCapture.recover ParentCapture.load WorkerRecords.read
  HistoryRead.read

/-! The direct return has no length prefix. The NC1 words follow x10..25
in the producer's order. The swap of the two 32-byte halves is later. -/

structure Direct where
  output : Fin 16 → Word
  tag : Fin 4 → Word

def Direct.words (r : Direct) : Words := List.ofFn r.output ++ List.ofFn r.tag
def Direct.emit (r : Direct) : Buf := bytesOf r.words

def direct (b : Buf) : Option Direct := do
  let o ← ReleaseStream.vector 16 (b.take 64)
  let m ← ReleaseStream.vector 4 (b.drop 64)
  return ⟨o,m⟩

theorem word_bytes (ws : Words) : (bytesOf ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (NC4.Sparse.le w ++ bytesOf ws).length = _
    rw [List.length_append,show (NC4.Sparse.le w).length = 4 from rfl,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem direct_sizes (r : Direct) :
    r.words.length = 20 ∧ r.emit.length = 80 ∧
    r.emit = bytesOf (List.ofFn r.output) ++ bytesOf (List.ofFn r.tag) := by
  have n : r.words.length = 20 := by
    rw [Direct.words,List.length_append,List.length_ofFn,List.length_ofFn]
  refine ⟨n,by rw [Direct.emit,word_bytes,n],?_⟩
  exact List.flatMap_append

theorem direct_iff {b : Buf} {r : Direct} : direct b = some r ↔ b = r.emit := by
  constructor
  · intro ok
    unfold direct at ok
    obtain ⟨o,a,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨m,d,e⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj e
    have lo := bytes_words (ReleaseStream.vector_iff.mp a)
    have hi := bytes_words (ReleaseStream.vector_iff.mp d)
    rw [(direct_sizes _).2.2]
    exact (List.take_append_drop 64 b).symm.trans (congrArg₂ List.append lo.symm hi.symm)
  · rintro rfl
    have n : (bytesOf (List.ofFn r.output)).length = 64 := by
      rw [word_bytes,List.length_ofFn]
    rw [direct,(direct_sizes r).2.2,List.take_left' n,List.drop_left' n]
    exact Option.bind_eq_some_iff.mpr ⟨r.output,ReleaseStream.vector_iff.mpr (words_bytes _),
      Option.bind_eq_some_iff.mpr ⟨r.tag,ReleaseStream.vector_iff.mpr (words_bytes _),rfl⟩⟩

theorem direct_exact {ws : Words} {r : Direct} :
    direct (bytesOf ws) = some r ↔ ws = r.words := by
  rw [direct_iff,Direct.emit]
  constructor
  · intro eq
    have v := congrArg wordsOf eq
    rw [words_bytes,words_bytes] at v
    exact Option.some.inj v
  · intro eq
    rw [eq]

theorem split_words {n : Nat} (ws : Words) (h : ws.length = n) :
    ∃ f : Fin n → Word, List.ofFn f = ws := by
  refine ⟨fun i => ws[i.val]'(h.symm ▸ i.isLt),?_⟩
  apply List.ext_getElem
  · rw [List.length_ofFn,h]
  · intro i _ _
    rw [List.getElem_ofFn]

theorem arbitrary_twenty (ws : Words) :
    (∃ r, direct (bytesOf ws) = some r) ↔ ws.length = 20 := by
  constructor
  · rintro ⟨r,h⟩
    rw [direct_exact.mp h]
    exact (direct_sizes r).1
  · intro len
    obtain ⟨o,lo⟩ := split_words (n := 16) (ws.take 16) (by rw [List.length_take,len]; decide)
    obtain ⟨m,hi⟩ := split_words (n := 4) (ws.drop 16) (by rw [List.length_drop,len])
    refine ⟨⟨o,m⟩,direct_exact.mpr ?_⟩
    change ws = List.ofFn o ++ List.ofFn m
    rw [lo,hi,List.take_append_drop]

theorem direct_wrong_size {b : Buf} (bad : b.length ≠ 80) : direct b = none := by
  cases h : direct b with
  | none => rfl
  | some r => exact (bad ((congrArg List.length (direct_iff.mp h)).trans
      (direct_sizes r).2.1)).elim

/-! Four positions are named file roles. The list interface below is in
canonical argument order, independent of filesystem enumeration order. -/

structure Four where
  words : Buf
  reader : ByteArray
  steps : ByteArray
  reply : Buf

inductive Part where
  | input (b : Buf)
  | reader (b : ByteArray)
  | steps (b : ByteArray)
  | reply (b : Buf)

def Four.parts (q : Four) : List Part :=
  [.input q.words,.reader q.reader,.steps q.steps,.reply q.reply]

def unpack : List Part → Option Four
  | [.input w,.reader r,.steps s,.reply b] => some ⟨w,r,s,b⟩
  | _ => none

theorem unpack_iff {xs : List Part} {q : Four} : unpack xs = some q ↔ xs = q.parts := by
  constructor
  · intro ok
    unfold unpack at ok
    split at ok
    · cases Option.some.inj ok
      rfl
    · contradiction
  · rintro rfl
    rfl

theorem wrong_inventory {xs : List Part} (bad : xs.length ≠ 4) : unpack xs = none := by
  cases h : unpack xs with
  | none => rfl
  | some q => exact (bad ((congrArg List.length (unpack_iff.mp h)).trans rfl)).elim

def Four.files (q : Four) (receipt : Buf) : ReleaseStream.Files :=
  ⟨q.words,q.reply.take 64,q.reply.drop 64,receipt⟩

/-- Writer framing only. No assumption that all fresh unified streams
have the length or transcript schedule of the archived profile. -/
def transport (q : Four) (meter : Buf) : Option Direct :=
  if 0 < q.words.length ∧ q.words.length % 4 = 0 ∧
     0 < q.reader.size ∧ q.reader.size % 4 = 0 ∧
     0 < q.steps.size ∧ q.steps.size % 4 = 0 ∧ q.reply.drop 64 = meter
  then direct q.reply else none

/-- Full replay uses the extant fixed-offset reader, including all 350
reader rows and all 53,698 serialized step words. -/
def Geometry (q : Four) (receipt meter : Buf) : Prop :=
  q.words.length = 1406164 ∧ q.reader.size = 17676 ∧ q.steps.size = 214792 ∧
  q.reply.length = 80 ∧ receipt.length = 33 ∧ meter.length = 16 ∧ q.reply.drop 64 = meter

instance (q : Four) (receipt meter : Buf) : Decidable (Geometry q receipt meter) := by
  unfold Geometry
  infer_instance

/-- False selects the specific ERC20 historical control. It never
means "any successful common replay". True requires registration. -/
def Identity (release : Bool) (q : Four) : Prop :=
  release = true ∨ (q.reply.take 64 = ReleaseBinding.ercRegisters ∧
    q.reply.drop 64 = CoreResult.archiveCounts)

instance (release : Bool) (q : Four) : Decidable (Identity release q) := by
  unfold Identity
  infer_instance

def inspect (release : Bool) (wire receipt meter : Buf) (q : Four) : Option Certificate :=
  if Geometry q receipt meter ∧ Identity release q then
    TranscriptCertificate.validate release wire (q.files receipt) q.reader q.steps
  else none

variable {q v : Four} {wire receipt meter : Buf} {release : Bool} {c : Certificate}

theorem inspected : inspect release wire receipt meter q = some c ↔
    Geometry q receipt meter ∧ Identity release q ∧
    TranscriptCertificate.validate release wire (q.files receipt) q.reader q.steps = some c := by
  rw [inspect,Option.ite_none_right_eq_some,and_assoc]

theorem wrong_geometry (bad : ¬ Geometry q receipt meter) :
    inspect release wire receipt meter q = none := by
  unfold inspect
  split
  · rename_i h
    exact (bad h.1).elim
  · rfl

theorem wrong_size (bad : q.words.length ≠ 1406164 ∨ q.reader.size ≠ 17676 ∨
    q.steps.size ≠ 214792 ∨ q.reply.length ≠ 80 ∨ receipt.length ≠ 33 ∨ meter.length ≠ 16) :
    inspect release wire receipt meter q = none := by
  apply wrong_geometry
  rintro ⟨w,r,s,a,t,m,_⟩
  rcases bad with h | h | h | h | h | h
  · exact h w
  · exact h r
  · exact h s
  · exact h a
  · exact h t
  · exact h m

theorem wrong_meter (bad : q.reply.drop 64 ≠ meter) :
    inspect release wire receipt meter q = none :=
  wrong_geometry fun h => bad h.2.2.2.2.2.2

theorem common (ok : inspect release wire receipt meter q = some c) :
    ReleaseStream.check wire (q.files receipt) = some c.report :=
  (TranscriptCertificate.return_and_actions (inspected.mp ok).2.2).1

def result (c : Certificate) : Direct := ⟨c.report.a.output,c.report.a.counts⟩

theorem returned (ok : inspect release wire receipt meter q = some c) :
    direct q.reply = some (result c) ∧ q.reply = (result c).emit ∧
    q.reply.drop 64 = meter ∧ ReleaseStream.stateOf meter = some c.report.a.meter ∧
    c.report.a.meter = c.report.tr.answer.wire ∧
    NC1.decode c.report.a.meter = some (⟨0,c.report.rounds,0,3⟩,c.report.components) ∧
    c.report.a.meter = NC1.encoded ⟨0,c.report.rounds,0,3⟩ c.report.components ∧
    ReturnBridge.totalsOf c.report.a.meter = some c.report.totals := by
  have pass := common ok
  have vfy := ReleaseStream.verified pass
  have out : ReleaseStream.vector 16 (q.reply.take 64) = some c.report.a.output :=
    ReleaseStream.vector_iff.mpr vfy.parsed.output
  have tag : ReleaseStream.vector 4 (q.reply.drop 64) = some c.report.a.counts :=
    ReleaseStream.vector_iff.mpr vfy.parsed.counts
  have read : direct q.reply = some (result c) := by
    unfold direct
    exact Option.bind_eq_some_iff.mpr ⟨_,out,Option.bind_eq_some_iff.mpr ⟨_,tag,rfl⟩⟩
  have eq : q.reply.drop 64 = meter := (inspected.mp ok).1.2.2.2.2.2.2
  obtain ⟨_,tot,dec,packed,_⟩ := ReleaseStream.counts pass
  rw [ReleaseStream.count_eq] at dec
  refine ⟨read,direct_iff.mp read,eq,?_,vfy.meter,dec,packed,tot⟩
  rw [← eq,ReleaseStream.stateOf,tag]
  rfl

theorem transported (ok : inspect release wire receipt meter q = some c) :
    transport q meter = some (result c) := by
  obtain ⟨w,r,s,_,_,_,eq⟩ := (inspected.mp ok).1
  unfold transport
  split
  · exact (returned ok).1
  · rename_i bad
    exact (bad ⟨by rw [w]; decide,by rw [w],by rw [r]; decide,by rw [r],
      by rw [s]; decide,by rw [s],eq⟩).elim

/-- Reconstruct every byte from the SAME successful comparison and the
ordered action sequence. No other file supplies the high eight registers. -/
def reconstruct (c : Certificate) : Four :=
  ⟨bytesOf c.report.a.stream,
   SuffixWire.toArray (bytesOf (c.actions.flatMap Action.read)),
   SuffixWire.toArray (bytesOf (TranscriptSteps.steps 0 c.actions)),(result c).emit⟩

theorem reassembled (ok : inspect release wire receipt meter q = some c) :
    q = reconstruct c ∧ c.report.a.stream.length = 351541 ∧
    c.actions.length = 1894 ∧ TranscriptSteps.shaped c.actions = true ∧
    TranscriptSteps.run c.report.a.stream 0 [] c.actions = some c.last := by
  have cert := (inspected.mp ok).2.2
  obtain ⟨pass,_,_,len,_,rs,ss,run⟩ := TranscriptCertificate.return_and_actions cert
  obtain ⟨width,shape,_⟩ := TranscriptSteps.evidence (TranscriptCertificate.accepted cert).2
  have full : bytesOf c.report.a.stream = q.words :=
    bytes_words (ReleaseStream.verified pass).parsed.stream
  refine ⟨?_,width,len,shape,run⟩
  rw [reconstruct,full,← rs,← ss,SuffixWire.toArray_bytes,SuffixWire.toArray_bytes,
    ← (returned ok).2.1]

theorem wire_exact (ok : inspect release wire receipt meter q = some c) :
    ReleaseStream.le32 q.words = some c.report.a.stream ∧
    NC4.Wire.encode V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
      c.report.a.stream = some wire ∧
    bytesOf c.report.tr.full = q.words ∧ c.report.tr.rest = [] := by
  have pass := common ok
  obtain ⟨_,enc,_,bytes,rest⟩ := ReleaseStream.expansion pass
  refine ⟨?_,enc,bytes,rest⟩
  rw [ReleaseStream.le32_eq]
  exact (ReleaseStream.verified pass).parsed.stream

/-- Optional offline reconstruction when the test directory lacks an
exported sidecar. This computes comparison bytes only. It is never a
fallback in read, evaluate, authorize or adjudicate and cannot witness
publication, transport or submission. The receipt remains separate. -/
def candidateWire (q : Four) : Option Buf := do
  let ws ← ReleaseStream.le32 q.words
  NC4.Wire.encode V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan ws

theorem candidate_exact (ok : inspect release wire receipt meter q = some c) :
    candidateWire q = some wire := by
  obtain ⟨input,encoded,_⟩ := wire_exact ok
  unfold candidateWire
  exact Option.bind_eq_some_iff.mpr ⟨_,input,encoded⟩

/-- Same full stream forces the packed wire, complete direct return,
typed receipt, history meter and report, even across different readers.
No uniqueness of a physical call or action history is inferred. -/
theorem no_splice {b : Bool} {u tag m : Buf} {d : Certificate}
    (ok : inspect release wire receipt meter q = some c)
    (again : inspect b u tag m v = some d) (same : q.words = v.words) :
    wire = u ∧ receipt = tag ∧ meter = m ∧ q.reply = v.reply ∧ c.report = d.report := by
  have a := common ok
  have z := common again
  have eq := ReleaseBinding.unique_wire a z same
  subst u
  obtain ⟨files,report⟩ := ReleaseBinding.unique_files a z
  have sameResult : result c = result d := by unfold result; rw [report]
  have out : q.reply = v.reply := by
    rw [(returned ok).2.1,(returned again).2.1,sameResult]
  have e : receipt = tag := congrArg ReleaseStream.Files.carrier files
  refine ⟨rfl,e,?_,out,report⟩
  rw [← (returned ok).2.2.1,← (returned again).2.2.1,out]

theorem changed_return {b : Bool} {u tag m : Buf}
    (ok : inspect release wire receipt meter q = some c) (same : q.words = v.words)
    (bad : wire ≠ u ∨ receipt ≠ tag ∨ meter ≠ m ∨ q.reply ≠ v.reply) :
    inspect b u tag m v = none := by
  cases h : inspect b u tag m v with
  | none => rfl
  | some d =>
    obtain ⟨w,t,k,r,_⟩ := no_splice ok h same
    rcases bad with h | h | h | h
    · exact (h w).elim
    · exact (h t).elim
    · exact (h k).elim
    · exact (h r).elim

/-- A swapped-in log cannot retain the same chronological actions.
The claim concerns byte equality, not the identity of the recorder. -/
theorem changed_log {b : Bool} {u tag m : Buf} {d : Certificate}
    (ok : inspect release wire receipt meter q = some c)
    (again : inspect b u tag m v = some d)
    (bad : q.reader ≠ v.reader ∨ q.steps ≠ v.steps) : c.actions ≠ d.actions := by
  intro eq
  obtain ⟨_,_,_,_,_,rs,ss,_⟩ :=
    TranscriptCertificate.return_and_actions (inspected.mp ok).2.2
  obtain ⟨_,_,_,_,_,rt,st,_⟩ :=
    TranscriptCertificate.return_and_actions (inspected.mp again).2.2
  rw [eq] at rs ss
  rcases bad with h | h
  · apply h
    rw [← SuffixWire.toArray_bytes q.reader,← SuffixWire.toArray_bytes v.reader,rs,rt]
  · apply h
    rw [← SuffixWire.toArray_bytes q.steps,← SuffixWire.toArray_bytes v.steps,ss,st]

theorem receipt_only (ok : inspect release wire receipt meter q = some c) (x : Buf) :
    c.report.value = (q.reply.take 64).drop 32 ++ (q.reply.take 64).take 32 ∧
    receipt = typed (keccak c.report.value) ∧
    (CoreResult.check .joined wire x = true ↔ x = receipt) := by
  have pass := common ok
  obtain ⟨_,swap,tag,_⟩ := ReleaseStream.layout pass
  have ret := (CoreResult.returned (bits := 32) le_rfl (fun _ => 0) wire).trans
    (ReleaseStream.returned_bytes (bits := 32) le_rfl (fun _ => 0) pass).1
  refine ⟨swap,tag,?_⟩
  rw [CoreResult.call_iff]
  constructor
  · rintro ⟨bs,got,eq⟩
    have same := Option.some.inj (got.symm.trans ret)
    rw [same] at eq
    exact eq.trans tag.symm
  · rintro rfl
    exact ⟨_,ret,tag⟩

theorem registered (ok : inspect true wire receipt meter q = some c) :
    ReleaseStream.release wire (q.files receipt) = some c.report ∧
    (q.reply.take 64).drop 32 = List.ofFn key ∧ c.report.tr.answer.digest = regs key := by
  have yes := TranscriptCertificate.identity (inspected.mp ok).2.2
  exact ⟨yes,ReleaseBinding.release_high yes,
    (ReleaseStream.registered_iff _).mp (Option.filter_eq_some_iff.mp yes).2⟩

theorem historical (ok : inspect false wire receipt meter q = some c)
    (u tag m : Buf) (same : q.words = v.words) :
    receipt = CoreReceiptControl.archived ∧ c.report.totals = (5,54) ∧
    CoreResult.check .joined wire CoreReceiptControl.exchanged = false ∧
    inspect true u tag m v = none := by
  have ids := (inspected.mp ok).2.1
  unfold Identity at ids
  obtain ⟨bank,counts⟩ := ids.resolve_left (by decide)
  have pass := common ok
  obtain ⟨eq,wrong,_⟩ := CoreReceiptControl.compare_file pass bank counts
  obtain ⟨_,_,_,n,_⟩ := CoreResult.archive_call pass bank counts
  refine ⟨eq,n,wrong,?_⟩
  cases h : inspect true u tag m v with
  | none => rfl
  | some d =>
    have no := ReleaseBinding.historical_full pass bank u (v.files tag) same
    rw [(registered h).1] at no
    contradiction

/-! Exact costs of the chronology, including the inherited failure bit.
4419 counts encoded reader words, 350 counts reader calls. A step budget
is charged in words. Neither of these counters is an action index. -/

open ReducedLimits (Left record total readWords stepWords)

theorem buffer_size (b : ByteArray) : (ArchiveReader.bytes b).length = b.size := by
  rw [ArchiveReader.bytes,List.length_map,Array.length_toList]
  rfl

theorem consumption (ok : inspect release wire receipt meter q = some c) :
    total Action.inc c.actions = 350 ∧ total readWords c.actions = 4419 ∧
    total stepWords c.actions = 53698 ∧
    q.words.length + q.reader.size + q.steps.size + q.reply.length = 1638712 := by
  obtain ⟨w,r,s,a,_⟩ := (inspected.mp ok).1
  obtain ⟨n,rs,ss,_⟩ := ReducedLimits.actual_terminal (inspected.mp ok).2.2
  obtain ⟨_,_,_,nr,_⟩ := ReducedLimits.terminal_limits
  rw [buffer_size,r] at rs
  rw [buffer_size,s] at ss
  exact ⟨n.trans nr,by omega,by omega,by omega⟩

theorem capacity (ok : inspect release wire receipt meter q = some c) (l : Left) :
    ((record l c.actions).failed = false ↔
      l.failed = false ∧ 350 ≤ l.reads ∧ 53698 ≤ l.words) ∧
    (record l c.actions).reads = l.reads - 350 ∧
    ((record l c.actions).failed = false →
      (record l c.actions).words + 53698 = l.words) := by
  obtain ⟨calls,_,steps,_⟩ := consumption ok
  refine ⟨?_,?_,fun clean => ?_⟩
  · rw [ReducedLimits.reader_success,calls,steps]
  · rw [ReducedLimits.retained_reads,calls]
  · rw [← steps]
    exact ReducedLimits.reader_spent l c.actions clean

/-- Simultaneous byte offsets and counters at each occurrence. At a
checkpoint the remaining read count is exact even after truncation.
The remaining step count is asserted only for an unfailed prefix. -/
theorem occurrence (ok : inspect release wire receipt meter q = some c)
    (l : Left) (pre post : List Action) (a : Action)
    (atA : c.actions = pre ++ a :: post) :
    ArchiveReader.bytes q.reader =
      bytesOf (pre.flatMap Action.read ++ a.read ++ post.flatMap Action.read) ∧
    ArchiveReader.bytes q.steps =
      bytesOf (TranscriptSteps.steps 0 pre ++ a.step (TranscriptSteps.reads pre) ++
        TranscriptSteps.steps (TranscriptSteps.reads pre + a.inc) post) ∧
    (bytesOf (pre.flatMap Action.read)).length = 4 * total readWords pre ∧
    (bytesOf (TranscriptSteps.steps 0 pre)).length = 4 * total stepWords pre ∧
    (record l pre).reads = l.reads - TranscriptSteps.reads pre ∧
    ((record l pre).failed = false → (record l pre).words + total stepWords pre = l.words) := by
  have steps := (TranscriptCertificate.accepted (inspected.mp ok).2.2).2
  rw [atA] at steps
  obtain ⟨reader,serialized⟩ := TranscriptSteps.in_order steps
  exact ⟨reader,serialized,by rw [word_bytes,ReducedLimits.read_account],
    by rw [word_bytes,ReducedLimits.step_account],ReducedLimits.retained_reads l pre,
    ReducedLimits.reader_spent l pre⟩

theorem boundaries (ok : inspect release wire receipt meter q = some c) :
    record ⟨350,53698,false⟩ c.actions = ⟨0,0,false⟩ ∧
    (record ⟨349,53698,false⟩ c.actions).failed = true ∧
    (record ⟨350,53697,false⟩ c.actions).failed = true ∧
    ∀ r s, (record ⟨r,s,true⟩ c.actions).failed = true := by
  obtain ⟨iffOk,reads,spent⟩ := capacity ok ⟨350,53698,false⟩
  have clean := iffOk.mpr (by decide)
  have words := spent clean
  change (record ⟨350,53698,false⟩ c.actions).words + 53698 = 53698 at words
  have zero : (record ⟨350,53698,false⟩ c.actions).words = 0 := by omega
  have forced {b : Bool} (no : b ≠ false) : b = true := by
    cases b with
    | false => exact (no rfl).elim
    | true => rfl
  have ext (l : Left) (a : l.reads = 0) (b : l.words = 0) (f : l.failed = false) :
      l = ⟨0,0,false⟩ := by
    cases l
    simp only at a b f
    rw [a,b,f]
  refine ⟨ext _ reads zero clean,?_,?_,fun r s => ?_⟩
  · exact forced fun h => (by decide :
      ¬ (false = false ∧ 350 ≤ 349 ∧ 53698 ≤ 53698))
      ((capacity ok ⟨349,53698,false⟩).1.mp h)
  · exact forced fun h => (by decide :
      ¬ (false = false ∧ 350 ≤ 350 ∧ 53698 ≤ 53697))
      ((capacity ok ⟨350,53697,false⟩).1.mp h)
  · exact forced fun h =>
      Bool.noConfusion ((capacity ok ⟨r,s,true⟩).1.mp h).1

/-! Same-directory joins. work_dispatch::check_artifact remeasures the
last exit. The first 128 words of build_unified_stream contain its caps,
followed by 33 value/time triples. This is a different register bank
from the 16+4 direct result. Do not attach the latter to the child. -/

def testBatch : BitVec 64 := 0x1020304050607080

structure History where
  pipeline : HistoryRead.Pipeline
  frames : List Buf
  meter : Buf

structure Bundle where
  parts : List Part
  parent : Buf
  observations : Buf
  history : History
  receipt : Buf

structure Join where
  parent : ParentCapture.File
  last : ParentCapture.Program
  records : Observed.Capture
  window : VerifierSuffix.Window
  entries : List VerifierReads.Entry
  memory : VerifierReads.Entry

/-- Work dispatch Call::header words 3 and 4 after the two handle
words and one owner id. Session::checked tests convergence from call
index 3. Compare every earlier exit to the next ND prefix directly on
words, avoiding recursive byte decoding of a large ND stream. -/
def headerPair (p : ParentCapture.Program) : Nat × Nat :=
  ((RetainedEpilogue.atWord p.metadata 6).toNat,(RetainedEpilogue.atWord p.metadata 7).toNat)

def convergence (ps : List ParentCapture.Program) : Bool :=
  let loops := ps.drop 3
  let n := loops.length
  decide (0 < n) && loops.zipIdx.all (fun row =>
    decide ((headerPair row.1 = (1,1)) ↔ row.2 + 1 = n))

def handoff : List ParentCapture.Program → Bool
  | [] => false
  | [_] => true
  | p :: q :: ps =>
    decide (p.caps ≠ [] ∧ p.regs.length = 99 ∧ q.nd.take p.caps.length = p.caps ∧
      (q.nd.drop p.caps.length).take 99 = p.regs) && handoff (q :: ps)

theorem handoff_eq (ps : List ParentCapture.Program) :
    handoff ps = DispatchExit.audit (ps.map ParentCapture.Program.entry) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q ps =>
      rw [handoff,ih]
      simp only [List.map_cons,DispatchExit.audit,DispatchExit.joined,
        ParentCapture.Program.entry,words_bytes]

def EndMatch (f : ParentCapture.File) (p : ParentCapture.Program)
    (t : Observed.Capture) (h : History) (d : ReleaseStream.Report) : Prop :=
  f.batch = testBatch ∧ f.frames = h.frames ∧ f.eventCount.toNat = t.events.length ∧
  f.programs.length = d.rounds + 3 ∧ p.caps.length = 128 ∧ p.regs.length = 99 ∧
  d.a.stream.take 128 = p.caps ∧ (d.a.stream.drop 128).take 99 = p.regs ∧
  handoff f.programs = true ∧ convergence f.programs = true

instance (f : ParentCapture.File) (p : ParentCapture.Program)
    (t : Observed.Capture) (h : History) (d : ReleaseStream.Report) :
    Decidable (EndMatch f p t h d) := by
  unfold EndMatch
  infer_instance

/-- An encoding of expected positions, never evidence of physical markers.
The last 68 events and 136 observations are compared in the ORIGINAL
full files, using absolute occurrence numbers including earlier work. -/
def expectedSuffix (f : ParentCapture.File) (c : Certificate) : ByteArray :=
  SuffixWire.reference f.eventCount.toNat (c.actions.filterMap SuffixWire.work)

def attach (b : Bundle) (q : Four) (c : Certificate) : Option Join := do
  let f ← ParentCapture.load b.parent
  let p ← f.programs.reverse.head?
  let t ← WorkerRecords.read f.archive.starts f.archive.events b.observations
  if (ParentCapture.recover f).isSome = true ∧ EndMatch f p t b.history c.report then
    let a ← SuffixProjection.checkCapture t q.reader (expectedSuffix f c)
    return ⟨f,p,t,a.1,a.2.1,a.2.2⟩
  else none

structure Linked (b : Bundle) (q : Four) (c : Certificate) (j : Join) : Prop where
  load : ParentCapture.load b.parent = some j.parent
  last : j.parent.programs.reverse.head? = some j.last
  read : WorkerRecords.read j.parent.archive.starts j.parent.archive.events
    b.observations = some j.records
  recovery : ∃ s z, ParentCapture.Aligned j.parent s z
  join : EndMatch j.parent j.last j.records b.history c.report
  suffix : SuffixProjection.checkCapture j.records q.reader (expectedSuffix j.parent c) =
    some (j.window,j.entries,j.memory)

variable {b : Bundle} {j : Join}

theorem attached (ok : attach b q c = some j) : Linked b q c j := by
  unfold attach at ok
  obtain ⟨f,load,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,last,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,read,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i yes
    obtain ⟨⟨s,z⟩,recov⟩ := Option.isSome_iff_exists.mp yes.1
    obtain ⟨⟨w,es,m⟩,suffix,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    exact ⟨load,last,read,⟨s,z,ParentCapture.recovered recov⟩,yes.2,suffix⟩
  · contradiction

/-- One entry point for the four private buffers and both original files.
A separately supplied wire is mandatory. No suffix file is read. -/
def read (release : Bool) (wire : Buf) (b : Bundle) : Option (Four × Certificate × Join) := do
  let q ← unpack b.parts
  let c ← inspect release wire b.receipt b.history.meter q
  let j ← attach b q c
  return (q,c,j)

theorem read_iff : read release wire b = some (q,c,j) ↔
    b.parts = q.parts ∧ inspect release wire b.receipt b.history.meter q = some c ∧
    attach b q c = some j := by
  unfold read
  constructor
  · intro h
    obtain ⟨u,inp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,ok,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,join,e⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,rest⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
    exact ⟨unpack_iff.mp inp,ok,join⟩
  · rintro ⟨parts,ok,join⟩
    exact Option.bind_eq_some_iff.mpr ⟨q,unpack_iff.mpr parts,
      Option.bind_eq_some_iff.mpr ⟨c,ok,Option.bind_eq_some_iff.mpr ⟨j,join,rfl⟩⟩⟩

theorem paired (ok : read release wire b = some (q,c,j)) :
    Linked b q c j ∧
    TranscriptCertificate.validate release wire (q.files b.receipt) q.reader q.steps = some c ∧
    b.parent.length = 4 * ReducedLimits.parentWords j.parent ∧
    b.observations.length = ReducedLimits.obsBytes j.records.obs ∧
    j.records.obs.length = total ReducedLimits.issue j.records.obs +
      total ReducedLimits.complete j.records.obs + total ReducedLimits.control j.records.obs +
      total ReducedLimits.marker j.records.obs + total ReducedLimits.digest j.records.obs := by
  obtain ⟨_,cert,join⟩ := read_iff.mp ok
  have link := attached join
  obtain ⟨_,_,bytes,counts,_⟩ := ReducedLimits.worker_files link.read
  exact ⟨link,(inspected.mp cert).2.2,ReducedLimits.parent_size link.load,bytes,counts⟩

theorem dispatches (ok : read release wire b = some (q,c,j)) :
    DispatchExit.audit j.parent.archive.calls = true ∧
    (∀ row ∈ (j.parent.programs.drop 3).zipIdx,
      headerPair row.1 = (1,1) ↔ row.2 + 1 = (j.parent.programs.drop 3).length) ∧
    ∀ (i : Nat) (u v : DispatchExit.Entry), j.parent.archive.calls[i]? = some u →
      j.parent.archive.calls[i+1]? = some v →
      ∃ w, DispatchExit.next u v w := by
  obtain ⟨_,_,_,_,_,_,_,_,hand,conv⟩ := (paired ok).1.join
  have checked : DispatchExit.audit j.parent.archive.calls = true :=
    (handoff_eq _).symm.trans hand
  refine ⟨checked,?_,fun _ _ _ a d => DispatchExit.adjacent checked a d⟩
  intro row mem
  unfold convergence at conv
  dsimp only at conv
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp conv).2 row mem)

theorem last_exit (ok : read release wire b = some (q,c,j)) :
    j.parent.programs.reverse.head? = some j.last ∧
    c.report.a.stream.take 128 = j.last.caps ∧
    OpeningTrace.exit j.last.regs = RetainedEpilogue.child (HistoryRead.header c.report) ∧
    ∃ k, NC1.decode (OpeningTrace.exit j.last.regs).wire =
        some (⟨0,c.report.rounds-1,0,3⟩,k) ∧
      k < c.report.components ∧ c.report.components ≤ k + 6 := by
  have h := (paired ok).1
  obtain ⟨_,_,_,_,_,_,caps,rs,_⟩ := h.join
  have eq : OpeningTrace.exit j.last.regs =
      RetainedEpilogue.child (c.report.a.stream.take 271) := by
    rw [← OpeningTrace.bank,List.drop_take,List.take_take]
    exact congrArg OpeningTrace.exit rs.symm
  have pass := common (read_iff.mp ok).2.1
  obtain ⟨_,_,_,k,_,_,_,_,nc,_,_,lt,hi,_⟩ := ReleaseStream.inherited pass
  exact ⟨h.last,caps,eq,k,by rw [eq]; exact nc,lt,hi⟩

theorem ordered_tail (ok : read release wire b = some (q,c,j)) :
    j.parent.eventCount.toNat = j.records.events.length ∧
    j.records = (SuffixProjection.before j.records).add
      (SuffixProjection.terminal (SuffixProjection.before j.records).events.length
        (c.actions.filterMap SuffixWire.work)) ∧
    (SuffixProjection.before j.records).events.length + 68 = j.records.events.length ∧
    (SuffixProjection.before j.records).obs.length + 136 = j.records.obs.length ∧
    ∀ i, i < 68 → ∃ pre r post, c.actions = pre ++ .verify r :: post ∧
      (pre.filterMap SuffixWire.work).length = i ∧
      (VerifierSuffix.rows j.entries j.memory)[i]? = some r ∧
      SuffixProjection.Located j.records i r ∧
      SuffixProjection.Fixed (List.ofFn r.seed) r.nonce r.bits.toNat (List.ofFn r.output) := by
  obtain ⟨link,cert,_⟩ := paired ok
  have replay := (TranscriptCertificate.accepted cert).2
  obtain ⟨file,n,_⟩ := (SuffixProjection.checked
    (s := SuffixProjection.cut j.records)).mp link.suffix
  have rows := SuffixWire.step_rows file replay
  obtain ⟨pieces,e,o⟩ := SuffixProjection.split_capture link.suffix
  rw [← rows] at pieces
  exact ⟨link.join.2.2.1,pieces,e.trans n.symm,o,
    fun i lt => SuffixProjection.action_at link.suffix replay i lt⟩

/-- Optional physical prefix validation can include earlier rechecks.
It is independent of the chronology recovered from the four companions. -/
theorem all_observations {J : Type} {det : Bool} {hs : List (Observed.Hint J)}
    {fs : List (Observed.Frame J)}
    (ok : read release wire b = some (q,c,j))
    (flat : Observed.Flat det hs [] 0 0 (SuffixProjection.before j.records) fs) :
    ReducedLimits.balanced j.records ∧
    j.records.obs.length = 2 * total ReducedLimits.demand j.records.events +
      total ReducedLimits.control j.records.obs + 2 * j.records.starts.length +
      2 * total ReducedLimits.digest j.records.obs ∧
    b.observations.length = 40 * total ReducedLimits.demand j.records.events +
      28 * total ReducedLimits.control j.records.obs + 16 * j.records.starts.length +
      48 * total ReducedLimits.digest j.records.obs := by
  have link := (paired ok).1
  exact ReducedLimits.with_rechecks link.read link.suffix flat

/-! Fresh CPU scope. Replay the unabridged reservation list. A successful
history is a distinct, stronger check than a successful terminal parse.
The expected batch is supplied from outside the file set. -/

structure Scope (α : Type) where
  used : Bool
  attempts : List (Reservation.Attempt α)

variable {α : Type} {x : Scope α} {batch : Batch}

/-- Identical to HistoryRead.cpu with just the common reader factored out.
The public checker below supplies only the report of the same terminal. -/
private def afterRead (p : HistoryRead.Pipeline) (f : ReleaseStream.Files)
    (r : Option ReleaseStream.Report) (batch : Batch) (x : Scope α) :
    Option (Reservation.Output α × ReleaseStream.History × ReleaseStream.Report) := do
  let t ← (Reservation.returned x.attempts).head?
  if !Reservation.replay Integrated.quota x.used x.attempts then none else
  let h ← HistoryRead.read p
  let d ← r
  if HistoryRead.aligns p d t = true ∧ d.value.drop 32 = outputBytes batch ∧
      f.carrier ≠ typed V33.NativeRoute.zero then some (t,h,d) else none

theorem reuse (ok : read true wire b = some (q,c,j)) (x : Scope α) (batch : Batch) :
    afterRead b.history.pipeline (q.files b.receipt) (some c.report) batch x =
      HistoryRead.cpu b.history.pipeline (q.files b.receipt) wire batch x.used x.attempts := by
  rw [← common (read_iff.mp ok).2.1]
  rfl

/-- Caps.count includes standalone initialization. Two header counts
(machines and delegations) alone would omit this work. -/
def amounts (t : Reservation.Output α) : List Nat :=
  t.runs.map (fun r => r.dispatch.caps.count)

def capPair (r : Matches.Capture α) : Nat × Nat :=
  ((r.dispatch.caps.machine.map (fun x => x.2.length)).sum,
    (r.dispatch.caps.delegation.map (fun x => x.2.length)).sum)

theorem cap_bill (r : Matches.Capture α) :
    r.dispatch.caps.count =
      r.dispatch.caps.standalone.length + ((capPair r).1 + (capPair r).2) := by
  rw [cap_count,index_count,expand_length]
  simp only [Caps.bins,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
    List.map_map,Function.comp_def,capPair]

structure Success (α : Type) where
  raw : Four
  cert : Certificate
  pair : Join
  ticket : Reservation.Output α
  history : ReleaseStream.History

def evaluate (wire : Buf) (batch : Batch) (b : Bundle) (x : Scope α) :
    Option (Success α) := do
  let z ← read true wire b
  let a ← afterRead b.history.pipeline (z.1.files b.receipt) (some z.2.1.report) batch x
  if HistoryRead.framesOK z.2.2.parent.batch b.history.frames.reverse
       a.1.layers a.1.runs.reverse = true ∧
       (amounts a.1).all (fun n => decide (0 < n)) = true ∧
       z.2.2.parent.programs.map headerPair = a.1.runs.map capPair
  then some ⟨z.1,z.2.1,z.2.2,a.1,a.2.1⟩ else none

variable {y : Success α}

structure Checked (wire : Buf) (batch : Batch) (b : Bundle) (x : Scope α)
    (y : Success α) : Prop where
  input : read true wire b = some (y.raw,y.cert,y.pair)
  cpu : HistoryRead.cpu b.history.pipeline (y.raw.files b.receipt) wire batch
    x.used x.attempts = some (y.ticket,y.history,y.cert.report)
  frames : HistoryRead.framesOK y.pair.parent.batch b.history.frames.reverse
    y.ticket.layers y.ticket.runs.reverse = true
  positive : (amounts y.ticket).all (fun n => decide (0 < n)) = true
  headers : y.pair.parent.programs.map headerPair = y.ticket.runs.map capPair

theorem checked (ok : evaluate wire batch b x = some y) : Checked wire batch b x y := by
  unfold evaluate at ok
  obtain ⟨⟨u,d,a⟩,readOK,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨t,h,r⟩,cpu,tests⟩ := Option.bind_eq_some_iff.mp more
  change afterRead b.history.pipeline (u.files b.receipt) (some d.report) batch x =
    some (t,h,r) at cpu
  rw [reuse readOK] at cpu
  obtain ⟨_,_,_,_,_,_,_,run⟩ := HistoryRead.cpu_checked cpu
  have same := (ReleaseStream.validate_iff.mp (ReleaseStream.cpu_checked run).1).1
  have eq : r = d.report := Option.some.inj (same.symm.trans (common (read_iff.mp readOK).2.1))
  subst r
  split at tests
  · rename_i yes
    cases Option.some.inj tests
    exact ⟨readOK,cpu,yes.1,yes.2.1,yes.2.2⟩
  · contradiction

/-- Start from the external recorder state at entry. The terminal files
do not store the configured capacities. A clean run on a larger buffer
does not demonstrate that the same run fit a smaller original allowance. -/
def limited (l : Left) (wire : Buf) (batch : Batch) (b : Bundle) (x : Scope α) :=
  (evaluate wire batch b x).filter fun y => !(record l y.cert.actions).failed

theorem limited_iff {l : Left} : limited l wire batch b x = some y ↔
    evaluate wire batch b x = some y ∧ l.failed = false ∧ 350 ≤ l.reads ∧ 53698 ≤ l.words := by
  rw [limited,Option.filter_eq_some_iff]
  apply and_congr_right
  intro ev
  have input := (read_iff.mp (checked ev).input).2.1
  rw [Bool.not_eq_true']
  exact (capacity input l).1

theorem remaining {l : Left} (ok : limited l wire batch b x = some y) :
    (record l y.cert.actions).failed = false ∧
    (record l y.cert.actions).reads + 350 = l.reads ∧
    (record l y.cert.actions).words + 53698 = l.words := by
  obtain ⟨ev,bounds⟩ := limited_iff.mp ok
  obtain ⟨allow,reads,spent⟩ := capacity (read_iff.mp (checked ev).input).2.1 l
  have clean := allow.mpr bounds
  exact ⟨clean,by rw [reads,Nat.sub_add_cancel bounds.2.1],spent clean⟩

theorem short_limit (l : Left) (bad : l.failed = true ∨ l.reads < 350 ∨ l.words < 53698) :
    limited l wire batch b x = none := by
  cases h : limited l wire batch b x with
  | none => rfl
  | some y =>
    obtain ⟨_,clean,reads,words⟩ := limited_iff.mp h
    rcases bad with fail | small | small
    · exact Bool.noConfusion (fail.symm.trans clean)
    · exact (Nat.not_le_of_gt small reads).elim
    · exact (Nat.not_le_of_gt small words).elim

theorem reservation (ok : evaluate wire batch b x = some y) :
    Reservation.replay Integrated.quota x.used x.attempts = true ∧
    x.used = false ∧ (Reservation.claims x.attempts).length = 1 ∧
    Reservation.returned x.attempts = [y.ticket] ∧
    Reservation.observed x.attempts = y.ticket.runs.flatMap Matches.Capture.events ∧
    Matches.matchesRun y.ticket.runs y.ticket.layers y.ticket.final = true ∧
    CPU.check Integrated.quota (Reservation.launches x.attempts) = true ∧
    Reservation.jobs x.attempts = y.cert.report.components ∧ y.cert.report.components ≤ 54 ∧
    y.cert.report.rounds + 3 ≤ 5 ∧ y.ticket.final = y.cert.report.totals ∧
    y.ticket.layers.length = y.cert.report.rounds + 3 ∧
    (y.cert.report.rounds = 1 ∨ y.cert.report.rounds = 2) ∧
    b.history.pipeline.state = HistoryRead.rawState y.cert.report.rounds ∧
    y.history.expectedDigest = List.ofFn key := by
  have cpu := (checked ok).cpu
  obtain ⟨scope,only,_⟩ := HistoryRead.cpu_checked cpu
  have hit : y.ticket ∈ Reservation.returned x.attempts := by rw [only]; simp
  obtain ⟨fresh,one,_,_,events,jobs,paid⟩ := Reservation.sole_output scope hit
  exact ⟨scope,fresh,one,only,events,jobs,paid,(HistoryRead.reserved cpu).2.2⟩

theorem interrupted {a : Reservation.Attempt α} (mem : a ∈ x.attempts)
    (claim : a.claimed = true) (absent : a.output = none) :
    evaluate wire batch b x = none := by
  cases h : evaluate wire batch b x with
  | none => rfl
  | some y =>
    obtain ⟨scope,_,_,only,_⟩ := reservation h
    rw [(Reservation.interrupted scope mem claim absent).2] at only
    contradiction

theorem used_up (used : x.used = true) : evaluate wire batch b x = none := by
  cases h : evaluate wire batch b x with
  | none => rfl
  | some y => exact Bool.noConfusion (used.symm.trans (reservation h).2.1)

theorem validated (ok : evaluate wire batch b x = some y) :
    ReleaseStream.cpu wire (y.raw.files b.receipt) batch y.history y.ticket.final =
      some y.cert.report ∧
    ReleaseStream.validate wire (y.raw.files b.receipt) batch = some y.cert.report ∧
    b.receipt = typed (receiptId batch) ∧ receiptId batch ≠ V33.NativeRoute.zero ∧
    y.cert.report.value.drop 32 = outputBytes batch ∧
    (y.raw.reply.take 64).drop 32 = List.ofFn key ∧
    ReleaseStream.stateOf (y.raw.reply.drop 64) = some y.cert.report.a.meter ∧
    ReturnBridge.totalsOf y.cert.report.a.meter = some y.ticket.final := by
  have yes := checked ok
  obtain ⟨_,_,_,_,_,_,_,run⟩ := HistoryRead.cpu_checked yes.cpu
  obtain ⟨val,totals,_⟩ := ReleaseStream.cpu_checked run
  obtain ⟨_,id,nz,_⟩ := ReleaseReadback.layout
    (ReleaseStream.inspect_stream (bits := 32) le_rfl (fun _ => 0) val).1
  have pass := (read_iff.mp yes.input).2.1
  obtain ⟨_,_,tag,meter,_⟩ := returned pass
  exact ⟨run,val,id,nz,(ReleaseStream.validate_iff.mp val).2.2.1,(registered pass).2.1,
    by rw [tag]; exact meter,totals⟩

/-! Reconstruct the ancestral count sequence. The reservation stores runs
oldest first and layers newest first. The operation below reverses the
layer traversal only. No dispatch or repeated layer is deduplicated. -/

def costs (ls : List Layer) : List Nat := ls.map (fun l => (expand l.bins).length)

theorem costs_sum (ls : List Layer) : (costs ls).sum = (components ls).length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change ((expand l.bins).length :: costs ls).sum = (expand l.bins ++ components ls).length
    rw [List.sum_cons,ih,List.length_append]

theorem linked_costs {ds : List (Dispatch α)} {ls : List Layer}
    (h : List.Forall₂ Dispatch.Linked ds ls) :
    ds.map (fun d => d.caps.count) = costs ls := by
  induction h with
  | nil => rfl
  | @cons d l ds ls one _ ih =>
    change d.caps.count :: ds.map (fun a => a.caps.count) =
      (expand l.bins).length :: costs ls
    rw [(dispatch_count one).1,ih]

theorem prior_snoc (ns : List Nat) (i k n : Nat) :
    HistoryFrames.priors i k (ns ++ [n]) = HistoryFrames.priors i k ns ++
      [HistoryFrames.inherited (i + ns.length) (k + ns.sum)] := by
  induction ns generalizing i k with
  | nil => rfl
  | cons a ns ih =>
    rw [List.cons_append,HistoryFrames.priors,ih,HistoryFrames.priors,List.cons_append,
      List.length_cons,List.sum_cons,show i + 1 + ns.length = i + (ns.length + 1) by omega,
      Nat.add_assoc k a ns.sum]

theorem prior_order (ls : List Layer) :
    HistoryFrames.priors 0 0 (costs ls).reverse = (CPU.inherited ls).reverse := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change HistoryFrames.priors 0 0 ((expand l.bins).length :: costs ls).reverse =
      (CPU.incoming (CPU.totals ls) :: CPU.inherited ls).reverse
    rw [List.reverse_cons,List.reverse_cons,prior_snoc,ih,List.length_reverse,
      List.sum_reverse,Nat.zero_add,Nat.zero_add,costs_sum]
    simp only [costs,List.length_map,HistoryFrames.inherited,CPU.incoming,CPU.totals]
    by_cases empty : ls.length = 0 <;> simp [empty]

theorem chronology (ok : evaluate wire batch b x = some y) :
    amounts y.ticket = (costs y.ticket.layers).reverse ∧
    (amounts y.ticket).length = y.cert.report.rounds + 3 ∧
    (amounts y.ticket).sum = y.cert.report.components ∧
    y.ticket.runs.map Matches.Capture.prior = HistoryFrames.priors 0 0 (amounts y.ticket) ∧
    ((Reservation.launches x.attempts).map Start.lookupCount).sum = y.cert.report.components ∧
    ((Reservation.launches x.attempts).map Start.size).sum = y.cert.report.components ∧
    ((Reservation.launches x.attempts).map Start.memoryCount).sum = y.cert.report.rounds + 3 := by
  obtain ⟨scope,_,_,only,_,matched,_,_,_,_,bill,size,_⟩ := reservation ok
  have hit : y.ticket ∈ Reservation.returned x.attempts := by rw [only]; simp
  obtain ⟨jobs,earlier,final⟩ := (run_spec _ _ _ _ _).mp (Bool.and_eq_true_iff.mp matched).2
  have links := (chain_coverage jobs).1
  have eq : amounts y.ticket = (costs y.ticket.layers).reverse := by
    simpa only [amounts,List.map_reverse,List.map_map,Function.comp_def,List.reverse_reverse]
      using congrArg List.reverse (linked_costs links)
  have n : (components y.ticket.layers).length = y.cert.report.components :=
    congrArg Prod.snd (final.symm.trans bill)
  have perm := Matches.projection matched
  obtain ⟨a,d,e⟩ := pipeline_count links
  rw [Reservation.chronological scope hit,(perm.map Start.lookupCount).sum_eq,
    (perm.map Start.size).sum_eq,(perm.map Start.memoryCount).sum_eq]
  refine ⟨eq,?_,?_,?_,a.trans n,d.trans n,e.trans size⟩
  · rw [eq,List.length_reverse,costs,List.length_map,size]
  · rw [eq,List.sum_reverse,costs_sum,n]
  · rw [eq,prior_order,earlier]

/-- Every ordinal receives its own header check. Only the separate
standalone list is added to these two Rust header counts. -/
theorem header_job (ok : evaluate wire batch b x = some y) (i : Nat)
    {p : ParentCapture.Program} (atP : y.pair.parent.programs[i]? = some p) :
    ∃ r, y.ticket.runs[i]? = some r ∧ headerPair p = capPair r ∧
      (amounts y.ticket)[i]? = some (r.dispatch.caps.standalone.length +
        ((headerPair p).1 + (headerPair p).2)) := by
  have eq := congrArg (fun xs : List (Nat × Nat) => xs[i]?) (checked ok).headers
  simp only [List.getElem?_map,atP,Option.map_some] at eq
  cases loc : y.ticket.runs[i]? with
  | none => rw [loc,Option.map_none] at eq; contradiction
  | some r =>
    rw [loc,Option.map_some] at eq
    have pair := Option.some.inj eq
    refine ⟨r,rfl,pair,?_⟩
    rw [amounts,List.getElem?_map,loc,Option.map_some,pair]
    exact congrArg some (cap_bill r)

theorem frames_prepend {id : BitVec 64} {fs : List Buf} {ls : List Layer}
    {cs : List (Matches.Capture α)} (ok : HistoryRead.framesOK id fs ls cs = true)
    {g : List Buf} {ys : List Layer} {ds : List (Matches.Capture α)}
    (more : HistoryRead.framesOK id g ys ds = true) :
    HistoryRead.framesOK id (fs.reverse ++ g) (ls.reverse ++ ys) (cs.reverse ++ ds) = true := by
  induction fs generalizing ls cs g ys ds with
  | nil =>
    cases ls <;> cases cs <;> try contradiction
    exact more
  | cons f fs ih =>
    cases ls <;> cases cs <;> try contradiction
    rename_i l ls a cs
    obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp ok
    have both : HistoryRead.framesOK id (f :: g) (l :: ys) (a :: ds) = true :=
      Bool.and_eq_true_iff.mpr ⟨one,more⟩
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih tail both

theorem frames_reverse {id : BitVec 64} {fs : List Buf} {ls : List Layer}
    {cs : List (Matches.Capture α)} (ok : HistoryRead.framesOK id fs.reverse ls cs.reverse = true) :
    HistoryRead.framesOK id fs ls.reverse cs = true := by
  simpa only [List.append_nil,List.reverse_reverse] using
    frames_prepend ok (show HistoryRead.framesOK id [] [] ([] : List (Matches.Capture α)) =
      true from rfl)

/-- Reconstruct the existing HistoryFrames meter test from the raw direct
return, the actual checked prior frames and per-dispatch caps. In particular
the sum and every prior are conclusions, never additional input fields. -/
theorem history_meter (ok : evaluate wire batch b x = some y) :
    HistoryFrames.accept y.pair.parent.batch b.history.pipeline (amounts y.ticket)
      y.pair.parent.frames (y.raw.reply.drop 64) = true := by
  have yes := checked ok
  have file := (paired yes.input).1
  have cert := (read_iff.mp yes.input).2.1
  obtain ⟨_,len,sum,priors,_⟩ := chronology ok
  obtain ⟨scope,only,info,align,_⟩ := HistoryRead.cpu_checked yes.cpu
  have hit : y.ticket ∈ Reservation.returned x.attempts := by rw [only]; simp
  obtain ⟨_,_,state,_,_,programs,_⟩ := HistoryRead.aligned (common cert) scope hit align
  obtain ⟨_,_,_,small,limit,_,_,rounds,_⟩ := HistoryRead.reserved yes.cpu
  obtain ⟨_,_,mt,raw,_,dec,_⟩ := returned cert
  have left : HistoryFrames.rows y.pair.parent.batch b.history.frames
      (HistoryRead.programs (amounts y.ticket).length).reverse
      (HistoryFrames.priors 0 0 (amounts y.ticket)) = true := by
    have swapped := (HistoryFrames.aligned (id := y.pair.parent.batch)
      (fs := b.history.frames) y.ticket.layers.reverse y.ticket.runs)
    rw [List.map_reverse,programs,← len,priors] at swapped
    rw [swapped]
    exact frames_reverse yes.frames
  rw [HistoryFrames.accept,Bool.and_eq_true]
  constructor
  · rw [HistoryFrames.check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true]
    refine ⟨⟨⟨⟨decide_eq_true ?_,yes.positive⟩,?_⟩,decide_eq_true ?_⟩,?_⟩
    · omega
    · exact Option.isSome_iff_exists.mpr ⟨_,info⟩
    · rw [state,len,Nat.add_sub_cancel]
    · rw [file.join.2.1]
      exact left
  · rw [decide_eq_true_eq,mt,raw,Option.bind_some,dec,len,sum,Nat.add_sub_cancel]

theorem debited (ok : evaluate wire batch b x = some y) :
    (x.attempts.map ReleaseDebits.attemptCost).sum =
      CPU.allowance CPU.workers y.cert.report.components y.cert.report.components
        (y.cert.report.rounds + 3) ∧
    (x.attempts.map ReleaseDebits.attemptCost).sum ≤ ReleaseDebits.cpuLimit := by
  obtain ⟨_,_,_,_,calls,units,launches⟩ := chronology ok
  obtain ⟨_,_,_,_,_,_,paid,_⟩ := reservation ok
  rw [ReleaseDebits.attempts_eq]
  refine ⟨?_,ReleaseDebits.cpu_le paid⟩
  rw [ReleaseDebits.cpu_eq,calls,units,launches]

/-- Exact exporter gate on the same full input and typed receipt.
Leave all profile and deployment inputs external. This equivalence
does not install an adapter or turn a private test into a submission. -/
theorem exporter_iff {W : Type} (i : FixedInputs.Selection W)
    (p : ReleaseBinding.ExportArgs) {l : Left}
    (ok : limited l wire i.batch b x = some y) :
    ReleaseBinding.admitWire p i wire = some (y.raw.files b.receipt,y.cert.report) ↔
    ReleaseBinding.approved p i ∧ i.ctx.active = true ∧
      V33.NativeRoute.readAt i.db (prior i.ctx) b.receipt = some true := by
  have val := (validated (limited_iff.mp ok).1).2.1
  rw [ReleaseBinding.admitWire_iff,ReleaseBinding.registration i val]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,val,h.2⟩⟩

/-! Only this separate route consumes external deployment observations.
Compare the original request number, unchanged launch chronology, guest
tape, selected context, configured code and actual call. The checks derive
activation and a positive parent entry. -/

variable {J K : Type} [DecidableEq J] {s : Scenario J K} {plan : Plan J}
  {rs : List (Chronology.Record J)} {g : GuestInput.Data} {provider : Provider}
  {a : HistoryRead.Runtime} {l : Left}

def observation (b : Bundle) (x : Scope α) (y : Success α) (a : HistoryRead.Runtime) :
    HistoryRead.Observation α :=
  ⟨x.used,x.attempts,b.history.frames,y.raw.files b.receipt,b.history.pipeline,a⟩

def authorize (s : Scenario J K) (plan : Plan J) (rs : List (Chronology.Record J))
    (g : GuestInput.Data) (provider : Provider) (a : HistoryRead.Runtime)
    (l : Left) (b : Bundle) (x : Scope α) : Option (Success α) :=
  let z := s.finish (Chronology.seen rs)
  (limited l z.wire z.batch b x).filter fun y =>
    decide (a.requestId = y.pair.parent.batch ∧ ReadCheck.audit s plan rs = true ∧
      Chronology.events rs = Reservation.observed x.attempts ∧
      HistoryRead.batchOK g a z.batch = true ∧ HistoryRead.routeOK provider z a = true)

theorem authorized (ok : authorize s plan rs g provider a l b x = some y) :
    let z := s.finish (Chronology.seen rs)
    limited l z.wire z.batch b x = some y ∧ a.requestId = testBatch ∧
    HistoryRead.check s plan rs g provider (observation b x y a) =
      some (y.ticket,y.history,y.cert.report) := by
  unfold authorize at ok
  dsimp only at ok ⊢
  obtain ⟨run,guardOK⟩ := Option.filter_eq_some_iff.mp ok
  obtain ⟨req,tests⟩ := of_decide_eq_true guardOK
  have result := checked (limited_iff.mp run).1
  refine ⟨run,req.trans (paired result.input).1.join.1,?_⟩
  unfold HistoryRead.check
  dsimp only [observation]
  refine Option.ite_none_right_eq_some.mpr ⟨tests, ?_⟩
  exact Option.filter_eq_some_iff.mpr ⟨result.cpu,by rw [req]; exact result.frames⟩

theorem active_route (ok : authorize s plan rs g provider a l b x = some y)
    {bits : Nat} (width : 32 ≤ bits) (fallback : Adapter.Reader) :
    let z := s.finish (Chronology.seen rs)
    z.ctx.active = true ∧ V33.NativeRoute.readAt z.db (prior z.ctx) b.receipt = some true ∧
    b.receipt = typed (receiptId z.batch) ∧
    V33.NativeRoute.Release.output bits fallback z.wire = some a.core ∧
    a.core = y.cert.report.value ∧ HistoryRead.fromCore a.core = some y.cert.report.pair ∧
    ReleaseCertificate.Capture s plan bits fallback rs (HistoryRead.fromCore a.core) := by
  obtain ⟨run,_,pass⟩ := authorized ok
  obtain ⟨_,_,_,_,_,_,active,entry,output,value,pair,_⟩ :=
    HistoryRead.correspondence width fallback pass
  exact ⟨active,entry,(validated (limited_iff.mp run).1).2.2.1,output,value,pair,
    HistoryRead.capture width fallback pass⟩

/-- The final launch frame still carries the inherited tagged meter.
The returned tag includes the new local charge. Identify both at their
own positions without treating either as an observation of the other. -/
theorem final_frame (ok : authorize s plan rs g provider a l b x = some y) :
    ReleaseStream.stateOf (y.pair.last.launch.drop 40) =
      some (OpeningTrace.exit y.pair.last.regs).wire ∧
    ReleaseStream.stateOf (y.raw.reply.drop 64) = some y.cert.report.a.meter ∧
    ∃ k, NC1.decode (OpeningTrace.exit y.pair.last.regs).wire =
      some (⟨0,y.cert.report.rounds-1,0,3⟩,k) ∧
      k < y.cert.report.components ∧ y.cert.report.components ≤ k + 6 := by
  obtain ⟨run,_,pass⟩ := authorized ok
  have accepted := (limited_iff.mp run).1
  have input := (checked accepted).input
  obtain ⟨last,_,exit,cost⟩ := last_exit input
  obtain ⟨_,_,_,_,bs,_,_,atB,_,_,_,_,state,_⟩ := HistoryRead.launches pass
  change b.history.frames.reverse.head? = some bs at atB
  have frames := (paired input).1.join.2.1
  rw [← frames,ParentCapture.File.frames,← List.map_reverse,List.head?_map,
    last,Option.map_some,Option.some.injEq] at atB
  have tag := (returned (read_iff.mp input).2.1).2.2
  refine ⟨?_,by rw [tag.1]; exact tag.2.1,cost⟩
  rw [atB,exit]
  exact state

theorem inactive (off : (s.finish (Chronology.seen rs)).ctx.active = false) :
    authorize s plan rs g provider a l b x = none := by
  cases h : authorize s plan rs g provider a l b x with
  | none => rfl
  | some y =>
    have on := (active_route h (bits := 32) le_rfl (fun _ => 0)).1
    exact Bool.noConfusion (on.symm.trans off)

theorem missing_entry
    (no : let z := s.finish (Chronology.seen rs)
          V33.NativeRoute.readAt z.db (prior z.ctx) b.receipt ≠ some true) :
    authorize s plan rs g provider a l b x = none := by
  cases h : authorize s plan rs g provider a l b x with
  | none => rfl
  | some y => exact (no (active_route h (bits := 32) le_rfl (fun _ => 0)).2.1).elim

/-! Read-only transport adapters. The caller selects the directory.
Pending directories can be inspected diagnostically. Publication and
attempt status are external, never inferred from the existence of files.
The archive control needs only readFour, inspect false and its independent
sidecar, receipt and tagged count. No CPU attempt is synthesized for it. -/

def readFour (dir : System.FilePath) : IO (Option Four) := do
  try
    let entries ← dir.readDir
    let companions := entries.filter fun e =>
      e.fileName.startsWith "terminal-" && e.fileName.endsWith ".le32"
    if companions.size != 4 then return none
    let w ← IO.FS.readBinFile (dir / "terminal-words.le32")
    let r ← IO.FS.readBinFile (dir / "terminal-reader.le32")
    let s ← IO.FS.readBinFile (dir / "terminal-steps.le32")
    let d ← IO.FS.readBinFile (dir / "terminal-return.le32")
    return some ⟨ArchiveReader.bytes w,r,s,ArchiveReader.bytes d⟩
  catch _ => return none

def readBundle (dir : System.FilePath) (history : History) (receipt : Buf) :
    IO (Option Bundle) := do
  let some q ← readFour dir | return none
  try
    let p ← IO.FS.readBinFile (dir / "capture.le32")
    let o ← IO.FS.readBinFile (dir / "observations.le32")
    return some ⟨q.parts,ArchiveReader.bytes p,ArchiveReader.bytes o,history,receipt⟩
  catch _ => return none

/-- Distinguish transport, current schedule and semantic errors before
joining the parent. A supported size alone is never a success. -/
inductive Diagnostic where
  | inventory
  | framing
  | unsupported
  | identity
  | inconsistent
  | replayed
  deriving DecidableEq

def diagnose (release : Bool) (wire : Buf) (b : Bundle) : Diagnostic :=
  match unpack b.parts with
  | none => .inventory
  | some q =>
    if (transport q b.history.meter).isNone || b.receipt.length != 33 then .framing
    else if ¬ Geometry q b.receipt b.history.meter then .unsupported
    else if ¬ Identity release q then .identity
    else if (inspect release wire b.receipt b.history.meter q).isSome then .replayed
    else .inconsistent

/-- Outer trial metadata are preserved verbatim. A completed file set may
still be unpublished. The CPU verdict here has no deployment implication. -/
inductive Phase where
  | stopped
  | aborted
  | failed
  | discarded
  | pending
  | published
  deriving DecidableEq

structure Row (T α : Type) where
  original : T
  phase : Phase
  scope : Scope α
  recorder : Option Left
  wire : Option Buf
  batch : Option Batch
  bundle : Option Bundle

variable {T : Type}

def adjudicate (row : Row T α) : Option (Success α) := do
  if row.phase = .published then
    let l ← row.recorder
    let w ← row.wire
    let n ← row.batch
    let data ← row.bundle
    limited l w n data row.scope
  else none

theorem adjudicated {row : Row T α} : adjudicate row = some y ↔
    row.phase = .published ∧ ∃ l w n data, row.recorder = some l ∧ row.wire = some w ∧
      row.batch = some n ∧ row.bundle = some data ∧ limited l w n data row.scope = some y := by
  unfold adjudicate
  rw [Option.ite_none_right_eq_some]
  apply and_congr_right
  intro _
  constructor
  · intro yes
    obtain ⟨l,recorder,h⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨w,wire,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n,batch,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨data,files,ev⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨l,w,n,data,recorder,wire,batch,files,ev⟩
  · rintro ⟨l,w,n,data,recorder,wire,batch,files,ev⟩
    exact Option.bind_eq_some_iff.mpr ⟨l,recorder,Option.bind_eq_some_iff.mpr
      ⟨w,wire,Option.bind_eq_some_iff.mpr ⟨n,batch,Option.bind_eq_some_iff.mpr
        ⟨data,files,ev⟩⟩⟩⟩

theorem incomplete (row : Row T α)
    (bad : row.phase ≠ .published ∨ row.recorder = none ∨ row.wire = none ∨
      row.batch = none ∨ row.bundle = none) :
    adjudicate row = none := by
  cases h : adjudicate row with
  | none => rfl
  | some y =>
    obtain ⟨phase,_,_,_,_,recorder,wire,batch,files,_⟩ := adjudicated.mp h
    rcases bad with no | no | no | no | no
    · exact (no phase).elim
    · rw [recorder] at no; contradiction
    · rw [wire] at no; contradiction
    · rw [batch] at no; contradiction
    · rw [files] at no; contradiction

def annotate (row : Row T α) : Row T α × Option (Success α) × Nat :=
  (row,adjudicate row,(row.scope.attempts.map ReleaseDebits.attemptCost).sum)

/-- All indices, multiplicities and arbitrary original weights survive.
The last equality charges even a missing bundle or interrupted owner.
A failed scope has no inferred upper bound from a successful return. -/
theorem population (rows : List (Row T α)) (i : Nat) (weight : T → Nat) :
    (rows.map annotate).map Prod.fst = rows ∧
    (rows.map annotate).length = rows.length ∧
    (rows.map annotate)[i]? = (rows[i]?).map annotate ∧
    ((rows.map annotate).map (fun z => weight z.1.original)).sum =
      (rows.map (fun r => weight r.original)).sum ∧
    ((rows.map annotate).map (fun z => z.2.2)).sum =
      (rows.map (fun r => ReleaseDebits.cpu (Reservation.launches r.scope.attempts))).sum := by
  refine ⟨?_,by rw [List.length_map],by rw [List.getElem?_map],?_,?_⟩
  · rw [List.map_map]
    change rows.map id = rows
    exact List.map_id rows
  · rw [List.map_map]
    rfl
  · simp only [List.map_map,Function.comp_def,annotate,ReleaseDebits.attempts_eq]

#print axioms word_bytes
#print axioms direct_sizes
#print axioms direct_iff
#print axioms direct_exact
#print axioms split_words
#print axioms arbitrary_twenty
#print axioms direct_wrong_size
#print axioms unpack_iff
#print axioms wrong_inventory
#print axioms inspected
#print axioms wrong_geometry
#print axioms wrong_size
#print axioms wrong_meter
#print axioms common
#print axioms returned
#print axioms transported
#print axioms reassembled
#print axioms wire_exact
#print axioms candidate_exact
#print axioms no_splice
#print axioms changed_return
#print axioms changed_log
#print axioms receipt_only
#print axioms registered
#print axioms historical
#print axioms buffer_size
#print axioms consumption
#print axioms capacity
#print axioms occurrence
#print axioms boundaries
#print axioms handoff_eq
#print axioms attached
#print axioms read_iff
#print axioms paired
#print axioms dispatches
#print axioms last_exit
#print axioms ordered_tail
#print axioms all_observations
#print axioms reuse
#print axioms cap_bill
#print axioms checked
#print axioms limited_iff
#print axioms remaining
#print axioms short_limit
#print axioms reservation
#print axioms interrupted
#print axioms used_up
#print axioms validated
#print axioms costs_sum
#print axioms linked_costs
#print axioms prior_snoc
#print axioms prior_order
#print axioms chronology
#print axioms header_job
#print axioms frames_prepend
#print axioms frames_reverse
#print axioms history_meter
#print axioms debited
#print axioms exporter_iff
#print axioms authorized
#print axioms active_route
#print axioms final_frame
#print axioms inactive
#print axioms missing_entry
#print axioms adjudicated
#print axioms incomplete
#print axioms population

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.TerminalReturn
