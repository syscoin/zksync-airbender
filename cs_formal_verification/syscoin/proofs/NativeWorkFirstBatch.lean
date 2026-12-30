import Lean.Data.Json
import BudgetInputs
import NC1
import NC4Sparse
import GuestABI
import NativeRouteIndex
import NativeRouteHistory
import NativeFinalizedRead
import NativeFinalizedPayload
import NativeFinalizedBatch
import NativeReceiptBudget
import NativeWorkReducedLog
import NativeWorkReducedBank
import NativeWorkCommitmentBook
import NativeWorkProducer
import NativeWorkMemoryOccurrence
import NativeWorkMemoryReservation
import NativeWorkObservedSequence
import NativeWorkMemoryAttribution
import NativeWorkReducedCapture
import NativeWorkReducedSource
import NativeWorkReducedCommitment
import NativeWorkReducedLimits
import NativeWorkStartWire
import NativeWorkEventWire
import NativeWorkWorkerRecords
import NativeWorkSuffixWire
import NativeWorkSuffixProjection
import NativeWorkOpeningTrace
import NativeWorkTranscriptSteps
import NativeWorkTranscriptCertificate
import NativeWorkReleaseStream
import NativeWorkReleaseBinding
import NativeWorkReleaseDebits
import NativeWorkReleaseCertificate
import NativeWorkDispatch
import NativeWorkSlots
import NativeWorkDispatchRecord
import NativeWorkDispatchExit
import NativeWorkMatches
import NativeWorkHistoryRead
import NativeWorkReturnBridge
import NativeWorkHistoryFrames
import NativeWorkReservation
import NativeWorkTerminalReturn
import NativeWorkFixedInputs
import NativeWorkFixedExecution
import NativeWorkGuestPublication
import NativeWorkBudgetProjection
import NativeWorkOuterDelivery
import NativeWorkOuterSource
import NativeWorkReleaseIndependent
import NativeWorkReleaseFailureSource
import NativeWorkSubmissionBinding
import NativeWorkSourceReadback
import NativeWorkSourceHistory
import NativeWorkSourceLiveIndex
import NativeWorkSourceReads
import NativeWorkSourceDecision
import NativeWorkSourceWire
import NativeWorkAdapterSource
import NativeWorkAdapterCommit
import NativeWorkSettlementLink

/-!
FF09 v33, b1d0553421bb700f130abf9297cb380f12f71b90.
Separate first-batch consumer for the original F9PC-1 representation.
The parent_capture_test.patch producer at this pin uses the diagnostic ID.
Nothing here turns its output into evidence of a first-batch run.

The disk boundary is the parent directory, the independently supplied
proof directory and the original FF09_APP_WORDS input. JSON is a projection
of the indicated objects, using Lean's parser. Require original, unambiguous
producer JSON and authentic complete files externally. No re-encoding of
the producer's frames, no generated sparse-wire input and no ID override.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.FirstBatch

open Lean (Json)
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf wordsOf)
open V33.Guest (Buf)
open V33.NativeRoute (Index)
open V33.NativeRoute.History (Policy)
open Ledger.NativeAdaptiveOracle.WorkStops
open CPU CPU.Bridge.Sequence
open ReducedReader.BankReadback
open ReducedReader.BankReadback.ParentCapture
open ReducedLimits (Left)
open TranscriptCertificate (Certificate)
open TerminalReturn (Four Join headerPair handoff convergence expectedSuffix amounts capPair)
open FixedExecution (Bound Engine selection)
open GuestPublication (Command)
open BudgetProjection (Evidence)
open SubmissionBinding (atHistory)
open AdapterCommit (Packet committed commitState setVerified finalProof)

attribute [local irreducible] ReleaseStream.check ReleaseStream.readWire
  TranscriptCertificate.validate TranscriptSteps.check V33.Guest.keccak V33.Pinned.digest
  ParentCapture.recover ParentCapture.load WorkerRecords.read HistoryRead.read
  V33.NativeRoute.Release.output V33.NativeRoute.Finalized.runtime
  GuestPublication.replay GuestPublication.publication ReleaseReadback.model

structure Disk where
  reservation : String
  history : String
  proof : String
  parent : Buf
  observations : Buf
  parts : List TerminalReturn.Part
  app : Buf
  wire : Buf
  receipt : Buf
  meter : Buf
  registers : Buf

private def buffer (file : System.FilePath) : IO Buf := do
  return (← IO.FS.readBinFile file).data.toList.map UInt8.toBitVec

/-- Compare the reserved attempt's pre-dispatch bytes with the separate
application tape before interpreting either as proof data. -/
def requestCheck (id recorded original : Buf) : Bool :=
  decide (id = [1,0,0,0,0,0,0,0] ∧ recorded = original)

theorem requestCheck_iff (id recorded original : Buf) :
    requestCheck id recorded original = true ↔
      id = [1,0,0,0,0,0,0,0] ∧ recorded = original :=
  ⟨of_decide_eq_true,decide_eq_true⟩

def readDisk (dir proofDir appPath : System.FilePath) : IO (Option Disk) := do
  let some q ← TerminalReturn.readFour dir | return none
  try
    let res ← IO.FS.readFile (dir / "reservation.json")
    let h ← IO.FS.readFile (dir / "history.json")
    let p ← IO.FS.readFile (dir / "proof.json")
    let f ← buffer (dir / "capture.le32")
    let o ← buffer (dir / "observations.le32")
    let app ← buffer appPath
    let id ← buffer (dir / "request-id.le64")
    let recorded ← buffer (dir / "request-words.le32")
    unless requestCheck id recorded app do return none
    let wire ← buffer (proofDir / "wire.nc4")
    let receipt ← buffer (proofDir / "computed-carrier.bin")
    let meter ← buffer (proofDir / "counts.bin")
    let regs ← buffer (proofDir / "registers.bin")
    return some ⟨res,h,p,f,o,q.parts,app,wire,receipt,meter,regs⟩
  catch _ => return none

private def bytes (x : Json) : Except String Buf := do
  let ns ← x.getArr?
  ns.toList.mapM fun n => do
    let v ← n.getNat?
    if v < 256 then return BitVec.ofNat 8 v
    throw "Byte out of range"

private def number (x : Json) (k : String) : Except String Nat := do
  (← x.getObjVal? k).getNat?

private def label (x : Json) (k : String) : Except String String := do
  (← x.getObjVal? k).getStr?

structure Metadata where
  batch : Nat
  proofId : Nat
  programCycles : Nat
  finalCycles : Nat
  limits : ReducedLimits.Limits
  history : TerminalReturn.History

/-- Direct serialization of tr.history in the parent tap. This is not
the history_le wrapper of the public history inspection example. -/
def parse (d : Disk) : Except String Metadata := do
  let r ← Json.parse d.reservation
  unless (← label r "schema") == "F9PC-1" && (← number r "workers") == 2 &&
      (← number r "programs") == 5 && (← number r "components") == 54 &&
      (← number r "lookups") == 54 && (← number r "events") == 65536 do
    throw "Unregistered parent quota"
  let k : ReducedLimits.Limits := ⟨← number r "probes", ← number r "reads",
    ← number r "step_words", ← number r "max_words", ← number r "owner_words"⟩
  unless [k.probes,k.reads,k.steps,k.dispatch,k.owners].all (fun n => decide (0 < n)) do
    throw "Empty allowance"
  let p ← Json.parse d.proof
  unless (← number p "schema_version") == 6 && (← label p "target") == "RecursionUnified" &&
      (← label p "security_level") == "Sec152" &&
      (← label p "soundness_mode") == "EthproofsSoundnessCalc" &&
      (← number p "inner_blake2s_rounds") == 10 do
    throw "Unsupported artifact profile"
  let h ← Json.parse d.history
  let pipeline : HistoryRead.Pipeline := ⟨← bytes (← h.getObjVal? "trusted_layers"),
    ← bytes (← h.getObjVal? "artifact_layers"), ← bytes (← h.getObjVal? "slots"),
    ← bytes (← h.getObjVal? "state")⟩
  let frames ← (← (← h.getObjVal? "frames").getArr?).toList.mapM bytes
  let meter ← bytes (← h.getObjVal? "meter")
  return ⟨← number r "batch", ← number p "batch_id", ← number p "program_cycles", ← number p "cycles",
    k,⟨pipeline,frames,meter⟩⟩

def metadata (d : Disk) : Option Metadata :=
  match parse d with
  | .ok x => some x
  | .error _ => none

def loadOne (raw : Buf) : Option ParentCapture.File :=
  (ParentCapture.load raw).filter fun f => decide (f.batch = 1)

variable {raw : Buf} {f : ParentCapture.File}

theorem loadOne_iff : loadOne raw = some f ↔
    ParentCapture.load raw = some f ∧ f.batch = 1 := by
  rw [loadOne,Option.filter_eq_some_iff,decide_eq_true_eq]

theorem diagnostic_rejected (file : ParentCapture.load raw = some f)
    (old : f.batch = TerminalReturn.testBatch) : loadOne raw = none := by
  have ne : TerminalReturn.testBatch ≠ 1 := by decide
  cases h : loadOne raw with
  | none => rfl
  | some g =>
    obtain ⟨seen,one⟩ := loadOne_iff.mp h
    have eq := Option.some.inj (seen.symm.trans file)
    subst g
    exact (ne (old.symm.trans one)).elim

private theorem read_pair (lo hi : Word) (tail : Words) :
    SourceReadback.frameId (bytesOf ([lo,hi] ++ tail)) =
      some (ParentCapture.pair64 lo hi) := by
  have split : SourceReadback.limbs (ParentCapture.pair64 lo hi) = [lo,hi] :=
    ParentCapture.pair64_words lo hi
  rw [← split,SourceReadback.read_limbs]

/-- Original LE64 size followed by magic and format version. The next
eight bytes, at offset 16, are the batch, including its high limb. -/
theorem disk_id (file : ParentCapture.load raw = some f) :
    SourceReadback.frameId (raw.drop 16) = some f.batch := by
  rw [ParentCapture.wire_exact file]
  exact read_pair f.batchLo f.batchHi (f.body.drop 4)

/-- Same last-exit, handoff, event and convergence tests as EndMatch.
The first conjunct compares to the raw reservation. loadOne fixes the
identifier before this comparison, with no narrowing of either JSON ID. -/
def EndTests (f : ParentCapture.File) (p : ParentCapture.Program)
    (t : Observed.Capture) (h : Metadata) (r : ReleaseStream.Report) : Prop :=
  h.batch = f.batch.toNat ∧ f.frames = h.history.frames ∧
  f.eventCount.toNat = t.events.length ∧ f.programs.length = r.rounds + 3 ∧
  p.caps.length = 128 ∧ p.regs.length = 99 ∧
  r.a.stream.take 128 = p.caps ∧ (r.a.stream.drop 128).take 99 = p.regs ∧
  handoff f.programs = true ∧ convergence f.programs = true

instance endDec (f : ParentCapture.File) (p : ParentCapture.Program)
    (t : Observed.Capture) (h : Metadata) (r : ReleaseStream.Report) :
    Decidable (EndTests f p t h r) := by
  unfold EndTests
  infer_instance

def Allowance (d : Disk) (l : Left) (h : Metadata) (q : Four) (c : Certificate)
    (f : ParentCapture.File) (t : Observed.Capture) : Prop :=
  h.proofId = h.batch ∧ h.history.meter = d.meter ∧ d.registers = q.reply.take 64 ∧
  f.eventCount.toNat ≤ 65536 ∧
  (ReducedLimits.usage f t c.actions).within h.limits = true ∧
  l.reads ≤ h.limits.reads ∧ l.words ≤ h.limits.steps ∧
  (ReducedLimits.record l c.actions).failed = false

instance allowanceDec (d : Disk) (l : Left) (h : Metadata) (q : Four) (c : Certificate)
    (f : ParentCapture.File) (t : Observed.Capture) :
    Decidable (Allowance d l h q c f t) := by
  unfold Allowance
  infer_instance

structure Acquired where
  info : Metadata
  raw : Four
  cert : Certificate
  pair : Join

def acquire (d : Disk) (l : Left) : Option Acquired := do
  let f ← loadOne d.parent
  let h ← metadata d
  let q ← TerminalReturn.unpack d.parts
  let c ← TerminalReturn.inspect true d.wire d.receipt d.meter q
  let p ← f.programs.reverse.head?
  let t ← WorkerRecords.read f.archive.starts f.archive.events d.observations
  if (ParentCapture.recover f).isSome = true ∧ EndTests f p t h c.report ∧
      Allowance d l h q c f t then
    let a ← SuffixProjection.checkCapture t q.reader (expectedSuffix f c)
    return ⟨h,q,c,⟨f,p,t,a.1,a.2.1,a.2.2⟩⟩
  else none

variable {d : Disk} {l : Left} {y : Acquired}

structure Checked (d : Disk) (l : Left) (y : Acquired) : Prop where
  file : ParentCapture.load d.parent = some y.pair.parent
  one : y.pair.parent.batch = 1
  info : parse d = .ok y.info
  parts : d.parts = y.raw.parts
  inspected : TerminalReturn.inspect true d.wire d.receipt d.meter y.raw = some y.cert
  last : y.pair.parent.programs.reverse.head? = some y.pair.last
  read : WorkerRecords.read y.pair.parent.archive.starts y.pair.parent.archive.events
    d.observations = some y.pair.records
  recovery : ∃ s z, ParentCapture.recover y.pair.parent = some (s,z)
  join : EndTests y.pair.parent y.pair.last y.pair.records y.info y.cert.report
  limits : Allowance d l y.info y.raw y.cert y.pair.parent y.pair.records
  suffix : SuffixProjection.checkCapture y.pair.records y.raw.reader
    (expectedSuffix y.pair.parent y.cert) = some (y.pair.window,y.pair.entries,y.pair.memory)

private theorem metadata_iff {h : Metadata} : metadata d = some h ↔ parse d = .ok h := by
  unfold metadata
  cases parse d <;> simp

theorem acquired (ok : acquire d l = some y) : Checked d l y := by
  unfold acquire at ok
  obtain ⟨u,one,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨m,info,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,parts,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,pass,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p,last,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,read,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i yes
    obtain ⟨⟨s,z⟩,recov⟩ := Option.isSome_iff_exists.mp yes.1
    obtain ⟨⟨w,es,b⟩,suffix,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    have file := loadOne_iff.mp one
    exact ⟨file.1,file.2,metadata_iff.mp info,TerminalReturn.unpack_iff.mp parts,pass,last,
      read,⟨s,z,recov⟩,yes.2.1,yes.2.2,suffix⟩
  · contradiction

theorem acquire_iff : acquire d l = some y ↔ Checked d l y := by
  refine ⟨acquired,fun h => ?_⟩
  unfold acquire
  refine Option.bind_eq_some_iff.mpr ⟨_,loadOne_iff.mpr ⟨h.file,h.one⟩,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,metadata_iff.mpr h.info,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,TerminalReturn.unpack_iff.mpr h.parts,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,h.inspected,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,h.last,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,h.read,?_⟩
  obtain ⟨s,z,recov⟩ := h.recovery
  rw [ite_eq_left (And.intro (Option.isSome_iff_exists.mpr ⟨(s,z),recov⟩)
    (And.intro h.join h.limits))]
  exact Option.bind_eq_some_iff.mpr ⟨_,h.suffix,rfl⟩

theorem diagnostic_parent {bundle : TerminalReturn.Bundle} {mode : Bool} {w : Buf}
    {q : Four} {c : Certificate} {j : Join}
    (ran : TerminalReturn.read mode w bundle = some (q,c,j))
    (same : d.parent = bundle.parent) : acquire d l = none := by
  have a := (TerminalReturn.paired ran).1
  have file := a.load
  rw [← same] at file
  unfold acquire
  rewrite [diagnostic_rejected file a.join.1]
  rfl

theorem identifiers (ok : acquire d l = some y) :
    SourceReadback.frameId (d.parent.drop 16) = some 1 ∧
    y.pair.parent.batch = 1 ∧ y.info.batch = 1 ∧ y.info.proofId = 1 ∧
    y.pair.parent.frames = y.info.history.frames := by
  have h := acquired ok
  have b := h.join.1
  rw [h.one] at b
  exact ⟨(disk_id h.file).trans (congrArg some h.one),h.one,b,h.limits.1.trans b,h.join.2.1⟩

/-- Every original program, at its own physical ordinal. The dispatch
header, owner header and history frame are read from different fields.
No comparison of their hash values is used. -/
theorem occurrence (ok : acquire d l = some y) {i : Nat} {p : ParentCapture.Program}
    (pos : y.pair.parent.programs[i]? = some p) :
    p.ownerId = i ∧ y.pair.parent.archive.calls[i]? = some p.entry ∧
    y.pair.parent.archive.snapshots[i]? = some (i,bytesOf p.owner) ∧
    y.info.history.frames[i]? = some (bytesOf p.frame) ∧
    p.frame.length = (if i = 0 then 10 else 14) ∧
    p.frame.take 2 = [1,0] ∧ p.entry.input.header.take 2 = [1,0] ∧
    p.owner.take 8 = [0x43393046,1,0] ++ wide p.binary.toNat ++
      [if i < 2 then 0 else 1,1,0] ∧
    SourceReadback.frameId (bytesOf p.frame) = some 1 := by
  have h := acquired ok
  obtain ⟨s,z,recov⟩ := h.recovery
  obtain ⟨valid,idx,call,_,snap,frame⟩ := ParentCapture.ordinal (ParentCapture.recovered recov) pos
  rw [h.join.2.1] at frame
  rw [h.one] at valid
  simp only [ParentCapture.Program.ok,decide_eq_true_eq] at valid
  obtain ⟨_,_,header,_,_,headEq,len,owner⟩ := valid
  have split : p.frame = SourceReadback.limbs 1 ++ p.frame.drop 2 :=
    (List.take_append_drop 2 p.frame).symm.trans
      (congrArg (fun ws => ws ++ p.frame.drop 2) headEq)
  refine ⟨idx,call,snap,frame,len,headEq,?_,owner,?_⟩
  · rewrite [header.2.2.2]
    rfl
  · rw [split,SourceReadback.read_limbs]

theorem every_frame (ok : acquire d l = some y) {i : Nat} {bs : Buf}
    (pos : y.info.history.frames[i]? = some bs) :
    ∃ p, y.pair.parent.programs[i]? = some p ∧ bs = bytesOf p.frame ∧
      SourceReadback.frameId bs = some 1 := by
  rw [← (acquired ok).join.2.1,ParentCapture.File.frames,List.getElem?_map] at pos
  obtain ⟨p,atP,eq⟩ := Option.map_eq_some_iff.mp pos
  subst bs
  exact ⟨p,atP,rfl,(occurrence ok atP).2.2.2.2.2.2.2.2⟩

/-- The terminal checks below follow TerminalReturn on the new join. -/
theorem dispatches (ok : acquire d l = some y) :
    DispatchExit.audit y.pair.parent.archive.calls = true ∧
    (∀ row ∈ (y.pair.parent.programs.drop 3).zipIdx,
      headerPair row.1 = (1,1) ↔ row.2 + 1 = (y.pair.parent.programs.drop 3).length) ∧
    ∀ (i : Nat) (u v : DispatchExit.Entry), y.pair.parent.archive.calls[i]? = some u →
      y.pair.parent.archive.calls[i+1]? = some v →
      ∃ w, DispatchExit.next u v w := by
  obtain ⟨_,_,_,_,_,_,_,_,hand,conv⟩ := (acquired ok).join
  have checked : DispatchExit.audit y.pair.parent.archive.calls = true :=
    (TerminalReturn.handoff_eq _).symm.trans hand
  refine ⟨checked,?_,fun _ _ _ a d => DispatchExit.adjacent checked a d⟩
  intro row mem
  unfold convergence at conv
  dsimp only at conv
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp conv).2 row mem)

theorem last_exit (ok : acquire d l = some y) :
    y.pair.parent.programs.reverse.head? = some y.pair.last ∧
    y.cert.report.a.stream.take 128 = y.pair.last.caps ∧
    OpeningTrace.exit y.pair.last.regs = RetainedEpilogue.child (HistoryRead.header y.cert.report) ∧
    ∃ k, NC1.decode (OpeningTrace.exit y.pair.last.regs).wire =
        some (⟨0,y.cert.report.rounds-1,0,3⟩,k) ∧
      k < y.cert.report.components ∧ y.cert.report.components ≤ k + 6 := by
  have h := acquired ok
  obtain ⟨_,_,_,_,_,_,caps,rs,_⟩ := h.join
  have eq : OpeningTrace.exit y.pair.last.regs =
      RetainedEpilogue.child (y.cert.report.a.stream.take 271) := by
    rw [← OpeningTrace.bank,List.drop_take,List.take_take]
    exact congrArg OpeningTrace.exit rs.symm
  have pass := TerminalReturn.common h.inspected
  obtain ⟨_,_,_,k,_,_,_,_,nc,_,_,lt,hi,_⟩ := ReleaseStream.inherited pass
  exact ⟨h.last,caps,eq,k,by rw [eq]; exact nc,lt,hi⟩

theorem ordered_tail (ok : acquire d l = some y) :
    y.pair.parent.eventCount.toNat = y.pair.records.events.length ∧
    y.pair.records = (SuffixProjection.before y.pair.records).add
      (SuffixProjection.terminal (SuffixProjection.before y.pair.records).events.length
        (y.cert.actions.filterMap SuffixWire.work)) ∧
    (SuffixProjection.before y.pair.records).events.length + 68 = y.pair.records.events.length ∧
    (SuffixProjection.before y.pair.records).obs.length + 136 = y.pair.records.obs.length ∧
    ∀ i, i < 68 → ∃ pre r post, y.cert.actions = pre ++ .verify r :: post ∧
      (pre.filterMap SuffixWire.work).length = i ∧
      (VerifierSuffix.rows y.pair.entries y.pair.memory)[i]? = some r ∧
      SuffixProjection.Located y.pair.records i r ∧
      SuffixProjection.Fixed (List.ofFn r.seed) r.nonce r.bits.toNat (List.ofFn r.output) := by
  have link := acquired ok
  have cert := (TerminalReturn.inspected.mp link.inspected).2.2
  have replay := (TranscriptCertificate.accepted cert).2
  obtain ⟨file,n,_⟩ := (SuffixProjection.checked
    (s := SuffixProjection.cut y.pair.records)).mp link.suffix
  have rows := SuffixWire.step_rows file replay
  obtain ⟨pieces,e,o⟩ := SuffixProjection.split_capture link.suffix
  rw [← rows] at pieces
  exact ⟨link.join.2.2.1,pieces,e.trans n.symm,o,
    fun i lt => SuffixProjection.action_at link.suffix replay i lt⟩

theorem inventory (ok : acquire d l = some y) :
    let a := y.pair.parent.archive
    a.references = a.memoryPrograms ∧ a.references.filterMap id = List.range a.calls.length ∧
    a.memoryPrograms[a.launch]? = some (some 1) ∧
    (a.references.filterMap id).Nodup ∧
    ∃ rs es, EventWire.checkPair a.starts a.events = some (rs,es) ∧
      EventWire.counted y.pair.parent.eventCount.toNat a.events = some es ∧
      StartWire.inventory es.length a.starts = some rs ∧
      y.pair.parent.launches.length = rs.length ∧
      ∀ z ∈ y.pair.parent.launches.zip rs,
        ParentCapture.launchOK y.pair.parent.programs.length es z.1 z.2 = true := by
  intro a
  obtain ⟨s,z,recov⟩ := (acquired ok).recovery
  have align := ParentCapture.recovered recov
  have routes := align.prep.routes
  obtain ⟨atOne,order,_⟩ := owner_order routes
  exact ⟨routes.2.2.2.2.1,routes.2.2.2.2.2.1,atOne,order,ParentCapture.rows_exact align.inventory⟩

theorem capacity (ok : acquire d l = some y) :
    l.failed = false ∧ 350 ≤ l.reads ∧ 53698 ≤ l.words ∧
    (ReducedLimits.record l y.cert.actions).reads + 350 = l.reads ∧
    (ReducedLimits.record l y.cert.actions).words + 53698 = l.words ∧
    y.pair.records.events.length ≤ 65536 ∧
    ReducedLimits.total ReducedLimits.issue y.pair.records.obs ≤ y.info.limits.probes ∧
    TranscriptSteps.reads y.cert.actions ≤ y.info.limits.reads ∧
    (TranscriptSteps.steps 0 y.cert.actions).length ≤ y.info.limits.steps := by
  have h := acquired ok
  obtain ⟨_,_,_,events,fit,_,_,clean⟩ := h.limits
  obtain ⟨allow,reads,spent⟩ := TerminalReturn.capacity h.inspected l
  obtain ⟨fresh,r,w⟩ := allow.mp clean
  obtain ⟨p,u,v,_⟩ := (ReducedLimits.debited _ _ _ _).mp fit
  rw [h.join.2.2.1] at events
  exact ⟨fresh,r,w,by rw [reads,Nat.sub_add_cancel r],spent clean,events,p,u,v⟩

/-! The independent journal and selected block are inputs to the existing
source check. The prior tuple comparison is on the full old tuple.
There is no field for a supplied batch selector or an asserted outcome. -/

variable {U B K A D : Type}

structure Input (U B K A D : Type) where
  fork : Option Nat
  request : SourceWire.Request
  bits : Nat
  env : Policy
  book : SourceHistory.Book
  a : SourceHistory.Record
  obs : SourceReads.Observations
  xs : SourceReads.Calls
  log : SourceReadback.Log
  qs : List (Command U)
  b : Bound U
  m : Engine B K A
  ev : Evidence D
  attempt : AdapterCommit.Attempt

structure Run (U D : Type) where
  data : Acquired
  v : SourceWire.Decoded
  c : SourceLiveIndex.Capture
  db : Index
  row : SubmissionBinding.Row U D
  pkt : Packet

def fields (p : HistoryRead.Pipeline) :=
  (p.trustedLayers,p.artifactLayers,p.slots,p.state)

theorem fields_injective : Function.Injective fields := by
  intro a b eq
  cases a
  cases b
  simp only [fields,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  rfl

/-! F9PC field 20 and the referenced search report. The two lists
are compared before taking any projection by kind, key or nonce.
Matches.Event.whir carries a slot only. Its physical outcome stays in
the unmodified worker file. Memory size is recovered from the caps,
outside the launch header, and is checked by Matches.stageOK. -/

def family : Ledger.Kind → Nat × Nat
  | .add_sub_lui_auipc_mop => (1,1)
  | .jump_branch_slt => (1,2)
  | .shift_binop => (1,3)
  | .unsigned_mul_div => (1,4)
  | .mem_word_only => (1,16)
  | .mem_subword_only => (1,17)
  | .unified_reduced_machine => (1,128)
  | .inits_and_teardowns => (2,255)
  | .blake2_with_extended_control => (3,0x7c7)
  | .blake2_g_function => (3,0x7c8)
  | .bigint_with_extended_control => (3,0x7ca)
  | .keccak_special5 => (3,0x7cb)
  | .keccak_theta_rho => (3,0x7cc)
  | .keccak_column_parity => (3,0x7cd)
  | .keccak_chi5 => (3,0x7ce)
  | .sha256_group4 => (3,0x7d2)

structure Mark where
  program : Nat
  role : Nat
  familyCode : Nat × Nat
  seq : Nat
  nonce : Option UInt64
  deriving DecidableEq

def mark (k : Nat) : Matches.Event → Mark
  | .memory _ n => ⟨k,0,(0,0),0,some n⟩
  | .lookup key n => ⟨k,1,family key.1,key.2,some n⟩
  | .whir key => ⟨k,2,family key.1,key.2,none⟩

def stages (runs : List (Matches.Capture D)) : List Mark :=
  runs.zipIdx.flatMap (fun t => t.1.events.map (mark t.2))

def reported (es : List Observed.Event) (z : Words × Observed.StartRow) : Option Mark :=
  match z.1, z.2.report with
  | [role,prog,_,_,fam,tag,seq,_,_], some j =>
    match es[j]? with
    | some (.search _ _ _ _ n) =>
      some ⟨prog.toNat,role.toNat,(fam.toNat,tag.toNat),seq.toNat,
        if role = 2 then none else some n⟩
    | _ => none
  | _,_ => none

def logRows (y : Acquired) := y.pair.parent.launches.zip y.pair.records.starts

def sameStarts (y : Acquired) (ticket : Reservation.Output D) : Bool :=
  decide ((logRows y).map (reported y.pair.records.events) = (stages ticket.runs).map some)

/-! work_dispatch.rs matches_owner and Exit::from_rows. F09C endpoint
times use two u32 limbs. The exit uses a 19-bit split. Compare the
original register words of every call, including the PC triple. -/

open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook (EndPoint)
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.Producer (endpoint endpoint_iff)

def cell (p : ParentCapture.Program) (endTime k : Nat) : Bool :=
  match endpoint p.owner k with
  | none => false
  | some e => decide ((k = 32 ∨ e.time < endTime) ∧
      (p.regs.drop (3*k)).take 3 = e.emit)

def cycles (p : ParentCapture.Program) : Option Nat := do
  let pc ← endpoint p.owner 32
  if 4 ≤ pc.time ∧ (pc.time - 4) % 4 = 0 ∧
      (List.range 33).all (cell p pc.time) = true then
    some ((pc.time - 4) / 4)
  else none

def ownerExits (y : Acquired) : Bool :=
  y.pair.parent.programs.all (fun p => (cycles p).isSome) &&
  decide ((y.pair.parent.programs.head?.bind cycles) = some y.info.programCycles ∧
    cycles y.pair.last = some y.info.finalCycles)

theorem exit_clock {p : ParentCapture.Program} {n : Nat} (ok : cycles p = some n) :
    ∃ pc, endpoint p.owner 32 = some pc ∧ pc.time = 4 + 4*n ∧ pc.time < 2^38 ∧
      ∀ k < 33, ∃ e, endpoint p.owner k = some e ∧ e.time < 2^38 ∧
        (k = 32 ∨ e.time < pc.time) ∧ (p.regs.drop (3*k)).take 3 = e.emit := by
  unfold cycles at ok
  obtain ⟨pc,read,test⟩ := Option.bind_eq_some_iff.mp ok
  split at test
  · rename_i yes
    obtain ⟨low,step,all⟩ := yes
    have eq : (pc.time - 4) / 4 = n := Option.some.inj test
    refine ⟨pc,read,by omega,((endpoint_iff _ _ _).mp read).1,?_⟩
    intro k lt
    have valid := List.all_eq_true.mp all k (List.mem_range.mpr lt)
    unfold cell at valid
    cases h : endpoint p.owner k with
    | none => rw [h] at valid; contradiction
    | some e =>
      rw [h] at valid
      exact ⟨e,rfl,((endpoint_iff _ _ _).mp h).1,of_decide_eq_true valid⟩
  · contradiction

def Conditions (i : Input U B K A D) (d : Disk) (y : Acquired)
    (row : SubmissionBinding.Row U D) : Prop :=
  32 ≤ i.bits ∧ d.wire = i.a.wire ∧ y.info.programCycles = i.a.cycles.toNat ∧
  SettlementLink.oldOK i.b = true ∧
  DispatchRecord.check i.b i.m (Chronology.seen i.ev.journal) y.pair.parent.frames
    (y.pair.parent.archive.calls.map DispatchExit.Entry.input) = true ∧
  wordsOf d.app = some i.b.app.nd ∧ i.b.app.nd.length = 3886 ∧
  fields y.info.history.pipeline = fields row.observed.pipeline ∧
  (amounts row.ticket).all (fun n => decide (0 < n)) = true ∧
  y.pair.parent.programs.map headerPair = row.ticket.runs.map capPair ∧
  sameStarts y row.ticket = true ∧ ownerExits y = true

instance conditionsDec (i : Input U B K A D) (d : Disk) (y : Acquired)
    (row : SubmissionBinding.Row U D) : Decidable (Conditions i d y row) := by
  unfold Conditions
  infer_instance

variable [DecidableEq U] {i : Input U B K A D} {r : Run U D}

def authorize (i : Input U B K A D) (d : Disk) (l : Left) : Option (Run U D) := do
  let y ← acquire d l
  let (v,c,db,row) ← SourceWire.check i.fork i.request i.bits i.env i.book i.a
    i.obs i.xs i.log i.qs i.b i.m i.ev
  let pkt ← AdapterCommit.linked i.attempt row.observed.call
  if Conditions i d y row then some ⟨y,v,c,db,row,pkt⟩ else none

structure Authorized (i : Input U B K A D) (d : Disk) (l : Left) (r : Run U D) : Prop where
  raw : acquire d l = some r.data
  wire : SourceWire.check i.fork i.request i.bits i.env i.book i.a
    i.obs i.xs i.log i.qs i.b i.m i.ev = some (r.v,r.c,r.db,r.row)
  link : AdapterCommit.linked i.attempt r.row.observed.call = some r.pkt
  tests : Conditions i d r.data r.row

theorem authorized (ok : authorize i d l = some r) : Authorized i d l r := by
  unfold authorize at ok
  obtain ⟨a,read,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨v,c,db,row⟩,wire,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨pkt,link,finish⟩ := Option.bind_eq_some_iff.mp next
  split at finish
  · rename_i yes
    cases Option.some.inj finish
    exact ⟨read,wire,link,yes⟩
  · contradiction

theorem authorize_iff : authorize i d l = some r ↔ Authorized i d l r := by
  refine ⟨authorized,fun h => ?_⟩
  unfold authorize
  refine Option.bind_eq_some_iff.mpr ⟨_,h.raw,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,h.wire,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,h.link,?_⟩
  exact ite_eq_left h.tests

theorem decision (ok : authorize i d l = some r) :
    SourceDecision.check i.bits i.env i.book i.a i.obs i.xs i.log i.qs i.b i.m i.ev =
      some (r.c,r.db,r.row) :=
  (SourceWire.check_iff.mp (authorized ok).wire).2

theorem history (ok : authorize i d l = some r) :
    SourceHistory.check i.bits i.env i.book i.a i.log i.qs i.b i.m i.ev = some r.row :=
  (SourceLiveIndex.readback (SourceDecision.check_iff.mp (decision ok)).2.1).1

theorem source (ok : authorize i d l = some r) :
    SourceReadback.Certificate i.bits i.env.bad i.log i.qs i.b i.m i.ev
      (SourceHistory.source i.book i.a) r.row :=
  SourceReadback.certify_iff.mp (SourceHistory.check_iff.mp (history ok)).2

private theorem narrow_one {n : BitVec 64} (eq : V33.NativeRoute.Finalized.wide n = 1) :
    n = 1 := by
  have fit : n.toNat < 2^256 := Nat.lt_trans n.isLt (by decide : 2^64 < 2^256)
  have e := congrArg BitVec.toNat eq
  rw [V33.NativeRoute.Finalized.wide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit] at e
  apply BitVec.eq_of_toNat_eq
  exact e

/-- The other direction of the join. Derive the ordinal independently
from the direct storage transition, before using any frame comparison. -/
theorem direct_id (ok : authorize i d l = some r) :
    let t := r.row.observed.call
    t.pending.number = 1 ∧ t.requestId = 1 ∧ t.proofId = 1 ∧ t.workId = 1 ∧
    r.row.command.cmd.id = 1 ∧ i.b.app.id = 1 ∧ (selection i.b).batchId = 1 ∧
    t.old.number.toNat = 0 := by
  intro t
  have h := authorized ok
  obtain ⟨parsed,dec⟩ := SourceWire.check_iff.mp h.wire
  have live := (SourceDecision.check_iff.mp dec).2.1
  have one : t.pending.number = 1 := narrow_one
    (AdapterCommit.commit_to_prove h.tests.1 parsed live h.link i.xs).2.2.2.1
  obtain ⟨work,proof,num,adj,_⟩ := HistoryRead.batch (SourceDecision.binding live).2.2.1
  have req : t.requestId = 1 := num.trans one
  have proofOne : t.proofId = 1 := proof.trans req
  obtain ⟨_,_,app,cmd,_⟩ := SourceDecision.instance_id dec
  have selected := (BudgetProjection.checked (SourceHistory.stopped h.tests.1 (history ok)).1).2.1
  refine ⟨one,req,proofOne,work.trans req,cmd.symm.trans proofOne,
    app.symm.trans proofOne,selected.symm.trans req,?_⟩
  change t.old.number.toNat + 1 = t.requestId.toNat at adj
  rw [req] at adj
  exact Nat.add_right_cancel (show t.old.number.toNat + 1 = 0 + 1 from adj)

/-- Byte equality of original files and the registered observation is
derived twice, via deterministic dispatch for launches and NC4 decoding
for the proof companions. Neither equality is an input to Conditions. -/
theorem same_files (ok : authorize i d l = some r) :
    i.ev.capture = some r.row.observed ∧
    r.data.info.history.pipeline = r.row.observed.pipeline ∧
    r.data.pair.parent.frames = r.row.observed.frames ∧
    r.data.info.history.frames = r.row.observed.frames ∧
    r.data.raw.files d.receipt = r.row.observed.files ∧
    r.data.cert.report = r.row.report ∧
    d.registers = r.row.observed.files.registers ∧
    d.meter = r.row.observed.files.counts := by
  have h := authorized ok
  have a := acquired h.raw
  obtain ⟨_,wire,_,_,snap,_,_,pipe,_⟩ := h.tests
  have live := (SourceDecision.check_iff.mp (decision ok)).2.1
  have read := TerminalReturn.common a.inspected
  rw [wire] at read
  obtain ⟨files,report⟩ := ReleaseBinding.unique_files read (SourceDecision.binding live).1.reader
  have pub := source ok
  have fixed : r.row.observed.frames =
      (FixedExecution.atView (FixedExecution.driver i.b.app i.m)
        (Chronology.seen i.ev.journal)).state.frames.reverse.map
          (FixedExecution.Row.frame i.b.app.id) :=
    of_decide_eq_true (GuestPublication.published pub.pub).2.1
  have frames := (DispatchRecord.exact_rows snap).2.1.trans fixed.symm
  refine ⟨pub.capture,fields_injective pipe,frames,a.join.2.1.symm.trans frames,
    files,report,?_,?_⟩
  · rw [← files]
    exact a.limits.2.2.1
  · rw [← files]
    exact (TerminalReturn.returned a.inspected).2.2.1.symm

theorem attempts (ok : authorize i d l = some r) :
    let o := r.row.observed
    SourceReadback.registrations i.log = i.qs.map GuestPublication.Command.scope ∧
    SourceReadback.decisions i.log i.b.app.scope = o.attempts.map Reservation.Attempt.claimed ∧
    Chronology.events i.ev.journal = Reservation.observed o.attempts ∧
    Reservation.replay Integrated.quota o.used o.attempts = true ∧
    o.used = false ∧ (Reservation.claims o.attempts).length = 1 ∧
    Reservation.returned o.attempts = [r.row.ticket] ∧
    ReleaseDebits.journalCost i.ev.journal = (o.attempts.map ReleaseDebits.attemptCost).sum ∧
    ReleaseDebits.journalCost i.ev.journal ≤ ReleaseDebits.cpuLimit ∧
    ∃ pre a post, o.attempts = pre ++ a :: post ∧ a.entered = true ∧ a.output = some r.row.ticket ∧
      ∀ t ∈ pre ++ post, t.claimed = false ∧ t.entered = false ∧ t.jobs = 0 ∧
        t.events = [] ∧ t.output = none := by
  intro o
  have p := (source ok).source
  have align := p.link
  unfold SourceReadback.aligned at align
  obtain ⟨reg,localRows⟩ := of_decide_eq_true align
  obtain ⟨paid,hit,_⟩ := SourceReadback.recorded_cpu p
  obtain ⟨fresh,one,only,_⟩ := Reservation.sole_output paid hit
  obtain ⟨check,_,_,cost,limit⟩ := SourceHistory.stopped (authorized ok).tests.1 (history ok)
  have events := (HistoryRead.checks (BudgetProjection.checked check).1).2.1
  exact ⟨reg,localRows,events,paid,fresh,one,only,cost,limit,Reservation.no_other_entry paid hit⟩

theorem original_command (ok : authorize i d l = some r) :
    r.row.command.cmd.id = 1 ∧
    r.data.info.programCycles = r.row.command.run.cycles ∧
    r.row.command.cmd.sample.tape = d.app ∧ d.app = bytesOf i.b.app.nd ∧
    i.b.app.nd.length = 3886 ∧
    ∃ j, SubmissionBinding.index i.qs i.b.app.scope = some j ∧
      i.qs[j]? = some r.row.command.cmd ∧
      ∀ k q, i.qs[k]? = some q → q.scope = i.b.app.scope → k = j := by
  obtain ⟨_,_,cycles,_,_,nd,len,_⟩ := (authorized ok).tests
  have dec := decision ok
  obtain ⟨_,_,_,_,_,_,tape,unique⟩ := SourceDecision.instance_id dec
  have raw := (NC4.Sparse.bytes_words nd).symm
  exact ⟨(direct_id ok).2.2.2.2.1,cycles.trans (SourceDecision.decoded_site dec).2.2.1,
    (SourceDecision.registered_job dec).1.trans (tape.trans raw.symm),raw,len,unique⟩

theorem dispatch (ok : authorize i d l = some r) :
    let calls := r.data.pair.parent.archive.calls.map DispatchExit.Entry.input
    (∃ x, calls[0]? = some x ∧ x.bin = i.b.guest.image ∧ x.text = i.b.guest.text ∧
      x.tape = d.app ∧ wordsOf x.tape = some i.b.guest.tape) ∧
    List.Forall₂ (HistoryRead.Launched 1) r.data.info.history.frames.reverse
      (r.row.ticket.layers.zip r.row.ticket.runs.reverse) ∧
    ∀ (k : Nat) (p : FixedExecution.Row B),
      (FixedExecution.atView (FixedExecution.driver i.b.app i.m)
        (Chronology.seen i.ev.journal)).state.frames.reverse[k]? = some p →
      r.data.info.history.frames[k]? = some (p.frame 1) ∧
      calls[k]? = some (DispatchRecord.row i.b.app i.m.fsv p) := by
  intro calls
  have h := authorized ok
  obtain ⟨_,_,frames,fs,_⟩ := same_files ok
  obtain ⟨width,_,_,_,snap,_⟩ := h.tests
  rw [frames] at snap
  have verify := (SourceHistory.stopped width (history ok)).1
  rw [BudgetProjection.verify_eq] at verify
  obtain ⟨⟨x,loc,bin,txt,raw,nd⟩,_,all,_⟩ :=
    DispatchRecord.published_calls i.b i.m width i.env.bad verify snap
  have tape := (SourceDecision.registered_job (decision ok)).1
  have same := (original_command ok).2.2.1
  have app := (direct_id ok).2.2.2.2.2.1
  refine ⟨⟨x,loc,bin,txt,raw.trans (tape.symm.trans same),nd⟩,?_,?_⟩
  · rw [fs]
    rw [app] at all
    exact all
  · intro k p pos
    obtain ⟨atF,atC,_⟩ := DispatchRecord.occurrence snap pos
    rw [app] at atF
    rw [fs]
    exact ⟨atF,atC⟩

theorem cpu (ok : authorize i d l = some r) :
    HistoryRead.cpu r.data.info.history.pipeline (r.data.raw.files d.receipt)
      d.wire (selection i.b).batch r.row.observed.used r.row.observed.attempts =
        some (r.row.ticket,r.row.history,r.data.cert.report) ∧
    HistoryRead.framesOK 1 r.data.info.history.frames.reverse
      r.row.ticket.layers r.row.ticket.runs.reverse = true := by
  have h := authorized ok
  obtain ⟨_,pipe,_,frames,files,report,_⟩ := same_files ok
  have checked := (BudgetProjection.checked (SourceHistory.stopped h.tests.1 (history ok)).1).1
  have checks := HistoryRead.checks checked
  have w : (OuterDelivery.inputAt (selection i.b) (OuterSource.program i.b i.m)
      i.ev.journal).wire = i.a.wire := (SourceReadback.request (source ok)).2.1
  constructor
  · rw [pipe,files,report,h.tests.2.1,← w,← OuterSource.batch_at (selection i.b)
      (OuterSource.program i.b i.m) i.ev.journal]
    exact checks.2.2.2.2.1
  · rw [frames,← (direct_id ok).2.1]
    exact checks.2.2.2.2.2

open NativeChain hiding record
open TerminalReturn (costs linked_costs costs_sum prior_order frames_reverse)

/-! Repeat the accounting argument using the independent CPU read
derived above. It does not depend on diagnostic evaluate. -/

theorem chronology (ok : authorize i d l = some r) :
    amounts r.row.ticket = (costs r.row.ticket.layers).reverse ∧
    (amounts r.row.ticket).length = r.data.cert.report.rounds + 3 ∧
    (amounts r.row.ticket).sum = r.data.cert.report.components ∧
    r.row.ticket.runs.map Matches.Capture.prior = HistoryFrames.priors 0 0 (amounts r.row.ticket) ∧
    ((Reservation.launches r.row.observed.attempts).map Start.lookupCount).sum = r.data.cert.report.components ∧
    ((Reservation.launches r.row.observed.attempts).map Start.size).sum = r.data.cert.report.components ∧
    ((Reservation.launches r.row.observed.attempts).map Start.memoryCount).sum = r.data.cert.report.rounds + 3 := by
  obtain ⟨scope,only,_⟩ := HistoryRead.cpu_checked (cpu ok).1
  obtain ⟨_,_,_,_,_,bill,size,_⟩ := HistoryRead.reserved (cpu ok).1
  have hit : r.row.ticket ∈ Reservation.returned r.row.observed.attempts := by rw [only]; simp
  obtain ⟨_,_,_,_,_,matched,_⟩ := Reservation.sole_output scope hit
  obtain ⟨jobs,earlier,final⟩ := (run_spec _ _ _ _ _).mp (Bool.and_eq_true_iff.mp matched).2
  have links := (chain_coverage jobs).1
  have eq : amounts r.row.ticket = (costs r.row.ticket.layers).reverse := by
    simpa only [amounts,List.map_reverse,List.map_map,Function.comp_def,List.reverse_reverse]
      using congrArg List.reverse (linked_costs links)
  have n : (components r.row.ticket.layers).length = r.data.cert.report.components :=
    congrArg Prod.snd (final.symm.trans bill)
  have perm := Matches.projection matched
  obtain ⟨a,d,e⟩ := pipeline_count links
  rw [Reservation.chronological scope hit,(perm.map Start.lookupCount).sum_eq,
    (perm.map Start.size).sum_eq,(perm.map Start.memoryCount).sum_eq]
  refine ⟨eq,?_,?_,?_,a.trans n,d.trans n,e.trans size⟩
  · rw [eq,List.length_reverse,costs,List.length_map,size]
  · rw [eq,List.sum_reverse,costs_sum,n]
  · rw [eq,prior_order,earlier]

theorem header_job (ok : authorize i d l = some r) (idx : Nat)
    {p : ParentCapture.Program} (atP : r.data.pair.parent.programs[idx]? = some p) :
    ∃ run, r.row.ticket.runs[idx]? = some run ∧ headerPair p = capPair run ∧
      (amounts r.row.ticket)[idx]? = some (run.dispatch.caps.standalone.length +
        ((headerPair p).1 + (headerPair p).2)) := by
  have eq := congrArg (fun xs : List (Nat × Nat) => xs[idx]?) (authorized ok).tests.2.2.2.2.2.2.2.2.2.1
  simp only [List.getElem?_map,atP,Option.map_some] at eq
  cases loc : r.row.ticket.runs[idx]? with
  | none => rw [loc,Option.map_none] at eq; contradiction
  | some run =>
    rw [loc,Option.map_some] at eq
    have pair := Option.some.inj eq
    refine ⟨run,rfl,pair,?_⟩
    rw [amounts,List.getElem?_map,loc,Option.map_some,pair]
    exact congrArg some (TerminalReturn.cap_bill run)

theorem history_meter (ok : authorize i d l = some r) :
    HistoryFrames.accept 1 r.data.info.history.pipeline (amounts r.row.ticket)
      r.data.pair.parent.frames (r.data.raw.reply.drop 64) = true := by
  have file := acquired (authorized ok).raw
  have cert := file.inspected
  obtain ⟨run,fsOK⟩ := cpu ok
  obtain ⟨_,_,_,_,_,_,_,_,positive,_⟩ := (authorized ok).tests
  obtain ⟨_,len,sum,priors,_⟩ := chronology ok
  obtain ⟨scope,only,info,align,_⟩ := HistoryRead.cpu_checked run
  have hit : r.row.ticket ∈ Reservation.returned r.row.observed.attempts := by rw [only]; simp
  obtain ⟨_,_,state,_,_,programs,_⟩ := HistoryRead.aligned (TerminalReturn.common cert) scope hit align
  obtain ⟨_,_,_,small,limit,_,_,rounds,_⟩ := HistoryRead.reserved run
  obtain ⟨_,_,mt,raw,_,dec,_⟩ := TerminalReturn.returned cert
  have left : HistoryFrames.rows 1 r.data.info.history.frames
      (HistoryRead.programs (amounts r.row.ticket).length).reverse
      (HistoryFrames.priors 0 0 (amounts r.row.ticket)) = true := by
    have swapped := (HistoryFrames.aligned (id := 1)
      (fs := r.data.info.history.frames) r.row.ticket.layers.reverse r.row.ticket.runs)
    rw [List.map_reverse,programs,← len,priors] at swapped
    rw [swapped]
    exact frames_reverse fsOK
  rw [HistoryFrames.accept,Bool.and_eq_true]
  constructor
  · rw [HistoryFrames.check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true]
    refine ⟨⟨⟨⟨decide_eq_true ?_,positive⟩,?_⟩,decide_eq_true ?_⟩,?_⟩
    · omega
    · exact Option.isSome_iff_exists.mpr ⟨_,info⟩
    · rw [state,len,Nat.add_sub_cancel]
    · rw [file.join.2.1]
      exact left
  · rw [decide_eq_true_eq,mt,raw,Option.bind_some,dec,len,sum,Nat.add_sub_cancel]

theorem debited (ok : authorize i d l = some r) :
    (r.row.observed.attempts.map ReleaseDebits.attemptCost).sum =
      CPU.allowance CPU.workers r.data.cert.report.components r.data.cert.report.components
        (r.data.cert.report.rounds + 3) ∧
    (r.row.observed.attempts.map ReleaseDebits.attemptCost).sum ≤ ReleaseDebits.cpuLimit := by
  obtain ⟨_,_,_,_,calls,units,launches⟩ := chronology ok
  obtain ⟨scope,hit,_⟩ := SourceReadback.recorded_cpu (source ok).source
  have paid := (Reservation.sole_output scope hit).2.2.2.2.2.2
  rw [ReleaseDebits.attempts_eq]
  refine ⟨?_,ReleaseDebits.cpu_le paid⟩
  rw [ReleaseDebits.cpu_eq,calls,units,launches]

open NativeChain.Boundary (typed)
open V33.Guest (receiptId key)
open V33.NativeRoute (prior)
open ReleaseIndependent (Readback)
open SubmissionBinding (answer verdict)

/-- The preflight DB in the supplied execution and the decoded live
index agree on this typed key. The actual callback has also completed.
The prior view is fixed before either lookup. -/
theorem receipt_read (ok : authorize i d l = some r) :
    let x := atHistory i.b i.m i.ev
    let tag := typed (receiptId x.batch)
    d.receipt = tag ∧ SourceDecision.packet i.book i.a = some (d.wire,d.receipt) ∧
    prior x.ctx = ⟨i.a.current.block.height,i.a.current.block.nevm⟩ ∧
    V33.NativeRoute.readAt r.db (prior x.ctx) d.receipt = some true ∧
    V33.NativeRoute.readAt x.db (prior x.ctx) d.receipt = some true ∧
    SourceReads.parentQuery r.c i.b i.m i.ev i.xs = some true ∧
    SourceDecision.lookupCall r.c (prior x.ctx) x.ctx.active 0x67
      (V33.NativeRoute.query (receiptId x.batch)) i.xs = some true ∧
    TerminalReturn.candidateWire r.data.raw = some d.wire := by
  intro x tag
  have h := authorized ok
  have dec := decision ok
  have live := (SourceDecision.check_iff.mp dec).2.1
  have files := (same_files ok).2.2.2.2.1
  have eq : d.receipt = tag :=
    (congrArg ReleaseStream.Files.carrier files).trans (SourceDecision.binding live).1.tag
  obtain ⟨_,_,_,_,_,_,seen,orig⟩ := SourceLiveIndex.readback live
  obtain ⟨view,_,_,_,_,_,lookup,_⟩ := SourceDecision.at_parent dec
  have callback := (SourceDecision.read_eq live i.xs).symm.trans
    (SourceDecision.completed dec).1
  refine ⟨eq,?_,view,?_,?_,callback,lookup,TerminalReturn.candidate_exact (acquired h.raw).inspected⟩
  · rw [eq,h.tests.2.1]
    exact (SourceWire.occurrence h.wire).1
  · rw [eq]
    exact seen
  · rw [eq]
    exact orig

theorem transition (ok : authorize i d l = some r) (kept : Bool) :
    let t := r.row.observed.call
    let s := committed i.attempt.setup r.pkt
    r.data.pair.parent.batch = t.pending.number ∧ t.pending.number = 1 ∧
    t.old = i.b.site.old ∧
    t.calldata = V33.NativeRoute.Finalized.proveCall t.addresses.diamond i.b.site.old
      (V33.NativeRoute.Finalized.intoStored i.b.site.pending) ∧
    commitState i.attempt = some s ∧ s.view.committed = 1 ∧ s.view.verified = 0 ∧
    finalProof s (SettlementLink.action i.b i.m i.ev r.c i.xs t s) kept =
      some (if kept then setVerified s 1 else s) := by
  intro t s
  have h := authorized ok
  have one := (direct_id ok).1
  have old := (SettlementLink.exact_old h.link i.b).mp h.tests.2.2.2.1
  obtain ⟨state,count,initial,_⟩ := AdapterCommit.linked_writes h.link
  have call := (SettlementLink.registration h.tests.1 h.wire).2.2.2.mpr old
  exact ⟨(acquired h.raw).one.trans one.symm,one,old,call,state,count,initial,
    SettlementLink.from_call h.tests.1 h.wire h.link kept⟩

/-- The original exporter gate on this exact wire now has just the
profile and two CLI comparisons left. -/
theorem exporter (ok : authorize i d l = some r) (p : ReleaseBinding.ExportArgs) :
    ReleaseBinding.admitWire p (selection i.b) d.wire =
        some (r.data.raw.files d.receipt,r.data.cert.report) ↔
      ReleaseBinding.approved p (selection i.b) := by
  have h := authorized ok
  have stream := (HistoryRead.cpu_checked (cpu ok).1).2.2.2.2.2.2.2
  have val := (ReleaseStream.cpu_checked stream).1
  have registered := (SettlementLink.registration h.tests.1 h.wire).2.2.1
  rw [ReleaseBinding.admitWire_iff]
  exact ⟨fun a => a.1,fun a => ⟨a,val,registered⟩⟩

/-! Optional independent reduced-source replay. These F9IS files are
separate inputs. The component proposal is computed before reading
the parent in ReducedCommitment.check. This gate is distinct from the
independent verifier's proposed result below. -/

def checkSources (d : Disk) (ins : ReducedSource.Inputs) :=
  ReducedCommitment.check d.parent ins

theorem proposal {ins : ReducedSource.Inputs} {u : ParentCapture.File}
    {s : ReducedReader.BankReadback.Source} {z : ParentCapture.Layout}
    {refs : List Buf} {caps : ReducedReader.BankReadback.Components}
    (ok : authorize i d l = some r)
    (seen : checkSources d ins = some (u,s,z,refs,caps)) :
    u = r.data.pair.parent ∧
    ReducedCommitment.predict ins = some caps ∧
    ReducedSource.Coverage d.parent ins r.data.pair.parent s z refs ∧
    ReducedCommitment.proposed s z caps = r.data.pair.parent.producer ∧
    ∃ p q, r.data.pair.parent.programs[1]? = some p ∧
      r.data.pair.parent.programs[2]? = some q ∧
      q.nd = ReducedCommitment.proposed s z caps ∧
      SourceReadback.frameId (bytesOf p.frame) = some 1 ∧
      SourceReadback.frameId (bytesOf q.frame) = some 1 ∧
      DispatchExit.joined p.entry q.entry = true := by
  have raw := (authorized ok).raw
  unfold checkSources at seen
  obtain ⟨predict,read,_⟩ := ReducedCommitment.checked seen
  have cov := ReducedSource.covered read
  have eq := Option.some.inj (cov.parent.symm.trans (acquired raw).file)
  subst u
  obtain ⟨p,q,hp,hq,_,_,_,_,_,nd,joined⟩ := ReducedCommitment.sender seen
  exact ⟨rfl,predict,cov,(ReducedCommitment.owner_wire seen).2.2.2.2.2,p,q,hp,hq,nd,
    (occurrence raw hp).2.2.2.2.2.2.2.2,(occurrence raw hq).2.2.2.2.2.2.2.2,joined⟩

/-! Publication and verifier observations remain independent inputs.
The publication path has its own waiting and invalid cases. A positive
read of the source command does not promote the sender's result. -/
structure Delivery where
  qualification : String
  manifest : String
  path : ReleaseFailureSource.PathRead
  args : ReleaseBinding.ExportArgs
  sender : Readback
  proposed : BudgetProjection.Result

def poll (b : Bound U) (e : Delivery) :=
  ReleaseFailureSource.poll
    (ReleaseFailureSource.expectedAt (selection b) e.qualification e.manifest) e.path

def profile (b : Bound U) (e : Delivery) : Bool :=
  decide (e.args.profileResult = e.args.recursion ∧ e.args.recursion = List.ofFn key ∧
    e.args.statement = V33.Guest.outputBytes (selection b).batch)

/-- The submitted wire is read independently, including when it differs
from the capture. The proposal is a separate input, including none.
The check uses the actual flag and register bytes in their native order. -/
def agrees (d : Disk) (e : Delivery) : Bool :=
  decide (e.sender.returned = true ∧ e.sender.registers = d.registers ∧
    SubmissionBinding.resolve e.sender = some e.proposed)

def finish (b : Bound U) (d : Disk) (e : Delivery) : Bool :=
  decide (poll b e = .submit d.wire ∧ profile b e = true ∧ agrees d e = true)

variable {e : Delivery}

theorem publication (ok : authorize i d l = some r) (yes : finish i.b d e = true) :
    ReleaseBinding.admitWire e.args (selection i.b) d.wire =
      some (r.data.raw.files d.receipt,r.data.cert.report) ∧
    ∃ f, e.path = .decoded f ∧ f.labels.batch = 1 ∧
      f.labels.qualification = e.qualification ∧ f.labels.manifest = e.manifest ∧
      f.labels.statement = List.ofFn (V33.Guest.outputStatement (selection i.b).batch) ∧
      f.labels.recursion = List.ofFn key ∧ f.proofMeasured = f.proofField ∧ f.sidecar = d.wire ∧
      typed (V33.Guest.keccak (f.labels.recursion ++ f.labels.statement)) = d.receipt := by
  unfold finish at yes
  obtain ⟨submit,gate,_⟩ := of_decide_eq_true yes
  unfold profile at gate
  have approved := of_decide_eq_true gate
  refine ⟨(exporter ok e.args).mpr approved,?_⟩
  unfold poll at submit
  obtain ⟨f,path,read⟩ := (ReleaseFailureSource.poll_iff _ _ _).mp submit
  obtain ⟨batch,q,m,tag,wire⟩ := ReleaseFailureSource.sealed_key _ _ _ _ _ read
  obtain ⟨_,_,labels,_,measured,_⟩ := (ReleaseFailureSource.take_iff _ _ _).mp read
  refine ⟨f,path,batch.trans (direct_id ok).2.2.2.2.2.2.1,q,m,?_,?_,measured,wire,?_⟩
  · rewrite [labels]
    rfl
  · rewrite [labels]
    rfl
  · have batchEq : (atHistory i.b i.m i.ev).batch = (selection i.b).batch :=
      OuterSource.batch_at (selection i.b) (OuterSource.program i.b i.m) i.ev.journal
    have carrier := (receipt_read ok).1
    rw [batchEq] at carrier
    exact tag.trans carrier.symm

theorem command_review (ok : authorize i d l = some r) (z : BudgetProjection.Result) :
    ReleaseIndependent.checkClaim i.b (ReleaseIndependent.prepare i.qs)
      (SubmissionBinding.index i.qs i.b.app.scope) z =
        ReleaseIndependent.disagrees r.row.command z := by
  have p := source ok
  obtain ⟨dispatchOK,label,_⟩ := SourceReadback.credentials p
  have assignment := (SubmissionBinding.assignment p.cmd dispatchOK p.source.batch label).2.2.1
  rw [ReleaseIndependent.checkClaim,← SubmissionBinding.command_eq,p.cmd]
  exact ite_eq_left assignment

/-- All flag, proposal and wire outcomes, even when finish refuses.
No restriction of the population to successful independent returns. -/
theorem alternatives (ok : authorize i d l = some r) (s : Readback)
    (z : BudgetProjection.Result) :
    let claim := verdict i.bits i.env.bad i.qs i.b i.m i.ev s z
    let sent := verdict i.bits i.env.bad i.qs i.b i.m i.ev s (answer s.sent)
    (claim.review = true ↔ z ≠ none ∧ z ≠ some r.data.cert.report.pair) ∧
    (claim.covered = true ↔ z = some r.data.cert.report.pair ∧
      ReleaseIndependent.flagOK s z = true ∧
      ReleaseIndependent.wireOK i.bits i.env.bad s.sent z = true) ∧
    sent.onWire = true ∧
    (sent.recorded = true ↔ SubmissionBinding.reference i.bits i.env.bad s = true) ∧
    (sent.covered = true ↔ s.returned = true ∧ s.registers = d.registers ∧
      SubmissionBinding.reference i.bits i.env.bad s = true) := by
  intro claim sent
  have width := (authorized ok).tests.1
  obtain ⟨_,_,_,_,_,report,regs,_⟩ := same_files ok
  rw [report,regs,← SubmissionBinding.resolve_iff width i.env.bad s z]
  exact SourceHistory.outcomes width (history ok) s z

theorem recorded (ok : authorize i d l = some r) (yes : agrees d e = true) :
    SubmissionBinding.readOK (SourceHistory.source i.book i.a) r.row.observed.files
      e.sender = true ∧
    e.proposed = some r.data.cert.report.pair ∧ answer e.sender.sent = e.proposed ∧
    (verdict i.bits i.env.bad i.qs i.b i.m i.ev e.sender e.proposed).covered = true ∧
    (verdict i.bits i.env.bad i.qs i.b i.m i.ev e.sender e.proposed).review ≠ true := by
  unfold agrees at yes
  obtain ⟨flag,regs,resolved⟩ := of_decide_eq_true yes
  have width := (authorized ok).tests.1
  have matchRead : SubmissionBinding.matchesRead e.sender = true := by
    unfold SubmissionBinding.resolve at resolved
    split at resolved
    · assumption
    · contradiction
  have sent := (alternatives ok e.sender e.proposed).2.2.2.2.mpr
    ⟨flag,regs,(SubmissionBinding.reference_eq width i.env.bad e.sender).symm.trans matchRead⟩
  have seen := (SourceDecision.coverage_iff width (decision ok) e.sender).mpr sent
  have live := (SourceDecision.check_iff.mp (decision ok)).2.1
  obtain ⟨_,_,same,ans,_⟩ := SubmissionBinding.read_bound
    (src := SourceHistory.source i.book i.a) width i.env.bad
    (SourceDecision.binding live).1.reader seen
  have pair := Option.some.inj (resolved.symm.trans same)
  have actual := ans.trans pair.symm
  have report := (same_files ok).2.2.2.2.2.1
  have result := pair.trans (congrArg (fun a : ReleaseStream.Report => some a.pair) report.symm)
  rw [actual] at sent
  exact ⟨seen,result,actual,sent,fun bad =>
    ((alternatives ok e.sender e.proposed).1.mp bad).2 result⟩

/-- Under a consistent independent return, equality with the original
submitted carrier is exactly the retained-payload comparison. Preserve
the separate-wire case without treating equal register banks as linkage. -/
theorem independent (ok : authorize i d l = some r) (yes : agrees d e = true)
    (valid : NativeChain.Digest → Prop) :
    e.sender.returned = true ∧
    e.sender.registers = r.row.command.cmd.sample.registers ++ List.ofFn key ∧
    r.row.observed.call.core = e.sender.registers.drop 32 ++ e.sender.registers.take 32 ∧
    ∃ w tr, e.sender.sent = some w ∧
      OuterDelivery.Selected valid i.bits i.env.bad
        (OuterDelivery.atWire (SourceLiveIndex.atIndex (atHistory i.b i.m i.ev) r.db) w) tr ∧
      some (OuterDelivery.pair tr) = e.proposed ∧
      (NC4.Sparse.ManyPilot.decode (w.drop 4) = some r.data.cert.report.tr.retained ↔
        w = d.wire) ∧
      (w = d.wire → tr = r.data.cert.report.tr) := by
  obtain ⟨seen,_,ans,_⟩ := recorded ok yes
  obtain ⟨_,_,flag,regs,core,w,tr,sent,selected,pair,iffPacket,trace⟩ :=
    SourceDecision.independent valid (authorized ok).tests.1 (decision ok) seen
  obtain ⟨tag,packet,_⟩ := receipt_read ok
  rw [tag] at packet
  have report := (same_files ok).2.2.2.2.2.1
  refine ⟨flag,regs,core,w,tr,sent,selected,pair.trans ans,?_,?_⟩
  · rw [report,iffPacket,packet,Option.some.injEq,Prod.mk.injEq]
    exact ⟨fun h => h.1.symm,fun h => ⟨h.symm,rfl⟩⟩
  · intro eq
    rw [report]
    exact (trace (by rw [eq]; exact packet)).2

/-! Total observation layer. None at one stage cannot be filled from
another stage. In particular a negative returned flag still carries its
own sent wire, registers and proposed result. Retain external observations
even if the parent directory never appeared. -/

structure Row (T U B K A D : Type) where
  original : T
  phase : TerminalReturn.Phase
  disk : Option Disk
  left : Option Left
  input : Option (Input U B K A D)
  delivery : Option Delivery
  kept : Option Bool

variable {T : Type} {x : Row T U B K A D}

/-- Keep the unconditioned source verdict available on refusals, without
requiring any Disk, recorder allowance, or successful first-batch checks. -/
def review (x : Row T U B K A D) : Option Bool := do
  let j ← x.input
  let a ← x.delivery
  return SourceWire.review j.fork (some j.request) j.bits j.env j.book
    (some (j.a,j.obs,j.xs)) j.log j.qs j.b j.m j.ev a.sender a.proposed

theorem review_eq (input : x.input = some i) (delivery : x.delivery = some e)
    (width : 32 ≤ i.bits) :
    review x = some (verdict i.bits i.env.bad i.qs i.b i.m i.ev e.sender e.proposed).review := by
  unfold review
  simp only [input,delivery,Option.bind_eq_bind,Option.bind_some]
  exact congrArg some (SourceWire.review_eq width (some i.request)
    (some (i.a,i.obs,i.xs)) e.sender e.proposed)

/-- Includes reverted proofs. Use kept only at finalProof, after the
authorized commit and read. A missing rollback observation is distinct. -/
def adjudicate (x : Row T U B K A D) : Option (Run U D) := do
  if x.phase = .published then
    let j ← x.input
    let data ← x.disk
    let remaining ← x.left
    let a ← x.delivery
    let run ← authorize j data remaining
    if finish j.b data a then some run else none
  else none

theorem adjudicated : adjudicate x = some r ↔
    x.phase = .published ∧
    ∃ j data remaining a, x.input = some j ∧ x.disk = some data ∧
      x.left = some remaining ∧ x.delivery = some a ∧
      authorize j data remaining = some r ∧ finish j.b data a = true := by
  unfold adjudicate
  rw [Option.ite_none_right_eq_some]
  apply and_congr_right
  intro _
  constructor
  · intro ok
    obtain ⟨j,src,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨data,files,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨remaining,left,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨a,deliv,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨run,pass,more⟩ := Option.bind_eq_some_iff.mp more
    split at more
    · rename_i done
      cases Option.some.inj more
      exact ⟨j,data,remaining,a,src,files,left,deliv,pass,done⟩
    · contradiction
  · rintro ⟨j,data,remaining,a,src,files,left,deliv,pass,done⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,src,Option.bind_eq_some_iff.mpr ⟨_,files,
      Option.bind_eq_some_iff.mpr ⟨_,left,Option.bind_eq_some_iff.mpr ⟨_,deliv,
      Option.bind_eq_some_iff.mpr ⟨_,pass,ite_eq_left done⟩⟩⟩⟩⟩

/-- One occurrence from the original parent through CPU replay, the
independent proposal, the physical callback and the linked transition.
Both possible outer dispositions are evaluated at the same call. -/
theorem first_batch (ok : adjudicate x = some r) :
    x.phase = .published ∧
    ∃ j data remaining a, x.input = some j ∧ x.disk = some data ∧
      x.left = some remaining ∧ x.delivery = some a ∧
      authorize j data remaining = some r ∧ finish j.b data a = true ∧
      SourceReadback.frameId (data.parent.drop 16) = some 1 ∧
      r.data.info.batch = 1 ∧ r.data.info.proofId = 1 ∧
      r.data.pair.parent.batch = 1 ∧ r.row.observed.call.pending.number = 1 ∧
      r.row.command.cmd.id = 1 ∧
      r.data.info.history.frames = r.row.observed.frames ∧
      (∀ (k : Nat) bs, r.row.observed.frames[k]? = some bs → SourceReadback.frameId bs = some 1) ∧
      HistoryFrames.accept 1 r.data.info.history.pipeline (amounts r.row.ticket)
        r.row.observed.frames r.data.info.history.meter = true ∧
      Reservation.returned r.row.observed.attempts = [r.row.ticket] ∧
      a.proposed = some r.data.cert.report.pair ∧
      (verdict j.bits j.env.bad j.qs j.b j.m j.ev a.sender a.proposed).covered = true ∧
      SourceReads.parentQuery r.c j.b j.m j.ev j.xs = some true ∧
      (∀ keep : Bool,
        let s := committed j.attempt.setup r.pkt
        finalProof s (SettlementLink.action j.b j.m j.ev r.c j.xs r.row.observed.call s)
          keep = some (if keep then setVerified s 1 else s)) := by
  obtain ⟨phase,j,data,remaining,a,src,files,left,deliv,pass,ready⟩ := adjudicated.mp ok
  have h := authorized pass
  have raw := acquired h.raw
  obtain ⟨diskId,one,batch,proof,_⟩ := identifiers h.raw
  obtain ⟨_,_,parent,frames,_⟩ := same_files pass
  have gate := ready
  unfold finish at gate
  obtain ⟨_,_,yes⟩ := of_decide_eq_true gate
  obtain ⟨_,result,_,covered,_⟩ := recorded pass yes
  have meter := history_meter pass
  rw [parent,(TerminalReturn.returned raw.inspected).2.2.1,← raw.limits.2.1] at meter
  have only := (HistoryRead.cpu_checked (cpu pass).1).2.1
  refine ⟨phase,j,data,remaining,a,src,files,left,deliv,pass,ready,diskId,batch,proof,one,
    (direct_id pass).1,(original_command pass).1,frames,?_,meter,only,result,covered,
    (receipt_read pass).2.2.2.2.2.1,?_⟩
  · intro k bs atFrame
    rw [← frames] at atFrame
    obtain ⟨_,_,_,batchId⟩ := every_frame h.raw atFrame
    exact batchId
  · intro keep
    exact (transition pass keep).2.2.2.2.2.2.2

theorem unavailable (bad : x.phase ≠ .published ∨ x.input = none ∨ x.disk = none ∨
    x.left = none ∨ x.delivery = none) : adjudicate x = none := by
  cases hit : adjudicate x with
  | none => rfl
  | some run =>
    obtain ⟨phase,_,_,_,_,src,files,left,deliv,_⟩ := adjudicated.mp hit
    rcases bad with off | miss | miss | miss | miss
    · exact (off phase).elim
    · rw [miss] at src
      contradiction
    · rw [miss] at files
      contradiction
    · rw [miss] at left
      contradiction
    · rw [miss] at deliv
      contradiction

theorem refused (delivery : x.delivery = some e)
    (bad : e.path = .missingDirectory ∨ e.path = .invalid ∨ e.sender.returned = false ∨
      e.proposed = none ∨ SubmissionBinding.resolve e.sender ≠ some e.proposed) :
    adjudicate x = none := by
  cases hit : adjudicate x with
  | none => rfl
  | some run =>
    obtain ⟨_,j,data,remaining,a,_,_,_,read,pass,done⟩ := adjudicated.mp hit
    have eq := Option.some.inj (read.symm.trans delivery)
    subst a
    unfold finish at done
    obtain ⟨submitted,_,agree⟩ := of_decide_eq_true done
    have result := (recorded pass agree).2.1
    unfold agrees at agree
    obtain ⟨flag,_,resolved⟩ := of_decide_eq_true agree
    unfold poll at submitted
    rcases bad with wait | invalid | negative | empty | mismatch
    · rw [wait,ReleaseFailureSource.poll] at submitted
      contradiction
    · rw [invalid,ReleaseFailureSource.poll] at submitted
      contradiction
    · exact Bool.noConfusion (negative.symm.trans flag)
    · rw [empty] at result
      contradiction
    · exact (mismatch resolved).elim

theorem interrupted {o : HistoryRead.Observation D} {a : Reservation.Attempt D}
    (capture : i.ev.capture = some o) (mem : a ∈ o.attempts)
    (claim : a.claimed = true) (absent : a.output = none) : authorize i d l = none := by
  cases hit : authorize i d l with
  | none => rfl
  | some run =>
    have eq := Option.some.inj (capture.symm.trans (source hit).capture)
    subst o
    obtain ⟨scope,only,_⟩ := HistoryRead.cpu_checked (cpu hit).1
    rw [(Reservation.interrupted scope mem claim absent).2] at only
    contradiction

theorem diagnostic {u : ParentCapture.File} (file : ParentCapture.load d.parent = some u)
    (old : u.batch = TerminalReturn.testBatch) : authorize i d l = none := by
  have miss : acquire d l = none := by
    unfold acquire
    rewrite [diagnostic_rejected file old]
    rfl
  unfold authorize
  rewrite [miss]
  rfl

def audit (xs : List (Row T U B K A D)) :=
  xs.map fun a => (a,review a,adjudicate a)

theorem population (xs : List (Row T U B K A D)) :
    (audit xs).map Prod.fst = xs ∧ (audit xs).length = xs.length ∧
    ∀ (k : Nat) a, xs[k]? = some a → (audit xs)[k]? = some (a,review a,adjudicate a) := by
  refine ⟨?_,by simp [audit],?_⟩
  · unfold audit
    rw [List.map_map]
    exact List.map_id _
  intro k a loc
  rewrite [audit,List.getElem?_map,loc]
  rfl

/-- Use the original input paths exactly once. The pure consumer above
also accepts previously collected bytes, including incomplete trials. -/
def inspectDirectory (original : T) (phase : TerminalReturn.Phase)
    (dir proofDir appPath : System.FilePath) (remaining : Option Left)
    (input : Option (Input U B K A D)) (delivery : Option Delivery) (kept : Option Bool) :
    IO (Row T U B K A D × Option Bool × Option (Run U D)) := do
  let disk ← readDisk dir proofDir appPath
  let item : Row T U B K A D := ⟨original,phase,disk,remaining,input,delivery,kept⟩
  return (item,review item,adjudicate item)

/-- Independent F9IS inventory, only when the optional tap was used.
Contiguous sequence names are mandatory. Never sort by contents, skip
a missing index or make the directory's count the expected count. -/
def readSources (dir : System.FilePath) (d : Disk) : IO (Option ReducedSource.Inputs) := do
  let some u := loadOne d.parent | return none
  let n := (u.launches.filter ReducedSource.isIT).length
  if n = 0 ∨ 8 < n then return none
  try
    let entries ← dir.readDir
    let itFiles := entries.filter fun a =>
      a.fileName.startsWith "it-" && a.fileName.endsWith ".le32"
    if itFiles.size != n then return none
    let inOrder ← (List.range n).mapM fun k => do
      let file ← IO.FS.readBinFile (dir / s!"it-{k}.le32")
      return some file
    return some inOrder
  catch _ => return none

/-- At the concrete opening-book specialization, the existing association
test follows from the dispatch check and the independently obtained
direct number. The trial and book parameters remain unconstrained
because this check reads only the bound, driver and journal. -/
def context (j : Input U B K A Words) (book : OpeningTrace.Book)
    (trial : Ledger.NativeReceiptBudget.Trial Nat) : ReducedReader.LogReadback.Context U B K A :=
  ⟨j.bits,j.env.bad,j.log,j.qs,j.b,j.m,j.ev,SourceHistory.source j.book j.a,book,trial⟩

theorem association {j : Input U B K A Words} {run : Run U Words}
    (ok : authorize j d l = some run) (book : OpeningTrace.Book) (trial : Ledger.NativeReceiptBudget.Trial Nat) :
    associated (context j book trial) run.data.pair.parent.archive
      run.data.pair.parent.frames = true := by
  have h := authorized ok
  have one := (acquired h.raw).one
  have app := (direct_id ok).2.2.2.2.2.1
  exact Bool.and_eq_true_iff.mpr ⟨h.tests.2.2.2.2.1,decide_eq_true (one.trans app.symm)⟩

open Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryAttribution (dispatchGuard batchNumber producer)

/-- The application owner in the original capture passes the generic
dispatch guard. The old standalone diagnostic producer is incompatible
with that very owner regardless of the other two inputs. -/
theorem application_owner (ok : authorize i d l = some r) :
    ∃ p, r.data.pair.parent.programs[0]? = some p ∧ p.entry.input.tape = d.app ∧
      batchNumber p.owner = some 1 ∧
      ∀ witness delivery : Words,
        dispatchGuard i.b ⟨p.owner,witness,delivery⟩ d.app = true ∧
        producer ⟨p.owner,witness,delivery⟩ = none := by
  obtain ⟨⟨call,loc,_,_,tape,_⟩,_,_⟩ := dispatch ok
  rw [List.getElem?_map] at loc
  obtain ⟨entry,atEntry,eq⟩ := Option.map_eq_some_iff.mp loc
  obtain ⟨p,hp,same,_⟩ := ParentCapture.at_program atEntry
  have owner := (occurrence (authorized ok).raw hp).2.2.2.2.2.2.2.1
  have split := (List.take_append_drop 8 p.owner).symm
  rw [owner] at split
  have number : batchNumber p.owner = some 1 := by
    rewrite [split]
    rfl
  have t : p.entry.input.tape = d.app := by
    rw [← same,eq,tape]
  obtain ⟨_,_,_,_,_,nd,len,_⟩ := (authorized ok).tests
  have app := (direct_id ok).2.2.2.2.2.1
  refine ⟨p,hp,t,number,?_⟩
  intro witness delivery
  constructor
  · apply decide_eq_true
    exact ⟨by rw [app]; exact number,nd,len⟩
  · cases h : producer ⟨p.owner,witness,delivery⟩ with
    | none => rfl
    | some v =>
      have bad : batchNumber p.owner = some 0x1020304050607080 :=
        (Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryAttribution.diagnostic_batch h).1
      exact ((by decide : (1 : Nat) ≠ 0x1020304050607080)
        (Option.some.inj (number.symm.trans bad))).elim

theorem wrong_history {h : Metadata} {k : Nat} {bs : Buf}
    (read : parse d = .ok h) (pos : h.history.frames[k]? = some bs)
    (bad : SourceReadback.frameId bs ≠ some 1) : acquire d l = none := by
  cases hit : acquire d l with
  | none => rfl
  | some a =>
    have eq := Except.ok.inj (read.symm.trans (acquired hit).info)
    subst h
    obtain ⟨_,_,_,one⟩ := every_frame hit pos
    exact (bad one).elim

/-- The original diagnostic path still refuses an accepted first parent
for *any* four companions, current or historical. -/
theorem disjoint (ok : acquire d l = some y) (mode : Bool) (wire : Buf)
    (bundle : TerminalReturn.Bundle) (eq : d.parent = bundle.parent) :
    TerminalReturn.read mode wire bundle = none := by
  cases hit : TerminalReturn.read mode wire bundle with
  | none => rfl
  | some result =>
    obtain ⟨q,c,j⟩ := result
    have bad := diagnostic_parent (l := l) hit eq
    rw [ok] at bad
    contradiction

/-! Minimal framing controls following ReducedCapture.emptyControl.
Both are intentionally empty envelopes, never production evidence. -/

def control (lo hi : Word) : Buf := bytesOf
  [92,0,0x43503946,1,lo,hi,0,0,0,0,
   30,0,0,31,0,0,32,1,0,33,1,0,0x31444e45]

theorem first_header :
    loadOne (control 1 0) = some (⟨1,0,0,0,[],[],[],[],[],[]⟩ : ParentCapture.File) := by
  decide +kernel

theorem old_header : loadOne (control 0x50607080 0x10203040) = none := by
  decide +kernel

theorem high_limb : loadOne (control 1 1) = none := by
  decide +kernel

/-- The starts in the parent file are exactly those in the worker
decoder. The external event stream uses the same ordinal space. -/
theorem start_inventory (ok : acquire d l = some y) :
    let f := y.pair.parent
    let t := y.pair.records
    EventWire.checkPair f.archive.starts f.archive.events = some (t.starts,t.events) ∧
    f.launches.length = t.starts.length ∧
    (StartWire.refs t.starts).Nodup ∧
    ∀ z ∈ logRows y, ParentCapture.launchOK f.programs.length t.events z.1 z.2 = true := by
  intro f t
  obtain ⟨_,_,_,_,rs,es,pair,counted,starts,size,all⟩ := inventory ok
  obtain ⟨actual,events,_⟩ := WorkerRecords.read_iff.mp (acquired ok).read
  have eq := Option.some.inj
    ((EventWire.decode_iff.mpr (EventWire.counted_iff.mp counted).1).symm.trans
      (EventWire.decode_iff.mpr events))
  subst es
  have same := Option.some.inj (starts.symm.trans actual)
  subst rs
  exact ⟨pair,size,(StartWire.inventory_iff.mp actual).2.2,all⟩

theorem launch_at (ok : authorize i d l = some r) :
    let y := r.data
    let runs := r.row.ticket.runs
    y.pair.parent.launches.length = (stages runs).length ∧
    (∀ k : Nat, (logRows y)[k]?.bind (reported y.pair.records.events) = (stages runs)[k]?) ∧
    ∀ (k : Nat) m, (stages runs)[k]? = some m →
      ∃ z, (logRows y)[k]? = some z ∧
        ParentCapture.launchOK y.pair.parent.programs.length y.pair.records.events z.1 z.2 = true ∧
        reported y.pair.records.events z = some m := by
  intro y runs
  have h := authorized ok
  obtain ⟨_,size,_,valid⟩ := start_inventory h.raw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,yes,_⟩ := h.tests
  unfold sameStarts at yes
  have eq := of_decide_eq_true yes
  have len := congrArg List.length eq
  rw [List.length_map,List.length_map,logRows,List.length_zip,size,Nat.min_self] at len
  have atK (k : Nat) :
      (logRows y)[k]?.bind (reported y.pair.records.events) = (stages runs)[k]? := by
    have e := congrArg (fun xs : List (Option Mark) => xs[k]?) eq
    simp only [List.getElem?_map] at e
    change (logRows y)[k]?.map (reported y.pair.records.events) =
      (stages runs)[k]?.map some at e
    cases a : (logRows y)[k]? with
    | none =>
      rw [a,Option.map_none] at e
      cases b : (stages runs)[k]? with
      | none => rfl
      | some m => rw [b,Option.map_some] at e; contradiction
    | some z =>
      rw [a,Option.map_some] at e
      cases b : (stages runs)[k]? with
      | none => rw [b,Option.map_none] at e; contradiction
      | some m =>
        rw [b,Option.map_some] at e
        exact Option.some.inj e
  refine ⟨size.trans len,atK,?_⟩
  intro k m found
  obtain ⟨z,loc,entry⟩ := Option.bind_eq_some_iff.mp ((atK k).trans found)
  exact ⟨z,loc,valid z (List.mem_of_getElem? loc),entry⟩

theorem owner_cycles (ok : authorize i d l = some r) :
    r.data.pair.parent.programs.head?.bind cycles = some r.row.command.run.cycles ∧
    cycles r.data.pair.last = some r.data.info.finalCycles ∧
    ∀ p ∈ r.data.pair.parent.programs, ∃ n pc,
      cycles p = some n ∧ endpoint p.owner 32 = some pc ∧ pc.time = 4 + 4*n ∧
      pc.time < 2^38 ∧ ∀ k < 33, ∃ e, endpoint p.owner k = some e ∧
        e.time < 2^38 ∧ (k = 32 ∨ e.time < pc.time) ∧
        (p.regs.drop (3*k)).take 3 = e.emit := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,yes⟩ := (authorized ok).tests
  unfold ownerExits at yes
  obtain ⟨all,eq⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨app,last⟩ := of_decide_eq_true eq
  rw [(original_command ok).2.1] at app
  refine ⟨app,last,?_⟩
  intro p mem
  obtain ⟨n,good⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all p mem)
  obtain ⟨pc,hit,time,lt,cells⟩ := exit_clock good
  exact ⟨n,pc,good,hit,time,lt,cells⟩

open Ledger.NativeAdaptiveOracle.WorkStops.Emission in
/-- Registration is recovered from the same proof read. There is no
pending supplement on this successful branch. The attempts themselves
are retained, including refusals on either side. -/
theorem memory_order (ok : authorize i d l = some r) :
    let scope := MemoryReservation.extract r.row.observed
    MemoryReservation.registered i.log i.qs i.b i.m i.ev.journal scope = true ∧
    MemoryReservation.pendingEvents i.ev.journal scope = [] ∧
    MemoryOccurrence.launches i.ev.journal =
      r.row.ticket.runs.map (fun a => (a.dispatch.caps.count,a.memory)) ∧
    Reservation.launches r.row.observed.attempts = ReleaseDebits.starts i.ev.journal := by
  intro scope
  have dec := decision ok
  rw [SourceDecision.check_eq] at dec
  obtain ⟨_,reg,empty,order⟩ := MemoryReservation.source_registered dec
  have eq := (MemoryReservation.registration reg).2.2.2.2.1
  rw [MemoryReservation.waiting,empty,List.filterMap_nil,List.append_nil] at eq
  exact ⟨reg,empty,order,eq⟩

/-- A successful acquisition verdict alone cannot certify persistence.
Do not fill an absent disposition with either Boolean. -/
def post (x : Row T U B K A D) : Option AdapterCommit.Store := do
  let j ← x.input
  let a ← adjudicate x
  let keep ← x.kept
  let s := committed j.attempt.setup a.pkt
  finalProof s (SettlementLink.action j.b j.m j.ev a.c j.xs a.row.observed.call s) keep

theorem disposition (ok : adjudicate x = some r) (input : x.input = some i) :
    let s := committed i.attempt.setup r.pkt
    post x = x.kept.map (fun keep => if keep then setVerified s 1 else s) := by
  intro s
  obtain ⟨_,j,data,remaining,_,src,_,_,_,pass,_⟩ := adjudicated.mp ok
  have eq := Option.some.inj (src.symm.trans input)
  subst j
  unfold post
  simp only [input,ok,Option.bind_eq_bind,Option.bind_some]
  cases h : x.kept with
  | none => rfl
  | some keep => exact (transition pass keep).2.2.2.2.2.2.2

theorem no_slot (miss : SubmissionBinding.index i.qs i.b.app.scope = none) :
    authorize i d l = none := by
  cases hit : authorize i d l with
  | none => rfl
  | some run =>
    obtain ⟨_,_,_,_,_,_,found,_⟩ := original_command hit
    rw [miss] at found
    contradiction

theorem no_callback
    (miss : ∀ c, SourceReads.collect i.obs = some c →
      SourceReads.parentQuery c i.b i.m i.ev i.xs ≠ some true) :
    authorize i d l = none := by
  cases hit : authorize i d l with
  | none => rfl
  | some run =>
    have sampled := (SourceDecision.check_iff.mp (decision hit)).1
    exact (miss run.c sampled (receipt_read hit).2.2.2.2.2.1).elim

theorem no_commit (miss : commitState i.attempt = none) : authorize i d l = none := by
  cases hit : authorize i d l with
  | none => rfl
  | some run =>
    have done := (AdapterCommit.linked_writes (authorized hit).link).1
    rw [miss] at done
    contradiction

/-- A single terminal certificate supplies both the reconstructed
reader files and the final physical worker suffix. The supported
geometry is exactly that of the imported terminal checker. -/
theorem terminal (ok : authorize i d l = some r) :
    let y := r.data
    d.parts = (TerminalReturn.reconstruct y.cert).parts ∧
    TranscriptSteps.run y.cert.report.a.stream 0 [] y.cert.actions = some y.cert.last ∧
    y.cert.report.a.stream.length = 351541 ∧ y.cert.actions.length = 1894 ∧
    y.pair.records = (SuffixProjection.before y.pair.records).add
      (SuffixProjection.terminal (SuffixProjection.before y.pair.records).events.length
        (y.cert.actions.filterMap SuffixWire.work)) ∧
    ReleaseStream.stateOf y.info.history.meter = some y.cert.report.a.meter ∧
    ReturnBridge.totalsOf y.cert.report.a.meter = some r.row.ticket.final := by
  intro y
  have raw := (authorized ok).raw
  have h := acquired raw
  obtain ⟨files,n,a,_,run⟩ := TerminalReturn.reassembled h.inspected
  have meter := (TerminalReturn.returned h.inspected).2.2.2.1
  have total := (HistoryRead.reserved (cpu ok).1).2.1
  exact ⟨h.parts.trans (congrArg TerminalReturn.Four.parts files),run,n,a,
    (ordered_tail raw).2.1,by rw [h.limits.2.1]; exact meter,total⟩

/-!
Scope and dependencies

* The import list is the direct Lean dependency list at this pin.
  Entry points are readDisk, acquire, authorize, adjudicate, post,
  inspectDirectory and audit. readSources and checkSources are the
  additional independent F9IS replay. They are not required to recover
  an independent verifier proposal.
* Private patches under cs_formal_verification/syscoin are
  parent_capture_test.patch (F9PC-1, original reservation and frames),
  terminal_capture_test.patch (four companions), reduced_source_test.patch
  (optional F9IS). Proof-side names follow inspect_terminal.lean.
  JSON projections follow prover_pipeline/src/work_history.rs,
  artifact.rs and lib.rs and prover/src/definitions/mod.rs.
* Program order, raw endpoints and clocks follow prover_pipeline/src/
  work_dispatch.rs (Exit, check_artifact, matches_owner, check_owners),
  common_constants/src/timestamps.rs and Producer.endpoint. The full
  ProofArtifact, its terminal proof/setup extraction and raw guest
  compilation are outside the JSON projection. owner_cycles compares
  all original exits, not an execution proof for any of those programs.
* Inventory tags follow transcript/src/pow.rs checked_chain and
  checked_inventory, transcript/src/pow_chain.rs, common_constants/src/
  circuit_families.rs and delegation_types, and parent field 20.
  launch_at checks program, role, family, sequence and represented
  winners in order. WHIR retains its report in the raw record.
  TerminalReturn.inspect true retains its supported sizes, identity,
  reader, transcript and no-fallback rules. No broader geometry follows.
* The external records must actually be from the indicated run and
  scope. Required evidence includes a genuine first-batch acquisition
  with consistent, complete, atomic files, original recorder capacity
  and attempts (including stops and retries), owner and start provenance,
  full worker scheduling and issue/completion evidence, faithful journal,
  chosen dispatch binaries, typed reservation payloads, profile and
  artifact correspondence, sealing, measured digests, command archive,
  sender independence and actual submission. A copied fixture is
  insufficient. Equal register bytes do not identify a submitted wire.
* The existing chain, policy and deployment boundaries remain. Require
  authentic selected headers, attachments, DB coverage, stable ordered
  observations, callback results, registered code, storage writes,
  authority and survival of the same calls. SourceHistory.Interprets is
  required for an external interpretation of its policy predicates.
  No Core finality, binary refinement, cryptographic assumption, new
  security price or change to the work population is supplied here.
-/

#print axioms Disk
#print axioms buffer
#print axioms readDisk
#print axioms bytes
#print axioms number
#print axioms label
#print axioms Metadata
#print axioms parse
#print axioms metadata
#print axioms requestCheck_iff
#print axioms loadOne
#print axioms loadOne_iff
#print axioms diagnostic_rejected
#print axioms read_pair
#print axioms disk_id
#print axioms EndTests
#print axioms endDec
#print axioms Allowance
#print axioms allowanceDec
#print axioms Acquired
#print axioms acquire
#print axioms Checked
#print axioms metadata_iff
#print axioms acquired
#print axioms acquire_iff
#print axioms diagnostic_parent
#print axioms identifiers
#print axioms occurrence
#print axioms every_frame
#print axioms dispatches
#print axioms last_exit
#print axioms ordered_tail
#print axioms inventory
#print axioms capacity
#print axioms Input
#print axioms Run
#print axioms fields
#print axioms fields_injective
#print axioms family
#print axioms Mark
#print axioms mark
#print axioms stages
#print axioms reported
#print axioms logRows
#print axioms sameStarts
#print axioms cell
#print axioms cycles
#print axioms ownerExits
#print axioms exit_clock
#print axioms Conditions
#print axioms conditionsDec
#print axioms authorize
#print axioms Authorized
#print axioms authorized
#print axioms authorize_iff
#print axioms decision
#print axioms history
#print axioms source
#print axioms narrow_one
#print axioms direct_id
#print axioms same_files
#print axioms attempts
#print axioms original_command
#print axioms dispatch
#print axioms cpu
#print axioms chronology
#print axioms header_job
#print axioms history_meter
#print axioms debited
#print axioms receipt_read
#print axioms transition
#print axioms exporter
#print axioms checkSources
#print axioms proposal
#print axioms Delivery
#print axioms poll
#print axioms profile
#print axioms agrees
#print axioms finish
#print axioms publication
#print axioms command_review
#print axioms alternatives
#print axioms recorded
#print axioms independent
#print axioms Row
#print axioms review
#print axioms review_eq
#print axioms adjudicate
#print axioms adjudicated
#print axioms first_batch
#print axioms unavailable
#print axioms refused
#print axioms interrupted
#print axioms diagnostic
#print axioms audit
#print axioms population
#print axioms inspectDirectory
#print axioms readSources
#print axioms context
#print axioms association
#print axioms application_owner
#print axioms wrong_history
#print axioms disjoint
#print axioms control
#print axioms first_header
#print axioms old_header
#print axioms high_limb
#print axioms start_inventory
#print axioms launch_at
#print axioms owner_cycles
#print axioms memory_order
#print axioms post
#print axioms disposition
#print axioms no_slot
#print axioms no_callback
#print axioms no_commit
#print axioms terminal

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.FirstBatch
