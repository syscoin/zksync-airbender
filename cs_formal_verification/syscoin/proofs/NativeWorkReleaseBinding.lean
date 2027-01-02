import NativeWorkReleaseSymbolic
import NativeWorkReleaseCensus
import NativeWorkFixedExecution
import NativeWorkGuestPublication
import NativeWorkReleaseStream
import NativeWorkReleaseReadback
import NativeWorkReleaseDebits
import NativeWorkReleaseCoverageCount
import NativeWorkReleaseIndependent
import NativeWorkBudgetProjection
import NativeWorkOuterSource
import NativeWorkLocalPrices
import NativeRelease
import NativeRegistered

/-!
FF09, PR 34, 0a4e795af0243dac0559e3dbd5e57e6f81de317c.

Source map (line numbers in this revision)
* tools/cli/README.md 57–79 and cs_formal_verification/syscoin/README.md
  274–285 give two different single-job invocations.
* tools/cli/src/main.rs Commands::Prove 147–176 and run_cli 488–521
  resolve the source descriptor, profile and input before the optional audit branch.
  read_artifact 423–432 also permits JSON. ProveBatch 523–583 is separate.
* tools/cli/src/work_audit.rs prove 23–53 and once 55–74 require a CPU,
  claim the marker and create pending before ProgramProver::new. The report
  carries batch_id, program_bin_keccak, program_text_keccak, inventory and
  history_le. A marker may survive any later failure, even after rename.
* prover_pipeline/src/lib.rs validate_native_profile 182–202,
  pipeline_registrations and register_pipeline_plan 788–911,
  advance_standard_stages 913–1048, unified_recursion_has_converged
  1124–1128, prove_words_with_inventory and prove_words_with_history
  1296–1335, prove_words 1580–1612, TrustedParams::native_identity and
  resolve 1938–1973, verify_against_chain 2046–2118.
* The richer in-memory methods prove_words_with_probes, _transcript,
  _dispatches, _registrations and _deliveries at 1342–1577 are distinct
  from the CLI call at work_audit.rs 37. See also work_history.rs
  Journal::checked and cs_formal_verification/syscoin/native_spans.py
  check_chain 1294, check_registrations 1590 and check_cpu_pipeline
  1647. A source-order test supplies no per-invocation observations.
* tools/cli/src/native_export.rs Profile::check 43–52 and run 62–101
  compare the native identity and the statement-first bank. The exporter
  writes NC4, with no work.json, scope or settlement parent argument.
  full_statement_verifier/src/native_sidecar/mod.rs encode 133–146.
* cs_formal_verification/syscoin/check.py 175–197, 230–258, 315–327,
  359–373, trusted_programs.py EXPECTED, ROLES and decode, inspect_nc4.lean
  replay, inspect_stream.lean compareReturn. Archive mode omits the
  release identity gate. The reference carrier in prover_pipeline/examples/
  ff09_readback.rs export 8–39 is computed locally.

The CLI projection below concerns parsed flags and decoded inputs. It
does not certify Rust execution, the filesystem, the registry source,
or the completeness of a deployment log. In particular none of the
reconstructed files is promoted to an independent observation.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4200000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseBinding

open Finset QueryOracle FreshTrials WorkView WorkStops.CPU WorkStops.CPU.Bridge
open NativeChain (Digest)
open NativeChain.Boundary (typed)
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf)
open V33.Guest (Buf key regs outputStatement outputBytes queryBytes receiptId keccak)
open V33.NativeRoute (prior zero)
open FixedExecution (Bound App Engine driver selection)
open ReleaseStream (Files Report Trace)
open ReleaseCensus (Inputs Study Target TableRow)
open ReleaseCoverageCount (Pick Event)
open LocalPrices (Assignment)
open BudgetProjection (Journal)
open scoped Classical

attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Fintype.card
  V33.Guest.keccak V33.NativeRoute.Release.output ReleaseReadback.model
  RetainedEpilogue.Unified.Statement.hash GuestPublication.replay
  GuestPublication.publication ReleaseStream.readWire

variable {U B K A C T D S W : Type}

/-! ## Prove, after parsing and before the first dispatch -/

/-- These flags refer to explicit options, never their default strings.
This projection is for single-job Prove alone. -/
structure Switches where
  compiled : Bool
  directory : Bool
  outputDir : Bool
  outputFile : Bool
  batchId : Option (BitVec 64)

def Switches.id (x : Switches) := x.batchId.getD 0

inductive Route where
  | conflict | ordinary | audited
  deriving DecidableEq

def route (x : Switches) : Route :=
  if x.directory then
    if x.compiled && !(x.outputDir || x.outputFile) then .audited else .conflict
  else .ordinary

def settlementCLI (built : Bool) (id : BitVec 64) : Switches :=
  ⟨built,false,true,true,some id⟩

def inventoryCLI : Switches := ⟨true,true,false,false,none⟩

theorem recipes (built : Bool) (id : BitVec 64) :
    route (settlementCLI built id) = .ordinary ∧
    route { settlementCLI built id with directory := true } = .conflict ∧
    route inventoryCLI = .audited ∧ inventoryCLI.id = 0 := by
  cases built <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- A necessary preflight for using the protected audit path. Even a
successful preflight says nothing about exclusive assignment or sync. -/
def start (x : Switches) (s : FixedExecution.Settlement) (scope : Nat)
    (cfg : FixedExecution.Config U) (im : FixedExecution.Image) (t : FixedExecution.Tape) :=
  if route x = .audited then FixedExecution.bind s scope cfg x.id im t else none

section Startup
variable (s : FixedExecution.Settlement) (scope : Nat) (cfg : FixedExecution.Config U)
  (im : FixedExecution.Image) (t : FixedExecution.Tape)

theorem start_iff (x : Switches) :
    (start x s scope cfg im t).isSome = true ↔
      route x = .audited ∧ t.words.isSome = true ∧ cfg.ok = true ∧
      x.id = s.pending.number ∧ s.old.number.toNat + 1 = x.id.toNat ∧
      V33.Group4.Guest.accepts im.bin im.text = true := by
  unfold start
  split
  · rename_i yes
    exact (FixedExecution.bind_iff s scope cfg x.id im t).trans
      ⟨fun h => ⟨yes,h⟩,fun h => h.2⟩
  · rename_i no
    exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => (no h.1).elim⟩

theorem successor_start :
    (start { inventoryCLI with batchId := some s.pending.number } s scope cfg im t).isSome = true ↔
      t.words.isSome = true ∧ cfg.ok = true ∧ s.old.number.toNat + 1 = s.pending.number.toNat ∧
      V33.Group4.Guest.accepts im.bin im.text = true := by
  rw [start_iff]
  exact ⟨fun h => ⟨h.2.1,h.2.2.1,h.2.2.2.2⟩, fun h => ⟨rfl,h.1,h.2.1,rfl,h.2.2⟩⟩

theorem zero_id (x : Switches) (hz : x.id = 0) :
    start x s scope cfg im t = none := by
  cases e : start x s scope cfg im t with
  | none => rfl
  | some b =>
    have ok := (start_iff s scope cfg im t x).mp (Option.isSome_iff_exists.mpr ⟨b,e⟩)
    have ne := ok.2.2.2.2.1
    rw [hz] at ne
    exact (Nat.succ_ne_zero s.old.number.toNat ne).elim

/-- Both examples at the cited pin fail this joint preflight for different
reasons. An ordinary job may still produce a valid export. -/
theorem documented (built : Bool) (id : BitVec 64) :
    start (settlementCLI built id) s scope cfg im t = none ∧
    start inventoryCLI s scope cfg im t = none :=
  ⟨rfl,zero_id s scope cfg im t inventoryCLI rfl⟩

theorem first_request (x : Switches) (b : Bound U)
    (ok : start x s scope cfg im t = some b) (fsv : FixedExecution.Fsv B) :
    route x = .audited ∧ t.words = some b.app.nd ∧ b.site = s ∧
    FixedExecution.request b.app fsv .app =
      ⟨x.id,im,.unrolledFullUnsigned,b.guest.tape⟩ ∧
    (selection b).batchId = s.pending.number := by
  unfold start at ok
  split at ok
  · rename_i yes
    obtain ⟨input,app,site,_,id,_⟩ := FixedExecution.admission b ok
    refine ⟨yes,input,site,?_,id⟩
    rw [app]
    rfl
  · contradiction
end Startup

/-- Even an independent guest replay cannot repair a zero CLI argument
by silently substituting the pending number. -/
theorem zero_site (q : GuestPublication.Command U) (r : GuestPublication.Run)
    (s : GuestPublication.Site) (run : GuestPublication.replay q = some r)
    (hz : q.id = 0) : GuestPublication.selectSite q r s = none := by
  cases e : GuestPublication.selectSite q r s with
  | none => rfl
  | some b =>
    have app := (GuestPublication.binding run e).app
    have ne := b.consecutive
    rw [app,hz] at ne
    exact (Nat.succ_ne_zero b.site.old.number.toNat ne).elim

/-! ## Inverting the comparison, from the bytes emitted by native_export

A successful full comparison has exactly one possible LE32 file, one
bank, one tagged counter file and one computed carrier. This inverse
runs the sparse reader once. The new carrier still needs comparison
with the independently selected settlement record.
-/

def meterWords (r : NC1.Regs) : Words :=
  [BitVec.ofNat 32 r.unrolled, BitVec.ofNat 32 r.unified,
   BitVec.ofNat 32 r.compression, BitVec.ofNat 32 r.word]

private theorem meter_back (a : ReturnBridge.Native) :
    meterWords a.meter = List.ofFn a.counts := by
  change meterWords a.meter = [a.counts 0,a.counts 1,a.counts 2,a.counts 3]
  simp only [meterWords,ReturnBridge.Native.meter,BitVec.ofNat_toNat,BitVec.setWidth_eq]

def deriveFiles (t : Trace) : Files :=
  let raw := V33.NativeRoute.raw t.answer
  ⟨bytesOf t.full,bytesOf raw,bytesOf (meterWords t.answer.wire),
    typed (keccak (V33.NativeRoute.copyOut raw))⟩

/-- Keep all the ReleaseStream checks, including low register loads and
the tagged meter. The cached reader is the sole changed argument. -/
private def compareAt (seenWire : Option Trace) (f : Files) : Option Report := do
  let a ← ReleaseStream.parse f
  let (s,n) ← ReleaseStream.decodeCount a
  if s ≠ ⟨0,s.unified,0,3⟩ ∨ s.unified = 0 ∨ ReleaseStream.copied a ≠ true then none else
    let tr ← seenWire
    if a.meter = tr.answer.wire ∧ List.ofFn a.output = V33.NativeRoute.raw tr.answer ∧
        f.carrier = typed (keccak (V33.NativeRoute.copyOut (V33.NativeRoute.raw tr.answer))) ∧
        a.stream = tr.full then some ⟨a,tr,s.unified,n⟩ else none

private theorem compare_exact (w : Buf) (f : Files) :
    compareAt (ReleaseStream.readWire w) f = ReleaseStream.check w f := rfl

attribute [local irreducible] ReleaseStream.check

def recover (w : Buf) : Option (Files × Report) :=
  (ReleaseStream.readWire w).bind fun t =>
    let f := deriveFiles t
    (compareAt (some t) f).map fun r => (f,r)

variable {w : Buf} {f : Files} {r : Report}

private theorem files_ext {x y : Files} (a : x.full = y.full)
    (b : x.registers = y.registers) (c : x.counts = y.counts)
    (d : x.carrier = y.carrier) : x = y := by
  cases x
  cases y
  dsimp only at a b c d
  subst_vars
  rfl

theorem canonical (ok : ReleaseStream.check w f = some r) :
    ReleaseStream.readWire w = some r.tr ∧ deriveFiles r.tr = f := by
  have v := ReleaseStream.verified ok
  refine ⟨(ReleaseStream.fast_reader w).trans v.source.1,files_ext ?_ ?_ ?_ ?_⟩
  · exact (ReleaseStream.expansion ok).2.2.2.1
  · change bytesOf (V33.NativeRoute.raw r.tr.answer) = f.registers
    rw [← v.output]
    exact NC4.Sparse.bytes_words v.parsed.output
  · change bytesOf (meterWords r.tr.answer.wire) = f.counts
    rw [← v.meter,meter_back]
    exact NC4.Sparse.bytes_words v.parsed.counts
  · exact (ReleaseStream.layout ok).2.2.1.symm

/-- Exact inversion, also for rejected and inconsistent file tuples. -/
theorem recover_iff :
    recover w = some (f,r) ↔ ReleaseStream.check w f = some r := by
  constructor
  · intro ok
    unfold recover at ok
    obtain ⟨t,read,rest⟩ := Option.bind_eq_some_iff.mp ok
    change (compareAt (some t) (deriveFiles t)).map (fun z => (deriveFiles t,z)) =
      some (f,r) at rest
    obtain ⟨z,pass,eq⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨ef,er⟩ := Prod.mk.inj eq
    rw [← compare_exact,read,← ef,← er]
    exact pass
  · intro ok
    obtain ⟨read,files⟩ := canonical ok
    rw [← compare_exact,read] at ok
    simp only [recover,read,Option.bind_some,files,ok,Option.map_some]

theorem unique_files {g : Files} {z : Report}
    (a : ReleaseStream.check w f = some r) (b : ReleaseStream.check w g = some z) :
    f = g ∧ r = z :=
  Prod.mk.inj (Option.some.inj ((recover_iff.mpr a).symm.trans (recover_iff.mpr b)))

/-- The full LE32 also determines the packed encoding. This does not
authenticate either file's origin. -/
theorem unique_wire {u : Buf} {g : Files} {z : Report}
    (a : ReleaseStream.check w f = some r) (b : ReleaseStream.check u g = some z)
    (same : f.full = g.full) : w = u := by
  have read := (ReleaseStream.verified a).parsed.stream
  rw [same,(ReleaseStream.verified b).parsed.stream] at read
  have eq := Option.some.inj read
  have enc := (ReleaseStream.expansion b).2.1
  rw [eq] at enc
  exact Option.some.inj ((ReleaseStream.expansion a).2.1.symm.trans enc)

/-- Observations from Profile::check and the two independent CLI
arguments, in byte order. The profile result needs a trusted provenance
chain back to the pinned parameter file and the compiled guest. -/
structure ExportArgs where
  profileResult : Buf
  recursion : Buf
  statement : Buf

def approved (p : ExportArgs) (i : FixedInputs.Selection W) : Prop :=
  p.profileResult = p.recursion ∧ p.recursion = List.ofFn key ∧
  p.statement = outputBytes i.batch

/-- Compare all native bytes before testing the typed parent lookup.
This function takes neither an Engine nor a claimed report. -/
def admitWire (p : ExportArgs) (i : FixedInputs.Selection W) (wire : Buf) :=
  (recover wire).filter fun z =>
    decide (p.profileResult = p.recursion ∧ p.recursion = List.ofFn key ∧
      p.statement = outputBytes i.batch ∧ z.1.registers = p.statement ++ p.recursion ∧
      z.1.carrier ≠ typed zero ∧ i.ctx.active = true ∧
      V33.NativeRoute.readAt i.db (prior i.ctx) z.1.carrier = some true)

private theorem validated (i : FixedInputs.Selection W)
    (pass : ReleaseStream.check w f = some r)
    (bank : f.registers = outputBytes i.batch ++ List.ofFn key)
    (nz : f.carrier ≠ typed zero) :
    ReleaseStream.validate w f i.batch = some r := by
  have swap := (ReleaseStream.layout pass).2.1
  rw [bank,V33.Guest.outputBytes_eq,List.drop_left' List.length_ofFn,
    List.take_left' List.length_ofFn] at swap
  refine ReleaseStream.validate_iff.mpr ⟨pass,(ReleaseStream.registered_iff r).mp ?_,?_,nz⟩
  · rw [ReleaseStream.registered,decide_eq_true_eq,swap,List.take_left' List.length_ofFn]
  · rw [swap,List.drop_left' List.length_ofFn,V33.Guest.outputBytes_eq]

theorem registration (i : FixedInputs.Selection W)
    (ok : ReleaseStream.validate w f i.batch = some r) :
    ReleaseDebits.registered i = true ↔ i.ctx.active = true ∧
      V33.NativeRoute.readAt i.db (prior i.ctx) f.carrier = some true := by
  obtain ⟨_,tag,nz,_⟩ := ReleaseReadback.layout
    (ReleaseStream.inspect_stream (bits := 32) le_rfl (fun _ => 0) ok).1
  rw [ReleaseDebits.registered_iff,LocalPrices.indexed,tag]
  exact ⟨fun h => h.2,fun h => ⟨nz,h⟩⟩

theorem admitWire_iff (p : ExportArgs) (i : FixedInputs.Selection W) :
    admitWire p i w = some (f,r) ↔
      approved p i ∧ ReleaseStream.validate w f i.batch = some r ∧
        ReleaseDebits.registered i = true := by
  unfold admitWire
  rw [Option.filter_eq_some_iff,recover_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨pass,profile,hi,lo,bank,nz,active,hit⟩
    change f.registers = p.statement ++ p.recursion at bank
    rw [lo,hi] at bank
    have good := validated i pass bank nz
    exact ⟨⟨profile,hi,lo⟩,good,(registration i good).mpr ⟨active,hit⟩⟩
  · rintro ⟨⟨profile,hi,lo⟩,good,indexed⟩
    obtain ⟨pass,_,_,nz⟩ := ReleaseStream.validate_iff.mp good
    refine ⟨pass,profile,hi,lo,?_,nz,(registration i good).mp indexed⟩
    change f.registers = p.statement ++ p.recursion
    rw [hi,lo,V33.Guest.outputBytes_eq]
    exact (FixedExecution.export_order (widthBits := 32) le_rfl (fun _ => 0) good).1

/-- Recover the exact independent report format and the actual machine
output, without treating these derived values as host observations. -/
theorem admitted_bytes (p : ExportArgs) (i : FixedInputs.Selection W)
    {bits : Nat} (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : admitWire p i w = some (f,r)) :
    ReleaseReadback.project f.registers = some (ReleaseCensus.expected i) ∧
    f.carrier = typed (receiptId i.batch) ∧
    V33.NativeRoute.Release.output bits fallback w = some (queryBytes i.batch) ∧
    NC4.Wire.encode V33.NativeRoute.Settlement.cache V33.NativeRoute.Release.plan
      r.a.stream = some w ∧
    f.full = bytesOf r.a.stream ∧ f.registers.length = 64 ∧ f.counts.length = 16 ∧
    f.carrier.length = 33 := by
  have yes := ((admitWire_iff p i).mp ok).2.1
  have pass := (ReleaseStream.validate_iff.mp yes).1
  have v := ReleaseStream.verified pass
  obtain ⟨reply,tag,_,pair,_⟩ := ReleaseReadback.layout (ReleaseStream.inspect_stream width fallback yes).1
  obtain ⟨_,bank,meter⟩ := ReleaseStream.byte_sizes v.parsed
  exact ⟨pair,tag,reply,(ReleaseStream.expansion pass).2.1,
    (NC4.Sparse.bytes_words v.parsed.stream).symm,bank,meter,(ReleaseStream.layout pass).2.2.2⟩

/-- Identify the actual eight-word release target through the existing
registered-image theorem. This is equality of the checked values. It
does not invert a digest or identify the source of a parameter file. -/
theorem admitted_profile (p : ExportArgs) (i : FixedInputs.Selection W)
    (ok : admitWire p i w = some (f,r)) :
    r.a.expected = V33.Pinned.imageHash V33.Pinned.approved ∧
    p.profileResult = bytesOf (List.ofFn r.a.expected) := by
  obtain ⟨⟨eq,hi,_⟩,valid,_⟩ := (admitWire_iff p i).mp ok
  obtain ⟨pass,id,_⟩ := ReleaseStream.validate_iff.mp valid
  have rel : ReleaseStream.release w f = some r :=
    Option.filter_eq_some_iff.mpr ⟨pass,(ReleaseStream.registered_iff r).mpr id⟩
  refine ⟨(ReleaseStream.release_layout rel).2.1,?_⟩
  rw [(ReleaseStream.verified pass).parsed.target,V33.Guest.regs_bytes]
  exact eq.trans hi

/-! ## A necessary transition, before any request

The initial state already presupposes an exclusive successful claim.
An attempted reentry cannot supply pending. No inference that a marker
exists is made from a successful sidecar. -/

section Boot

open FixedExecution (Op State Failure interpret initial journal atView askNext)

def opensPending : List Op → Bool
  | .reenter _ _ :: ops => opensPending ops
  | .pending :: _ => true
  | _ => false

private def Dormant (s : State B) : Prop :=
  s.phase.active = false ∧ s.phase.exit ≠ .candidate ∧ s.frames = []

private theorem sealed_state (app : App U) (m : Engine B K A)
    (why : Failure) (tail : List Op) :
    Dormant (interpret app m [] ⟨.closed why,[]⟩ tail) := by
  rw [← FixedExecution.lower_correct,FixedExecution.failed]
  cases why <;> exact ⟨rfl,(by intro h; cases h),rfl⟩

private theorem no_open (app : App U) (m : Engine B K A) (ops : List Op)
    (off : opensPending ops = false) :
    Dormant (interpret app m [] initial ops) := by
  induction ops with
  | nil => exact ⟨rfl,(by intro h; cases h),rfl⟩
  | cons op tail ih =>
    rw [interpret]
    cases op with
    | pending => exact (Bool.false_ne_true off.symm).elim
    | reenter id ws => exact ih off
    | fail why => exact sealed_state app m why tail
    | enter nested => cases nested <;> exact sealed_state app m .rejected tail
    | inventory =>
      rw [FixedExecution.emit]
      split <;> exact sealed_state app m .rejected tail
    | checked =>
      rw [FixedExecution.emit]
      split <;> exact sealed_state app m .rejected tail
    | _ => exact sealed_state app m .rejected tail

private theorem inactive_view (d : FixedExecution.Driver B K A)
    (off : (journal d []).phase.active = false) (v : Seen Request) :
    (atView d v).state = journal d [] ∧ (atView d v).read = none := by
  have step := FixedExecution.inactive d [] off
  unfold atView
  cases d.count with
  | zero => exact ⟨rfl,rfl⟩
  | succ n => rw [FixedExecution.inspect,step]; exact ⟨rfl,rfl⟩

variable (b : Bound U) (m : Engine B K A)
local notation "drv" => driver b.app m
local notation "sel" => selection b
local notation "prg" => OuterSource.program b m

theorem before_dispatch (off : opensPending (m.code []) = false) (v : Seen Request) :
    askNext drv v = none ∧ (atView drv v).state.frames = [] ∧
    FixedInputs.status sel prg v ≠ .candidate ∧
    (FixedInputs.finish sel prg v).wire = (m.exportProof none).wire := by
  have halt : Dormant (journal drv []) := by
    rw [FixedExecution.pipeline_eq,FixedExecution.pipeline]
    exact no_open b.app m _ off
  obtain ⟨st,read⟩ := inactive_view drv halt.1 v
  have status : FixedInputs.status sel prg v ≠ .candidate := by
    intro yes
    have exit := (FixedExecution.handoff b drv v).2.1
    rw [st] at exit
    exact halt.2.1 (exit.symm.trans yes)
  refine ⟨?_,?_,status,?_⟩
  · unfold askNext
    split
    · exact read
    · rfl
  · rw [st]
    exact halt.2.2
  · rw [ReleaseCoverageCount.finish_wire b m v,
      (ReleaseCoverageCount.none_iff b m v).mpr status]
    rfl

/-- A successful reported exit also requires a reached prove command
returning the actual converged loop product at this original App ID. -/
theorem necessary_path (v : Seen Request)
    (yes : FixedInputs.status sel prg v = .candidate) :
    opensPending (m.code []) = true ∧
      ∃ pre child y endpoint,
        FixedExecution.Reached drv pre ∧ .prove ∈ m.code pre ∧
        m.prove pre (FixedExecution.request b.app m.fsv (.loop 0 none child)) =
          some (y,some endpoint) ∧
        y.machines = 1 ∧ y.delegations = 1 ∧
        (FixedInputs.finish sel prg v).wire =
          (m.exportProof (some (FixedExecution.finalize b.app y.body))).wire := by
  constructor
  · by_contra no
    exact (before_dispatch b m (Bool.eq_false_iff.mpr no) v).2.2.1 yes
  · have live : ReleaseCoverageCount.bodyAt b m v ≠ none :=
      fun h => (ReleaseCoverageCount.none_iff b m v).mp h yes
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr live)
    obtain ⟨pre,child,y,endpoint,reach,op,run,ma,de,body⟩ :=
      ReleaseSymbolic.issued_body b m v x hx
    refine ⟨pre,child,y,endpoint,reach,op,run,ma,de,?_⟩
    rw [ReleaseCoverageCount.finish_wire b m v,hx,body]
    rfl

end Boot

/-! ## Exact price of a missing initial transition -/

private theorem constant_stop (s : Scenario Request K) (pick : Pick) (E : Event)
    (g : TableRow) (empty : ∀ f : TableRow, trace s f = [])
    (P : Prop) [Decidable P] (same : E [] ↔ P) :
    (LocalPrices.tags s pick E).card = if P then 2^224 else 0 := by
  rw [← Finset.card_image_of_injective (LocalPrices.tags s pick E) ReleaseDebits.code_inj]
  by_cases yes : E []
  · have eq : (LocalPrices.tags s pick E).image ReleaseDebits.code =
        ReleaseCoverageCount.column s (pick []) := by
      ext u
      rw [ReleaseCoverageCount.mem_codes,ReleaseCoverageCount.mem_column]
      constructor
      · rintro ⟨f,_,hit⟩
        rw [empty f] at hit
        exact ⟨f (pick []),hit⟩
      · rintro ⟨x,hx⟩
        refine ⟨fun _ => x,?_,?_⟩
        · rw [empty]; exact yes
        · rw [empty]; exact hx
    rw [ite_eq_left (same.mp yes),eq,ReleaseCoverageCount.column_size s _ (g (pick []))]
  · have eq : (LocalPrices.tags s pick E).image ReleaseDebits.code = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨f,hit,_⟩ := (ReleaseCoverageCount.mem_codes s pick E u).mp hu
      rw [empty f] at hit
      exact yes hit
    rw [ite_eq_right (mt same.mpr yes),eq,Finset.card_empty]

section Idle
variable (b : Bound U) (m : Engine B K A) (a : Assignment)
  (bits : Nat) (fallback : Adapter.Reader)
local notation "sel" => selection b
local notation "prg" => OuterSource.program b m
local notation "sc" => FixedInputs.stopped sel prg

/-- The model always materializes a wire, also on failure. Test the
actual no-body export. No default wire or registration is postulated. -/
def idleTransfer : Bool :=
  decide (ReleaseDebits.registered sel = true ∧
    ReleaseCoverageCount.acceptsBody b m bits fallback none = false)

private theorem no_logs (off : opensPending (m.code []) = false) (f : TableRow) :
    trace sc f = [] :=
  (ReleaseCensus.runLog_eq b m f).symm.trans
    (ReleaseCensus.no_request b m f (before_dispatch b m off []).1).1

theorem idle_counts (valid : Digest → Prop) (off : opensPending (m.code []) = false) :
    (LocalPrices.extraTags sel prg a).card =
      (if m.extra [] = true then 2^224 else 0) ∧
    (LocalPrices.boundaryTags sel prg valid a bits fallback).card =
      (if LocalPrices.boundaryCheck sel prg valid bits fallback [] then 2^224 else 0) ∧
    (LocalPrices.transferTags sel prg a bits fallback).card =
      (if idleTransfer b m bits fallback = true then 2^224 else 0) := by
  have blocked : LocalPrices.transportCheck sel prg bits fallback [] ↔
      idleTransfer b m bits fallback = true := by
    rw [idleTransfer,decide_eq_true_eq]
    exact ReleaseCoverageCount.no_candidate b m bits fallback []
      (before_dispatch b m off _).2.2.1
  refine ⟨?_,?_,?_⟩
  · exact constant_stop sc a.extraPick (fun h => m.extra h = true) a.initial
      (no_logs b m off) (m.extra [] = true) Iff.rfl
  · exact constant_stop sc a.boundaryPick (LocalPrices.boundaryCheck sel prg valid bits fallback)
      a.initial (no_logs b m off) (LocalPrices.boundaryCheck sel prg valid bits fallback []) Iff.rfl
  · exact constant_stop sc a.transferPick (LocalPrices.transportCheck sel prg bits fallback)
      a.initial (no_logs b m off) (idleTransfer b m bits fallback = true) blocked

theorem idle_units (off : opensPending (m.code []) = false)
    (bad : idleTransfer b m bits fallback = true) :
    ReceiptCoverage.tagUnits (LocalPrices.transferTags sel prg a bits fallback).card = 2^209 := by
  rw [(idle_counts b m a bits fallback (fun _ => True) off).2.2,ite_eq_left bad]
  decide +kernel

end Idle

/-! ## Separating Control, the historical fixture, and a v33 release -/

/-- Even before testing the output words, an encoded file has the NC4
header and some packed payload. No assumption on the terminal plan. -/
theorem encoded_size {R : Type} {cache : NC4.Sidecar.Setup.Cache}
    {plan : NC4.Sidecar.Plan R} {src : Words}
    (ok : NC4.Wire.encode cache plan src = some w) :
    8 ≤ w.length ∧ w.take 4 = NC4.Wire.header := by
  obtain ⟨t,run,_,frame,_⟩ := NC4.Wire.encode_iff.mp ok
  obtain ⟨_,_,_,_,cap⟩ := NC4.Sidecar.reconstruct run
  rw [← frame]
  constructor
  · rw [NC4.Wire.frame_size cap]
    omega
  · rfl

theorem control_four (b : Bound U) (v : Seen Request) :
    (FixedInputs.finish (selection b)
      (OuterSource.program b FixedExecution.Control.engine) v).wire.length = 4 := by
  rw [FixedInputs.finish_eq]
  rfl

/-- No encoded sidecar, including a rejected or unregistered one, can
be the concrete four-byte materialization of the test controller. -/
theorem not_control {src : Words}
    (ok : NC4.Wire.encode V33.NativeRoute.Settlement.cache
      V33.NativeRoute.Release.plan src = some w)
    (b : Bound U) (v : Seen Request) :
    (FixedInputs.finish (selection b)
      (OuterSource.program b FixedExecution.Control.engine) v).wire ≠ w := by
  intro eq
  have size := control_four b v
  rw [eq] at size
  have lo := (encoded_size ok).1
  rw [size] at lo
  exact (by decide : ¬ 8 ≤ (4 : Nat)) lo

theorem genuine_size (i : FixedInputs.Selection W) (p : FixedInputs.Program S K A)
    (v : Seen Request) (ok : ReleaseStream.check (FixedInputs.finish i p v).wire f = some r) :
    ¬ ReleaseCoverageCount.Tiny p := by
  intro tiny
  have short := ReleaseCoverageCount.tiny_wire i p tiny v
  exact (Nat.not_le_of_gt short)
    (NC4.Wire.verify_iff.mp (ReleaseStream.verified ok).source.1).2.1

/-- Public expected values from full_statement_verifier/tests/common/
miri_stream.rs ERC20 12–19 and prover_pipeline/src/l1_tests.rs
native_erc20_statement_and_counts 227–252. The last four registers
are a separate meter, never an extension of the returned byte bank.
No evaluation of the historical verifier is assumed here. -/
def ercRegisters : Buf := bytesOf [
  0x4682db5b,0x913b8960,0xafff68f7,0x1514219f,
  0x1a0b3525,0x575bd0c5,0xd333d221,0x12360f5c,
  0xc1eb09ff,0x40969ee2,0x3a395eaf,0x875db87c,
  0x42f8ea47,0x36ff8861,0xf1e396fe,0xe39e7ab5]

def ercMeter : NC1.Regs := ⟨0,2,0,0xe6010363⟩

theorem historical_values :
    ercRegisters.length = 64 ∧ (ercRegisters.drop 32).head? = some 0xff ∧
    (List.ofFn key).head? = some 0x5a ∧
    NC1.decode ercMeter = some (⟨0,2,0,3⟩,54) ∧
    NC1.programs ⟨0,2,0,3⟩ = some 5 := by
  decide +kernel

theorem historical_mismatch : ercRegisters.drop 32 ≠ List.ofFn key := by
  intro eq
  have byte := historical_values.2.1
  rw [eq,historical_values.2.2.1] at byte
  exact (by decide : (0x5a : BitVec 8) ≠ 0xff) (Option.some.inj byte)

/-- Even an entirely different sidecar cannot turn an exporter invocation
using the historical expected recursion into a v33 admission. -/
theorem historical_profile (i : FixedInputs.Selection W) (profile statement wire : Buf) :
    admitWire ⟨profile,ercRegisters.drop 32,statement⟩ i wire = none := by
  cases h : admitWire ⟨profile,ercRegisters.drop 32,statement⟩ i wire with
  | none => rfl
  | some z =>
    obtain ⟨file,report⟩ := z
    have ok := (admitWire_iff ⟨profile,ercRegisters.drop 32,statement⟩ i).mp h
    exact (historical_mismatch ok.1.2.1).elim

theorem release_high (ok : ReleaseStream.release w f = some r) :
    f.registers.drop 32 = List.ofFn key := by
  obtain ⟨pass,reg⟩ := Option.filter_eq_some_iff.mp ok
  have len := (ReleaseStream.byte_sizes (ReleaseStream.verified pass).parsed).2.1
  have half : (f.registers.drop 32).length = 32 := by rw [List.length_drop,len]
  have high : r.value.take 32 = List.ofFn key := of_decide_eq_true reg
  rw [(ReleaseStream.layout pass).2.1,List.take_left' half] at high
  exact high

theorem other_bank (no : f.registers.drop 32 ≠ List.ofFn key) (wire : Buf) :
    ReleaseStream.release wire f = none := by
  cases h : ReleaseStream.release wire f with
  | none => rfl
  | some d => exact (no (release_high h)).elim

/-- The supplied public vector fails independently of stream, sidecar,
carrier and meter. This is a statement about those exact registers. -/
theorem historical_rejected (wire full meter tag : Buf) :
    ReleaseStream.release wire ⟨full,ercRegisters,meter,tag⟩ = none :=
  other_bank (f := ⟨full,ercRegisters,meter,tag⟩) historical_mismatch wire

/-- Once the *common* comparison has linked a full input to that bank,
changing another file or repacking the same full stream cannot help. -/
theorem historical_full (pass : ReleaseStream.check w f = some r)
    (bank : f.registers = ercRegisters) (u : Buf) (g : Files)
    (same : f.full = g.full) : ReleaseStream.release u g = none := by
  cases h : ReleaseStream.release u g with
  | none => rfl
  | some d =>
    have common := (Option.filter_eq_some_iff.mp h).1
    have uw := unique_wire pass common same
    have high := release_high h
    rw [← uw] at common
    rw [← (unique_files pass common).1,bank] at high
    exact (historical_mismatch high).elim

/-- The first four bytes of fixtures/native/erc20_320.le32. This
separate negative test concerns supplying raw LE32 in the NC4 slot. -/
theorem raw_prefix (tail : Buf) :
    recover (0xa5 :: 0x8e :: 0x7d :: 0x95 :: tail) = none := by
  cases h : recover (0xa5 :: 0x8e :: 0x7d :: 0x95 :: tail) with
  | none => rfl
  | some z =>
    obtain ⟨file,d⟩ := z
    have enc := (ReleaseStream.expansion (recover_iff.mp h)).2.1
    have head : ([0xa5,0x8e,0x7d,0x95] : Buf) = NC4.Wire.header :=
      (encoded_size enc).2
    exact ((by decide : ([0xa5,0x8e,0x7d,0x95] : Buf) ≠ NC4.Wire.header) head).elim

/-! ## A compact witness for the existing publication checker

Only the LE32 and x10..25 comparison files can be omitted here. The
independent tagged counts, actual carrier, returns and ordered records
remain inputs. Exactness below is existential completion of the Lean
comparison. It is not evidence of a second measurement.
-/

structure Capture (D : Type) where
  labels : GuestPublication.Labels
  wire : Buf
  used : Bool
  attempts : List (Reservation.Attempt D)
  frames : List Buf
  counts : Buf
  carrier : Buf
  pipeline : HistoryRead.Pipeline
  adapterInput : Buf
  adapterReply : Buf
  core : Buf

def Capture.fill (y : Capture D) (v : Buf × Buf) : GuestPublication.Publication D :=
  ⟨y.labels,y.wire,y.used,y.attempts,y.frames,⟨v.1,v.2,y.counts,y.carrier⟩,
    y.pipeline,y.adapterInput,y.adapterReply,y.core⟩

def Capture.completion (y : Capture D) : Option (Buf × Buf) :=
  (recover y.wire).map fun z => (z.1.full,z.1.registers)

section Association
open V33.NativeRoute.Finalized (Provider)
open GuestPublication (Command Run Site)
variable {q : Command U} {s : Site} {m : Engine B K A} {rs : Journal}
  {provider : Provider} {y : Capture D} {v : Buf × Buf} {g : Run} {b : Bound U}
  {t : Reservation.Output D} {h : ReleaseStream.History}

private theorem full_validation
    (ok : GuestPublication.validate q s m rs provider (y.fill v) = some (g,b,t,h,r)) :
    ReleaseStream.validate y.wire (y.fill v).files (selection b).batch = some r ∧
    BudgetProjection.verify (selection b) (OuterSource.program b m) rs provider
      (GuestPublication.observe q s b (y.fill v)) = some (t,h,r) := by
  rw [GuestPublication.validate_exact] at ok
  obtain ⟨run,site,_,verified⟩ := GuestPublication.checks ok
  have fields : (selection b).batch = g.result.b := (GuestPublication.binding run site).fields
  obtain ⟨_,_,_,_,cpu,_⟩ := GuestPublication.joined ok
  have terminal := (HistoryRead.cpu_checked cpu).2.2.2.2.2.2.2
  rw [fields,BudgetProjection.verify_eq]
  exact ⟨(ReleaseStream.cpu_checked terminal).1,verified⟩

/-- No search over possible full inputs or a posteriori choice of a
return bank. Any passing completion equals the one computed from NC4. -/
theorem forced_completion
    (ok : GuestPublication.validate q s m rs provider (y.fill v) = some (g,b,t,h,r)) :
    y.completion = some v := by
  have yes := (ReleaseStream.validate_iff.mp (full_validation ok).1).1
  rw [Capture.completion,recover_iff.mpr yes]
  rfl

def observeJob (q : Command U) (s : Site) (m : Engine B K A)
    (rs : Journal) (provider : Provider) (y : Capture D) :=
  y.completion.bind fun z => GuestPublication.validate q s m rs provider (y.fill z)

theorem observeJob_iff :
    observeJob q s m rs provider y = some (g,b,t,h,r) ↔
      ∃ z, GuestPublication.validate q s m rs provider (y.fill z) = some (g,b,t,h,r) := by
  unfold observeJob
  constructor
  · intro ok
    obtain ⟨z,_,pass⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨z,pass⟩
  · rintro ⟨z,pass⟩
    exact Option.bind_eq_some_iff.mpr ⟨z,forced_completion pass,pass⟩

/-- Match the resolved switches and exporter arguments to the very
same selected command. The trusted identity here is an observation
from native_identity, not a digest inferred from the output. -/
def checkJob (x : Switches) (p : ExportArgs) (q : Command U) (s : Site)
    (m : Engine B K A) (rs : Journal) (provider : Provider) (y : Capture D) :=
  if route x = .audited ∧ x.id = q.id then
    (observeJob q s m rs provider y).filter fun z =>
      decide (p.profileResult = p.recursion ∧ p.recursion = List.ofFn key ∧
        p.statement = outputBytes (selection z.2.1).batch)
  else none

variable {x : Switches} {p : ExportArgs}

theorem checkJob_iff :
    checkJob x p q s m rs provider y = some (g,b,t,h,r) ↔
      (route x = .audited ∧ x.id = q.id) ∧ approved p (selection b) ∧
      ∃ z, GuestPublication.validate q s m rs provider (y.fill z) = some (g,b,t,h,r) := by
  unfold checkJob
  split
  · rename_i yes
    rw [Option.filter_eq_some_iff,decide_eq_true_eq,observeJob_iff]
    exact ⟨fun h => ⟨yes,h.2,h.1⟩,fun h => ⟨h.2.2,h.2.1⟩⟩
  · rename_i no
    exact ⟨(fun h => by cases h),fun h => (no h.1).elim⟩

/-- The inferred comparison is linked to the independently supplied
carrier and the exact active parent lookup. All attempted work remains
in the CPU sum. The first App call and the verified final artifact are
derived by the two existing driver theorems on the same validation. -/
theorem job_witness
    (ok : checkJob x p q s m rs provider y = some (g,b,t,h,r)) :
    opensPending (m.code []) = true ∧
    ReleaseDebits.journalCost rs = (y.attempts.map ReleaseDebits.attemptCost).sum ∧
    ReleaseDebits.journalCost rs ≤ ReleaseDebits.cpuLimit ∧
    ∃ z, y.completion = some z ∧
      admitWire p (selection b) y.wire = some ((y.fill z).files,r) ∧
      GuestPublication.validate q s m rs provider (y.fill z) = some (g,b,t,h,r) ∧
      (∃ pre product, FixedExecution.Reached (driver b.app m) pre ∧ .prove ∈ m.code pre ∧
        m.prove pre ⟨q.id,q.loaded,.unrolledFullUnsigned,g.guest.tape⟩ =
          some (product,some V33.Pinned.app)) ∧
      (∃ pre body, FixedExecution.Reached (driver b.app m) pre ∧ .verified ∈ m.code pre ∧
        m.verify pre ⟨q.id,q.loaded,body⟩ = true ∧
        (m.exportProof (some ⟨q.id,q.loaded,body⟩)).wire = y.wire) := by
  obtain ⟨_,profile,z,pass⟩ := checkJob_iff.mp ok
  obtain ⟨val,ver⟩ := full_validation pass
  have openStep := (necessary_path b m (Chronology.seen rs) (BudgetProjection.checked ver).2.2).1
  obtain ⟨bill,_,cap⟩ := ReleaseDebits.verified_cost ver
  refine ⟨openStep,bill,cap,z,forced_completion pass,?_,pass,?_,?_⟩
  · have run := pass
    rw [GuestPublication.validate_exact] at run
    obtain ⟨read,site,_,_⟩ := GuestPublication.checks run
    have link := GuestPublication.binding read site
    obtain ⟨_,_,_,_,_,active,entry,_⟩ := GuestPublication.settlement run
    have tag := (ReleaseReadback.layout
      (ReleaseStream.inspect_stream (bits := 32) le_rfl (fun _ => 0) val).1).2.1
    apply (admitWire_iff p (selection b)).mpr
    refine ⟨profile,val,(registration (selection b) val).mpr ?_⟩
    rw [tag]
    change b.site.ctx.active = true ∧ V33.NativeRoute.readAt b.site.db (prior b.site.ctx)
      (typed (receiptId (V33.NativeRoute.Finalized.guestBatch b.site.old b.site.pending))) = some true
    rw [link.database,link.context,link.fields]
    exact ⟨active,entry⟩
  · obtain ⟨_,a,_,prod,_,reach,_,_,cmd,got,_⟩ := GuestPublication.application pass
    exact ⟨a,prod,reach,cmd,got⟩
  · obtain ⟨_,a,_,body,_,reach,_,_,cmd,got,out⟩ := GuestPublication.artifact pass
    exact ⟨a,body,reach,cmd,got,out⟩

/-- The meter and ordered attempts bound a real successful history.
Five programs and 54 components are ceilings, not assumed totals.
The actual wire rules out the tiny-program premise at this same job. -/
theorem job_inventory (ok : checkJob x p q s m rs provider y = some (g,b,t,h,r)) :
    ¬ ReleaseCoverageCount.Tiny (OuterSource.program b m) ∧
    y.wire = (FixedInputs.finish (selection b) (OuterSource.program b m)
      (Chronology.seen rs)).wire ∧
    ReturnBridge.totalsOf r.a.meter = some t.final ∧
    Reservation.jobs y.attempts = r.components ∧ r.components ≤ 54 ∧
    t.layers.length = r.rounds + 3 ∧ r.rounds + 3 ≤ 5 ∧
    (r.rounds = 1 ∨ r.rounds = 2) ∧
    ReleaseDebits.journalCost rs =
      WorkStops.CPU.allowance workers r.components r.components (r.rounds + 3) := by
  obtain ⟨_,_,z,pass⟩ := checkJob_iff.mp ok
  obtain ⟨val,ver⟩ := full_validation pass
  rw [GuestPublication.validate_exact] at pass
  obtain ⟨wire,_,_,_,cpu,_⟩ := GuestPublication.joined pass
  obtain ⟨_,total,jobs,cap,limit,_,layers,rounds,_⟩ := HistoryRead.reserved cpu
  have eq : (FixedInputs.finish (selection b) (OuterSource.program b m)
      (Chronology.seen rs)).wire = y.wire := wire
  refine ⟨?_,eq.symm,total,jobs,cap,layers,limit,rounds,(ReleaseDebits.verified_cost ver).2.1⟩
  apply genuine_size (selection b) (OuterSource.program b m) (Chronology.seen rs)
    (f := (y.fill z).files) (r := r)
  rw [eq]
  exact (ReleaseStream.validate_iff.mp val).1

/-- Neither documented recipe can pass the joint publication test,
even if the files and selected engine are supplied separately. -/
theorem job_route (ok : checkJob x p q s m rs provider y = some (g,b,t,h,r)) :
    route x = .audited ∧ x.id = q.id ∧ x.id ≠ 0 := by
  obtain ⟨⟨audit,id⟩,_,z,pass⟩ := checkJob_iff.mp ok
  rw [GuestPublication.validate_exact] at pass
  obtain ⟨run,site,_⟩ := GuestPublication.checks pass
  refine ⟨audit,id,fun hz => ?_⟩
  rw [zero_site q g s run (id.symm.trans hz)] at site
  cases site

/-- Match both published IDs and the base cycle count to this command.
The guest run, loaded image and App tape come from the selected replay,
independently of the statement requested from the exporter. -/
theorem job_selection (ok : checkJob x p q s m rs provider y = some (g,b,t,h,r)) :
    b.app = ⟨q.scope,q.config,x.id,q.loaded,g.guest.tape⟩ ∧
    x.id = b.site.pending.number ∧ y.labels.proofId = x.id ∧
    y.labels.workId = x.id ∧ y.labels.programCycles.toNat = g.cycles ∧
    (selection b).batch = g.result.b ∧ p.statement = outputBytes g.result.b ∧
    GuestInput.runs b.guest (regs (outputStatement (selection b).batch)) := by
  obtain ⟨⟨_,id⟩,profile,z,pass⟩ := checkJob_iff.mp ok
  rw [GuestPublication.validate_exact] at pass
  obtain ⟨run,site,pub,_⟩ := GuestPublication.checks pass
  have app := (GuestPublication.binding run site).app
  obtain ⟨batch,_,_,executed,_⟩ := GuestPublication.selected run site
  obtain ⟨labels,_⟩ := GuestPublication.published pub
  obtain ⟨proof,work,cycles⟩ := of_decide_eq_true labels
  have number := b.number
  rw [app] at number
  rw [id]
  exact ⟨app,number,proof,work,cycles,batch,
    profile.2.2.trans (congrArg outputBytes batch),executed⟩

/-- The genuine admission already supplies registration. If the
*same* program also has a probe-only noncandidate and its actual
no-body export fails, the transfer floor still applies. No Control
program, observed frequency, or successful-only sample is used. -/
theorem job_probe_floor
    (ok : checkJob x p q s m rs provider y = some (g,b,t,h,r))
    (a : Assignment) (bits : Nat) (fallback : Adapter.Reader)
    (search : ReleaseSymbolic.Search) (stop : Seen Request)
    (reached : ReleaseSymbolic.explore b m search = some stop)
    (failed : FixedInputs.status (selection b) (OuterSource.program b m) stop ≠ .candidate)
    (refused : ReleaseCoverageCount.acceptsBody b m bits fallback none = false) :
    let z := LocalPrices.transferTags (selection b) (OuterSource.program b m) a bits fallback
    2^192 ≤ z.card ∧ 2^177 ≤ ReceiptCoverage.tagUnits z.card ∧
      ∀ paid : Finset ReleaseDebits.Code, 2^192 - paid.card ≤ (ReleaseDebits.missing z paid).card := by
  obtain ⟨_,_,_,_,_,wire,_⟩ := job_witness ok
  have reg := ((admitWire_iff p (selection b)).mp wire).2.2
  apply ReleaseSymbolic.transfer_floor b m bits fallback a reg search stop reached
  rw [(ReleaseCoverageCount.none_iff b m stop).mpr failed,refused]
  exact Bool.false_ne_true

end Association

/-! ## What successful exports cannot measure

The CLI consumes a ProofArtifact, while the model's exportProof is
total on Option Artifact. The following result concerns information
content only. It neither registers an engine nor installs any fallback.
Even the restriction to *every* actual artifact cannot determine this
bit from the successful inputs of the function alone. The extra input
required is the behavior at none, or a proof that the relevant stops
cannot use it. A missing file is never interpreted as an empty wire.
-/

theorem no_failure_inference (m : Engine B K A) (p : ExportArgs)
    (i : FixedInputs.Selection W) (ok : admitWire p i w = some (f,r))
    {bits : Nat} (width : 32 ≤ bits) (fallback : Adapter.Reader) :
    ¬ ∃ verdict : Bool, ∀ fn : Option (FixedExecution.Artifact B) → FixedInputs.ProofData K,
      (∀ x, fn (some x) = m.exportProof (some x)) →
      (verdict = true ↔ V33.NativeRoute.Release.output bits fallback (fn none).wire =
        some (queryBytes i.batch)) := by
  rintro ⟨verdict,determined⟩
  let fillAt (buf : Buf) (arg : Option (FixedExecution.Artifact B)) : FixedInputs.ProofData K :=
    match arg with
    | some x => m.exportProof (some x)
    | none => { m.exportProof none with wire := buf }
  have good := (admitted_bytes p i width fallback ok).2.2.1
  have yes : verdict = true := (determined (fillAt w) (fun _ => rfl)).mpr good
  have no := ReleaseCoverageCount.short_output fallback width [] (by decide) (queryBytes i.batch)
  exact no ((determined (fillAt []) (fun _ => rfl)).mp yes)

/-! ## Per-coin feasibility on the unmodified census

A lack of a file in this Git tree is not a negative observation about
a particular deployment coin. The following functions use the capture
and result already present at each original index. -/

section Population

variable (d : Inputs C T U B K A D)
local notation "job" => d.boundAt
local notation "eng" => d.engineAt

/-- The first necessary transition and the high register bytes alone.
The ongoing, failed or missing CPU capture remains at its own index. -/
def feasible (c : C) : Bool :=
  opensPending ((eng c).code []) &&
    match (d.obs c).capture with
    | none => false
    | some o => decide (o.files.registers.drop 32 = List.ofFn key)

theorem cpu_requires (c : C) (cpu : ReleaseCensus.cpuAt d c = true) :
    feasible d c = true := by
  have live := (ReleaseCensus.cpu_at d c).mp cpu
  obtain ⟨_,_,o,v,found,ok,_⟩ := BudgetProjection.replay_stop d.family d.obs c live
  have needed := (necessary_path (job c) (eng c) (Chronology.seen (d.obs c).journal)
    (BudgetProjection.checked ok).2.2).1
  have high := release_high (BudgetProjection.registered ok)
  rw [feasible,found]
  exact Bool.and_eq_true_iff.mpr ⟨needed,decide_eq_true high⟩

theorem historical_infeasible (c : C) (o : HistoryRead.Observation D)
    (found : (d.obs c).capture = some o) (bank : o.files.registers = ercRegisters) :
    feasible d c = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rw [feasible,found] at yes
  have high : o.files.registers.drop 32 = List.ofFn key :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2
  rw [bank] at high
  exact historical_mismatch high

def flagged (cs : Finset C) :=
  cs.filter fun c => feasible d c = false ∧ (d.result c).isSome = true

variable [DecidableEq U] (study : Study C) (cs : Finset C) (valid : Digest → Prop)

theorem review_infeasible (c : C) (off : feasible d c = false) :
    ReleaseCensus.review d c = (d.result c).isSome := by
  have no : ReleaseCensus.cpuAt d c = false := Bool.eq_false_iff.mpr fun yes =>
    Bool.false_ne_true (off.symm.trans (cpu_requires d c yes))
  simp [ReleaseCensus.review,no]

theorem contained : flagged d cs ⊆ ReleaseCensus.faults d cs := by
  intro c hc
  obtain ⟨mem,off,pos⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨mem,(review_infeasible d c off).trans pos⟩

theorem small_exclusion (width : 32 ≤ d.bits) (small : cs.card ≤ 2^144)
    (bad : (flagged d cs).Nonempty) : ¬ Target d study cs valid := by
  intro paid
  obtain ⟨c,hc⟩ := bad
  have mem := contained d cs hc
  rw [ReleaseCensus.small_population d study cs valid width small paid] at mem
  simp at mem

/-- Even one flagged position leaves no room at this boundary for a
second review, whether or not that second review was predictable here. -/
theorem boundary_145 (width : 32 ≤ d.bits) (n : cs.card = 2^145)
    (bad : (flagged d cs).Nonempty) :
    Target d study cs valid ↔ (ReleaseCensus.faults d cs).card = 1 ∧
      ReleaseCoverageCount.debit d.family valid cs study.choices d.bits d.fallback ≤
        11637383071994478591 := by
  constructor
  · intro paid
    have lower := (Finset.card_pos.mpr bad).trans_le (Finset.card_le_card (contained d cs))
    have one : (ReleaseCensus.faults d cs).card = 1 := by
      by_contra ne
      have two : 2 ≤ (ReleaseCensus.faults d cs).card := by omega
      have fits := (ReleaseCensus.target_eq d study cs valid width).mp paid
      rw [n] at fits
      have impossible : ReceiptCoverage.countsFit (2^145) 2 0 :=
        ReceiptCoverage.countsFit_mono two (Nat.zero_le _) fits
      have ok := (ReleaseCensus.within_iff (2^145) 2 0).mpr ⟨by decide,impossible⟩
      rw [ReleaseCensus.within,ReleaseCensus.boundaries.2.2.1] at ok
      exact Bool.false_ne_true ok
    exact ⟨one,(ReleaseCensus.one_145 d study cs valid width n one).mp paid⟩
  · rintro ⟨one,cap⟩
    exact (ReleaseCensus.one_145 d study cs valid width n one).mpr cap

/-- A transfer obstruction for any registered program failing the
initial transition and the no-body comparison. Unlike a review, this
test does not depend on whether a report was delivered. -/
theorem idle_exclusion (width : 32 ≤ d.bits) (c : C) (hc : c ∈ cs)
    (off : opensPending ((eng c).code []) = false)
    (bad : idleTransfer (job c) (eng c) d.bits d.fallback = true) :
    ¬ Target d study cs valid := by
  intro paid
  have bound := (ReleaseCoverageCount.affordable d.family valid cs study.choices
    d.bits d.fallback _ ((ReleaseCensus.target_eq d study cs valid width).mp paid) c hc).1
  have small := Nat.lt_of_le_of_lt bound
    (show MeasuredBudget.publicRoom * 32768 < 2^224 by decide +kernel)
  have lt := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) small
  have exactSize := (idle_counts (job c) (eng c) (study.choices c) d.bits d.fallback
    valid off).2.2
  rw [ite_eq_left bad] at exactSize
  exact (Nat.ne_of_lt lt) exactSize

end Population

/-
Evidence boundary at the named revision

1. The release registry is reproducible from v33-programs.json, with
   check.py's exact indent=2 reserialization. For Standard Unified,
   pipeline_registrations uses App (UnrolledFullUnsigned), Unrolled
   (UnrolledReduced), Bridge and Unified (both Unified, distinct
   program hashes). The last repeats until one machine and one
   delegation proof. NativeChain.trusted, NativeProgram.flatten and
   NativeRegistered.registered fix the four occupied and four blank
   slots. The profile check alone does not authenticate which file,
   ROMs or binary were used. check.py read_guest, check_programs and
   inspect_program.lean main also need the unpadded fe795895 guest.
   The two examples/zksync_os files fail the supplied guest SHA tests.

2. The settlement example can export an ordinary proof. It bypasses
   the exclusive marker. In the inventory example at the cited pin the CLI default ID
   is zero. For joint admission one needs the real successor ID in the
   audited invocation, an assigned protected scope including failed
   callers, the resolved CPU/configuration, loaded guest bytes, decoded
   tape and budget, and independently selected old and pending records,
   parent context and database. The first absent physical observation
   on the ordinary branch is the successful exclusive marker creation
   assumed by initial. Inside that model the first progress event is
   pending, before load, non-nested entry and the App dispatch.

3. After successful final sync only, complete/proof.json is a possible
   read_artifact input. Bind that exact file and the guest to the
   separate export with the independently sourced statement, registry
   and expected recursion. Retain actual exit and storage events even
   on failure or after a visible rename. At wire level recover needs
   only NC4. admitWire additionally consumes the profile and selection
   observations. At publication level checkJob requires the guest
   command and site, provider, original journal, labels, scope state,
   attempts, frames, tagged counts, pipeline, carrier, adapter bytes,
   Core return and sidecar. Neither computed files nor an archive
   replace an independently required observation. Keep both original
   files as well whenever the claim concerns their physical custody.

4. The source provides no serialization of a complete FixedExecution.Engine
   in the CLI export. Bind the actual code, scheduler, book, rows,
   stage handlers, verify, inventory, history, extra and export functions
   on every prefix independently of the realized result. Preserve the
   original observations and results, including missing or rejected
   evidence, interrupted jobs, repetitions and discarded work. A positive
   job does not establish coverage or admission of projected roots for
   other stops. The unchanged census still requires all three charges,
   independent review, original population and external correspondence.
   No fixed-hash or general QROM conclusion follows from ideal tables.

Read-only source and byte checks. Run the following block as a shell
command. It reads Git objects, parses literal Python data and checks
known encodings. It does not execute the repository's Python or Rust,
run a verifier, infer an archive return from raw low registers or
prove the absence of private exports under other names. See also
docs/native_ext6.md 121–138, docs/native_ext6_erc320.json profiles.FF09
and cs_formal_verification/syscoin/archive_work.py PIN.

python3 -IB - <<'PY'
import ast, hashlib, json, re, struct, subprocess
h = '4ae222a9445607ef8233163b791ad52c42edc189'
def git(*args):
    return subprocess.check_output(['git', *args])
def get(path):
    return git('show', h + ':' + path)
def sha(b):
    return hashlib.sha256(b).hexdigest()
s = 'cs_formal_verification/syscoin/'
def literal(file, name):
    for n in ast.parse(get(s + file)).body:
        if isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', '') == name:
            return ast.literal_eval(n.value)
    raise KeyError(name)
roles = literal('trusted_programs.py', 'ROLES')
data = json.loads(get(s + 'v33-programs.json'))
registry = json.dumps(data, indent=2).encode()
assert sha(registry) == literal('trusted_programs.py', 'EXPECTED')
assert (data['schema_version'], data['inner_blake2s_rounds'],
        data['soundness_mode']) == (2, 10, 'EthproofsSoundnessCalc')
assert bytes(data['program_hash']).hex() == roles['App'][0]
programs = {bytes(p['program_hash']).hex():p for p in data['programs']}
assert len(programs) == len(data['programs']) == len(roles) == 4
lean = get(s + 'proofs/NativeProgram.lean').decode()
digest = {}
for role, (identifier, machine, pc, tags) in roles.items():
    p = programs[identifier]
    assert (p['machine'], p['exit_pc']) == (machine, pc)
    assert set(p['setups']) == set(map(str, tags))
    blocks = struct.pack('<16I', pc, *([0]*15))
    for t in tags:
        rows = p['setups'][str(t)]['setup_caps']['cap']
        assert len(rows) == 16
        blocks += b''.join(struct.pack('<8I', *row) for row in rows)
    d = digest[role] = struct.pack('<8I', *p['end_params'])
    assert hashlib.blake2s(blocks).digest() == d
    arr = lean.split('def ' + role.lower() + ' : Digest :=')[1].split(']')[0]
    assert struct.pack('<8I', *(int(x,16) for x in re.findall('0x[0-9a-f]+',arr))) == d
key = re.search(rb'be 32 0x([a-f0-9]{64})',
                get(s+'proofs/GuestKeccak.lean').split(b'def key : Hash :=')[1])[1].decode()
image = (digest['App'] + digest['Unrolled'] + bytes(32) + digest['Bridge'] +
         digest['Unified'] + bytes(96))
assert hashlib.blake2s(image).hexdigest() == key
pins = json.loads(get(s + 'source_hashes.json'))
for role, (stem, size, offset, address, length) in literal('check.py','ROM_LAYOUTS').items():
    path = ('tools/gkr_verifier/full_statement_verifiers/ethproofs_soundcalc/' +
            'fsv_' + stem + '_layer_sec_152_blake2_with_compression.elf')
    elf = get(path)
    assert sha(elf) == pins[path]
    print(role, 'ELF matches pin', len(elf))
fixture = get('fixtures/native/erc20_320.le32')
assert sha(fixture) == literal('archive_work.py','PIN')
assert fixture[:4].hex() == 'a58e7d95'
rs = get('full_statement_verifier/tests/common/miri_stream.rs')
bank = rs.split(b'pub const ERC20:')[1].split(b');')[0]
assert b'[0, 2, 0, 0xe601_0363]' in bank
raw = struct.pack('<16I', *(int(x,16) for x in re.findall(rb'0x[0-9a-f]{8}',bank)))
arch = json.loads(get('docs/native_ext6_erc320.json'))['profiles']['FF09']
assert raw[32:].hex() == arch['recursion'][2:] != key
print('registry', sha(registry), 'release', key)
print('archive', len(fixture), sha(fixture), raw.hex())
for file, expected in literal('check.py','GUEST').items():
    supplied = sha(get('examples/zksync_os/' + file))
    print(file, supplied, 'matches guest pin', supplied == expected)
names = git('ls-tree','-r','--name-only',h).decode().splitlines()
print('candidate names', [n for n in names if n.lower().endswith('.nc4') or
       n.split('/')[-1] in ('trusted.json','proof.json','proof.zlib','work.json')])
PY
-/

#print axioms Switches
#print axioms Switches.id
#print axioms Route
#print axioms route
#print axioms settlementCLI
#print axioms inventoryCLI
#print axioms recipes
#print axioms start
#print axioms start_iff
#print axioms successor_start
#print axioms zero_id
#print axioms documented
#print axioms first_request
#print axioms zero_site
#print axioms meterWords
#print axioms meter_back
#print axioms deriveFiles
#print axioms compareAt
#print axioms compare_exact
#print axioms recover
#print axioms files_ext
#print axioms canonical
#print axioms recover_iff
#print axioms unique_files
#print axioms unique_wire
#print axioms ExportArgs
#print axioms approved
#print axioms admitWire
#print axioms validated
#print axioms registration
#print axioms admitWire_iff
#print axioms admitted_bytes
#print axioms admitted_profile
#print axioms opensPending
#print axioms Dormant
#print axioms sealed_state
#print axioms no_open
#print axioms inactive_view
#print axioms before_dispatch
#print axioms necessary_path
#print axioms constant_stop
#print axioms idleTransfer
#print axioms no_logs
#print axioms idle_counts
#print axioms idle_units
#print axioms encoded_size
#print axioms control_four
#print axioms not_control
#print axioms genuine_size
#print axioms ercRegisters
#print axioms ercMeter
#print axioms historical_values
#print axioms historical_mismatch
#print axioms historical_profile
#print axioms release_high
#print axioms other_bank
#print axioms historical_rejected
#print axioms historical_full
#print axioms raw_prefix
#print axioms Capture
#print axioms Capture.fill
#print axioms Capture.completion
#print axioms full_validation
#print axioms forced_completion
#print axioms observeJob
#print axioms observeJob_iff
#print axioms checkJob
#print axioms checkJob_iff
#print axioms job_witness
#print axioms job_inventory
#print axioms job_route
#print axioms job_selection
#print axioms job_probe_floor
#print axioms no_failure_inference
#print axioms feasible
#print axioms cpu_requires
#print axioms historical_infeasible
#print axioms flagged
#print axioms review_infeasible
#print axioms contained
#print axioms small_exclusion
#print axioms boundary_145
#print axioms idle_exclusion

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseBinding
