import NativeWorkObservationWire
import NativeWorkEventWire

/-!
Public observe_packets test in transcript/tests/pow_audit.rs, round12.
The seed is supplied literally and the work width is 9. The worker runs
the serial loop from transcript/src/pow.rs twice, with a caught failing
verification in between. After a winning verification the search returns
the advanced seed. There is no challenge-buffer draw in this test.

Keep the FF09 validation surface intact. The negative result below is
about the type of work this test exercises. The positive results check
the recorded execution directly at its stated width, without selecting
a fictitious protocol kind, hashing a fabricated source or adding a draw.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.WorkerSample
open Observed ObservationWire.Sample
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte)
open Worker (Key Binding)
open Worker.RecordedRun (Input)
open Blocks.Concrete
attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Statement.hash

variable {J K : Type} {st ev obs : List Byte} {det : Bool} {hs : List (Hint J)}
  {fs : List (Frame J)}

/-- The two checked decoders agree on the complete public fixture. -/
theorem wires :
    checkFiles EventWire.decode startBytes EventWire.Tests.bytes bytes = true :=
  checkFiles_iff.mpr ⟨rfl,EventWire.Tests.sample.2.1,rfl⟩

theorem width_gap (src : HashRead.Source) : src.width ≠ 9 := by
  cases src with
  | lookup k _ _ => simp only [HashRead.Source.width]; cases k <;> decide +kernel
  | memory => exact (by decide : Statement.workBits ≠ 9)

/-- No choice of job metadata, scheduler flag or key type can turn the
first row of this fixture into a completed R7 protocol launch. -/
theorem validate_none [DecidableEq J] (det : Bool) (hs : List (Hint J)) :
    Observed.validate det hs ObservationWire.Sample.trace = none := by
  cases ok : Observed.validate det hs ObservationWire.Sample.trace with
  | none => rfl
  | some fs =>
    have done := ObservationWire.replay_iff.mpr ⟨assembled.1,ok⟩
    obtain ⟨_,run⟩ := ObservationWire.joined done
    obtain ⟨i,b,j,os,xs,h⟩ := StartWire.matched run (k := 0) (by decide +kernel)
    have valid := (RepeatReads.finished (Job.checked h.checked)).1.launch
    have width : j.l.bits = 9 := congrArg StartRow.bits (Option.some.inj h.row).symm
    exact (width_gap j.l.src (valid.width.symm.trans width)).elim

theorem remaining [DecidableEq J] (ok : checkFiles EventWire.decode st ev obs = true)
    (det : Bool) (hs : List (Hint J)) :
    EventWire.decode ev = some events ∧
    ObservationWire.capture st events obs = some ObservationWire.Sample.trace ∧
    ObservationWire.replay det hs st events obs = none := by
  obtain ⟨evs,cap,_⟩ := ObservationWire.Sample.remaining (det := det) (hs := hs) (fs := []) ok
  refine ⟨evs,cap,?_⟩
  cases h : ObservationWire.replay det hs st events obs with
  | none => rfl
  | some p =>
    obtain ⟨t,xs⟩ := p
    obtain ⟨log,valid⟩ := ObservationWire.replay_iff.mp h
    rw [cap] at log
    cases Option.some.inj log
    rw [validate_none] at valid
    contradiction

/-- Literal eight-word input, as distinct from a source-message hash. -/
def inputSeed : HashRead.Block := ![0,1,2,3,4,5,6,7]

def winner : FinalizeRead.Row :=
  ⟨inputSeed,113,0,9,![4966040,1954189278,2753776321,2479745430,
    3342217874,2016955514,954415533,3308926237]⟩

def failure : FinalizeRead.Row :=
  ⟨inputSeed,0,0,9,![2339140275,604961650,2089503491,11254992,
    1220211231,3975477806,688527863,1899554076]⟩

def failedVisit : RepeatReads.Visit := ⟨⟨.verifier,0,true,none⟩,failure⟩

/-- A projection used to exercise the existing non-header checkers.
All claims for this projection quantify over the source. -/
def fields (src : HashRead.Source) : ProbePacket.Launch := ⟨src,inputSeed,9,1⟩

theorem no_header (src : HashRead.Source) : ProbePacket.header (fields src) = false := by
  cases h : ProbePacket.header (fields src) with
  | false => rfl
  | true => exact (width_gap src (ProbePacket.header_iff _ |>.mp h).width.symm).elim

def verifyValue (r : FinalizeRead.Row) : Bool :=
  ReadCheck.block r.output (Blake.hashes.hash (List.ofFn r.seed ++ [r.lo,r.hi])).get

theorem digests :
    verifyValue winner = true ∧ verifyValue failure = true ∧
    winner.passed = true ∧ failure.passed = false := by
  decide +kernel


def literal : RetainedEpilogue.Unified.Seed := ⟨#[0,1,2,3,4,5,6,7]⟩

def work (i : Nat) : RetainedEpilogue.Unified.Seed :=
  Statement.workSeed literal (BitVec.ofNat 32 i) (BitVec.ofNat 32 (i / 2^32))

def computed (i : Nat) : Word := work i 0

-- Each kernel invocation evaluates six candidates so it can release
-- intermediate hash states before evaluating the next group.
private theorem group0 :
    (raw.drop 0).take 6 = (List.range' 0 6).map computed := by decide +kernel

private theorem group6 :
    (raw.drop 6).take 6 = (List.range' 6 6).map computed := by decide +kernel

private theorem group12 :
    (raw.drop 12).take 6 = (List.range' 12 6).map computed := by decide +kernel

private theorem group18 :
    (raw.drop 18).take 6 = (List.range' 18 6).map computed := by decide +kernel

private theorem group24 :
    (raw.drop 24).take 6 = (List.range' 24 6).map computed := by decide +kernel

private theorem group30 :
    (raw.drop 30).take 6 = (List.range' 30 6).map computed := by decide +kernel

private theorem group36 :
    (raw.drop 36).take 6 = (List.range' 36 6).map computed := by decide +kernel

private theorem group42 :
    (raw.drop 42).take 6 = (List.range' 42 6).map computed := by decide +kernel

private theorem group48 :
    (raw.drop 48).take 6 = (List.range' 48 6).map computed := by decide +kernel

private theorem group54 :
    (raw.drop 54).take 6 = (List.range' 54 6).map computed := by decide +kernel

private theorem group60 :
    (raw.drop 60).take 6 = (List.range' 60 6).map computed := by decide +kernel

private theorem group66 :
    (raw.drop 66).take 6 = (List.range' 66 6).map computed := by decide +kernel

private theorem group72 :
    (raw.drop 72).take 6 = (List.range' 72 6).map computed := by decide +kernel

private theorem group78 :
    (raw.drop 78).take 6 = (List.range' 78 6).map computed := by decide +kernel

private theorem group84 :
    (raw.drop 84).take 6 = (List.range' 84 6).map computed := by decide +kernel

private theorem group90 :
    (raw.drop 90).take 6 = (List.range' 90 6).map computed := by decide +kernel

private theorem group96 :
    (raw.drop 96).take 6 = (List.range' 96 6).map computed := by decide +kernel

private theorem group102 :
    (raw.drop 102).take 6 = (List.range' 102 6).map computed := by decide +kernel

private theorem group108 :
    (raw.drop 108).take 6 = (List.range' 108 6).map computed := by decide +kernel

theorem words_exact : raw = (List.range 114).map computed := by
  have split : List.range 114 =
      List.range' 0 6 ++
      List.range' 6 6 ++
      List.range' 12 6 ++
      List.range' 18 6 ++
      List.range' 24 6 ++
      List.range' 30 6 ++
      List.range' 36 6 ++
      List.range' 42 6 ++
      List.range' 48 6 ++
      List.range' 54 6 ++
      List.range' 60 6 ++
      List.range' 66 6 ++
      List.range' 72 6 ++
      List.range' 78 6 ++
      List.range' 84 6 ++
      List.range' 90 6 ++
      List.range' 96 6 ++
      List.range' 102 6 ++
      List.range' 108 6 := by decide +kernel
  rw [split]
  simp only [List.map_append,← group0,
    ← group6,
    ← group12,
    ← group18,
    ← group24,
    ← group30,
    ← group36,
    ← group42,
    ← group48,
    ← group54,
    ← group60,
    ← group66,
    ← group72,
    ← group78,
    ← group84,
    ← group90,
    ← group96,
    ← group102,
    ← group108]
  decide +kernel


/-- Parsing verification rows does not require the protocol header. The
host sites are the rechecks done by finalize_pow_result. Neither host
invocation asks for a separate challenge draw. -/
def host : RepeatReads.Visit := ⟨⟨.host,113,false,none⟩,winner⟩

def visits : List RepeatReads.Visit := [host,failedVisit,host]

def verificationBytes : List Byte := NC4.Sparse.bytesOf (
  seed ++ [113,0,9] ++ winning ++ seed ++ [0,0,9] ++ rejected ++
  seed ++ [113,0,9] ++ winning)

theorem verification_rows :
    RepeatReads.parse [host.call,failedVisit.call,host.call] verificationBytes = some visits ∧
    visits.map (fun v => v.row.passed) = [true,false,true] ∧
    visits.map (fun v => v.call.draw.isSome) = [false,false,false] := by
  exact ⟨(RepeatReads.parse_iff _ _ _).mpr ⟨rfl,by decide +kernel⟩,by decide +kernel,rfl⟩

theorem checked_value {r : FinalizeRead.Row} (src : HashRead.Source)
    (h : verifyValue r = true) :
    HashRead.Reading.Checked (r.args (fields src)) r.verify := by
  rw [verifyValue,ReadCheck.block,decide_eq_true_eq,List.ofFn_inj] at h
  exact ⟨h,rfl⟩

theorem visit_checks (src : HashRead.Source) :
    FinalizeRead.check (fields src) 113 winner = true ∧
    FinalizeRead.check (fields src) 0 failure = true ∧
    visits.all (RepeatReads.Visit.check (fields src) [114]) = true ∧
    failedVisit.call.draw = none := by
  have v : FinalizeRead.check (fields src) 113 winner = true := by
    rw [FinalizeRead.check,Bool.and_eq_true]
    exact ⟨rfl,(ReadCheck.reading_iff _ _).mpr (checked_value src digests.1)⟩
  have u : FinalizeRead.check (fields src) 0 failure = true := by
    rw [FinalizeRead.check,Bool.and_eq_true]
    exact ⟨rfl,(ReadCheck.reading_iff _ _).mpr (checked_value src digests.2.1)⟩
  refine ⟨v,u,?_,rfl⟩
  have a : host.check (fields src) [114] = true := by
    change (NativeWorkSchedule.issued [114] 113 && FinalizeRead.check (fields src) 113 winner &&
      true) = true
    rw [v]; decide +kernel
  have b : failedVisit.check (fields src) [114] = true := by
    change (NativeWorkSchedule.issued [114] 0 && FinalizeRead.check (fields src) 0 failure &&
      true) = true
    rw [u]; decide +kernel
  simp only [visits,List.all_cons,a,b,List.all_nil,Bool.and_true]


/-- Hash computation is shared only in the proof. The event and worker
projections retain both physical occurrences of every packet. -/
theorem word_at (i : Nat) (h : i < 114) : raw[i]? = some (computed i) := by
  rw [words_exact,List.getElem?_map,List.getElem?_range h]
  rfl

theorem passes_at (i : Nat) (h : i < 114) :
    HashRead.passes (computed i) 9 = decide (i = 113) := by
  have table : ∀ n : Fin 114, (raw[n.val]?).map (fun w => HashRead.passes w 9) =
      some (decide (n.val = 113)) := by decide +kernel
  have hit := table ⟨i,h⟩
  change (raw[i]?).map _ = _ at hit
  rw [word_at i h] at hit
  exact Option.some.inj hit

/-- Serial first-hit loop, with the remaining number of candidates as
fuel. The actual Rust exclusive endpoint is 2^64 - 2. -/
def search : Nat → Nat → Option Nat
  | 0,_ => none
  | fuel+1,i =>
    if HashRead.passes (computed i) 9 then some i else search fuel (i+1)

theorem search_exact (fuel i : Nat) (le : i ≤ 113) :
    search fuel i = if 113 < i+fuel then some 113 else none := by
  induction fuel generalizing i with
  | zero => rw [search,ite_eq_right (by omega)]
  | succ n ih =>
    rw [search,passes_at i (by omega)]
    simp only [decide_eq_true_eq]
    by_cases hi : i = 113
    · rw [ite_eq_left hi,ite_eq_left (by omega),hi]
    · rw [ite_eq_right hi,ih (i+1) (by omega),show i+1+n = i+(n+1) by omega]

theorem stop :
    search NativeWorkSchedule.limit 0 = some 113 ∧
    search 114 0 = some 113 ∧ search 113 0 = none := by
  rw [search_exact _ _ (by decide),search_exact _ _ (by decide),search_exact _ _ (by decide)]
  decide +kernel

/-- The pre-assertion digest survives an unwind. Only a successful
verification returns an advanced seed. -/
def verify (n : Nat) : Words × Option Words :=
  let digest := work n
  let lanes := List.ofFn digest.get
  (lanes,if HashRead.passes (digest 0) 9 then some lanes else none)

theorem outputs : verify 113 = (winning,some winning) ∧ verify 0 = (rejected,none) := by
  have win : List.ofFn (work 113).get = winning := by
    have h := digests.1
    rw [verifyValue,ReadCheck.block,decide_eq_true_eq] at h
    exact h.symm
  have fail : List.ofFn (work 0).get = rejected := by
    have h := digests.2.1
    rw [verifyValue,ReadCheck.block,decide_eq_true_eq] at h
    exact h.symm
  change (List.ofFn (work 113).get,if HashRead.passes (computed 113) 9 then
      some (List.ofFn (work 113).get) else none) = _ ∧
    (List.ofFn (work 0).get,if HashRead.passes (computed 0) 9 then
      some (List.ofFn (work 0).get) else none) = _
  rw [win,fail,passes_at _ (by decide),passes_at _ (by decide)]
  exact ⟨rfl,rfl⟩


/-- Check every recorded issue with the existing probe checker (the
worker count, ordinal, scheduled nonce, recomputed word and pass flag).
Its independent source-header test is addressed by no_header above. -/
theorem candidate (src : HashRead.Source) (i : Nat) (hi : i < 114) :
    ProbePacket.check (fields src) 0 i (packet i (computed i)) = true := by
  have small : i < 2^32 := by omega
  have low : (BitVec.ofNat 32 i).toNat = i := Nat.mod_eq_of_lt small
  have high : i / 2^32 = 0 := Nat.div_eq_of_lt small
  have root : computed i = ((packet i (computed i)).args (fields src)).root 0 := by
    unfold computed work
    rw [high]
    rfl
  simp only [ProbePacket.check,Bool.and_eq_true,decide_eq_true_eq,ReadCheck.reading_iff]
  refine ⟨⟨⟨⟨rfl,by exact Nat.zero_lt_one⟩,?_⟩,?_⟩,root,?_⟩
  · change i < NativeWorkSchedule.limit
    unfold NativeWorkSchedule.limit
    omega
  · change (BitVec.ofNat 32 i).toNat + 0 * 2^32 = NativeWorkSchedule.nonce 1 0 i
    rw [low,Worker.serial_index,Nat.zero_mul,Nat.add_zero]
  · change (i == 113) = HashRead.passes (computed i) 9
    rw [passes_at i hi]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]

theorem both_packets (src : HashRead.Source) (i : Nat) (hi : i < 114) :
    ∃ p, (packets (body observations.tail))[i]? = some p ∧
      (packets (body (observations.drop 235)))[i]? = some p ∧
      ProbePacket.check (fields src) 0 i p = true := by
  have facts : ∀ j : Fin 114, (packets (body observations.tail))[j.val]? =
      (raw[j.val]?).map (packet j.val) := by decide +kernel
  have atI : (packets (body observations.tail))[i]? = (raw[i]?).map (packet i) := facts ⟨i,hi⟩
  rw [word_at i hi] at atI
  exact ⟨_,atI,by rw [← reports.1]; exact atI,candidate src i hi⟩

/-- Emit the same one-lane issue/completion pairs, taking ticket numbers
from the absolute position of the start. The pass flag is computed
from the word, independently of the candidate's ordinal. -/
def journal (sid base : Nat) (ws : Words) : List Op :=
  ws.zipIdx.flatMap fun z =>
    let p : ProbePacket.Packet := ⟨0,BitVec.ofNat 32 z.2,BitVec.ofNat 32 (z.2 / 2^32),
      z.1,HashRead.passes z.1 9⟩
    [.probe sid p,.complete (base+1+2*z.2)]

def segment (sid base eid n : Nat) (ws digest : Words) : Capture :=
  let zs := journal sid base ws
  let seedWords := List.ofFn literal.get
  let winnerNonce := UInt64.ofNat n
  ⟨[⟨seedWords,9,1,some eid,some (eid+1)⟩],
   [.verification seedWords winnerNonce 9,
    .search seedWords 9 [ws.length] (Observed.passing 1 (packets zs)) winnerNonce],
   .start sid :: (zs.map Observation.work ++ [.event eid,.digest eid digest,.event (eid+1)])⟩

/-- Both searches start with the unchanged input. Finalization advances
a local copy. The intervening caught assertion has its own event and
digest, but no successful seed or report. -/
def execute (fuel : Nat) : Option Capture := do
  let n ← search fuel 0
  let first ← (verify n).2
  let a := segment 0 0 0 n ((List.range (n+1)).map computed) first
  let (digest,status) := verify 0
  if status.isSome then none else
    let mid : Capture := ⟨[],[.verification (List.ofFn literal.get) 0 9],
      [.event a.events.length,.digest a.events.length digest]⟩
    let prefixLog := a.add mid
    let m ← search fuel 0
    let second ← (verify m).2
    let b := segment prefixLog.starts.length prefixLog.obs.length prefixLog.events.length
      m ((List.range (m+1)).map computed) second
    some (prefixLog.add b)

theorem executed :
    execute NativeWorkSchedule.limit = some ObservationWire.Sample.trace ∧
    execute 114 = some ObservationWire.Sample.trace ∧ execute 113 = none := by
  have eq (fuel : Nat) (h : search fuel 0 = some 113) :
      execute fuel = some ObservationWire.Sample.trace := by
    simp only [execute,h,Option.bind_eq_bind,Option.bind_some,outputs.1,outputs.2,
      Option.isSome_none,Bool.false_eq_true,ite_false]
    rw [show 113+1 = 114 by rfl,← words_exact]
    decide +kernel
  exact ⟨eq _ stop.1,eq _ stop.2.1,by rw [execute,stop.2.2]; rfl⟩

theorem execution_of_files
    (ok : ObservationWire.Sample.checkFiles
      EventWire.decode st ev obs = true) :
    (EventWire.decode ev).bind
      (fun es => ObservationWire.capture st es obs) =
        execute NativeWorkSchedule.limit ∧
    execute NativeWorkSchedule.limit =
      some ObservationWire.Sample.trace := by
  obtain ⟨rfl,h,rfl⟩ :=
    ObservationWire.Sample.checkFiles_iff.mp ok
  refine ⟨?_,executed.1⟩
  rw [h,Option.bind_some]
  exact ObservationWire.Sample.assembled.1.trans executed.1.symm

#print axioms wires
#print axioms width_gap
#print axioms validate_none
#print axioms remaining
#print axioms inputSeed
#print axioms winner
#print axioms failure
#print axioms failedVisit
#print axioms fields
#print axioms no_header
#print axioms verifyValue
#print axioms digests
#print axioms literal
#print axioms work
#print axioms computed
#print axioms words_exact
#print axioms host
#print axioms visits
#print axioms verificationBytes
#print axioms verification_rows
#print axioms checked_value
#print axioms visit_checks
#print axioms word_at
#print axioms passes_at
#print axioms search
#print axioms search_exact
#print axioms stop
#print axioms verify
#print axioms outputs
#print axioms candidate
#print axioms both_packets
#print axioms journal
#print axioms segment
#print axioms execute
#print axioms executed
#print axioms execution_of_files
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence.WorkerSample
