import NativeWorkMemoryReservation
import NativeWorkMemoryStops
import NativeWorkMemoryOccurrence
import NativeWorkMemoryDecode
import NativeWorkMemoryLabels
import NativeWorkReleaseDebits
import NativeWorkFixedExecution
import NativeWorkSourceReadback
import NativeWorkFirstCoverage
import NativeWorkArchiveReader
import NativeWorkStartWire
import NativeWorkObservedSequence
import NativeWorkProbePacket
import NativeWorkSourceReads
import NativeWorkFirstAdmission
import NativeWorkAppCommitment
import NativeWorkAppWitness
import NativeWorkAppReplay
import NativeWorkAppDenseWorkers
import NativeWorkDispatchRecord
import NativeWorkObservationWire
import NativeWorkEventWire

/-!
FF09 v33, Lean 4.35.0. Source 248be22672d23f8fe3ddb8d16d0486ca787368f7.

cpu_execution_prover/tests/registered_app.rs isolates one Unrolled
FullUnsigned memory call through external_challenges. Its diagnostic
batch has one dispatch, one start and one F09D delivery. Keep it separate
from the later 36-job standalone search. The preselected first policy
failed on that stream at tick 7829 (poll 0 versus poll 1).

Reconstruct the cap inventory from the witness. Check the owner, F09D,
start and report, then read the physical observations. The rerun is a
value comparison only. For an independent engine the active caller,
book, stage, absolute tickets and source messages have separate tests.
For a returned ticket use the original command and stage tables.
Nothing selects a policy from a stream. No production run is inferred.
The comparison recipe and missing evidence are at the end of the file.
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24576

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryAttribution

open Blocks.Concrete
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf)
open RetainedEpilogue.Unified
open CPU.Bridge.Sequence
open CPU.Bridge.Worker.Events (Event)
open CPU.Bridge.Worker.RecordedRun (Input packetInput)
open Observed (Observation Op)
open CommitmentBook
open BudgetProjection (Evidence Journal)
open FixedExecution (Engine)
open GuestPublication (Command)
open MemoryReservation (Active ScopeLog)
open ProbePacket (Packet)

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed
  NativeMemoryTrials.space NativeSampler.limit Fintype.card
  V33.Guest.keccak ReleaseReadback.model

variable {U B Z D C : Type}

/-! ## Two orders of the same eleven tagged commitments

The Word payload convention is that of DenseFirstAdmission.capAt.
No family sort, erasure of empty sequences or content search.
-/
open CommitmentBook.App.DenseFirstAdmission
  (family familyKeys standaloneKey capAt capCheck cap_spec Opening)

abbrev Slot := Fin 11

def machines : List Slot := [0,1,2,3,4,5]
def delegations : List Slot := [7,8,9,10]
def ordinal : Slot → Slot := ![1,2,3,4,5,6,0,7,8,9,10]
def atOrdinal : Slot → Slot := ![6,0,1,2,3,4,5,7,8,9,10]

theorem slot_order :
    (∀ i, atOrdinal (ordinal i) = i ∧ ordinal (atOrdinal i) = i) ∧
    (∀ i : Slot, (i.val < 6 → i ∈ machines) ∧
      (i ≠ 6 → ¬ i.val < 6 → i ∈ delegations)) ∧
    CPU.slotsOK familyKeys MemoryReservation.appSlots = true := by
  decide +kernel

def bin (ws : Words) (i : Slot) : Ledger.Kind × List Words :=
  ((App.layout i).kind,[App.Witness.flat ws i])

def built (ws : Words) : CPU.Caps Word :=
  ⟨machines.map (bin ws),[App.Witness.flat ws 6],delegations.map (bin ws)⟩

def agrees (c : CPU.Caps Word) (ws : Words) : Bool :=
  let d := built ws
  decide (c.machine = d.machine ∧ c.standalone = d.standalone ∧ c.delegation = d.delegation)

theorem agrees_iff {c : CPU.Caps Word} {ws : Words} :
    agrees c ws = true ↔ c = built ws := by
  cases c
  dsimp only [agrees,built]
  rw [CPU.Caps.mk.injEq]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

def serial (c : CPU.Caps Word) : List (Ledger.Kind × List Words) :=
  (.inits_and_teardowns,c.standalone) :: (c.machine ++ c.delegation)

theorem built_indices (ws : Words) :
    CPU.indices (built ws).bins = MemoryReservation.appSlots ∧ (built ws).count = 11 :=
  ⟨rfl,rfl⟩

theorem position (ws : Words) (i : Slot) :
    (serial (built ws))[(ordinal i).val]? = some (bin ws i) ∧
    (CPU.indices (built ws).bins)[(ordinal i).val]? = some (family i) := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem registered_caps {c : CPU.Matches.Capture Word} {a : Opening}
    (ok : agrees c.dispatch.caps a.witness = true) :
    capCheck c a = true := by
  apply (cap_spec ..).mpr
  rw [agrees_iff.mp ok,(built_indices _).1]
  refine ⟨slot_order.2.2,fun i => ?_⟩
  unfold capAt
  split
  · rename_i eq
    subst i
    rfl
  · rename_i ne
    split
    · rename_i lt
      exact List.mem_map.mpr ⟨i,(slot_order.2.1 i).1 lt,rfl⟩
    · rename_i ge
      exact List.mem_map.mpr ⟨i,(slot_order.2.1 i).2 ne ge,rfl⟩

structure ProducerFiles where
  owner : Words
  witness : Words
  delivery : Words

def producer (d : ProducerFiles) : Option App.View := do
  let v ← App.decode d.owner
  let t ← Deliveries.decode d.delivery
  if App.Witness.check d.owner d.witness && App.attached v t.receipt &&
      decide (t.issue = 0 ∧ t.insertion = 0 ∧ t.receipt.id = 0) then
    some v else none

variable {d : ProducerFiles} {v : App.View}

theorem parsed (ok : producer d = some v) :
    App.decode d.owner = some v ∧ App.Witness.check d.owner d.witness = true ∧
    ∃ t, Deliveries.decode d.delivery = some t ∧ d.delivery = Deliveries.encode t ∧
      t.issue = 0 ∧ t.insertion = 0 ∧ t.receipt.id = 0 ∧ t.receipt.owner = 0 ∧
      t.receipt.plan.batch = App.batch ∧ t.receipt.plan.sequence = 0 ∧
      t.receipt.plan.unified = false ∧ t.receipt.cosets = v.blake := by
  unfold producer at ok
  obtain ⟨x,dec,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,row,test⟩ := Option.bind_eq_some_iff.mp more
  simp only [Option.ite_none_right_eq_some,Option.some.injEq,Bool.and_eq_true,
    App.attached,decide_eq_true_eq] at test
  obtain ⟨⟨⟨w,att⟩,a,b,c⟩,rfl⟩ := test
  exact ⟨dec,w,t,row,(Deliveries.canonical row).2.2,a,b,c,att⟩

theorem inventory (ok : producer d = some v) :
    d.owner.length = 1589 ∧ d.owner = App.image v ∧
    d.witness.length = 3085 ∧
    d.witness = App.Witness.packed (App.Witness.flat d.witness) ++ d.owner ∧
    App.Witness.fresh (App.Witness.flat d.witness) v.tops = App.message v ∧
    v.init = App.Witness.flat d.witness 6 ∧
    App.Witness.flat d.witness 7 = joinCap false v.blake ∧
    ∀ i : Slot, (App.Witness.flat d.witness i).length = 128 ∧
      (serial (built d.witness))[(ordinal i).val]? =
        some ((App.layout i).kind,[(d.witness.drop (136*i.val+8)).take 128]) ∧
      (CPU.indices (built d.witness).bins)[(ordinal i).val]? = some (family i) := by
  obtain ⟨dec,w,_⟩ := parsed ok
  obtain ⟨len,_,_,image,_⟩ := App.canonical_owner dec
  obtain ⟨size,pack,_,flat⟩ := App.Witness.exact_file w
  exact ⟨len,image,size,pack,App.Witness.preimage w dec,
    congrArg App.View.init (App.Witness.slots w dec),(App.Witness.recovered w dec).2,
    fun i => ⟨flat i,position d.witness i⟩⟩

/-! ## Physical launch, report and the host's second verification -/

structure Files where
  src : ProducerFiles
  st : List Byte
  ev : List Byte
  external : Words
  wire : List Byte

def read (f : Files) : Option (App.View × App.Run) := do
  let base ← producer f.src
  let r ← App.readRun f.st f.ev
  if App.checkedDraw (App.seed base) r f.st f.ev f.external then some (base,r) else none

variable {f : Files} {r : App.Run}

theorem read_spec (ok : read f = some (v,r)) :
    producer f.src = some v ∧ App.readRun f.st f.ev = some r ∧
      App.checkedDraw (App.seed v) r f.st f.ev f.external = true := by
  unfold read at ok
  obtain ⟨base,h,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨run,rd,test⟩ := Option.bind_eq_some_iff.mp more
  simp only [Option.ite_none_right_eq_some,Option.some.injEq,Prod.mk.injEq] at test
  obtain ⟨pass,rfl,rfl⟩ := test
  exact ⟨h,rd,pass⟩

theorem with_packets (ok : read f = some (v,r)) {ps : List ChunkEvidence.Packet}
    (check : App.verify ps f.src.delivery f.src.owner f.st f.ev f.external = some (v,r)) :
    ∃ t : Delivery, t.owner = 0 ∧ t.plan.batch = App.batch ∧ t.plan.sequence = 0 ∧
      ∃ part : ChunkEvidence.Piece, t.plan.read (ChunkEvidence.project t.id ps) = some part ∧
        ChunkEvidence.project t.id ps = t.plan.encode part ∧
        App.Witness.flat f.src.witness 7 = part.cap := by
  obtain ⟨dec,w,_⟩ := parsed (read_spec ok).1
  obtain ⟨_,_,⟨t,o,b,s,part,rd,pk,_,msg⟩,_⟩ := App.linked check
  have cap : joinCap false v.blake = part.cap := by
    unfold App.message at msg
    simpa only [List.append_assoc,List.append_cancel_left_eq,List.append_cancel_right_eq] using msg
  exact ⟨t,o,b,s,part,rd,pk,(App.Witness.recovered w dec).2.trans cap⟩

/-- HashRead.header ignores the first 128 words. Use the actual standalone
cap there as an adapter. No serialized Unified proof header is claimed. -/
def source (base : App.View) : HashRead.Source :=
  .memory (base.init ++ RegisterTrace.observed) 1
    (App.sectionWords App.machines base.main ++ App.tagged 255 base.init ++
      base.tops ++ List.replicate 8 0)
    (joinCap false base.blake ++ App.sectionWords App.others base.rest)

def launch (base : App.View) : ProbePacket.Launch :=
  ⟨source base,(App.seed base).get,19,2⟩

theorem preimage (ok : producer d = some v) :
    (source v).message = App.message v ∧ (source v).seed = App.seed v := by
  have n := (App.owner_count (parsed ok).1).2.2
  have tag : Statement.tag 1 = App.tagged 1991 [] := by decide +kernel
  have head : Statement.header (v.init ++ RegisterTrace.observed) =
      RegisterTrace.observed ++ List.replicate 13 0 := by
    rw [Statement.header,show 224 = 128 + 96 by decide,← List.drop_drop,
      List.drop_left' n]
    decide +kernel
  have eq : (source v).message = App.message v := by
    simp only [source,HashRead.Source.message,head,tag,App.message,App.beforeBlake,
      List.append_assoc]
  exact ⟨eq,congrArg Blake.hashes.hash eq⟩

theorem launch_valid (ok : producer d = some v) :
    (launch v).Valid := by
  refine ⟨by change 0 < 2 ∧ 2 ≤ CPU.workers; decide,rfl,by change 19 ≤ 32; decide,?_⟩
  change (App.seed v).get = (source v).seed.get
  rw [(preimage ok).2]

def startRow (base : App.View) : Observed.StartRow :=
  ⟨List.ofFn (launch base).seed,(launch base).bits,(launch base).cores,some 0,some 1⟩

theorem wire_launch (ok : read f = some (v,r)) :
    ProbePacket.header (launch v) = true ∧
    StartWire.decode f.st = some [startRow v] ∧
    (∃ ws, StartWire.pack 0 (startRow v) = some ws ∧
      wordsOf (StartWire.slice f.st 0) = some ws ∧ StartWire.unpack 0 ws = some (startRow v)) ∧
    EventWire.decode f.ev = some (App.events (App.seed v) r) ∧
    r.lengths.length = 2 ∧ r.passing.length = 2 ∧ some r.winner.toNat ∈ r.passing ∧
    f.external = Statement.challenges (Statement.workSeed (App.seed v) r.lo r.hi) := by
  obtain ⟨base,_,draw⟩ := read_spec ok
  obtain ⟨st,ev,_,len,lanes,hit,_⟩ := App.launch_words draw
  have dec : StartWire.decode f.st = some [startRow v] :=
    StartWire.decode_iff.mpr (StartWire.inventory_iff.mp st).1
  refine ⟨(ProbePacket.header_iff _).mpr (launch_valid base),dec,
    StartWire.occurrence dec (k := 0) rfl,EventWire.decode_iff.mpr ev,len,lanes,hit,?_⟩
  simp only [App.checkedDraw,decide_eq_true_eq] at draw
  exact draw.2.2.2.2.2

theorem lane_bytes (ok : read f = some (v,r)) (i : Fin 2) :
    ∃ n p, r.lengths[i.val]? = some n ∧ r.passing[i.val]? = some p ∧
      (f.ev.drop (100 + 20*i.val)).take 20 = bytesOf (EventWire.worker n p) := by
  obtain ⟨_,_,_,dec,len,lanes,_⟩ := wire_launch ok
  have lt : i.val < r.lengths.length := by rw [len]; exact i.isLt
  have lt' : i.val < r.passing.length := by rw [lanes]; exact i.isLt
  have a := List.getElem?_eq_getElem lt
  have b := List.getElem?_eq_getElem lt'
  let s := App.seed v
  let es := App.events s r
  let first := Observed.Event.verification (List.ofFn s) r.winner 19
  have head : es[0]? = some first := rfl
  have middle : es[1]? = some (.search (List.ofFn s) 19 r.lengths r.passing r.winner) := rfl
  have bytes := EventWire.worker_at dec middle a b
  have off : EventWire.offset es 1 = 48 := by
    change 4 * (EventWire.stream [first]).length = 48
    rw [EventWire.stream,List.flatMap_singleton,
      EventWire.record_width (EventWire.occurrence dec head).1]; all_goals rfl
  rw [show EventWire.offset (App.events (App.seed v) r) 1 = 48 from off,
    ← Nat.add_assoc] at bytes
  exact ⟨_,_,a,b,bytes⟩

/-! ## Single-launch fold
DenseWorkers.move supports the 19-bit, two-core case. The 36-report
termination guard is deliberately never applied to this launch. The
extra verification/digest after the report is checked by App.replay.
-/
open CommitmentBook.App.DenseWorkers
  (Job State advance live tickets finishedAt issuedBy tally reported)

def job (base : App.View) (run : App.Run) : Job :=
  let s := App.seed base
  ⟨⟨List.ofFn s,run.lo,run.hi,19⟩,s,run.lengths,run.passing,
    List.ofFn (Statement.workSeed s run.lo run.hi)⟩

def beginAt (j : Job) : State := {rest := [j]}

def throughReport (os : List Observation) := os.take (os.length-2)

structure Trace where
  base : App.View
  report : App.Run
  obs : List Observation
  ops : List Op
  inputs : List Input
  finalState : State

def compare (f : Files) : Option Trace := do
  let pair ← read f
  let os ← ObservationWire.decode f.wire
  let ops := Observed.body (os.drop 1)
  let xs ← Observed.scan 0 0 1 [] ops
  let u ← (throughReport os).foldlM App.DenseWorkers.advance (beginAt (job pair.1 pair.2))
  if App.replay (App.seed pair.1) pair.2 f.st f.ev f.external os && decide (u.sid = 1) then
    some ⟨pair.1,pair.2,os,ops,xs,u⟩ else none

def Trace.events (t : Trace) : List Event := .start :: t.inputs.map Input.event
def Trace.count (t : Trace) := (Observed.packets t.ops).length
def Trace.job (t : Trace) := MemoryAttribution.job t.base t.report

variable {t : Trace}

structure Checked (f : Files) (t : Trace) : Prop where
  header : read f = some (t.base,t.report)
  decoded : ObservationWire.decode f.wire = some t.obs
  ops : t.ops = Observed.body (t.obs.drop 1)
  scan : Observed.scan 0 0 1 [] t.ops = some t.inputs
  folded : (throughReport t.obs).foldlM App.DenseWorkers.advance (beginAt t.job) = some t.finalState
  closed : t.finalState.sid = 1
  replay : App.replay (App.seed t.base) t.report f.st f.ev f.external t.obs = true

theorem compared (ok : compare f = some t) : Checked f t := by
  unfold compare at ok
  obtain ⟨⟨v,r⟩,head,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨os,dec,next⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨xs,sc,tail⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨u,fold,fin⟩ := Option.bind_eq_some_iff.mp tail
  simp only [Option.ite_none_right_eq_some,Option.some.injEq,Bool.and_eq_true,
    decide_eq_true_eq] at fin
  obtain ⟨⟨pass,closed⟩,rfl⟩ := fin
  exact ⟨head,dec,rfl,sc,fold,closed,pass⟩

theorem worker_order (ok : compare f = some t) :
    t.obs = .start 0 :: (t.ops.map Observation.work ++
      App.epilogue (App.seed t.base) t.report) ∧
    (Observed.completions t.ops).Nodup ∧
    (Observed.completions t.ops).Perm (Observed.issues 1 t.ops) ∧
    Observed.passing 2 (Observed.packets t.ops) = t.report.passing ∧
    0 < t.count := by
  have c := compared ok
  obtain ⟨_,os,order,pass,hashed⟩ := App.split_replay c.replay
  have body (ys : List Op) : Observed.body (ys.map Observation.work ++
      App.epilogue (App.seed t.base) t.report) = ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons,List.cons_append,Observed.body,ih]
  have eq := c.ops
  rw [order,List.drop_succ_cons,List.drop_zero,body] at eq
  rw [eq]
  obtain ⟨nd,perm,passes,_⟩ := App.exact_workers pass
  have pos : 0 < (Observed.packets os).length :=
    (of_decide_eq_true (Bool.and_eq_true_iff.mp hashed).1).1
  exact ⟨order,nd,perm,passes,by rw [Trace.count,eq]; exact pos⟩

theorem lane_counts (ok : compare f = some t) (w : Nat) :
    (throughReport t.obs).countP (issuedBy 0 w) = (t.report.lengths[w]?).getD 0 := by
  have c := compared ok
  have run : (throughReport t.obs).foldlM App.DenseWorkers.advance ({rest := [t.job]} : State) =
      some t.finalState := c.folded
  rw [← App.DenseWorkers.tally_start run,tally,ite_eq_left (show 0 < t.finalState.sid by
    rw [c.closed]; decide)]
  rfl

/-- Every candidate is a Verified probe of the constructed memory
launch at its original lane ordinal, including every losing nonce. -/
theorem verified_probe (ok : compare f = some t) {i k : Nat} {p : Packet}
    (atI : (throughReport t.obs)[i]? = some (.work (.probe k p))) :
    k = 0 ∧ ObservationWire.At f.wire i (.work (.probe k p)) ∧
      ProbePacket.Verified (launch t.base) p.index
        ((t.obs.take i).countP (issuedBy k p.index)) p := by
  have c := compared ok
  have run : (throughReport t.obs).foldlM App.DenseWorkers.advance ({rest := [t.job]} : State) =
      some t.finalState := c.folded
  obtain ⟨j,pos,valid⟩ := App.DenseWorkers.probe_ordinal run atI
  have small := (List.getElem?_eq_some_iff.mp pos).choose
  rw [List.length_singleton] at small
  have zero : k = 0 := by omega
  subst k
  have same : j = t.job := (Option.some.inj (show some t.job = some j from pos)).symm
  subst j
  have bound := (List.getElem?_eq_some_iff.mp atI).choose
  unfold throughReport at bound valid atI
  rw [List.length_take] at bound
  have lt : i < t.obs.length - 2 := by omega
  rw [List.take_take,Nat.min_eq_left lt.le] at valid
  have loc : t.obs[i]? = some (.work (.probe 0 p)) := by
    rw [List.getElem?_take_of_lt lt] at atI
    exact atI
  obtain ⟨lane,range,number,word,flag⟩ := App.DenseWorkers.valid_iff.mp valid
  have base := (read_spec c.header).1
  have args := ProbePacket.valid_args (launch_valid base) p
  refine ⟨rfl,(ObservationWire.at_iff c.decoded).mpr loc,rfl,lane,range,number,args,?_⟩
  change p.raw = (p.args (launch t.base)).root 0 ∧ p.passed = HashRead.passes p.raw 19
  rw [(HashRead.encoding args).2.2.2]
  change p.raw = Statement.workSeed (source t.base).seed p.lo p.hi 0 ∧ _
  rw [(preimage base).2]
  exact ⟨word,flag⟩

theorem op_at (ok : compare f = some t) {i : Nat} {op : Op}
    (hit : t.ops[i]? = some op) :
    (throughReport t.obs)[i+1]? = some (.work op) ∧
    ObservationWire.At f.wire (i+1) (.work op) := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have mapLt : i < (t.ops.map Observation.work).length := by rw [List.length_map]; exact lt
  have atObs : t.obs[i+1]? = some (.work op) := by
    rw [(worker_order ok).1,List.getElem?_cons_succ,List.getElem?_append_left mapLt,
      List.getElem?_map,hit]; all_goals rfl
  have fits : i+1 < t.obs.length-2 := by
    rw [(worker_order ok).1,List.length_cons,List.length_append,List.length_map,
      show (App.epilogue (App.seed t.base) t.report).length = 5 from rfl]
    omega
  exact ⟨by rw [throughReport,List.getElem?_take_of_lt fits,atObs],
    (ObservationWire.at_iff (compared ok).decoded).mpr atObs⟩

/-- An actual issue offset determines its chronological rank, visible
event and later completion, even when completion order is reversed. -/
theorem occurrence (ok : compare f = some t) {i a : Nat} {p : Packet}
    (hit : t.ops[i]? = some (.probe a p)) :
    a = 0 ∧ ObservationWire.At f.wire (i+1) (.work (.probe 0 p)) ∧
    (Observed.packets t.ops)[(Observed.packets (t.ops.take i)).length]? = some p ∧
    t.events[i+1]? = some (.issue p.index p.value) ∧
    (∃ q > i, ObservationWire.At f.wire (q+1) (.work (.complete (i+1))) ∧
      t.events[q+1]? = some (.complete (i+1) p.raw.toNat p.passed)) ∧
    ProbePacket.Verified (launch t.base) p.index
      ((t.obs.take (i+1)).countP (issuedBy 0 p.index)) p := by
  have proj := Observed.projection (compared ok).scan
  obtain ⟨rfl,input⟩ := proj.issue hit
  obtain ⟨_,wire,auth⟩ := verified_probe ok (op_at ok hit).1
  obtain ⟨q,lt,close,out,_⟩ := MemoryOccurrence.completed proj hit
  rw [Nat.zero_add,Nat.add_comm 1 i] at close
  rw [Nat.add_comm 1 i] at out
  refine ⟨rfl,wire,MemoryOccurrence.split_at (MemoryOccurrence.packet_at hit),?_,
    ⟨q,lt,(op_at ok close).2,?_⟩,auth⟩
  · rw [Trace.events,List.getElem?_cons_succ,List.getElem?_map,input]; all_goals rfl
  · rw [Trace.events,List.getElem?_cons_succ,List.getElem?_map,out]; all_goals rfl

theorem priced (ok : compare f = some t) :
    let bill := ReleaseDebits.memoryBill 11 t.report.passing
    ReleaseDebits.read5757 f.src.owner f.st f.ev f.external t.obs = some bill ∧
    bill.reservation = 108343098657308934144 ∧
    1 ≤ (bill.passes.filterMap id).length ∧ (bill.passes.filterMap id).length ≤ 2 ∧
    bill.workerCost ≤ 1128573944346968064 := by
  intro bill
  have checked := compared ok
  obtain ⟨base,rd,_⟩ := read_spec checked.header
  have dec := (parsed base).1
  have n : ReleaseDebits.pieces t.base = 11 := (App.owner_count dec).1
  have eq : ReleaseDebits.read5757 f.src.owner f.st f.ev f.external t.obs = some bill := by
    rw [ReleaseDebits.read5757,dec,Option.bind_some,rd,Option.bind_some,
      ite_eq_left checked.replay,n]
  obtain ⟨_,_,_,lo,hi,work,paid,_⟩ := ReleaseDebits.from_packets eq
  exact ⟨eq,paid,lo,hi,work⟩

/-! ## Interruptions on the physical wire

A prefix of a finalized file is retrospective. Only closed tickets
justify revealing a pass. An incomplete byte record remains in carry.
An unpatched issue with the Rust sentinel is outside the canonical packet
codec. Its earlier charge survives even if no byte file was produced.
-/

theorem unpatched (w lo hi : Word) :
    ProbePacket.unpack [w,lo,hi,0,4294967295] = none := by
  rw [ProbePacket.unpack,ite_eq_right (by decide),ite_eq_right (by decide)]

theorem cannot_pack (row : Observed.StartRow) (k : Nat)
    (miss : row.verification = none ∨ row.report = none) :
    StartWire.pack k row = none := by
  cases h : StartWire.pack k row with
  | none => rfl
  | some ws =>
    obtain ⟨_,_,a,b,_⟩ := StartWire.pack_iff.mp h
    rcases miss with m | m
    · rw [m] at a; contradiction
    · rw [m] at b; contradiction

theorem hidden (base : App.View) (sched : CPU.Bridge.Worker.Events.Schedule)
    (q : CPU.Bridge.Worker.Events.Machine) (w n u z : Nat) :
    let c := App.config (App.seed base)
    let a := CPU.Bridge.Worker.Events.issue c q w n u
    let b := CPU.Bridge.Worker.Events.issue c q w n z
    a.history = b.history ∧ sched a.history = sched b.history ∧ a.counts = b.counts :=
  CPU.Bridge.Worker.Events.private_word _ sched q w n u z

/-- Only seed and bit width are live during work. No report, digest or
winner is read in this grammar. The zero key limbs are unused fields. -/
def beforeReport (base : App.View) : Job :=
  ⟨⟨List.ofFn (App.seed base),0,0,19⟩,App.seed base,[],[],[]⟩

theorem no_future (base : App.View) (run : App.Run) (sid tick : Nat)
    (pool : App.DenseWorkers.Pool) (op : Op) :
    (beforeReport base).initial = (job base run).initial ∧
    App.DenseWorkers.move (beforeReport base) sid tick pool op =
      App.DenseWorkers.move (job base run) sid tick pool op := by
  constructor
  · rfl
  · cases op <;> rfl

def localOnly : Observation → Bool
  | .work _ => true
  | _ => false

def started : List Observation → Bool
  | .start 0 :: os => os.all localOnly
  | _ => false

structure Partial where
  base : App.View
  obs : List Observation
  carry : List Byte
  state : State

def stop (d : ProducerFiles) (bytes : List Byte) : Option Partial := do
  let base ← producer d
  let part ← ObservationWire.chunk bytes
  if started part.1 then
    let u ← part.1.foldlM App.DenseWorkers.advance (beginAt (beforeReport base))
    some ⟨base,part.1,part.2,u⟩
  else none

variable {bs : List Byte} {y : Partial}

theorem stop_spec (ok : stop d bs = some y) :
    producer d = some y.base ∧ started y.obs = true ∧
    bs = ObservationWire.wire y.obs ++ y.carry ∧ ObservationWire.PendingBytes y.carry ∧
    y.obs.foldlM App.DenseWorkers.advance (beginAt (beforeReport y.base)) = some y.state := by
  unfold stop at ok
  obtain ⟨base,head,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨os,c⟩,chunks,test⟩ := Option.bind_eq_some_iff.mp more
  split at test
  · rename_i first
    obtain ⟨u,run,eq⟩ := Option.bind_eq_some_iff.mp test
    cases Option.some.inj eq
    obtain ⟨_,wire,pending⟩ := ObservationWire.chunk_iff.mp chunks
    exact ⟨head,first,wire,pending,run⟩
  · contradiction

/-- Whole (ticket,packet) pairs survive. Only then project IDs. In
particular there can be no double counting across the two lists. -/
theorem outstanding {j : Job} {os : List Observation} {u : State}
    (steps : os.foldlM App.DenseWorkers.advance (beginAt j) = some u) :
    u.tick = os.length ∧ u.issued = (tickets 0 os).length ∧
    ∃ closed : Observed.Pending, closed.map Prod.fst = os.flatMap finishedAt ∧
      (tickets 0 os).Perm (closed ++ App.DenseWorkers.live u) ∧
      (os.flatMap finishedAt ++ (App.DenseWorkers.live u).map Prod.fst).Nodup ∧
      u.issued = (os.flatMap finishedAt).length + (App.DenseWorkers.live u).length := by
  have run := App.DenseWorkers.run steps
  have tick : u.tick = 0 + os.length := run.tick
  have n : u.issued = 0 + (tickets 0 os).length := run.issued
  rw [Nat.zero_add] at tick n
  obtain ⟨closed,ids,perm⟩ := run.balance
  change (tickets 0 os ++ []).Perm (closed ++ App.DenseWorkers.live u) at perm
  rw [List.append_nil] at perm
  have nd := ((App.DenseWorkers.tickets_distinct 0 os).1).perm (perm.map Prod.fst)
  rw [List.map_append,ids] at nd
  exact ⟨tick,n,closed,ids,perm,nd,by rw [← ids,List.length_map,n,perm.length_eq,
    List.length_append]⟩

theorem stopped (ok : stop d bs = some y) :
    y.state.issued = (y.obs.flatMap finishedAt).length + (App.DenseWorkers.live y.state).length ∧
    (y.obs.flatMap finishedAt ++ (App.DenseWorkers.live y.state).map Prod.fst).Nodup ∧
    (∀ i k p, y.obs[i]? = some (.work (.probe k p)) →
      k = 0 ∧ p.index < 2 ∧
      p.value = NativeWorkSchedule.nonce 2 p.index
        ((y.obs.take i).countP (issuedBy k p.index))) := by
  have run := (stop_spec ok).2.2.2.2
  obtain ⟨_,_,_,_,_,nd,n⟩ := outstanding run
  refine ⟨n,nd,?_⟩
  intro i k p hit
  obtain ⟨j,pos,valid⟩ := App.DenseWorkers.probe_ordinal
    (js := [beforeReport y.base]) run hit
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  rw [List.length_singleton] at lt
  have eq : k = 0 := by omega
  subst k
  have same : j = beforeReport y.base :=
    (Option.some.inj (show some (beforeReport y.base) = some j from pos)).symm
  subst j
  obtain ⟨lane,_,num,_⟩ := App.DenseWorkers.valid_iff.mp valid
  exact ⟨rfl,lane,num⟩

/-! ## The selected stage, even if there is no output

The empty frame stack need not mean an empty prefix of calls.
-/
section EngineLink
variable {b : FixedExecution.Bound U} {m : Engine B Z Word}
  {rs : Journal} {endAt : Nat} {events : List Event} {x : Active}
  {log : SourceReadback.Log} {qs : List (Command U)} {o : ScopeLog D}

def beforeFrame (b : FixedExecution.Bound U) (m : Engine B Z Word) (x : Active) :=
  (FixedExecution.journal (FixedExecution.driver b.app m) x.part.past).frames.isEmpty

theorem app_phase {z : FixedExecution.State B}
    (safe : FixedExecution.Safe z) (empty : z.frames = [])
    (on : z.phase.active = true) : z.phase = .proving .app := by
  have ok := safe.2
  rw [empty] at ok
  cases e : z.phase <;> rw [e] at on ok <;> try exact False.elim (Bool.false_ne_true on)
  · rename_i task
    change FixedExecution.Phase.proving (FixedExecution.Task.app : FixedExecution.Task B) =
        .proving task at ok
    exact ok.symm
  · rename_i body
    change FixedExecution.Phase.proving (FixedExecution.Task.app : FixedExecution.Task B) =
        .artifact body at ok
    contradiction

theorem selected_app (hit : MemoryReservation.active b m rs endAt events = some x)
    (first : beforeFrame b m x = true) :
    let request := FixedExecution.request b.app m.fsv .app
    (FixedExecution.pipeline b.app m x.part.past).phase = .proving .app ∧
    request.id = b.site.pending.number ∧ request.machine = .unrolledFullUnsigned ∧
    request.program.bin = b.guest.image ∧ request.program.text = b.guest.text ∧
    request.nd = b.guest.tape ∧ bytesOf request.nd = b.guest.raw ∧
    ∃ step, m.work (.issue request) x.part.past = some step ∧
      step.choice = .search x.seed x.width x.det x.sched := by
  intro request
  let drv := FixedExecution.driver b.app m
  have picked := (MemoryReservation.selected hit).2.1
  change (FixedExecution.choose drv x.part.past).map FixedInputs.Issuing.Step.choice =
    some (.search x.seed x.width x.det x.sched) at picked
  obtain ⟨step,sel,choice⟩ := Option.map_eq_some_iff.mp picked
  unfold FixedExecution.choose at sel
  split at sel
  · rename_i on
    have phase := app_phase (FixedExecution.journal_safe drv x.part.past)
      (List.isEmpty_iff.mp first) on
    rw [phase] at sel
    obtain ⟨num,binEq,textEq,tape,raw,kind⟩ := FixedExecution.app_request b m.fsv
    exact ⟨by rw [← FixedExecution.pipeline_eq]; exact phase,
      num,kind,binEq,textEq,tape,raw,step,sel,choice⟩
  · contradiction

def bookCheck (ws : Words) : Physical.Work Word → Bool
  | .memory caps .. => agrees caps ws
  | .lookup .. => false

theorem exact_book {w : Physical.Work Word} {ws : Words} (ok : bookCheck ws w = true) :
    MemoryReservation.appBook w = true ∧
    ∃ caps leading tables small, w = .memory caps leading tables small ∧ caps = built ws := by
  cases w with
  | lookup => contradiction
  | memory caps leading tables small =>
    have eq : caps = built ws := agrees_iff.mp ok
    refine ⟨?_,caps,leading,tables,small,rfl,eq⟩
    change decide (CPU.indices caps.bins = MemoryReservation.appSlots) = true
    exact decide_eq_true (by rw [eq,(built_indices ws).1])

def rowSource (base : App.View) (a : MemoryAttachment.Record) : Bool :=
  (MemoryLabels.probe a).isSome && decide (a.read.args.src.message = App.message base)

def checkCut (d : ProducerFiles) (b : FixedExecution.Bound U) (m : Engine B Z Word)
    (rs : Journal) (endAt : Nat) (events : List Event) : Option (App.View × Active) := do
  let base ← producer d
  let a ← MemoryReservation.active b m rs endAt events
  if beforeFrame b m a && bookCheck d.witness (m.book a.seed) &&
      decide (a.seed = Statement.digest (App.seed base) ∧ a.cores = 2 ∧ a.det = true) &&
      a.part.rows.all (rowSource base) then some (base,a) else none

structure Cut (d : ProducerFiles) (b : FixedExecution.Bound U) (m : Engine B Z Word)
    (rs : Journal) (endAt : Nat) (events : List Event) (v : App.View) (x : Active) : Prop where
  owner : producer d = some v
  found : MemoryReservation.active b m rs endAt events = some x
  first : beforeFrame b m x = true
  book : bookCheck d.witness (m.book x.seed) = true
  seed : x.seed = Statement.digest (App.seed v)
  cores : x.cores = 2
  det : x.det = true
  rows : ∀ a ∈ x.part.rows, (MemoryLabels.probe a).isSome = true ∧
    a.read.args.src.message = App.message v

theorem cut_spec (ok : checkCut d b m rs endAt events = some (v,x)) :
    Cut d b m rs endAt events v x := by
  unfold checkCut at ok
  obtain ⟨base,p,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,h,test⟩ := Option.bind_eq_some_iff.mp more
  simp only [Option.ite_none_right_eq_some,Option.some.injEq,Prod.mk.injEq,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,rowSource] at test
  obtain ⟨⟨⟨⟨first,book⟩,seed,cores,det⟩,rows⟩,rfl,rfl⟩ := test
  exact ⟨p,h,first,book,seed,cores,det,rows⟩

theorem configured (ok : checkCut d b m rs endAt events = some (v,x)) :
    x.cfg m = App.config (App.seed v) ∧ x.n m = 11 ∧
    (x.cfg m).header.charge = .memory 11 ∧
    (∀ k, (x.cfg m).header.key k =
      (Statement.digest (App.seed v),CPU.Bridge.Worker.encode k)) ∧
    (∀ base : Scenario Blocks.Request Z, CPU.Bridge.Worker.Binding
      (App.config (App.seed v)) (Physical.model base m.book) CPU.workers) := by
  have h := cut_spec ok
  obtain ⟨slot,n⟩ := MemoryReservation.app_components (exact_book h.book).1
  have cores : x.width.val + 1 = 2 := h.cores
  have cfg : x.cfg m = App.config (App.seed v) := by
    unfold MemoryReservation.Active.cfg Physical.config Physical.header App.config
    rw [slot,n,cores,h.det,h.seed]
  refine ⟨cfg,n,by rw [cfg]; all_goals rfl,fun k => by rw [cfg]; all_goals rfl,?_⟩
  intro base
  rw [← cfg]
  exact Physical.binding base m.book x.seed x.width x.det

theorem accounted (ok : checkCut d b m rs endAt events = some (v,x))
    (reg : MemoryReservation.registered log qs b m rs o = true) :
    let pre := MemoryReservation.earlier x rs endAt
    let rest := ReleaseDebits.journalCost (rs.drop endAt)
    let queued := ReleaseDebits.cpu (MemoryReservation.waiting rs o)
    (∃ nonce, (CPU.Reservation.observed o.attempts)[MemoryReservation.jobIndex x rs endAt]? =
      some (.memory 11 nonce)) ∧
    x.state.history.countP MemoryStops.ended + x.pending = x.part.rows.length ∧
    x.done + x.pending ≤ 2 ∧ x.places m = 108343098657308934144 ∧
    (o.attempts.map ReleaseDebits.attemptCost).sum =
      ReleaseDebits.journalCost pre + 108343098657308934144 + (rest + queued) ∧
    ReleaseDebits.journalCost pre + (rest + queued) ≤ 447088810746541768704 ∧
    (0 < (x.window endAt).offset → rest + queued ≤ 447088808324884856832) := by
  intro pre rest queued
  have h := cut_spec ok
  have book := (exact_book h.book).1
  obtain ⟨nonce,pos⟩ := MemoryReservation.reserved_event reg h.found
  rw [(configured ok).2.1] at pos
  obtain ⟨_,_,len,cores,_⟩ := MemoryReservation.one_start h.found
  obtain ⟨price,le,_,_,sum⟩ := MemoryReservation.eleven reg h.found book
  have splitCost := (MemoryReservation.charged reg h.found).2.1
  rw [splitCost] at le sum
  refine ⟨⟨nonce,pos⟩,len,cores.trans_eq h.cores,price,sum,le,?_⟩
  intro posOff
  have lower := (MemoryReservation.noninitial reg h.found posOff).2.2.2 book
  rw [splitCost] at lower
  exact lower

/-! ## Compare the constructed event history, never a fitted scheduler

In the isolated profile the first start is at zero. End the CPU slice
at the number of issued packets computed by the parser. Compare just
the issue fields in this order. Discard flags stay on the original rows.
-/

abbrev Fingerprint := Nat × Word × Word × Option (Word × Bool)

def recordKey (a : MemoryAttachment.Record) : Fingerprint :=
  (a.read.args.nonce.toNat,a.read.args.lo,a.read.args.hi,MemoryLabels.probe a)

def packetKey (p : Packet) : Fingerprint :=
  (p.value,p.lo,p.hi,some (p.raw,p.passed))

def join (b : FixedExecution.Bound U) (m : Engine B Z Word)
    (rs : Journal) (f : Files) : Option (Trace × Active) := do
  let z ← compare f
  let pair ← checkCut f.src b m rs z.count z.events
  if decide (pair.2.part.rows.map recordKey = (Observed.packets z.ops).map packetKey) then
    some (z,pair.2) else none

theorem joined (ok : join b m rs f = some (t,x)) :
    compare f = some t ∧ checkCut f.src b m rs t.count t.events = some (t.base,x) ∧
    x.part.rows.map recordKey = (Observed.packets t.ops).map packetKey ∧
    x.part.rows.length = t.count ∧ (x.window t.count).offset = 0 ∧
    rs = x.part.rows ++ rs.drop t.count := by
  unfold join at ok
  obtain ⟨z,seen,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨base,a⟩,cut,test⟩ := Option.bind_eq_some_iff.mp more
  simp only [Option.ite_none_right_eq_some,Option.some.injEq,Prod.mk.injEq,
    decide_eq_true_eq] at test
  obtain ⟨rows,zt,ax⟩ := test
  subst t
  subst x
  have same := Option.some.inj ((cut_spec cut).owner.symm.trans
    (read_spec (compared seen).header).1)
  subst base
  have n := congrArg List.length rows
  rw [List.length_map,List.length_map] at n
  have off : (a.window z.count).offset = 0 := Nat.sub_eq_zero_of_le n.ge
  have whole := (MemoryReservation.window_at (cut_spec cut).found).2.1
  rw [off,List.take_zero,List.nil_append] at whole
  exact ⟨seen,cut,rows,n,off,whole⟩

theorem completed_count {sid base i : Nat} {ps : Observed.Pending} {ops : List Op}
    {xs : List Input} (run : Observed.Projects sid base i ps ops xs) :
    (xs.map Input.event).countP MemoryStops.ended = (Observed.completions ops).length ∧
    (Observed.issues (base+i) ops).length = (Observed.packets ops).length := by
  induction run with
  | endAt => exact ⟨rfl,rfl⟩
  | poll _ ih | publish _ ih | probe _ _ ih | complete _ _ ih =>
    simp only [List.map_cons,List.countP_cons,Input.event,packetInput,MemoryStops.ended,
      Observed.completions,List.filterMap_cons,Observed.issues,Observed.packets,
      List.length_cons,Bool.false_eq_true,↓reduceIte] at ih ⊢
    rw [← Nat.add_assoc] at ih
    exact ⟨by omega,by omega⟩

theorem reverse_count (es : List Event) :
    es.reverse.countP MemoryStops.ended = es.countP MemoryStops.ended := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rw [List.reverse_cons,List.countP_append,ih,List.countP_cons,List.countP_cons,
      List.countP_nil]
    cases MemoryStops.ended a <;> simp

theorem settled (ok : join b m rs f = some (t,x)) :
    x.pending = 0 ∧ x.done ≤ 2 ∧ x.state.history.reverse = t.events ∧
    (FixedExecution.pipeline b.app m x.part.past).phase = .proving .app := by
  obtain ⟨seen,cut,_,n,_⟩ := joined ok
  have c := cut_spec cut
  have order := (MemoryReservation.selected c.found).2.2.2.2.2.1
  obtain ⟨_,_,len,le,_⟩ := MemoryReservation.one_start c.found
  have run := Observed.projection (compared seen).scan
  obtain ⟨ec,ic⟩ := completed_count run
  have total : x.state.history.countP MemoryStops.ended = t.count := by
    rw [← reverse_count,← order,Trace.events,List.countP_cons]
    change (t.inputs.map Input.event).countP MemoryStops.ended + 0 = _
    rw [Nat.add_zero,ec,run.tickets.2.length_eq]
    exact ic
  rw [n,total] at len
  rw [c.cores] at le
  exact ⟨by omega,by omega,order.symm,(selected_app c.found c.first).1⟩

/-- Absolute issue tick to read offset in the unfiltered original journal. -/
theorem journal_at (ok : join b m rs f = some (t,x)) {i k : Nat} {p : Packet}
    (hit : t.ops[i]? = some (.probe k p)) :
    let rank := (Observed.packets (t.ops.take i)).length
    k = 0 ∧ ObservationWire.At f.wire (i+1) (.work (.probe 0 p)) ∧
    x.state.history.reverse[i+1]? = some (.issue p.index p.value) ∧
    ∃ a, rs[rank]? = some a ∧ a ∈ x.part.rows ∧
      a.read.args.src.message = App.message t.base ∧
      a.read.args.nonce.toNat = p.value ∧ a.read.args.lo = p.lo ∧
      a.read.args.hi = p.hi ∧ a.read.reading = .probe p.raw p.passed := by
  intro rank
  obtain ⟨seen,cut,rows,_,_,allRows⟩ := joined ok
  obtain ⟨zero,wire,num,issue,_⟩ := occurrence seen hit
  have key : (x.part.rows.map recordKey)[rank]? = some (packetKey p) := by
    rw [rows,List.getElem?_map,num]; all_goals rfl
  rw [List.getElem?_map] at key
  obtain ⟨a,pos,eq⟩ := Option.map_eq_some_iff.mp key
  have mem := List.mem_of_getElem? pos
  simp only [recordKey,packetKey,Prod.mk.injEq] at eq
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  refine ⟨zero,wire,by rw [(settled ok).2.2.1]; exact issue,a,?_,mem,
    ((cut_spec cut).rows a mem).2,eq.1,eq.2.1,eq.2.2.1,
    (MemoryLabels.read_probe eq.2.2.2).2⟩
  rw [allRows,List.getElem?_append_left lt,pos]

/-! ## Discharging ticketRows

Before a second charged start, an issued memory ticket must refer to
the unique charged event already seen. WHIR events still advance the
cursor. Nothing about matching winner values is needed.
-/
open CPU.Matches (charge)
open MemoryReservation (earlier jobIndex)

theorem unique_charge {es : MemoryLabels.Jobs} {i j : Nat} {a b : CPU.Matches.Event}
    (few : (es.filterMap CPU.Matches.charge).length ≤ 1)
    (left : es[i]? = some a) (right : es[j]? = some b)
    (ha : (CPU.Matches.charge a).isSome = true) (hb : (CPU.Matches.charge b).isSome = true) : i = j := by
  have pos {xs : MemoryLabels.Jobs} {k : Nat} {e : CPU.Matches.Event}
      (found : xs[k]? = some e) (paid : (CPU.Matches.charge e).isSome = true) :
      0 < (xs.filterMap CPU.Matches.charge).length := by
    obtain ⟨z,eq⟩ := Option.isSome_iff_exists.mp paid
    exact List.length_pos_of_mem (List.mem_filterMap.mpr ⟨e,List.mem_of_getElem? found,eq⟩ :
      z ∈ xs.filterMap CPU.Matches.charge)
  induction es generalizing i j with
  | nil => simp at left
  | cons e es ih =>
    rw [List.filterMap_cons] at few
    cases i <;> cases j
    · rfl
    · cases Option.some.inj left
      obtain ⟨z,eq⟩ := Option.isSome_iff_exists.mp ha
      rw [eq] at few
      simp only [List.length_cons] at few
      rw [List.getElem?_cons_succ] at right
      have h := pos right hb
      omega
    · cases Option.some.inj right
      obtain ⟨z,eq⟩ := Option.isSome_iff_exists.mp hb
      rw [eq] at few
      simp only [List.length_cons] at few
      rw [List.getElem?_cons_succ] at left
      have h := pos left ha
      omega
    · rw [List.getElem?_cons_succ] at left right
      apply congrArg Nat.succ
      refine ih ?_ left right
      cases h : CPU.Matches.charge e <;> rw [h] at few
      · exact few
      · simp only [List.length_cons] at few
        omega

theorem slot_memory {es : MemoryLabels.Jobs} {obs : List Observation}
    {j : Nat} {p : Packet} (mem : (j,p) ∈ MemoryLabels.slots es obs) :
    ∃ n nonce, es[j]? = some (.memory n nonce) := by
  obtain ⟨z,_,eq⟩ := List.mem_filterMap.mp mem
  rw [MemoryLabels.issue_eq eq] at eq
  change MemoryLabels.issue es (.work (.probe j p)) = some (j,p) at eq
  rw [MemoryLabels.issue] at eq
  split at eq
  · rename_i yes
    change (MemoryLabels.components es j).isSome = true at yes
    unfold MemoryLabels.components at yes
    split at yes
    · rename_i n nonce atJ
      exact ⟨n,nonce,atJ⟩
    · contradiction
  · contradiction

variable {raw : MemoryLabels.Export} {labels : MemoryLabels.Output}

theorem derived_tickets (ok : checkCut d b m rs endAt events = some (v,x))
    (first : ReleaseDebits.starts (earlier x rs endAt) = [])
    (decoded : MemoryLabels.run raw rs = some labels) :
    MemoryReservation.ticketRows x rs endAt labels = true := by
  have h := cut_spec ok
  let pre := earlier x rs endAt
  let seg := pre ++ x.part.rows
  have allRows : rs = seg ++ rs.drop endAt := (MemoryReservation.window_at h.found).2.1
  have one : ReleaseDebits.starts seg = [.memory (x.n m)] := by
    rw [show seg = earlier x rs endAt ++ x.part.rows from rfl,
      MemoryReservation.starts_append,first,List.nil_append,(MemoryReservation.one_start h.found).1]
  have jobs : Chronology.events rs = Chronology.events seg ++ Chronology.events (rs.drop endAt) :=
    by simpa only [Chronology.events,List.flatMap_append] using congrArg Chronology.events allRows
  obtain ⟨nonce,loc,_⟩ := MemoryReservation.memory_event (es := Chronology.events x.part.rows)
    (MemoryReservation.one_start h.found).1
  have target : (Chronology.events seg)[jobIndex x rs endAt]? =
      some (.memory (x.n m) nonce) := by
    have front : Chronology.events seg =
        Chronology.events pre ++ Chronology.events x.part.rows := by
      simp only [seg,Chronology.events,List.flatMap_append]
    change (Chronology.events seg)[(Chronology.events pre).length +
      MemoryReservation.skipWhir (Chronology.events x.part.rows)]? = _
    rw [front,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact loc
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr (fun a mem => (h.rows a mem).1),List.all_eq_true.mpr ?_⟩
  intro k mem
  have lt : k < x.part.rows.length := List.mem_range.mp mem
  let a := x.part.rows[k]
  let left := pre ++ x.part.rows.take k
  let right := x.part.rows.drop (k+1)
  have splitRows : seg = left ++ a :: right := by
    dsimp only [seg,left,right,a]
    rw [List.append_assoc,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have splitAll : rs = left ++ a :: (right ++ rs.drop endAt) := by
    exact allRows.trans (by rw [splitRows,List.append_assoc,List.cons_append])
  have exportOK := decoded
  rw [splitAll] at exportOK
  obtain ⟨⟨j,p⟩,pos,_,agree,_⟩ :=
    MemoryLabels.journal_slot exportOK (h.rows a (List.getElem_mem lt)).1
  rw [← splitAll] at pos
  obtain ⟨n,u,key⟩ := slot_memory (List.mem_of_getElem? pos)
  have early : j < MemoryLabels.cursor 0 left a := (MemoryLabels.agrees_iff.mp agree).1.1
  have bound : j < (Chronology.events seg).length := by
    rw [MemoryLabels.cursor,Nat.zero_add] at early
    rw [splitRows,Chronology.events,List.flatMap_append,List.flatMap_cons,
      List.length_append,List.length_append]
    change j < (Chronology.events left).length + (a.starts.length + _)
    omega
  rw [jobs,List.getElem?_append_left bound] at key
  have few : ((Chronology.events seg).filterMap CPU.Matches.charge).length ≤ 1 := by
    change (ReleaseDebits.starts seg).length ≤ 1
    rw [one]; all_goals exact le_rfl
  have same := unique_charge few key target rfl rfl
  apply decide_eq_true
  change ((MemoryLabels.slots (Chronology.events rs) labels.capture.obs)[MemoryLabels.observed left]?).map Prod.fst = some (jobIndex x rs endAt)
  rw [pos,Option.map_some]
  exact congrArg some same

theorem retained (ok : join b m rs f = some (t,x))
    (reg : MemoryReservation.registered log qs b m rs o = true)
    (decoded : MemoryLabels.run raw rs = some labels) :
    let outside := (MemoryAttachment.outside labels.rows).toFinset
    let here := MemoryReservation.issueRange x rs t.count
    here ⊆ outside ∧ (outside \ here).card + t.count +
      MemoryLabels.total labels.capture labels.entries = rs.countP MemoryLabels.memory ∧
    (o.attempts.map ReleaseDebits.attemptCost).sum =
      108343098657308934144 + ReleaseDebits.cpu (MemoryReservation.later rs t.count o) := by
  intro outside here
  obtain ⟨_,cut,_,n,off,_⟩ := joined ok
  have h := cut_spec cut
  have empty : earlier x rs t.count = [] := by rw [earlier,off,List.take_zero]
  have first : ReleaseDebits.starts (earlier x rs t.count) = [] := by rw [empty]; all_goals rfl
  have ticks := derived_tickets cut first decoded
  have other : x.n m ≠ 2 := by rw [(configured cut).2.1]; decide
  obtain ⟨sub,number,eq⟩ :=
    MemoryReservation.unowned_count reg h.found decoded ticks (.inl other)
  have len := (MemoryReservation.one_start h.found).2.2.1
  rw [len,n] at number
  have price := (MemoryReservation.eleven reg h.found (exact_book h.book).1).1
  rw [empty,price,show ReleaseDebits.journalCost [] = 0 from rfl,Nat.zero_add] at eq
  exact ⟨sub,number,eq⟩
/-! The next two journal cells have different depths even though they
use the same winner. Check the next positions, never a later pair found
by searching on that value. A stop before either cell leaves the probe
invoice unchanged. No success of this test is required by retained. -/

def atWinner (t : Trace) (a : MemoryAttachment.Record) : Bool :=
  MemoryDecode.checkedRead a && a.starts.isEmpty &&
    decide (a.read.args.src.message = App.message t.base ∧
      a.read.args.lo = t.report.lo ∧ a.read.args.hi = t.report.hi ∧ a.read.args.bits = 19)

def hostPair (t : Trace) (rs : Journal) :
    Option (MemoryAttachment.Record × MemoryAttachment.Record) := do
  let a ← rs[t.count]?
  let z ← rs[t.count+1]?
  if atWinner t a && MemoryDecode.verification a && atWinner t z && MemoryDecode.full z then
    some (a,z) else none

theorem winner_args {a : MemoryAttachment.Record} (ok : atWinner t a = true) :
    a.starts = [] ∧ a.read.key = (Statement.digest (App.seed t.base),
      Statement.nonce t.report.lo t.report.hi) ∧
    a.read.args.root = Statement.workSeed (App.seed t.base) t.report.lo t.report.hi ∧
    a.read.args.bits = 19 ∧ HashRead.Reading.Checked a.read.args a.read.reading := by
  obtain ⟨both,fields⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨checked,empty⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨msg,lo,hi,bits⟩ := of_decide_eq_true fields
  obtain ⟨key,args,words⟩ := MemoryDecode.checked_iff.mp checked
  have seed : a.read.args.src.seed = App.seed t.base := congrArg Blake.hashes.hash msg
  obtain ⟨req,_,_,root⟩ := HashRead.encoding args
  rw [seed,lo,hi] at req root
  exact ⟨List.isEmpty_iff.mp empty,key.trans req,root,bits,words⟩

theorem host_positions {a z : MemoryAttachment.Record}
    (ok : compare f = some t) (pair : hostPair t rs = some (a,z)) :
    let digest := (Statement.workSeed (App.seed t.base) t.report.lo t.report.hi).get
    rs[t.count]? = some a ∧ rs[t.count+1]? = some z ∧ a.starts = [] ∧ z.starts = [] ∧
    a.read.key = z.read.key ∧ a.read.reading = .verify digest true ∧
    MemoryDecode.verification a = true ∧ MemoryDecode.full z = true ∧
    ReleaseDebits.readCode a.read.pair = none ∧
    ∃ blocks, z.read.reading = .memory blocks ∧ blocks 0 = digest ∧
      MemoryDecode.cell z.read.key blocks ∈ ReleaseDebits.names rs := by
  intro digest
  unfold hostPair at pair
  obtain ⟨u,first,more⟩ := Option.bind_eq_some_iff.mp pair
  obtain ⟨v,last,test⟩ := Option.bind_eq_some_iff.mp more
  simp only [Option.ite_none_right_eq_some,Option.some.injEq,Prod.mk.injEq,
    Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨hu,verify⟩,hv⟩,full⟩,eu,ev⟩ := test
  subst u
  subst v
  obtain ⟨start,key,root,bits,good⟩ := winner_args hu
  obtain ⟨start',key',root',_,good'⟩ := winner_args hv
  obtain ⟨_,w,flag,rd⟩ := MemoryDecode.verification_iff.mp verify
  obtain ⟨_,blocks,draw⟩ := MemoryDecode.full_iff.mp full
  rw [rd] at good
  rw [draw] at good'
  obtain ⟨word,pass⟩ := good
  have win := (App.launch_words (read_spec (compared ok).header).2.2).2.2.2.2.2.2
  rw [root] at word
  rw [word,bits] at pass
  have hit : flag = true := by
    rw [pass,HashRead.passes,decide_eq_true_eq]
    exact win
  refine ⟨first,last,start,start',key.trans key'.symm,?_,verify,full,
    MemoryDecode.word_only verify,blocks,draw,?_,(MemoryDecode.debited last draw).2.1⟩
  · rw [rd,word,hit]
  · have link : blocks 0 = z.read.args.root.get := good'.2.1
    rw [root'] at link
    exact link

/-- The two additional reads increase the residual by at least two.
The older two-component labels cannot silently absorb either visit. -/
theorem host_residual {a z : MemoryAttachment.Record} (ok : join b m rs f = some (t,x))
    (pair : hostPair t rs = some (a,z)) (decoded : MemoryLabels.run raw rs = some labels) :
    let rest := (MemoryAttachment.outside labels.rows).toFinset \
      MemoryReservation.issueRange x rs t.count
    labels.rows[t.count]? = some (none,a) ∧ labels.rows[t.count+1]? = some (none,z) ∧
      t.count ∈ rest ∧ t.count+1 ∈ rest ∧ 2 ≤ rest.card := by
  intro rest
  obtain ⟨seen,_,_,size,off,_⟩ := joined ok
  obtain ⟨atA,atZ,_,_,_,_,verify,full,_⟩ := host_positions seen pair
  obtain ⟨_,rowA,outA⟩ := MemoryDecode.no_issue decoded atA (.inl verify)
  obtain ⟨_,rowZ,outZ⟩ := MemoryDecode.no_issue decoded atZ (.inr full)
  have after (k : Nat) (ge : t.count ≤ k) (out : k ∈ MemoryAttachment.outside labels.rows) :
      k ∈ rest := by
    refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr out,?_⟩
    intro old
    obtain ⟨i,mem,eq⟩ := Finset.mem_image.mp old
    have lt : i < x.part.rows.length := Finset.mem_range.mp mem
    rw [earlier,off,List.take_zero,List.length_nil,Nat.zero_add] at eq
    omega
  have one := after _ le_rfl outA
  have two := after _ (Nat.le_succ _) outZ
  have sub : ({t.count,t.count+1} : Finset Nat) ⊆ rest := by
    intro i mem
    rcases Finset.mem_insert.mp mem with eq | eq
    · rw [eq]; exact one
    · rw [Finset.mem_singleton.mp eq]; exact two
  have card := Finset.card_le_card sub
  have diff : t.count ∉ ({t.count+1} : Finset Nat) := by simp
  rw [Finset.card_insert_of_notMem diff,Finset.card_singleton] at card
  exact ⟨rowA,rowZ,one,two,card⟩

end EngineLink

/-! ## The original command, dispatch, queue and launch

Use the pre-existing FirstAdmission order. There is no caller-supplied
queue index, chosen stage, proposed nonce, list of matched probes or
replacement command on failure. A missing first cell fails the test.
-/
section Release
open CommitmentBook.App.DenseFirstAdmission
  (Stage JobTable jobBook orderAt queuesMatch recordedLayouts layoutOf)
open CommitmentBook.App.DenseFirstCoverage (Recipe)
open CPU.Matches (Capture)

variable {qs : List (Command U)} {scope : Nat} {table : JobTable}
  {ticket : CPU.Reservation.Output Word} {a : Opening}

def testFirst (f : Files) (t : CPU.Reservation.Output Word)
    (stages : List Stage) (c : Capture Word) (a : Opening) : Bool :=
  queuesMatch (jobBook stages) t && agrees c.dispatch.caps a.witness &&
  decide (a.owner = f.src.owner ∧ a.witness = f.src.witness ∧ a.external = f.external ∧
    (App.readRun f.st f.ev).map App.Run.winner = some c.memory) && a.read.isSome

def resolve (f : Files) (qs : List (Command U)) (scope : Nat) (table : JobTable)
    (ticket : CPU.Reservation.Output Word) : Option Opening := do
  let stages ← orderAt qs scope table
  let c ← ticket.runs.head?
  let a ← ((jobBook stages).choices[0]?).join
  if testFirst f ticket stages c a then some a else none

theorem resolved (ok : resolve f qs scope table ticket = some a) :
    ∃ s ss c cs recp, orderAt qs scope table = some (s :: ss) ∧
      ticket.runs = c :: cs ∧ (some a) ∈ (jobBook (s :: ss)).choices ∧
      (jobBook (s :: ss)).work = recordedLayouts ticket ∧
      c.dispatch.caps = built a.witness ∧ a.owner = f.src.owner ∧
      a.witness = f.src.witness ∧ a.external = f.external ∧
      (App.readRun f.st f.ev).map App.Run.winner = some c.memory ∧ a.read = some recp := by
  unfold resolve at ok
  obtain ⟨stages,ord,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,head,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨file,atFile,test⟩ := Option.bind_eq_some_iff.mp rest
  rw [Option.ite_none_right_eq_some,Option.some.injEq] at test
  obtain ⟨good,eq⟩ := test
  subst file
  simp only [testFirst,queuesMatch,Bool.and_eq_true,decide_eq_true_eq,
    agrees_iff,Option.isSome_iff_exists] at good
  obtain ⟨⟨⟨sync,caps⟩,owner,w,extra,run⟩,recp,rd⟩ := good
  have mem : some a ∈ (jobBook stages).choices := by
    cases h : (jobBook stages).choices[0]? with
    | none => rw [h] at atFile; contradiction
    | some cell =>
      rw [h,Option.join_some] at atFile
      rw [atFile] at h
      exact List.mem_of_getElem? h
  cases stages with
  | nil =>
    change some a ∈ ([] : List (Option Opening)) at mem
    simp at mem
  | cons s ss =>
    cases h : ticket.runs with
    | nil => rw [h] at head; contradiction
    | cons p cs =>
      rw [h] at head
      have same : p = c := Option.some.inj head
      subst p
      exact ⟨s,ss,c,cs,recp,ord,rfl,mem,sync,caps,owner,w,extra,run,rd⟩

variable {b : FixedExecution.Bound U} {m : Engine B Z Word}
  {log : SourceReadback.Log} {bits : Nat} {bad : Adapter.Reader}
  {ev : Evidence Word} {src : SubmissionBinding.Source}
  {row : SubmissionBinding.Row U Word} {snaps : List DispatchRecord.Snapshot}

theorem stage_head {c : Capture Word} (stage : CPU.Matches.stageOK c = true) :
    ∃ tail, c.events = .memory c.dispatch.caps.count c.memory :: tail := by
  unfold CPU.Matches.stageOK at stage
  split at stage
  · rename_i n u es cut
    obtain ⟨size,nonce⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp stage).1
    exact ⟨es,by rw [cut,size,nonce]⟩
  · contradiction

theorem release_start (cert : SourceReadback.Certificate bits bad log qs b m ev src row)
    (ord : resolve f qs b.app.scope table row.ticket = some a)
    (readOK : read f = some (v,r)) :
    ∃ c cs tail, row.ticket.runs = c :: cs ∧ c.dispatch.caps = built f.src.witness ∧
      c.memory = r.winner ∧ c.events = .memory 11 r.winner :: tail ∧
      Chronology.events ev.journal =
        .memory 11 r.winner :: (tail ++ cs.flatMap Capture.events) ∧
      CPU.Reservation.observed row.observed.attempts = Chronology.events ev.journal ∧
      ReleaseDebits.journalCost ev.journal =
        108343098657308934144 +
          ReleaseDebits.cpu ((tail ++ cs.flatMap Capture.events).filterMap CPU.Matches.charge) ∧
      (layoutOf c.dispatch).queue.Nodup ∧
      (layoutOf c.dispatch).queue.Perm MemoryReservation.appSlots := by
  obtain ⟨_,_,c,cs,_,_,head,_,_,caps,_,w,_,win,_⟩ := resolved ord
  rw [w] at caps
  rw [(read_spec readOK).2.1,Option.map_some,Option.some.injEq] at win
  obtain ⟨paid,hit,_⟩ := SourceReadback.recorded_cpu cert.source
  obtain ⟨_,_,_,_,original,matched,_⟩ := CPU.Reservation.sole_output paid hit
  have mem : c ∈ row.ticket.runs := by rw [head]; exact List.mem_cons_self
  have stage := List.all_eq_true.mp (Bool.and_eq_true_iff.mp matched).1 c mem
  obtain ⟨tail,start⟩ := stage_head stage
  rw [caps,(built_indices _).2,← win] at start
  obtain ⟨nd,perm⟩ := App.DenseFirstAdmission.captured_slot paid hit mem
  rw [caps,(built_indices _).1] at perm
  have journal := (MemoryOccurrence.registration
    (SourceReadback.released_iff.mpr cert.source)).2.2.1
  have same := original.trans journal.symm
  rw [head,List.flatMap_cons,start,List.cons_append] at journal
  refine ⟨c,cs,tail,head,caps,win.symm,start,journal,same,?_,nd,perm⟩
  simp only [ReleaseDebits.journalCost,ReleaseDebits.starts,journal,List.filterMap_cons,
    CPU.Matches.charge,ReleaseDebits.cpu,List.map_cons,List.sum_cons,
    MemoryReservation.eleven_price]

/-- DispatchRecord supplies the first application frame. The slot in
the original assignment and the slot in the actual queue are derived
separately. Every registered job header is checked at its own index. -/
theorem release_slots [DecidableEq U]
    (cert : SourceReadback.Certificate bits bad log qs b m ev src row)
    (snap : DispatchRecord.check b m (Chronology.seen ev.journal) row.observed.frames snaps = true)
    (ord : resolve f qs b.app.scope table row.ticket = some a)
    (readOK : read f = some (v,r)) :
    ∃ j, ∃ s : Stage, ∃ ss frame z, ∃ i : Nat, ∃ recipe : Recipe,
      SubmissionBinding.index qs b.app.scope = some j ∧ qs[j]? = some row.command.cmd ∧
      table[j]? = some (some (s :: ss)) ∧ row.observed.frames[0]? = some frame ∧
      snaps[0]? = some z ∧ App.DenseFirstCoverage.observed j b.app.scope 0 frame z =
        some (App.DenseFirstCoverage.expected j row.command.cmd .app) ∧
      (s.cached ++ s.replay)[i]? = some (standaloneKey,some a) ∧
      (jobBook (s :: ss)).choices.length = 1 ∧ a.read = some recipe ∧
      recipe.fields.base = v ∧ recipe.fields.extra = f.external ∧
      (∀ k : Slot, a.columns[k.val]? = some (recipe.fields.jobs k) ∧
        (recipe.fields.jobs k).header = App.Masks.header f.src.witness v.tops k
          (recipe.fields.jobs k).used) ∧
      ∃ c, row.ticket.runs[0]? = some c ∧ capCheck c a = true ∧
        (s.layout.queue)[i]? = some standaloneKey ∧
        (layoutOf c.dispatch).queue[i]? = some standaloneKey ∧
        (∀ k : Slot, (serial c.dispatch.caps)[(ordinal k).val]? = some (bin f.src.witness k)) := by
  obtain ⟨s,ss,c,cs,recipe,atStage,head,cell,sync,caps,owner,w,external,_,rd⟩ := resolved ord
  obtain ⟨j,frame,z,idx,atQ,atF,atZ,stamp⟩ := App.DenseFirstAdmission.certified_stamp cert snap
  obtain ⟨j',idx',reg⟩ := (App.DenseFirstAdmission.order_iff ..).mp atStage
  have eq : j' = j := Option.some.inj (idx'.symm.trans idx)
  subst j'
  obtain ⟨i,atI⟩ := (App.DenseFirstAdmission.job_cell s ss (some a)).mp cell
  have keys : s.layout.queue[i]? = some standaloneKey := by
    change (s.cached.map Prod.fst ++ s.replay.map Prod.fst)[i]? = _
    rw [← List.map_append,List.getElem?_map,atI]; all_goals rfl
  have syncHead := sync
  rw [recordedLayouts,head,List.map_cons] at syncHead
  change s.layout :: ss.map Stage.layout = layoutOf c.dispatch :: _ at syncHead
  have layout := (List.cons.inj syncHead).1
  have cap : capCheck c a = true := registered_caps (agrees_iff.mpr caps)
  obtain ⟨paid,hit,_⟩ := SourceReadback.recorded_cpu cert.source
  have proper := App.DenseFirstAdmission.captured_proper paid hit head ((cap_spec ..).mp cap).1
  rw [← sync] at proper
  have size := (App.DenseFirstAdmission.proper_job _ proper).1
  obtain ⟨len,good,eqFields⟩ := (App.DenseFirstAdmission.opening_iff a recipe).mp rd
  have dec := ((App.DenseFirstAdmission.good_iff a len).mp good).1
  have actual : App.decode a.owner = some v := by
    rw [owner]; exact (parsed (read_spec readOK).1).1
  have base : recipe.fields.base = v := by
    rw [← eqFields]
    exact Option.some.inj (dec.symm.trans actual)
  obtain ⟨_,_,_,_,_,_,extra,_,_,jobs⟩ := App.DenseFirstAdmission.opening_data rd
  refine ⟨j,s,ss,frame,z,i,recipe,idx,atQ,reg,atF,atZ,stamp,atI,size,rd,base,
    extra.trans external,?_,c,by rw [head]; all_goals rfl,cap,keys,by rw [← layout]; exact keys,?_⟩
  · intro k
    obtain ⟨atK,_,header⟩ := jobs k
    rw [base,w] at header
    exact ⟨atK,header⟩
  · intro k
    rw [caps,w]
    exact (position f.src.witness k).1

/-- Optional independent in-process evidence for delivery::attach,
Records::contains and Book::start. The first coordinate is an abstract
capture identity (Arc identity under a faithful recording), the second
is the original allocation slot. None and abandoned slots are retained.
This data is not in owner.le32, delivery.le32 or starts.le32. -/
structure Origins where
  scope : Nat
  slots : List (Option Words)
  dispatch : List (Nat × Nat)
  tokens : List (Option (Nat × Nat))

def ownerAt (g : Origins) (d : ProducerFiles) (numStarts index : Nat) : Option Nat := do
  let t ← Deliveries.decode d.delivery
  let token ← (g.tokens[index]?).join
  let origin ← g.dispatch[t.receipt.owner]?
  let ws ← (g.slots[origin.2]?).join
  if g.dispatch.length = g.slots.length ∧ g.tokens.length = numStarts ∧
      origin.1 = g.scope ∧ origin.2 = t.receipt.owner ∧ token = origin ∧ ws = d.owner
    then some token.2 else none

theorem owner_slot {g : Origins} {index k n : Nat} (ok : producer d = some v)
    (atOwner : ownerAt g d n index = some k) :
    k = 0 ∧ g.dispatch.length = g.slots.length ∧ g.tokens.length = n ∧
    g.dispatch[0]? = some (g.scope,0) ∧ g.tokens[index]? = some (some (g.scope,0)) ∧
    g.slots[0]? = some (some (App.image v)) := by
  obtain ⟨_,_,t,dec,_,_,_,_,idEq,_⟩ := parsed ok
  unfold ownerAt at atOwner
  simp only [dec,Option.bind_eq_bind,Option.bind_some,idEq] at atOwner
  obtain ⟨token,tk,rest⟩ := Option.bind_eq_some_iff.mp atOwner
  obtain ⟨origin,dispatch,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ws,slot,test⟩ := Option.bind_eq_some_iff.mp rest
  rw [Option.ite_none_right_eq_some,Option.some.injEq] at test
  obtain ⟨⟨len,count,scopeEq,num,equal,words⟩,key⟩ := test
  have originEq : origin = (g.scope,0) := Prod.ext scopeEq num
  rw [equal,originEq] at tk key
  rw [originEq] at dispatch
  rw [num,words,(inventory ok).2.1] at slot
  have nested {α : Type} {p : Option (Option α)} {a : α} (h : p.join = some a) :
      p = some (some a) := by
    cases p with
    | none => contradiction
    | some b => exact congrArg some (show b = some a from h)
  exact ⟨key.symm,len,count,dispatch,nested tk,nested slot⟩

/-- Without the scope evidence there are two token histories with the
same sealed owner and dispatch. The producer and worker byte readers
have exactly the same inputs on both. -/
theorem not_serialized (ok : producer d = some v) :
    let g : Origins := ⟨0,[some d.owner],[(0,0)],[some (0,0)]⟩
    ownerAt g d 1 0 = some 0 ∧ ownerAt {g with tokens := [none]} d 1 0 = none := by
  intro g
  obtain ⟨_,_,t,dec,_,_,_,_,idEq,_⟩ := parsed ok
  have yes : ownerAt g d 1 0 = some 0 := by
    simp only [ownerAt,dec,Option.bind_eq_bind,Option.bind_some,idEq]
    change (if 1 = 1 ∧ 1 = 1 ∧ (0 : Nat) = 0 ∧ (0 : Nat) = 0 ∧
        ((0,0) : Nat × Nat) = (0,0) ∧ d.owner = d.owner then some 0 else none) = some 0
    exact ite_eq_left ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨yes,by rw [ownerAt,dec]; all_goals rfl⟩

variable [DecidableEq U]
  {env : V33.NativeRoute.History.Policy} {book : SourceHistory.Book}
  {rec0 : SourceHistory.Record} {obs : SourceReads.Observations} {calls : SourceReads.Calls}
  {capture : SourceLiveIndex.Capture} {db : V33.NativeRoute.Index} {x : Active}

theorem source_certificate
    (raw : SourceReads.check bits env book rec0 obs calls log qs b m ev = some (capture,db,row)) :
    SourceReadback.Certificate bits env.bad log qs b m ev (SourceHistory.source book rec0) row := by
  have hist := (SourceLiveIndex.check_iff.mp (SourceReads.check_iff.mp raw).2.1).2.2
  exact SourceReadback.certify_iff.mp (SourceHistory.check_iff.mp hist).2

/-- Identify the ordinal without using the local start number as a
global ID. The first stage's first event is forced by matchesRun.
If the release token log exists it is checked at precisely this ID. -/
theorem attribution
    (raw : SourceReads.check bits env book rec0 obs calls log qs b m ev = some (capture,db,row))
    (ord : resolve f qs b.app.scope table row.ticket = some a)
    (bound : join b m ev.journal f = some (t,x)) :
    let j := MemoryReservation.jobIndex x ev.journal t.count
    let jobs := CPU.Reservation.observed row.observed.attempts
    j = 0 ∧ jobs[j]? = some (.memory 11 t.report.winner) ∧
    (FixedExecution.pipeline b.app m x.part.past).phase = .proving .app ∧
    x.cfg m = App.config (App.seed t.base) ∧
    x.state.history.reverse = t.events ∧ x.pending = 0 ∧
    MemoryReservation.pendingEvents ev.journal (MemoryReservation.extract row.observed) = [] ∧
    (row.observed.attempts.map ReleaseDebits.attemptCost).sum =
      108343098657308934144 + ReleaseDebits.journalCost (ev.journal.drop t.count) ∧
    (∀ g k, ownerAt g f.src jobs.length j = some k →
      k = 0 ∧ g.tokens[0]? = some (some (g.scope,0)) ∧
      g.slots[0]? = some (some (App.image t.base))) := by
  intro j jobs
  obtain ⟨_,reg,no,_⟩ := MemoryReservation.source_registered raw
  obtain ⟨seen,cut,_,_,off,splitRows⟩ := joined bound
  have h := cut_spec cut
  obtain ⟨_,_,tail,_,_,_,_,ordered,same,_⟩ :=
    release_start (source_certificate raw) ord (compared seen).header
  have first : (Chronology.events ev.journal)[0]? = some (.memory 11 t.report.winner) := by
    rw [ordered]; all_goals rfl
  have early : MemoryReservation.earlier x ev.journal t.count = [] := by
    rw [MemoryReservation.earlier,off,List.take_zero]
  have nonempty : 0 < (Chronology.events x.part.rows).length := by
    obtain ⟨_,atE,_⟩ := MemoryReservation.memory_event (es := Chronology.events x.part.rows)
      (MemoryReservation.one_start h.found).1
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp atE).choose
  have splitEvents : Chronology.events ev.journal =
      Chronology.events x.part.rows ++ Chronology.events (ev.journal.drop t.count) :=
    by simpa only [Chronology.events,List.flatMap_append] using congrArg Chronology.events splitRows
  have head := first
  rw [splitEvents,List.getElem?_append_left nonempty] at head
  have zero : j = 0 := by
    change MemoryReservation.jobIndex x ev.journal t.count = 0
    rw [MemoryReservation.jobIndex,early]
    cases e : Chronology.events x.part.rows with
    | nil => rw [e] at head; contradiction
    | cons start es =>
      rw [e] at head
      have tag : start = .memory 11 t.report.winner := Option.some.inj head
      rw [tag]; all_goals rfl
  have atJ : jobs[j]? = some (.memory 11 t.report.winner) := by
    rw [zero]; exact (congrArg (fun xs => xs[0]?) same).trans first
  obtain ⟨idle,_,history,phase⟩ := settled bound
  have sum := (accounted cut reg).2.2.2.2.1
  have wait : MemoryReservation.waiting ev.journal (MemoryReservation.extract row.observed) = [] :=
    by rw [MemoryReservation.waiting,no]; all_goals rfl
  rw [early,wait,show ReleaseDebits.journalCost [] = 0 from rfl,
    show ReleaseDebits.cpu [] = 0 from rfl,Nat.zero_add,Nat.add_zero] at sum
  refine ⟨zero,atJ,phase,(configured cut).1,history,idle,no,sum,?_⟩
  intro g k readId
  rw [zero] at readId
  obtain ⟨value,_,_,_,token,slot⟩ := owner_slot h.owner readId
  exact ⟨value,token,slot⟩

end Release

/-! ## An unanswered final batch is outside the preceding read window -/
section Last
open MemoryReservation (pendingEvents waiting)
open ReleaseDebits (cpu journalCost)
variable {log : SourceReadback.Log} {qs : List (Command U)} {b : FixedExecution.Bound U}
  {m : Engine B Z Word} {rs : Journal} {o : ScopeLog D}

/-- Here the supplied event is a position in the recorded outstanding
batch, not a reported winner. The nonce field on an interrupted launch
is never interpreted as a successful work check. -/
theorem final_batch (ok : MemoryReservation.registered log qs b m rs o = true)
    {k : Nat} {w : UInt64}
    (pos : (pendingEvents rs o)[k]? = some (.memory 11 w)) :
    let pre := ((pendingEvents rs o).take k).filterMap CPU.Matches.charge
    let post := ((pendingEvents rs o).drop (k+1)).filterMap CPU.Matches.charge
    let h := Chronology.seen rs
    let drv := FixedExecution.driver b.app m
    (CPU.Reservation.observed o.attempts)[(Chronology.events rs).length+k]? =
      some (.memory 11 w) ∧
    waiting rs o = pre ++ .memory 11 :: post ∧
    (FixedExecution.askNext drv h).isSome = true ∧
    (FixedExecution.bill drv h)[pre.length]? = some (.memory 11) ∧
    (o.attempts.map ReleaseDebits.attemptCost).sum =
      journalCost rs + (cpu pre + (108343098657308934144 + cpu post)) ∧
    journalCost rs + cpu pre + cpu post ≤ 447088810746541768704 := by
  intro pre post h drv
  obtain ⟨_,_,order,audit,_,_,cost,le⟩ := MemoryReservation.registration ok
  have atStart : (CPU.Reservation.observed o.attempts)[(Chronology.events rs).length+k]? =
      some (.memory 11 w) := by
    rw [order,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact pos
  have parts : waiting rs o = pre ++ .memory 11 :: post := by
    obtain ⟨lt,entry⟩ := List.getElem?_eq_some_iff.mp pos
    have eq := List.take_append_drop k (pendingEvents rs o)
    rw [List.drop_eq_getElem_cons lt,entry] at eq
    unfold waiting
    rw [← eq,List.filterMap_append,List.filterMap_cons,CPU.Matches.charge]
  have gate : MemoryReservation.leading (FixedExecution.askNext drv)
      (FixedExecution.bill drv) (drv.count * 2^64) h (waiting rs o) = true :=
    (Bool.and_eq_true_iff.mp audit).2
  have live : (waiting rs o).isEmpty = false := by
    rw [parts]; cases pre <;> rfl
  simp only [MemoryReservation.leading,live,Bool.false_eq_true,↓reduceIte,
    Bool.and_eq_true,decide_eq_true_eq] at gate
  obtain ⟨⟨_,ask⟩,paid⟩ := gate
  have idx := MemoryOccurrence.split_at parts
  have lt := (List.getElem?_eq_some_iff.mp idx).choose
  have bill := congrArg (fun xs : List CPU.Start => xs[pre.length]?) paid
  rw [idx,List.getElem?_take_of_lt lt] at bill
  have value : cpu (waiting rs o) = cpu pre + (108343098657308934144 + cpu post) := by
    rw [parts,MemoryReservation.cpu_append]
    simp only [ReleaseDebits.cpu,List.map_cons,List.sum_cons,MemoryReservation.eleven_price]
  rw [value] at cost le
  unfold ReleaseDebits.cpuLimit at le
  exact ⟨atStart,parts,ask,bill.symm,cost,by omega⟩

theorem failed {endAt : Nat} {events : List Event} {x : Active}
    (ok : checkCut d b m rs endAt events = some (v,x))
    (reg : MemoryReservation.registered log qs b m rs o = true)
    (noneBack : CPU.Reservation.returned o.attempts = []) :
    ∃ j q before a after w, SubmissionBinding.index qs b.app.scope = some j ∧
      qs[j]? = some q ∧ q.scope = b.app.scope ∧
      (GuestPublication.replay q = none → SubmissionBinding.commandAt qs b = none) ∧
      o.attempts = before ++ a :: after ∧ a.entered = true ∧ a.output = none ∧
      a.events[MemoryReservation.jobIndex x rs endAt]? = some (.memory 11 w) ∧
      ReleaseDebits.attemptCost a = journalCost rs + cpu (waiting rs o) ∧
      (∀ z ∈ before ++ after, z.claimed = false ∧ z.entered = false ∧
        z.jobs = 0 ∧ z.events = [] ∧ z.output = none) := by
  obtain ⟨_,j,q,idx,slot,scope,_,_,miss,before,a,after,w,parts,_,entered,no,atJ,price,rest⟩ :=
    MemoryReservation.interrupted reg (cut_spec ok).found noneBack
  rw [(configured ok).2.1] at atJ
  exact ⟨j,q,before,a,after,w,idx,slot,scope,miss,parts,entered,no,atJ,price,rest⟩
end Last

/-! ## Conservation on the original population

Classify one checked application slice per supplied cut. All other
charges stay in the residual. A rejection makes the attribution zero,
never the underlying debit. The existing common column is reconciliation
only. No review, transfer, or receipt threshold is weakened.
-/
section Population
open MemoryReservation (CutInput scopeAt registered invoice)
variable (log : SourceReadback.Log) (qs : List (Command U)) (b : FixedExecution.Bound U)
  (m : Engine B Z Word) (ev : Evidence D) (input : CutInput D) (data : Option ProducerFiles)

def tagged : Bool :=
  match data, scopeAt ev input with
  | some files, some o =>
    registered log qs b m ev.journal o &&
      (checkCut files b m ev.journal input.endAt input.events).isSome
  | _, _ => false

def attributed :=
  if tagged log qs b m ev input data then 108343098657308934144 else 0

theorem split_charge :
    let price := attributed log qs b m ev input data
    let bill := invoice log qs b m ev input
    price ≤ bill.amount ∧
      (price ≠ 0 → bill.linked = true ∧ bill.atCut = price ∧
        bill.amount = bill.beforeCut + price + bill.afterCut + bill.awaiting) := by
  intro price bill
  by_cases yes : tagged log qs b m ev input data = true
  · have value : price = 108343098657308934144 := by
      dsimp only [price,attributed]
      rw [ite_eq_left yes]
    cases data with
    | none =>
      have no : tagged log qs b m ev input none = false := by
        unfold tagged
        cases scopeAt ev input <;> rfl
      rw [no] at yes
      contradiction
    | some files =>
      cases scope : scopeAt ev input with
      | none =>
        unfold tagged at yes
        rw [scope] at yes
        contradiction
      | some o =>
        unfold tagged at yes
        rw [scope] at yes
        obtain ⟨paid,seen⟩ := Bool.and_eq_true_iff.mp yes
        obtain ⟨⟨base,x⟩,cut⟩ := Option.isSome_iff_exists.mp seen
        have h := cut_spec cut
        have layout := (exact_book h.book).1
        have eq := (MemoryReservation.eleven paid h.found layout).1
        have parts : bill.linked = true ∧ bill.atCut = price := by
          change (invoice log qs b m ev input).linked = true ∧
            (invoice log qs b m ev input).atCut = price
          simp only [invoice,scope,ite_eq_left paid,MemoryReservation.detail,h.found]
          exact ⟨True.intro,eq.trans value.symm⟩
        have total : bill.amount = bill.beforeCut + price + bill.afterCut + bill.awaiting := by
          rw [MemoryReservation.Invoice.amount,parts.2]
        exact ⟨by rw [total]; omega,fun _ => ⟨parts.1,parts.2,total⟩⟩
  · have zero : price = 0 := by
      dsimp only [price,attributed]
      rw [ite_eq_right yes]
    rw [zero]
    exact ⟨Nat.zero_le _,fun h => False.elim (h rfl)⟩

variable {T : Type} (labels : C → T) (jobs : T → FixedExecution.Bound U)
  (build : C → FixedExecution.App U → Engine B Z Word) (obs : C → Evidence D)
  (logs : C → SourceReadback.Log) (cuts : C → CutInput D)
  (files : C → Option ProducerFiles) (cs : Finset C)

def portion (i : C) :=
  let jobAt := jobs (labels i)
  attributed (logs i) qs jobAt (build i jobAt.app) (obs i) (cuts i) (files i)

local notation "priceAt" => portion qs labels jobs build obs logs cuts files
local notation "lineAt" => MemoryReservation.line labels jobs build obs qs logs cuts

theorem population :
    (∑ i ∈ cs, priceAt i) + (∑ i ∈ cs, ((lineAt i).amount - priceAt i)) +
      (∑ i ∈ cs, (lineAt i).common) =
    ReleaseDebits.total cs obs (ReleaseDebits.work (FixedExecution.family labels jobs build)) +
      (∑ i ∈ cs, MemoryReservation.extra (obs i) (cuts i)) := by
  rw [← MemoryReservation.reconcile labels jobs build obs qs logs cuts cs,
    ← Finset.sum_add_distrib]
  apply congrArg (fun n => n + ∑ i ∈ cs, (lineAt i).common)
  refine Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le ?_
  exact (split_charge (logs i) qs (jobs (labels i)) (build i (jobs (labels i)).app)
    (obs i) (cuts i) (files i)).1
end Population

/-! ## Construct a stopped event list from the original stream

A fragment lacking the final report can be compared without fitting a
schedule, issuing a second search or requiring App.readRun. Complete
gets its payload only by popping a live ticket. An issued word in a
retrospective file is never inserted into the public issue event.
-/
def visibleTurn (s : State) : Observation → Option Event
  | .start 0 => some .start
  | .work (.poll _ w n old) => some (.poll w n old)
  | .work (.publish _ w n old) => some (.update w n old)
  | .work (.probe _ p) => some (.issue p.index p.value)
  | .work (.complete id) =>
    (Observed.pop id (App.DenseWorkers.live s)).map fun z => .complete id z.1.raw.toNat z.1.passed
  | _ => none

theorem end_turn {s : State} {z : Observation} {e : Event} (ok : visibleTurn s z = some e) :
    (if MemoryStops.ended e then 1 else 0) = (finishedAt z).length := by
  cases z with
  | start n =>
    cases n with
    | zero => cases Option.some.inj ok; rfl
    | succ => contradiction
  | digest | event => contradiction
  | work op =>
    cases op with
    | poll | publish | probe => cases Option.some.inj ok; rfl
    | complete id =>
      rw [visibleTurn] at ok
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
      rfl

def appendTurn (acc : State × List Event) (z : Observation) :
    Option (State × List Event) := do
  let e ← visibleTurn acc.1 z
  let u ← App.DenseWorkers.advance acc.1 z
  return (u,e :: acc.2)

theorem projected {os : List Observation} {s u : State} {es out : List Event}
    (ok : os.foldlM appendTurn (s,es) = some (u,out)) :
    os.foldlM App.DenseWorkers.advance s = some u ∧ out.length = es.length + os.length ∧
    out.countP MemoryStops.ended = es.countP MemoryStops.ended + (os.flatMap finishedAt).length := by
  induction os generalizing s es with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨rfl,rfl,rfl⟩
  | cons z os ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    unfold appendTurn at one
    obtain ⟨e,vis,more⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨a,step,eq⟩ := Option.bind_eq_some_iff.mp more
    have sEq : App.DenseWorkers.advance s z = some a := step
    have nextEq : (a,e :: es) = next := Option.some.inj eq
    subst next
    obtain ⟨fold,len,number⟩ := ih rest
    have endEq := end_turn vis
    rw [List.length_cons] at len
    rw [List.countP_cons,endEq] at number
    refine ⟨?_,by rw [List.length_cons]; omega,?_⟩
    · rw [List.foldlM_cons]
      exact Option.bind_eq_some_iff.mpr ⟨a,sEq,fold⟩
    · rw [number,List.flatMap_cons,List.length_append,Nat.add_assoc]

def prefixCut (d : ProducerFiles) (bs : List Byte) (b : FixedExecution.Bound U)
    (m : Engine B Z Word) (rs : Journal) : Option (Partial × Active) := do
  let y ← stop d bs
  let turns ← y.obs.foldlM appendTurn (beginAt (beforeReport y.base),[])
  let pair ← checkCut d b m rs y.state.issued turns.2.reverse
  if decide (pair.2.part.rows.map recordKey =
      (tickets 0 y.obs).map (fun z => packetKey z.2)) then some (y,pair.2) else none

theorem prefix_account {b : FixedExecution.Bound U} {m : Engine B Z Word} {rs : Journal}
    {x : Active} {log : SourceReadback.Log} {qs : List (Command U)} {o : ScopeLog D}
    (ok : prefixCut d bs b m rs = some (y,x))
    (reg : MemoryReservation.registered log qs b m rs o = true) :
    stop d bs = some y ∧
    checkCut d b m rs y.state.issued x.state.history.reverse = some (y.base,x) ∧
    x.state.history.length = y.obs.length ∧
    x.state.history.countP MemoryStops.ended = (y.obs.flatMap finishedAt).length ∧
    x.pending = (App.DenseWorkers.live y.state).length ∧ x.done + (App.DenseWorkers.live y.state).length ≤ 2 ∧
    x.part.rows.length = y.state.issued ∧
    (o.attempts.map ReleaseDebits.attemptCost).sum =
      108343098657308934144 + (ReleaseDebits.journalCost (rs.drop y.state.issued) +
        ReleaseDebits.cpu (MemoryReservation.waiting rs o)) := by
  unfold prefixCut at ok
  obtain ⟨part,parsedStop,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨u,es⟩,fold,more⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨base,a⟩,cut,test⟩ := Option.bind_eq_some_iff.mp more
  simp only [Option.ite_none_right_eq_some,Option.some.injEq,Prod.mk.injEq,
    decide_eq_true_eq] at test
  obtain ⟨keys,py,ax⟩ := test
  subst part
  subst a
  have h := cut_spec cut
  obtain ⟨owner,_,_,_,run⟩ := stop_spec parsedStop
  have eq := Option.some.inj (h.owner.symm.trans owner)
  subst base
  obtain ⟨_,len,n⟩ := projected fold
  rw [List.length_nil,Nat.zero_add] at len
  rw [List.countP_nil,Nat.zero_add] at n
  have order := (MemoryReservation.selected h.found).2.2.2.2.2.1
  have back : es = x.state.history := by
    simpa only [List.reverse_reverse] using congrArg List.reverse order
  rw [back] at len n cut
  have size := congrArg List.length keys
  rw [List.length_map,List.length_map,← (outstanding run).2.1] at size
  have balance := (stopped parsedStop).1
  obtain ⟨_,held,cores,_,sum,_⟩ := accounted cut reg
  have pending : x.pending = (App.DenseWorkers.live y.state).length := by omega
  rw [pending] at cores
  have empty : MemoryReservation.earlier x rs y.state.issued = [] := by
    rw [MemoryReservation.earlier,MemoryReservation.Active.window]
    change rs.take (y.state.issued - x.part.rows.length) = []
    rw [size,Nat.sub_self,List.take_zero]
  rw [empty,show ReleaseDebits.journalCost [] = 0 from rfl,Nat.zero_add] at sum
  exact ⟨parsedStop,cut,len,n,pending,cores,size,sum⟩

/-! ## Prevent promotion of the isolated diagnostic into a release run

F09C has a batch and binary handle, not the registration ordinal. Check
the low/high limbs against the selected application call and use the
unmodified caller tape. Even a pass is only a necessary comparison.
-/
def batchNumber (w : Words) : Option Nat := do
  let lo ← w[1]?
  let hi ← w[2]?
  some (lo.toNat + 2^32 * hi.toNat)

theorem diagnostic_batch (ok : producer d = some v) :
    batchNumber d.owner = some 0x1020304050607080 ∧
    d.owner.take 9 = [0x43393046,0x50607080,0x10203040,0,0,0,1,0,0] := by
  rw [(inventory ok).2.1]
  exact ⟨rfl,rfl⟩

def dispatchGuard (b : FixedExecution.Bound U) (d : ProducerFiles) (tape : List Byte) :=
  decide (batchNumber d.owner = some b.app.id.toNat ∧
    wordsOf tape = some b.app.nd ∧ b.app.nd.length = 3886)

theorem guard_iff (b : FixedExecution.Bound U) (tape : List Byte) (ok : producer d = some v) :
    dispatchGuard b d tape = true ↔
      b.site.pending.number.toNat = 0x1020304050607080 ∧
      tape = b.guest.raw ∧ b.guest.tape.length = 3886 := by
  have le : wordsOf tape = some b.app.nd ↔ tape = b.guest.raw := by
    rw [← b.tape]
    constructor
    · intro yes
      exact (NC4.Sparse.bytes_words yes).symm.trans (NC4.Sparse.bytes_words b.guest.decoded)
    · intro eq
      rw [eq]; exact b.guest.decoded
  rw [dispatchGuard,decide_eq_true_eq,le,(diagnostic_batch ok).1,Option.some.injEq,
    b.number,← b.tape]
  exact and_congr eq_comm Iff.rfl

/-- Pure saved-file entry, with the owner's LE32 inverse and exact
original bytes of starts, events and observations. -/
structure Raw where
  owner : List Byte
  witness : List Byte
  delivery : List Byte
  challenges : List Byte
  starts : List Byte
  events : List Byte
  observations : List Byte

def load (z : Raw) : Option Files := do
  let owner ← wordsOf z.owner
  let ws ← wordsOf z.witness
  let row ← wordsOf z.delivery
  let e ← wordsOf z.challenges
  some ⟨⟨owner,ws,row⟩,z.starts,z.events,e,z.observations⟩

def saved (z : Raw) := (load z).bind compare

theorem saved_bytes {z : Raw} (ok : saved z = some t) :
    ∃ f, compare f = some t ∧
      bytesOf f.src.owner = z.owner ∧ bytesOf f.src.witness = z.witness ∧
      bytesOf f.src.delivery = z.delivery ∧ bytesOf f.external = z.challenges ∧
      f.st = z.starts ∧ f.ev = z.events ∧ f.wire = z.observations ∧
      App.readRun z.starts z.events = some t.report ∧
      ObservationWire.decode z.observations = some t.obs := by
  obtain ⟨f,got,pass⟩ := Option.bind_eq_some_iff.mp ok
  have checked := compared pass
  have run := (read_spec checked.header).2.1
  unfold load at got
  obtain ⟨owner,h,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨ws,w,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨row,p,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨e,external,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  exact ⟨_,pass,NC4.Sparse.bytes_words h,NC4.Sparse.bytes_words w,NC4.Sparse.bytes_words p,
    NC4.Sparse.bytes_words external,rfl,rfl,rfl,run,checked.decoded⟩

/-!
Server comparison on existing private inputs only. From cs_formal_verification/syscoin
with the pinned Lean environment and the new module available, first run

    python3 -IB check_app_work.py "$FF09_APP_GUEST" "$FF09_APP_WORDS" "$FF09_APP_OUTPUT"
    lean --run inspect_deliveries.lean --app "$FF09_APP_OUTPUT"
    lean --run inspect_app_witness.lean "$FF09_APP_OUTPUT" "$FF09_RECOMPUTED_CAP" "$FF09_ALL_CAPS"
    lean -s524288 --run inspect_app_workers.lean "$FF09_APP_OUTPUT"

The witness command needs the two separately retained diagnostic files.
Do not substitute a standalone job directory. A small private driver for
this module (save as inspect_attribution.lean outside the proof roots)

    import NativeWorkMemoryAttribution
    open Ledger.NativeAdaptiveOracle.Blocks.Concrete
    open Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryAttribution
    def main (args : List String) : IO Unit := do
      let [dir,ws] := args | throw (IO.userError "application directory and full caps")
      let root : System.FilePath := dir
      unless ← (root/"complete").pathExists do throw (IO.userError "incomplete capture")
      let readFile : System.FilePath → IO (List NC4.Sparse.Byte) := fun p => do
        return ArchiveReader.bytes (← IO.FS.readBinFile p)
      let z : Raw := ⟨(← readFile (root/"owner.le32")), (← readFile ws),
        (← readFile (root/"delivery.le32")), (← readFile (root/"challenges.le32")),
        (← readFile (root/"starts.le32")), (← readFile (root/"events.le32")),
        (← readFile (root/"observations.le32"))⟩
      let some t := saved z | throw (IO.userError "saved comparison rejected")
      IO.println s!"isolated app only, issues {t.count}, lanes {t.report.lengths}"

    lean -s524288 --run inspect_attribution.lean "$FF09_APP_OUTPUT" "$FF09_ALL_CAPS"

Use a trusted capture boundary. The original writer checked a common
scope before saving. An isolated file set does not contain its Arc, the
full reservation vector, originals of denied claims, an independent engine,
the protected dispatch requests or the full release journal. A completed
report cannot reconstruct a lost outstanding batch, private unfinished
words, or the other seven digest limbs of a probe. Keep polls, completions,
publication predecessors, read metadata and discard flags at their original
indices. Retain both incomplete byte tails and all unlinked invoices.
The isolated test stops before prove. The full-witness diagnostic stops before
the search. These comparisons have no distributional consequence.
-/

#print axioms MemoryAttribution.Slot
#print axioms MemoryAttribution.machines
#print axioms MemoryAttribution.delegations
#print axioms MemoryAttribution.ordinal
#print axioms MemoryAttribution.atOrdinal
#print axioms MemoryAttribution.slot_order
#print axioms MemoryAttribution.bin
#print axioms MemoryAttribution.built
#print axioms MemoryAttribution.agrees
#print axioms MemoryAttribution.agrees_iff
#print axioms MemoryAttribution.serial
#print axioms MemoryAttribution.built_indices
#print axioms MemoryAttribution.position
#print axioms MemoryAttribution.registered_caps
#print axioms MemoryAttribution.ProducerFiles
#print axioms MemoryAttribution.producer
#print axioms MemoryAttribution.parsed
#print axioms MemoryAttribution.inventory
#print axioms MemoryAttribution.Files
#print axioms MemoryAttribution.read
#print axioms MemoryAttribution.read_spec
#print axioms MemoryAttribution.with_packets
#print axioms MemoryAttribution.source
#print axioms MemoryAttribution.launch
#print axioms MemoryAttribution.preimage
#print axioms MemoryAttribution.launch_valid
#print axioms MemoryAttribution.startRow
#print axioms MemoryAttribution.wire_launch
#print axioms MemoryAttribution.lane_bytes
#print axioms MemoryAttribution.job
#print axioms MemoryAttribution.beginAt
#print axioms MemoryAttribution.throughReport
#print axioms MemoryAttribution.Trace
#print axioms MemoryAttribution.compare
#print axioms MemoryAttribution.Trace.events
#print axioms MemoryAttribution.Trace.count
#print axioms MemoryAttribution.Trace.job
#print axioms MemoryAttribution.Checked
#print axioms MemoryAttribution.compared
#print axioms MemoryAttribution.worker_order
#print axioms MemoryAttribution.lane_counts
#print axioms MemoryAttribution.verified_probe
#print axioms MemoryAttribution.op_at
#print axioms MemoryAttribution.occurrence
#print axioms MemoryAttribution.priced
#print axioms MemoryAttribution.unpatched
#print axioms MemoryAttribution.cannot_pack
#print axioms MemoryAttribution.hidden
#print axioms MemoryAttribution.beforeReport
#print axioms MemoryAttribution.no_future
#print axioms MemoryAttribution.localOnly
#print axioms MemoryAttribution.started
#print axioms MemoryAttribution.Partial
#print axioms MemoryAttribution.stop
#print axioms MemoryAttribution.stop_spec
#print axioms MemoryAttribution.outstanding
#print axioms MemoryAttribution.stopped
#print axioms MemoryAttribution.beforeFrame
#print axioms MemoryAttribution.app_phase
#print axioms MemoryAttribution.selected_app
#print axioms MemoryAttribution.bookCheck
#print axioms MemoryAttribution.exact_book
#print axioms MemoryAttribution.rowSource
#print axioms MemoryAttribution.checkCut
#print axioms MemoryAttribution.Cut
#print axioms MemoryAttribution.cut_spec
#print axioms MemoryAttribution.configured
#print axioms MemoryAttribution.accounted
#print axioms MemoryAttribution.Fingerprint
#print axioms MemoryAttribution.recordKey
#print axioms MemoryAttribution.packetKey
#print axioms MemoryAttribution.join
#print axioms MemoryAttribution.joined
#print axioms MemoryAttribution.completed_count
#print axioms MemoryAttribution.reverse_count
#print axioms MemoryAttribution.settled
#print axioms MemoryAttribution.journal_at
#print axioms MemoryAttribution.unique_charge
#print axioms MemoryAttribution.slot_memory
#print axioms MemoryAttribution.derived_tickets
#print axioms MemoryAttribution.retained
#print axioms MemoryAttribution.atWinner
#print axioms MemoryAttribution.hostPair
#print axioms MemoryAttribution.winner_args
#print axioms MemoryAttribution.host_positions
#print axioms MemoryAttribution.host_residual
#print axioms MemoryAttribution.testFirst
#print axioms MemoryAttribution.resolve
#print axioms MemoryAttribution.resolved
#print axioms MemoryAttribution.stage_head
#print axioms MemoryAttribution.release_start
#print axioms MemoryAttribution.release_slots
#print axioms MemoryAttribution.Origins
#print axioms MemoryAttribution.ownerAt
#print axioms MemoryAttribution.owner_slot
#print axioms MemoryAttribution.not_serialized
#print axioms MemoryAttribution.source_certificate
#print axioms MemoryAttribution.attribution
#print axioms MemoryAttribution.final_batch
#print axioms MemoryAttribution.failed
#print axioms MemoryAttribution.tagged
#print axioms MemoryAttribution.attributed
#print axioms MemoryAttribution.split_charge
#print axioms MemoryAttribution.portion
#print axioms MemoryAttribution.population
#print axioms MemoryAttribution.visibleTurn
#print axioms MemoryAttribution.end_turn
#print axioms MemoryAttribution.appendTurn
#print axioms MemoryAttribution.projected
#print axioms MemoryAttribution.prefixCut
#print axioms MemoryAttribution.prefix_account
#print axioms MemoryAttribution.batchNumber
#print axioms MemoryAttribution.diagnostic_batch
#print axioms MemoryAttribution.dispatchGuard
#print axioms MemoryAttribution.guard_iff
#print axioms MemoryAttribution.Raw
#print axioms MemoryAttribution.load
#print axioms MemoryAttribution.saved
#print axioms MemoryAttribution.saved_bytes

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryAttribution
