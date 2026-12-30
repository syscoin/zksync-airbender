import NativeWorkFirstAdmission
import NativeWorkFirstCoverage
import NativeWorkMemoryOccurrence
import NativeWorkProbePacket
import NativeWorkSchedule
import NativeWorkReadCheck
import NativeWorkEventWire
import NativeWorkGuestPublication
import NativeWorkFixedInputs
import NativeWorkOuterSource
import NativeWorkMemoryDecode
import NativeWorkMemoryLabels
import NativeWorkReleaseDebits
import NativeWorkBudgetProjection
import NativeWorkWorkerProgress
import NativeWorkMemoryStops
import NativeWorkMemoryAttachment
import NativeWorkAppCommitment
import NativeWorkAppReplay
import NativeWorkAppWorkers
import NativeWorkObservationWire
import NativeWorkAppWitness
import NativeWorkAppMasks
import NativeWorkAppDenseLookup
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseFoldResidual
import NativeWorkWorkerEvents
import NativeWorkRecordedRun
import NativeWorkLaunchSequence
import NativeWorkObservedSequence
import NativeWorkFinalizeRead
import NativeWorkHashRead
import NativeWorkMatches
import NativeWorkReservation
import NativeWorkSourceReadback
import NativeWorkFixedExecution
import NativeStatementDraw
import NativeStatementSampler
import NC4Sparse

/-!
FF09 v33. Source correspondence at 248be22672d23f8fe3ddb8d16d0486ca787368f7.
The producer takes no nominated external words. There are distinct cuts
at commitment, issue, completion, join, finalization, host draw and proof
dispatch. The registered policy may stop. All assertions about recorded
outputs use the original ordinal and a comparison against that execution.

Rust sources at this revision, with one-based line numbers

* execution_prover/src/prover/baby_bear/proof_artifacts.rs 33-171, 268-307,
  317-381 and execution_prover/src/caps.rs 4-21. CommitMemoryResult precedes
  search. Join per-coset caps in tree order. Count sequences, including
  standalone once. The host uses the original seed and search.1.
* circuit_defs/trace_and_split/src/lib.rs 439-532. Register triples,
  padded PC, sorted nonempty machine families, standalone cap followed
  by padded top bits, then sorted delegations. The owner file and the
  hash message have different orders. The specialization below uses the
  measured 5757 application shape and its specific owner decoder.
* transcript/src/pow.rs 943-1231 and transcript/src/blake2s.rs 367-428.
  At 19 bits the worker loop is parallel, with 65536 consecutive nonces
  per chunk. Relaxed poll and publication order are inputs. With
  deterministic_pow the update is fetch_min and polling stops at a
  base at least the published value. Otherwise it is first publication.
  The candidate predicate uses one word. The joined result is verified
  before search recording. The audit can already contain the eight-word
  verification digest. The schedule's probe view has just word zero.
* prover/src/definitions/mod.rs 211-343 and transcript/src/blake2s.rs
  325-358, 630-671. Verify again, then iterate the resulting digest
  from lane zero. Skip one word. Raw BabyBear reduction in Ext6 order
  c0.c0, c0.c1, c1.c0, c1.c1, c2.c0, c2.c1. Six linear terms then one
  additive term. See field/src/baby_bear/{base,ext6}.rs.
* execution_prover/src/prover/baby_bear/pipeline/{cache_seed.rs 67-90,
  results.rs 96-117} copy the same value into both kinds of ProofRequest.
  cpu_execution_prover/src/jobs/baby_bear/proof.rs 36-98 and
  prover/src/gkr/prover/mod.rs 970-1068 use those challenges before
  lookup work. Later proof data need not exist at memory launch.
* prover_pipeline/src/lib.rs 1075-1105, 1579-1619 records the proof
  memory nonce separately from lookup nonces and before base exit
  validation. full_statement_verifier/src/program_proof.rs 191-245,
  310-331 serializes the first available RISC-V proof's external words
  early and the two memory limbs after delegations. Compare this copy
  separately. The body excludes prepended setups.

These are source-level interfaces. Authentic capture, completeness,
scheduler registration and the link to a running executable are external.
There is no conversion of adaptive outputs into a static source list.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4200000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstExternal

open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf)
open Blocks.Concrete
open Blocks.WorkView (Seen Visible)
open CPU.Bridge.Sequence
open CPU.Bridge.Worker (Config)
open CPU.Bridge.Worker.Events (Schedule Machine Event)
open CPU.Bridge.Worker.RecordedRun (Input)
open DenseFirstAdmission (Opening)
open DenseFirstCoverage (Recipe)
open MemoryOccurrence (Block)
open BudgetProjection (Journal Evidence)

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed
attribute [local irreducible] NativeMemoryTrials.space Fintype.card
attribute [local irreducible] FixedExecution.driver GuestPublication.replay
attribute [local irreducible] DenseWhir.registered DenseWhir.replay DenseDispatch.concrete

variable {U B K A D C : Type}

/-! ## Commitment and encoding, independent of every worker answer -/

def low (n : UInt64) : Word := BitVec.ofNat 32 n.toNat
def high (n : UInt64) : Word := BitVec.ofNat 32 (n.toNat / 2^32)

def root (msg : Words) (n : UInt64) :=
  Statement.workSeed (Blake.hashes.hash msg) (low n) (high n)

def produce (msg : Words) (n : UInt64) : Words := Statement.challenges (root msg n)

def candidate (msg : Words) (n : UInt64) : Words :=
  List.ofFn (Blake.hashes.hash msg) ++ [low n,high n]

theorem limbs (n : UInt64) :
    (low n).toNat = n.toNat % 2^32 ∧ (high n).toNat = n.toNat / 2^32 ∧
      Statement.packedNonce (low n) (high n) = n.toNat := by
  have upper : n.toNat / 2^32 < 2^32 := by
    have bound : n.toNat < 2^64 := n.toBitVec.isLt
    omega
  have hi : (high n).toNat = n.toNat / 2^32 := by
    rw [high,BitVec.toNat_ofNat,Nat.mod_eq_of_lt upper]
  have lo : (low n).toNat = n.toNat % 2^32 := by rw [low,BitVec.toNat_ofNat]
  refine ⟨lo,hi,?_⟩
  rw [Statement.packedNonce,lo,hi,Nat.mul_comm,Nat.mod_add_div]

theorem bytes_length (ws : Words) : (bytesOf ws).length = ws.length * 4 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (NC4.Sparse.le w ++ bytesOf ws).length = _
    rw [List.length_append,ih,List.length_cons]
    have four : (NC4.Sparse.le w).length = 4 := rfl
    omega

theorem nonce_input (msg : Words) (n : UInt64) :
    root msg n = Blake.hashes.hash (candidate msg n) ∧
    (bytesOf (candidate msg n)).length = 40 ∧
    bytesOf (candidate msg n) =
      bytesOf (List.ofFn (Blake.hashes.hash msg)) ++ bytesOf [low n,high n] := by
  refine ⟨?_,?_,?_⟩
  · unfold root candidate Statement.workSeed; rfl
  · rw [bytes_length,candidate,List.length_append,List.length_ofFn]
    all_goals rfl
  · simp only [candidate,bytesOf,List.flatMap_append]

theorem word_order (msg : Words) (n : UInt64) :
    (produce msg n).length = 42 ∧ (bytesOf (produce msg n)).length = 168 ∧
    (produce msg n).all canonical = true ∧
    ∀ (j : Fin 7) (i : Fin 6),
      (produce msg n)[j.val*6+i.val]? =
        some (reduceRaw (Statement.lane (root msg n) (1+(j.val*6+i.val)))) := by
  obtain ⟨len,valid⟩ := Statement.canonical_draw (root msg n)
  refine ⟨len,?_,valid,?_⟩
  · rw [bytes_length,produce,len]
  · intro j i
    exact Statement.challenge_at _ (by omega)

/-- At disclosure the work lane has been skipped. Five advances are
needed for the remaining 35 words. The last five lanes are unused. -/
theorem digest_positions :
    (∀ k : Fin 42, (1+k.val)/8 ≤ 5 ∧ ((1+k.val)/8 = 0 ↔ k.val < 7)) ∧
    (∀ j : Fin 7, ∀ i : Fin 6, (1+j.val*6+i.val)/8 = 5 ↔ 39 ≤ j.val*6+i.val) ∧
    (1+41 : Nat) / 8 = 5 ∧ (1+41 : Nat) % 8 = 2 := by
  refine ⟨fun k => ?_,fun j i => ?_,rfl,rfl⟩ <;> omega

/-- Both encodings are checked as bytes, with no padding or prefix
acceptance. The sender does not use a saved vector as an input. -/
def compareBytes (msg : Words) (n : UInt64) (raw : List Byte) :=
  decide (wordsOf raw = some (produce msg n))

theorem compare_exact (msg : Words) (n : UInt64) (raw : List Byte) :
    compareBytes msg n raw = true ↔ raw = bytesOf (produce msg n) := by
  rw [compareBytes,decide_eq_true_eq]
  exact ⟨fun h => (NC4.Sparse.bytes_words h).symm,fun h => by rw [h,NC4.Sparse.words_bytes]⟩

theorem section_length (tags : Words) (cs : List Words)
    (lens : cs.map List.length = List.replicate tags.length 128) :
    (App.sectionWords tags cs).length = tags.length * 144 := by
  induction tags generalizing cs with
  | nil => simp [App.sectionWords]
  | cons tag ts ih =>
    cases cs with
    | nil => simp [List.replicate_succ] at lens
    | cons c cs =>
      rw [List.map_cons,List.length_cons,List.replicate_succ,List.cons.injEq] at lens
      change (App.tagged tag c ++ App.sectionWords ts cs).length = _
      rw [List.length_append,ih cs lens.2,List.length_cons,App.tagged,List.length_cons,
        List.length_append,List.length_replicate,lens.1]
      omega

/-- The owner contains the endpoint encoding, family caps and tops.
Only its parsed commitment is input to the memory computation. -/
structure Commitment where
  owner : Words
  witness : Words

def Commitment.view (a : Commitment) := App.parse a.owner
def Commitment.msg (a : Commitment) := App.message a.view
def Commitment.seed (a : Commitment) := App.seed a.view
def Commitment.valid (a : Commitment) :=
  decide (App.decode a.owner = some a.view) && Witness.check a.owner a.witness

theorem committed {a : Commitment} (ok : a.valid = true) :
    a.owner.length = 1589 ∧ a.view.tops.length = 8 ∧ a.view.init.length = 128 ∧
    a.msg = Witness.fresh (Witness.flat a.witness) a.view.tops ∧
    a.msg.length = 1712 ∧ (bytesOf a.msg).length = 6848 ∧
    a.seed = Blake.hashes.hash a.msg ∧
    (∀ i : Witness.Index, (Witness.flat a.witness i).length = 128) := by
  obtain ⟨dec,check⟩ := Bool.and_eq_true_iff.mp ok
  have read : App.decode a.owner = some a.view := of_decide_eq_true dec
  obtain ⟨owner,_,geom,_⟩ := App.canonical_owner read
  unfold App.geometry at geom
  obtain ⟨tops,init,main,_,rest⟩ := of_decide_eq_true geom
  have left := section_length App.machines a.view.main main
  have right := section_length App.others a.view.rest rest
  have inner : (joinCap false a.view.blake).length = 128 := by
    rw [← (Witness.recovered check read).2]
    exact (Witness.exact_file check).2.2.2 7
  have len : a.msg.length = 1712 := by
    have regs : RegisterTrace.observed.length = 99 := by decide +kernel
    have tag (w : Word) (v : Words) : (App.tagged w v).length = 16 + v.length := by
      simp only [App.tagged,List.length_cons,List.length_append,List.length_replicate]
      omega
    simp only [Commitment.msg,App.message,App.beforeBlake,List.length_append,regs,
      List.length_replicate,left,right,tag,init,tops,inner,List.length_nil]
    all_goals rfl
  exact ⟨owner,tops,init,(Witness.preimage check read).symm,len,
    by rw [bytes_length,len],rfl,(Witness.exact_file check).2.2.2⟩


/-! ## Same launch, recheck and host buffer -/

section Values
variable {x : Block} {t : Observed.Capture} {det : Bool}

theorem from_memory (ok : x.accept t det = true) :
    ∃ hdr count ms ds, x.job.l.src = .memory hdr count ms ds := by
  have kind := (MemoryOccurrence.worker ok).2.2.2.2.2.1
  cases src : x.job.l.src with
  | lookup k init hdr => rw [src] at kind; contradiction
  | memory hdr count ms ds => exact ⟨hdr,count,ms,ds,rfl⟩

theorem block_words (ok : x.accept t det = true) :
    x.job.l.bits = 19 ∧ x.job.final.lo = low x.job.winner ∧
    x.job.final.hi = high x.job.winner ∧
    x.job.final.output = (root x.message x.job.winner).get ∧
    (x.job.final.output 0).toNat ≤ 8191 ∧
    x.job.padded.length = 48 ∧
    (∃ raw : Words, raw.length = 42 ∧ x.job.padded.take 43 = x.job.final.output 0 :: raw) ∧
    x.job.reduced = produce x.message x.job.winner ∧
    MemoryAttachment.external (HashRead.memoryValue (x.job.final.blocks 5)).2 =
      x.job.reduced := by
  obtain ⟨_,rc,paid,⟨a,got,pad,red,_⟩,_⟩ := MemoryOccurrence.search ok
  obtain ⟨hdr,count,ms,ds,src⟩ := from_memory ok
  have kind := (MemoryOccurrence.worker ok).2.2.2.2.2.1
  have width : x.job.l.bits = 19 := by rw [rc.launch.width,src]; rfl
  have lo : x.job.final.lo = low x.job.winner :=
    BitVec.eq_of_toNat_eq (rc.fields.2.1.trans (limbs _).1.symm)
  have hi : x.job.final.hi = high x.job.winner :=
    BitVec.eq_of_toNat_eq (rc.fields.2.2.1.trans (limbs _).2.1.symm)
  have out := rc.fields.2.2.2.2
  have eq : x.job.reduced = Statement.challenges
      (Statement.workSeed x.job.l.src.seed x.job.final.lo x.job.final.hi) :=
    red.trans (rc.memory got src).1
  have truth := rc.projection.1
  rw [FinalizeRead.Row.project,ite_eq_left paid,ite_eq_left kind,HashRead.Reading.Checked]
    at truth
  have vis : MemoryAttachment.external (HashRead.memoryValue (x.job.final.blocks 5)).2 =
      x.job.reduced := by
    rw [(HashRead.memory_lanes rc.args truth.2).1,eq]
    exact MemoryAttachment.native_words _ _ _
  rw [lo,hi] at out eq
  rw [FinalizeRead.Row.passed,HashRead.passes,decide_eq_true_eq,
    rc.fields.2.2.2.1,width] at paid
  have buf := rc.sampler got
  simp only [ite_eq_left kind] at buf
  change x.job.padded = a.padded at pad
  refine ⟨width,lo,hi,out,paid,by rw [pad]; exact buf.2.2.1,?_,eq,vis⟩
  rw [pad]
  exact ⟨a.raw,buf.2.1,buf.2.2.2.1⟩

/-- The launch seed, worker geometry and mode are checked independently
of whether a proposed clock policy explains its trace. -/
theorem worker_config (ok : x.accept t det = true) :
    x.job.c.deterministic = det ∧
    x.job.c.seed = Statement.digest (Blake.hashes.hash x.message) ∧
    x.job.c.cores = x.job.l.cores ∧
    Observed.tag x.job.c.header.slot = Observed.tag x.job.l.src.slot := by
  unfold MemoryOccurrence.Block.accept at ok
  obtain ⟨data,_⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨mode,_,link,_⟩ := of_decide_eq_true data
  simp only [Observed.linked,Bool.and_eq_true,decide_eq_true_eq] at link
  exact ⟨mode,List.ofFn_injective link.1.2,link.2,link.1.1⟩

end Values

/-! ## Select by order in the original ticket

The equality of the *entire* vectors is retained. The head is the first
memory start of the returned ticket in this profile. This is not a
search for a run whose nonce or output matches the receipt. -/

section Tickets
variable {bits : Nat} {bad : Adapter.Reader} {reg : SourceReadback.Log}
  {qs : List (GuestPublication.Command U)} {b : FixedExecution.Bound U}
  {m : FixedExecution.Engine B K A} {ev : Evidence D} {src : SubmissionBinding.Source}
  {raw : MemoryOccurrence.Bundle} {out : MemoryOccurrence.Output}

structure Located (log : Journal) (raw : MemoryOccurrence.Bundle)
    (out : MemoryOccurrence.Output) (c : CPU.Matches.Capture D) (x : Block) : Prop where
  passed : x.accept out.labels.capture raw.saved.deterministic = true
  width : x.width = c.dispatch.caps.count
  nonce : x.job.winner = c.memory
  atStart : (Chronology.events log)[x.sid]? = some (.memory x.width x.job.winner)
  saved : (raw.saved.jobs[x.sid]?).bind id = some x.job
  wire : ∃ (l : List Observed.Op) (p : ProbePacket.Packet) (u : List Observed.Op) (q : Nat),
    x.ops = l ++ .probe x.sid p :: u ∧
    FinalizeRead.Winner x.job.l x.job.winner x.job.final p
      (ProbePacket.ordinal p.index (Observed.packets l)) ∧
    l.length < q ∧ q < x.ops.length ∧
    ObservationWire.At raw.labels.wire (x.base+1+l.length) (.work (.probe x.sid p)) ∧
    ObservationWire.At raw.labels.wire (x.base+1+q) (.work (.complete (x.base+1+l.length))) ∧
    (Observed.completions x.ops).Nodup
  host : ∃ (i j : Nat) (v d : Chronology.Record Blocks.Request), log[i]? = some v ∧ log[j]? = some d ∧ i < j ∧
    v.read.key = (x.job.final.args x.job.l).request ∧
    d.read.key = (x.job.final.args x.job.l).request ∧
    v.read.reading = x.job.final.verify ∧
    d.read.reading = .memory (x.job.final.blocks 5) ∧
    ReleaseDebits.readCode v.read.pair = none ∧
    MemoryDecode.cell (x.job.final.args x.job.l).request (x.job.final.blocks 5) ∈
      ReleaseDebits.names log

theorem first_ticket
    (ok : MemoryOccurrence.check bits bad reg qs b m ev src raw = some out) :
    ∃ (a : HistoryRead.Observation D) (t : CPU.Reservation.Output D)
        (c : CPU.Matches.Capture D) (cs : List (CPU.Matches.Capture D)) (x : Block) (xs : List Block),
      ev.capture = some a ∧ CPU.Reservation.replay Integrated.quota a.used a.attempts = true ∧
      t ∈ CPU.Reservation.returned a.attempts ∧
      t.runs = c :: cs ∧ out.blocks = x :: xs ∧
      xs.map MemoryOccurrence.Block.spec =
        cs.map (fun y => (y.dispatch.caps.count,y.memory)) ∧
      GuestPublication.auditAt (FixedExecution.selection b) (OuterSource.program b m)
        ev.journal = true ∧
      Located ev.journal raw out c x ∧
      x.job.reduced = produce x.message c.memory ∧
      ReleaseDebits.journalCost ev.journal = (a.attempts.map ReleaseDebits.attemptCost).sum ∧
      ReleaseDebits.journalCost ev.journal ≤ ReleaseDebits.cpuLimit := by
  obtain ⟨a,t,h,cap,released,dec,bind⟩ := MemoryOccurrence.checked ok
  obtain ⟨_,audit,_,vector,_,cost,limit⟩ := MemoryOccurrence.registration released
  obtain ⟨paid,hit,_⟩ := SourceReadback.recorded_cpu (SourceReadback.released_iff.mp released)
  have ordered := (MemoryOccurrence.bound bind).1.trans vector
  cases blocks : out.blocks with
  | nil =>
    have len := (MemoryOccurrence.debit ok).2.1
    rw [blocks,List.length_nil] at len
    omega
  | cons x xs =>
    cases runs : t.runs with
    | nil =>
      rw [blocks,runs,List.map_cons,List.map_nil] at ordered
      contradiction
    | cons c cs =>
      rw [blocks,runs,List.map_cons,List.map_cons] at ordered
      have first : (x.width,x.job.winner) = (c.dispatch.caps.count,c.memory) :=
        (List.cons.inj ordered).1
      obtain ⟨width,nonce⟩ := Prod.mk.inj first
      obtain ⟨pass,atStart,saved,_⟩ := (MemoryOccurrence.bound bind).2.1 x
        (by rw [blocks]; exact List.mem_cons_self ..)
      obtain ⟨l,p,u,q,cut,_,win,lt,qt,iss,done,nd,_⟩ :=
        MemoryOccurrence.winner (MemoryDecode.decoded dec).1 pass
      rw [blocks] at bind
      obtain ⟨i,j,v,d,_,_,iv,jd,ij,kv,kd,ver,draw,zero,_,name⟩ :=
        MemoryOccurrence.host_value (l := []) (x := x) (u := xs) bind audit
      have ext := (block_words pass).2.2.2.2.2.2.2.1
      rw [nonce] at ext
      exact ⟨a,t,c,cs,x,xs,cap,paid,hit,runs,rfl,(List.cons.inj ordered).2,audit,
        ⟨pass,width,nonce,atStart,saved,⟨l,p,u,q,cut,win,lt,qt,iss,done,nd⟩,
          ⟨i,j,v,d,iv,jd,ij,kv,kd,ver,draw,zero,name⟩⟩,ext,cost,limit⟩

end Tickets

/-! ## Test a previously fixed policy at every observed turn

The word on issue is backfilled. It affects the state of that worker,
never the argument to the scheduler at issue. A completion has to agree
with the state produced by step. The scheduler is an argument, never
synthesized from the observed worker list. -/

section Policy
open CPU.Bridge.Worker.Events
open CPU.Bridge.Worker.RecordedRun
open Blocks (Request)

def follows (s : Schedule) : List Event → List Input → Bool
  | past, [] => decide (s past = .join)
  | past, a :: xs => decide (s past = .run a.worker) && follows s (a.event :: past) xs

theorem issue_private (s : Schedule) (past : List Event) (w n u v : Nat) (xs : List Input) :
    follows s past (.issue w n u :: xs) = follows s past (.issue w n v :: xs) := by
  simp only [follows,Input.worker,Input.event]
  rfl

variable (c : Config Request) (s : Schedule)

def chosen (v : Seen Request) : Option Nat := do
  let q ← boundary c s v
  match demand c s q with
  | .check i => some i
  | _ => none

theorem replay_prefix {q r : Machine} {xs : List Input} {v : Seen Request}
    (policy : follows s q.history xs = true)
    (ok : CPU.Bridge.Worker.RecordedRun.run c q.history.length q xs = some r)
    (past : boundary c s v = some (settle c s q)) :
    boundary c s (feed c v xs) = some r ∧
    r.history = (xs.map Input.event).reverse ++ q.history ∧ s r.history = .join := by
  induction xs generalizing q v with
  | nil =>
    cases Option.some.inj ok
    have turn : s r.history = .join := by simpa only [follows,decide_eq_true_eq] using policy
    have no : quiet c s r = none := by simp only [quiet,turn]
    rw [settle,no] at past
    exact ⟨past,rfl,turn⟩
  | cons a xs ih =>
    rw [follows,Bool.and_eq_true,decide_eq_true_eq] at policy
    simp only [CPU.Bridge.Worker.RecordedRun.run,Option.bind_eq_bind,
      Option.bind_eq_some_iff] at ok
    obtain ⟨z,st,sub⟩ := ok
    have e := extends_history c st
    have len : z.history.length = q.history.length + 1 := by rw [e,List.length_cons]
    have p := (CPU.Bridge.Worker.RecordedRun.advance c policy.1 st past).1
    obtain ⟨last,eq,turn⟩ := ih (q := z) (by rw [e]; exact policy.2)
      (by rw [len]; exact sub) p
    refine ⟨last,?_,turn⟩
    rw [eq,e,List.map_cons,List.reverse_cons,List.append_assoc]
    rfl

/-- Only these three configuration projections affect the worker state.
The physical keys in feed and next will come from c. -/
theorem transfer (d : Config Request) (slot : c.header.slot = d.header.slot)
    (cores : c.cores = d.cores) (mode : c.deterministic = d.deterministic)
    (xs : List Input) (n : Nat) :
    CPU.Bridge.Worker.RecordedRun.accept c xs n =
      CPU.Bridge.Worker.RecordedRun.accept d xs n := by
  have size : c.size = d.size := by simp only [Config.size,slot,cores]
  have cap : c.cap = d.cap := by simp only [Config.cap,slot,size]
  have again : CPU.Bridge.Worker.Events.resume c = CPU.Bridge.Worker.Events.resume d := by
    funext k
    simp only [CPU.Bridge.Worker.Events.resume,cap,slot]
  have loc : localStep c = localStep d := by
    funext old w k ph
    cases ph <;> simp only [localStep,grant,Config.pass,Config.publish,again,size,slot,mode]
    all_goals rfl
  have stepEq : CPU.Bridge.Worker.RecordedRun.step c = CPU.Bridge.Worker.RecordedRun.step d := by
    funext pos q a
    cases a <;> simp only [CPU.Bridge.Worker.RecordedRun.step,quiet,loc,size]
  have runs (pos : Nat) (q : Machine) :
      CPU.Bridge.Worker.RecordedRun.run c pos q xs =
      CPU.Bridge.Worker.RecordedRun.run d pos q xs := by
    induction xs generalizing pos q with
    | nil => rfl
    | cons a ys ih =>
      simp only [CPU.Bridge.Worker.RecordedRun.run,stepEq,ih]
  have init : initial c = initial d := by
    simp only [CPU.Bridge.Worker.Events.initial,again,size]
  have dem : demand c (fun _ => .join) = demand d (fun _ => .join) := by
    funext q
    simp only [demand,slot]
  unfold CPU.Bridge.Worker.RecordedRun.accept
  simp only [runs,init,dem]

def policyCheck (s : Schedule) (x : Block) :=
  match Observed.scan x.sid x.base 1 [] x.ops with
  | none => false
  | some xs => follows s [.start] xs

theorem replay_block {x : Block} {t : Observed.Capture} {det : Bool}
    (ok : x.accept t det = true) (clock : policyCheck s x = true)
    (slot : c.header.slot = .memory) (cores : c.cores = x.job.l.cores)
    (mode : c.deterministic = det) :
    ∃ (xs : List Input) (q : Machine), Observed.scan x.sid x.base 1 [] x.ops = some xs ∧
      (Observed.completions x.ops).Perm (Observed.issues (x.base+1) x.ops) ∧
      boundary c s (feed c [] xs) = some q ∧
      q.history = (xs.map Input.event).reverse ++ [.start] ∧
      demand c s q = .check x.job.winner.toNat ∧
      chosen c s (feed c [] xs) = some x.job.winner.toNat := by
  obtain ⟨_,_,_,_,src⟩ := from_memory ok
  obtain ⟨detEq,_,size,tag⟩ := worker_config ok
  have mem : x.job.c.header.slot = .memory := by
    rw [src] at tag
    cases h : x.job.c.header.slot with
    | memory => rfl
    | lookup k => rw [h] at tag; contradiction
  unfold policyCheck at clock
  cases scan : Observed.scan x.sid x.base 1 [] x.ops with
  | none => rw [scan] at clock; contradiction
  | some xs =>
    rw [scan] at clock
    unfold MemoryOccurrence.Block.accept at ok
    obtain ⟨_,check⟩ := Bool.and_eq_true_iff.mp ok
    rw [scan] at check
    have acc : CPU.Bridge.Worker.RecordedRun.accept c xs x.job.winner.toNat = true := by
      rw [transfer c x.job.c (slot.trans mem.symm) (cores.trans size.symm)
        (mode.trans detEq.symm)]
      exact Observed.Job.accepted (j := x.job) (os := x.ops) check
    unfold CPU.Bridge.Worker.RecordedRun.accept at acc
    split at acc
    · contradiction
    next q ran =>
      have start : boundary c s [] = some (settle c s (initial c)) := rfl
      obtain ⟨state,hist,turn⟩ := replay_prefix c s (q := initial c) (xs := xs) clock ran start
      have win : demand c s q = .check x.job.winner.toNat := by
        have endTurn := of_decide_eq_true acc
        unfold demand at endTurn ⊢
        rw [turn]
        exact endTurn
      refine ⟨xs,q,rfl,(Observed.projection scan).tickets.2,state,hist,win,?_⟩
      simp only [chosen,state,Option.bind_eq_bind,Option.bind,win]


/-- A cancelled or unjoined boundary carries every pending issue.
Even a stage with no read has its start in the terminal inventory. -/
theorem any_cut {v : Seen Request} {q : Machine} (state : boundary c s v = some q) :
    q.history.countP MemoryStops.ended + q.rows.countP MemoryStops.busy = v.length ∧
    v.filterMap ReleaseDebits.readCode = [] ∧
    (if v.isEmpty then [c.header.charge] else []) ++
      issued (CPU.Bridge.Worker.Events.plan c s) v = [c.header.charge] ∧
    (s q.history = .abort → chosen c s v = none ∧
      CPU.Bridge.Worker.Events.next c s v = none) := by
  obtain ⟨_,_,empty,inv⟩ := MemoryStops.worker_cut c s state
  refine ⟨(MemoryStops.held c s state).1,empty,inv,?_⟩
  intro stop
  constructor
  · simp only [chosen,state,Option.bind_eq_bind,Option.bind,demand,stop]
  · simp only [CPU.Bridge.Worker.Events.next,state,demand,stop,CPU.Bridge.Worker.Events.request]

/-- A join first exposes a probe request. The verification reply still
does not deliver a full read. Either of the two following scheduler
decisions can stop progress, even for a word below the threshold. -/
theorem final_gate {v : Seen Request} {q : Machine} {n : Nat}
    (state : boundary c s v = some q) (win : demand c s q = .check n) (u : Nat) :
    let k := c.header.key n
    let z : Final := ⟨n,u,q.history⟩
    CPU.Bridge.Worker.Events.next c s v = some (k,.probe) ∧
    q.rows.countP MemoryStops.busy = 0 ∧ q.history.countP MemoryStops.ended = v.length ∧
    ((k,.word u) :: v).filterMap ReleaseDebits.readCode = [] ∧
    CPU.Bridge.Worker.Events.next c s ((k,.word u) :: v) =
      (if unlock c s z then some (k,.full) else none) ∧
    (unlock c s z = true ↔
      (s (.verify n :: q.history) = .join ∧ c.pass u = true) ∧
        s (.digest u :: .verify n :: q.history) = .join) := by
  intro k z
  have last : (demand c s q).finalNonce = some n := by rw [win]; rfl
  obtain ⟨empty,ended,no,yes,noneFull,_⟩ := MemoryStops.final_cut c s
    (j := k) (u := u) state last
  refine ⟨?_,empty,ended,noneFull,?_,?_⟩
  · simp only [CPU.Bridge.Worker.Events.next,state,win,CPU.Bridge.Worker.Events.request,k]
  · simp only [CPU.Bridge.Worker.Events.next,no,yes,Option.bind_eq_bind,Option.bind,z,k]
  · simp only [unlock,z,Final.requested,Bool.and_eq_true]
    constructor
    · rintro ⟨⟨p,b⟩,q⟩
      exact ⟨⟨of_decide_eq_true p,b⟩,of_decide_eq_true q⟩
    · rintro ⟨⟨p,b⟩,q⟩
      exact ⟨⟨decide_eq_true p,b⟩,decide_eq_true q⟩

def delivered (f : Finished Request) : Option Words :=
  match f.replies with
  | [(_, .memory p)] => some (MemoryAttachment.external p.2)
  | _ => none

def keep (p : Request × Visible) : Bool :=
  match p.2 with
  | .word _ => false
  | _ => true

theorem probes (v : Seen Request) (xs : List Input) :
    (feed c v xs).filter keep = v.filter keep := by
  induction xs generalizing v with
  | nil => rfl
  | cons a xs ih =>
    rw [feed,ih]
    cases a with
    | quiet => rfl
    | issue w n u =>
      simp only [Input.feed,List.filter_cons,keep,Bool.false_eq_true,ite_false]

theorem disclosure (xs : List Input) (k : Request) (u : Nat) (p : Nat × NativeMemoryTrials.Draw) :
    let v := feed c [] xs
    let close := (Stage.search c s).close
    (close v).replies = [] ∧
    (close ((k,.word u) :: v)).replies = [] ∧
    (close ((k,.memory p) :: (k,.word u) :: v)).replies = [(k,.memory p)] ∧
    delivered (close ((k,.memory p) :: (k,.word u) :: v)) =
      some (MemoryAttachment.external p.2) := by
  intro v close
  have no : v.filter keep = [] := probes c [] xs
  have probe : (((k,Visible.word u) :: v).filter keep) = [] := by
    rw [List.filter_cons,ite_eq_right (show ¬ keep (k,.word u) = true by simp [keep])]
    exact no
  have yes : (close ((k,.memory p) :: (k,.word u) :: v)).replies = [(k,.memory p)] := by
    change ((k,Visible.memory p) :: (k,.word u) :: v).filter keep = _
    rw [List.filter_cons,ite_eq_left (show keep (k,.memory p) = true from rfl),probe]
  refine ⟨no,probe,yes,?_⟩
  rw [delivered,yes]


end Policy

/-! ## Registered physical selection and exact source

Use the audit of the later full row to establish the slot in the
immutable book. No inference of a message from a hash equality.
The comparison on message words is a separate, decidable input. -/

section Registered
open CPU.Bridge.Worker.Events
open CPU.Bridge.Worker.RecordedRun (feed)
open Blocks (Request)
variable {b : FixedExecution.Bound U} {m : FixedExecution.Engine B K A}
  {log : Journal} {raw : MemoryOccurrence.Bundle} {out : MemoryOccurrence.Output}
  {ticket : CPU.Matches.Capture D} {x : Block} {a : Commitment}
  {s : Schedule} {pre : FixedExecution.Past} {w : Fin CPU.workers}

local notation "programHere" => OuterSource.program b m
local notation "seedHere" => Statement.digest a.seed
local notation "physicalHere" => Physical.config (FixedInputs.Program.book programHere)
  seedHere w raw.saved.deterministic

theorem location_slot
    (audit : GuestPublication.auditAt (FixedExecution.selection b) programHere log = true)
    (loc : Located log raw out ticket x) :
    ((programHere).book (Statement.digest (Blake.hashes.hash x.message))).slot = .memory := by
  obtain ⟨_,_,_,d,_,row,_,_,key,_,full,_⟩ := loc.host
  have dc := MemoryOccurrence.local_read audit (List.mem_of_getElem? row)
  have truth := (MemoryDecode.checked_iff.mp dc).2.2
  rw [full,HashRead.Reading.Checked] at truth
  have src : d.read.args.src.slot = .memory := by
    have h := truth.1
    cases eq : d.read.args.src with
    | lookup => rw [eq] at h; contradiction
    | memory => rfl
  unfold GuestPublication.auditAt at audit
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp audit).1).2
  unfold ReadCheck.recordsAt at all
  have one := List.all_eq_true.mp all d (List.mem_of_getElem? row)
  simp only [ReadCheck.checkAt,Bool.and_eq_true] at one
  have slot := one.1.1.1
  have rc := (MemoryOccurrence.search loc.passed).2.1
  rw [src,key,rc.request] at slot
  change ReadCheck.slot
    (some ((programHere).book (Statement.digest (Blake.hashes.hash x.message))).slot)
    .memory = true at slot
  cases eq : ((programHere).book (Statement.digest (Blake.hashes.hash x.message))).slot with
  | lookup => rw [eq] at slot; contradiction
  | memory => rfl

/-- This comparison takes no separate external words, nonce or receipt.
The cap test for a raw-word capture is added at the admission boundary. -/
def matchSource (a : Commitment) (w : Fin CPU.workers) (s : Schedule) (x : Block) :=
  a.valid && decide (x.message = a.msg ∧ x.job.l.cores = w.val + 1) && policyCheck s x

theorem request_key (a : Commitment) (n : UInt64) (w : Fin CPU.workers)
    (det : Bool) (book : NativeSampler.DrawLayout.Digest → Physical.Work A) :
    (Physical.config book (Statement.digest a.seed) w det).header.key n.toNat =
      (Statement.digest a.seed,n.toFin) := by
  change (Statement.digest a.seed,CPU.Bridge.Worker.encode n.toNat) = _
  have e : CPU.Bridge.Worker.encode n.toNat = n.toFin := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (show n.toNat < 2^64 from n.toBitVec.isLt)
  rw [e]
  rfl

/-- The policy's key is the request at both located rows. Its nonce is
fixed by the worker prefix alone. The conditional equation for next
keeps *both* cancellation points between the probe and the full read.
Delivering the value requires that full reply to occur. -/
theorem registered
    (audit : GuestPublication.auditAt (FixedExecution.selection b) programHere log = true)
    (loc : Located log raw out ticket x)
    (choice : (programHere).select pre =
      some (.search seedHere w raw.saved.deterministic s))
    (check : matchSource a w s x = true) :
    let cfg := physicalHere
    let n := ticket.memory
    let k := (x.job.final.args x.job.l).request
    let u := (x.job.final.output 0).toNat
    let p := HashRead.memoryValue (x.job.final.blocks 5)
    FixedInputs.policy programHere pre = some (.search cfg s) ∧
    cfg.header.slot = .memory ∧ k = (seedHere,n.toFin) ∧
    x.job.reduced = produce a.msg n ∧
    ∃ (xs : List Input) (q : Machine),
      Observed.scan x.sid x.base 1 [] x.ops = some xs ∧
      (Observed.completions x.ops).Perm (Observed.issues (x.base+1) x.ops) ∧
      q.history = (xs.map Input.event).reverse ++ [.start] ∧
      let v := feed cfg [] xs
      let z : Final := ⟨n.toNat,u,q.history⟩
      boundary cfg s v = some q ∧ chosen cfg s v = some n.toNat ∧
      CPU.Bridge.Worker.Events.next cfg s v = some (k,.probe) ∧
      CPU.Bridge.Worker.Events.next cfg s ((k,.word u) :: v) =
        (if unlock cfg s z then some (k,.full) else none) ∧
      delivered ((Stage.search cfg s).close ((k,.word u) :: v)) = none ∧
      delivered ((Stage.search cfg s).close ((k,.memory p) :: (k,.word u) :: v)) =
        some (produce a.msg n) := by
  intro cfg n k u p
  obtain ⟨data,clock⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨_,test⟩ := Bool.and_eq_true_iff.mp data
  obtain ⟨message,width⟩ := of_decide_eq_true test
  have slot := location_slot audit loc
  rw [message] at slot
  have mem : cfg.header.slot = .memory := slot
  have key : k = (seedHere,n.toFin) := by
    have req := (MemoryOccurrence.search loc.passed).2.1.request
    change k = (Statement.digest (Blake.hashes.hash x.message),x.job.winner.toFin) at req
    rw [message,loc.nonce] at req
    exact req
  have phys : cfg.header.key n.toNat = k :=
    (request_key a n w raw.saved.deterministic (programHere).book).trans key.symm
  obtain ⟨_,_,_,_,_,_,_,ext,copy⟩ := block_words loc.passed
  rw [message,loc.nonce] at ext
  refine ⟨?_,mem,key,ext,?_⟩
  · rw [FixedInputs.policy,Physical.policy,choice]; rfl
  obtain ⟨xs,q,scan,perm,state,hist,win,nonce⟩ :=
    replay_block cfg s loc.passed clock mem width.symm rfl
  rw [loc.nonce] at win nonce
  refine ⟨xs,q,scan,perm,hist,state,nonce,?_⟩
  obtain ⟨first,_,_,_,second,_⟩ := final_gate cfg s state win u
  change cfg.header.key ticket.memory.toNat = k at phys
  rw [phys] at first second
  obtain ⟨_,noneYet,_,sent⟩ := disclosure cfg s xs k u p
  refine ⟨first,second,?_,sent.trans (congrArg some (copy.trans ext))⟩
  rw [delivered,noneYet]

end Registered

/-! ## Supply the external field to FirstAdmission

This constructs a value for the executed invocation. Reading this
opening does not insert it into an independently registered source
table or discharge the missing-source ledger. The masks, their headers
and the scheduler code are separate inputs. -/

def Commitment.opening (a : Commitment) (n : UInt64) (jobs : Masks.Jobs)
    (code : Nat) : Opening :=
  ⟨a.owner,a.witness,List.ofFn jobs,produce a.msg n,code⟩

def Commitment.caps (a : Commitment) (c : CPU.Matches.Capture Word) :=
  DenseFirstAdmission.capCheck c ⟨a.owner,a.witness,[],[],0⟩

theorem read_opening {a : Commitment} {jobs : Masks.Jobs}
    (valid : a.valid = true) (top : Masks.TopOK a.view.tops = true)
    (distinct : Masks.distinct a.view.tops = true)
    (checks : Masks.Checked jobs a.witness a.view.tops) (n : UInt64) (code : Nat) :
    ∃ r : Recipe, (a.opening n jobs code).read = some r ∧
      r.fields = ⟨jobs,a.view,produce a.msg n,code,none⟩ := by
  let o := a.opening n jobs code
  have len : o.columns.length = 11 := by
    change (List.ofFn jobs).length = 11
    rw [List.length_ofFn]
  have eq : o.jobs len = jobs :=
    List.ofFn_injective (DenseFirstAdmission.columns_eq o len).symm
  obtain ⟨dec,wt⟩ := Bool.and_eq_true_iff.mp valid
  have ok : o.good len = true := by
    apply (DenseFirstAdmission.good_iff o len).mpr
    rw [eq]
    exact ⟨of_decide_eq_true dec,wt,top,distinct,checks⟩
  let r : Recipe := ⟨o.fields len,(committed valid).2.1,(word_order a.msg n).1⟩
  refine ⟨r,(DenseFirstAdmission.opening_iff o r).mpr ⟨len,ok,rfl⟩,?_⟩
  change o.fields len = _
  rw [DenseFirstAdmission.Opening.fields,eq]; rfl

section Admission
open DenseFirstAdmission (recordedLayouts proper standaloneKey capAt)
open DenseFoldResidual (Submission)
variable {a : Commitment} {jobs : Masks.Jobs} {code : Nat}
  {c : CPU.Matches.Capture Word} {x : Block} {log : Journal}
  {raw : MemoryOccurrence.Bundle} {out : MemoryOccurrence.Output}

/-- Split the dispatch without imposing an order within the cache and
replay queues. The actual job index and its uniqueness in the combined
queue follow from the ticket and the cap layout. -/
theorem dispatched {attempts : List (CPU.Reservation.Attempt Word)} {used : Bool}
    {t : CPU.Reservation.Output Word} {cs : List (CPU.Matches.Capture Word)}
    (paid : CPU.Reservation.replay Integrated.quota used attempts = true)
    (hit : t ∈ CPU.Reservation.returned attempts) (head : t.runs = c :: cs)
    (caps : a.caps c = true) :
    proper (recordedLayouts t) = true ∧
    (c.dispatch.cached ++ c.dispatch.replay).count standaloneKey = 1 ∧
    (standaloneKey ∈ c.dispatch.cached ∨ standaloneKey ∈ c.dispatch.replay) ∧
    ∀ i, capAt c.dispatch.caps i a.witness := by
  have tests := (DenseFirstAdmission.cap_spec c ⟨a.owner,a.witness,[],[],0⟩).mp caps
  have shape := DenseFirstAdmission.captured_proper paid hit head tests.1
  have count := DenseFirstAdmission.proper_queue shape
  obtain ⟨i,index⟩ := DenseFirstAdmission.exists_index shape
  rw [recordedLayouts,head,List.map_cons] at count index
  refine ⟨shape,count,List.mem_append.mp ?_,tests.2⟩
  change (c.dispatch.cached ++ c.dispatch.replay)[i]? = some standaloneKey at index
  exact List.mem_of_getElem? index

theorem admission (loc : Located log raw out c x)
    (valid : a.valid = true) (message : x.message = a.msg) (caps : a.caps c = true)
    (top : Masks.TopOK a.view.tops = true) (distinct : Masks.distinct a.view.tops = true)
    (checks : Masks.Checked jobs a.witness a.view.tops) (code : Nat) :
    let o := a.opening c.memory jobs code
    DenseFirstAdmission.capCheck c o = true ∧
    o.external = x.job.reduced ∧
    o.external = MemoryAttachment.external (HashRead.memoryValue (x.job.final.blocks 5)).2 ∧
    ∃ r : Recipe, o.read = some r ∧ r.fields = ⟨jobs,a.view,x.job.reduced,code,none⟩ := by
  intro o
  obtain ⟨_,_,_,_,_,_,_,ext,copy⟩ := block_words loc.passed
  rw [message,loc.nonce] at ext
  obtain ⟨r,rd,eq⟩ := read_opening valid top distinct checks c.memory code
  refine ⟨caps,ext.symm,ext.symm.trans copy.symm,r,rd,?_⟩
  rw [eq,ext]

/-- Compare the submitted *report* with the ordinal from the checked
worker block. A live receipt need not carry this side evidence. Reject
a missing event on either side, even if both are missing. -/
def sameReport (out : MemoryOccurrence.Output) (x : Block) (d : Submission) :=
  match EventWire.checkPair d.sm d.em with
  | none => false
  | some (_,es) =>
    match es[1]? with
    | none => false
    | some e => decide (out.labels.capture.events[2*x.sid+1]? = some e)

def reportedRun (x : Block) : App.Run :=
  ⟨x.job.winner,x.job.ns,Observed.passing x.job.ns.length x.ps⟩

theorem report_at (loc : Located log raw out c x) :
    out.labels.capture.events[2*x.sid+1]? = some (x.job.report x.ops) := by
  have pair := (MemoryOccurrence.worker loc.passed).2.2.2.1
  have second := congrArg (fun es : List Observed.Event => es[1]?) pair
  change ((out.labels.capture.events.drop (2*x.sid)).take 2)[1]? = _ at second
  rw [List.getElem?_take,ite_eq_left (by decide : 1 < 2),List.getElem?_drop] at second
  exact second

theorem same_run {d : Submission} (loc : Located log raw out c x)
    (same : sameReport out x d = true) :
    App.readRun d.sm d.em = some (reportedRun x) ∧
    DenseFirstAdmission.sameMemory c d = true := by
  have found : App.readRun d.sm d.em = some (reportedRun x) := by
    unfold sameReport at same
    cases files : EventWire.checkPair d.sm d.em with
    | none => rw [files] at same; contradiction
    | some pair =>
      obtain ⟨starts,es⟩ := pair
      simp only [files] at same
      have row : es[1]? = some (x.job.report x.ops) := by
        cases search : es[1]? with
        | none => rw [search] at same; contradiction
        | some e =>
          rw [search] at same
          have atOrdinal : out.labels.capture.events[2*x.sid+1]? = some e :=
            of_decide_eq_true same
          exact atOrdinal.symm.trans (report_at loc)
      simp only [App.readRun,files,Option.bind_eq_bind,Option.bind,row,Observed.Job.report,
        pure,reportedRun,MemoryOccurrence.Block.ps]
  refine ⟨found,?_⟩
  rw [DenseFirstAdmission.sameMemory,decide_eq_true_eq,found,Option.map_some]
  exact congrArg some loc.nonce

/-- No comparison of external bytes is a premise. A separately
submitted proof must still pass its own reader. The independent owner,
report and job comparison cannot be inferred from a ticket alone. -/
theorem receipt {d : Submission} {r : Recipe} {code : Nat}
    (loc : Located log raw out c x) (same : sameReport out x d = true)
    (owner : a.owner = d.owner) (caps : a.caps c = true) (ok : d.ok = true)
    (rd : (a.opening c.memory d.jobs code).read = some r) :
    let o := a.opening c.memory d.jobs code
    DenseFirstAdmission.observedRun o d code = true ∧
    r.fields = DenseFirstAdmission.report d code ∧
    c.dispatch.caps.standalone = [d.view.init] ∧
    produce a.msg c.memory = d.e ∧
    (∀ i : Cells.Slot, capAt c.dispatch.caps i a.witness ∧
      o.columns[i.val]? = some (d.jobs i) ∧
      (d.jobs i).header = Masks.header a.witness d.view.tops i (d.jobs i).used) := by
  intro o
  obtain ⟨found,memory⟩ := same_run loc same
  have obs : DenseFirstAdmission.observedRun o d code = true := by
    simp only [DenseFirstAdmission.observedRun,found,decide_eq_true_eq]
    refine ⟨owner,rfl,?_,rfl⟩
    change produce (App.message (App.parse a.owner)) c.memory =
      Statement.challenges (Statement.workSeed (App.seed d.view)
        (low x.job.winner) (high x.job.winner))
    rw [loc.nonce,owner]; rfl
  obtain ⟨one,_,e,all,_⟩ := DenseFirstAdmission.same_inputs rd caps ok memory obs
  exact ⟨obs,(DenseFirstAdmission.observed_iff rd ok code).mp obs,one,e,all⟩

end Admission

/-! ## Byte offsets at the two consumers

The setup prefix is external to the Unrolled body. The region argument
contains machine regions, the standalone count and proofs, and delegation
regions in that order. It need not be available before the memory launch.
The comparison takes its boundaries from the caller's independent parser.
No scan for the winning bytes is performed. -/

theorem slice {α : Type} (left middle right : List α) {i k : Nat}
    (off : left.length = i) (size : middle.length = k) :
    ((left ++ middle ++ right).drop i).take k = middle := by
  rw [List.append_assoc,← off,List.drop_left,← size,List.take_left]

def body (msg : Words) (n : UInt64) (regions chain : Words) : Words :=
  RegisterTrace.observed ++ produce msg n ++ regions ++ [low n,high n] ++ chain

theorem body_offsets (msg : Words) (n : UInt64) (regions chain : Words) :
    let ws := body msg n regions chain
    (ws.drop 99).take 42 = produce msg n ∧
    ((bytesOf ws).drop 396).take 168 = bytesOf (produce msg n) ∧
    (ws.drop (141 + regions.length)).take 2 = [low n,high n] ∧
    ((bytesOf ws).drop (4 * (141 + regions.length))).take 8 = bytesOf [low n,high n] := by
  intro ws
  have regs : RegisterTrace.observed.length = 99 := by decide +kernel
  have words := (word_order msg n).1
  let front := RegisterTrace.observed ++ produce msg n ++ regions
  let rest := regions ++ [low n,high n] ++ chain
  have size : front.length = 141 + regions.length := by
    rw [show front = RegisterTrace.observed ++ produce msg n ++ regions from rfl,
      List.length_append,List.length_append,regs,words]
  have start : ws = RegisterTrace.observed ++ produce msg n ++ rest := by
    simp only [ws,body,rest,List.append_assoc]
  have back : ws = front ++ [low n,high n] ++ chain := rfl
  have join (l m r : Words) :
      bytesOf (l ++ m ++ r) = bytesOf l ++ bytesOf m ++ bytesOf r := by
    simp only [bytesOf,List.flatMap_append]
  refine ⟨?_,?_,?_,?_⟩
  · rw [start]
    exact slice _ _ _ regs words
  · rw [start,join]
    exact slice _ _ _ (by rw [bytes_length,regs]) (word_order msg n).2.1
  · rw [back]
    exact slice _ _ _ size rfl
  · rw [back,join]
    exact slice _ _ _ (by rw [bytes_length,size,Nat.mul_comm]) (by rw [bytes_length]; rfl)

/-- Only the two fields of interest. The nonce offset is determined by
the region parser. The test gives no validity claim for other bytes. -/
def compareBody (msg : Words) (n : UInt64) (span : Nat) (bs : List Byte) :=
  compareBytes msg n ((bs.drop 396).take 168) &&
  decide ((bs.drop (4 * (141 + span))).take 8 = bytesOf [low n,high n])

theorem body_test (msg : Words) (n : UInt64) (regions chain : Words) :
    compareBody msg n regions.length (bytesOf (body msg n regions chain)) = true := by
  obtain ⟨_,a,_,b⟩ := body_offsets msg n regions chain
  rw [compareBody,Bool.and_eq_true,compare_exact,decide_eq_true_eq]
  exact ⟨a,b⟩

/-- The registered standalone header input. The header digest is the
seed of the zero-bit lookup. The first word and full digest at nonce
zero are both retained before any branch on subsequent proof data. -/
theorem standalone_header {a : Commitment} (valid : a.valid = true)
    (n : UInt64) (j : Masks.Job) (H : DenseDispatch.Oracle) :
    let e := produce a.msg n
    let hdr := DenseLookup.header a.view e
    let seed := DenseGkrPosted.initial a.view e H
    let key := DenseLookup.root seed
    hdr.length = 178 ∧ (hdr.drop 8).take 42 = e ∧
    ((bytesOf hdr).drop 32).take 168 = bytesOf e ∧
    (DenseLookup.zero seed H).log = [.partialWord key (H key 0),.full key (H key)] ∧
    ∃ tail : DensePrior.Log, (DenseLaunch.gkr j a.view e H).log =
      .full hdr (H hdr) :: .partialWord key (H key 0) :: .full key (H key) :: tail := by
  intro e hdr seed key
  obtain ⟨_,tops,init,_⟩ := committed valid
  have size : e.length = 42 := (word_order a.msg n).1
  refine ⟨?_,slice a.view.tops e a.view.init tops size,?_,DenseLookup.exposures H seed,?_⟩
  · simp only [hdr,DenseLookup.header,List.length_append,tops,init,size]
  · have eq : bytesOf hdr = bytesOf a.view.tops ++ bytesOf e ++ bytesOf a.view.init := by
      simp only [hdr,DenseLookup.header,bytesOf,List.flatMap_append]
    rw [eq]
    exact slice _ _ _ (by rw [bytes_length,tops]) (word_order a.msg n).2.1
  · rw [DenseGkrPosted.journal]
    exact ⟨DenseDrawPolicy.ledger H (DenseGkrPosted.keys H
      (DenseGkrPosted.generated j a.view e H)),rfl⟩


/-! ## Execute the disclosure check with the registered selector

Apply this to the actual pre-stage history, including previous failures.
For a first-stage application that argument is []. Existence of *some*
favorable history is insufficient. The check compares both post-join
decisions at their actual inputs. It takes the scheduler and worker count from the selected program.
The winner and reduced words in the block remain checked outputs. -/

section Screen
open CPU.Bridge.Worker.Events
open CPU.Bridge.Worker.RecordedRun (feed)
open Blocks (Request)
variable {b : FixedExecution.Bound U} {m : FixedExecution.Engine B K A}
  {pre : FixedExecution.Past} {a : Commitment} {raw : MemoryOccurrence.Bundle}
  {out : MemoryOccurrence.Output} {x : Block} {log : Journal}
  {c : CPU.Matches.Capture D}

def finishCheck (s : Schedule) (x : Block) :=
  match Observed.scan x.sid x.base 1 [] x.ops with
  | none => false
  | some xs =>
    let old := (xs.map Input.event).reverse ++ [Event.start]
    let v := Event.verify x.job.winner.toNat :: old
    decide (s v = CPU.Bridge.Worker.Events.Turn.join ∧ s (.digest (x.job.final.output 0).toNat :: v) = CPU.Bridge.Worker.Events.Turn.join)

def screen (b : FixedExecution.Bound U) (m : FixedExecution.Engine B K A)
    (pre : FixedExecution.Past) (a : Commitment) (raw : MemoryOccurrence.Bundle) (x : Block) :=
  match (OuterSource.program b m).select pre with
  | some (.search seed w det s) =>
    decide (List.ofFn seed = List.ofFn (Statement.digest a.seed) ∧
      det = raw.saved.deterministic) && matchSource a w s x && finishCheck s x
  | _ => false

theorem screened (ok : screen b m pre a raw x = true) :
    ∃ (w : Fin CPU.workers) (s : Schedule),
      (OuterSource.program b m).select pre =
        some (.search (Statement.digest a.seed) w raw.saved.deterministic s) ∧
      matchSource a w s x = true ∧ finishCheck s x = true := by
  unfold screen at ok
  cases choice : (OuterSource.program b m).select pre with
  | none => rw [choice] at ok; contradiction
  | some ch =>
    rw [choice] at ok
    cases ch with
    | check | reuse => contradiction
    | search seed w det s =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨e,d⟩,test⟩,last⟩ := ok
      have same : seed = Statement.digest a.seed := List.ofFn_injective e
      rw [same,d]
      exact ⟨w,s,rfl,test,last⟩

theorem full_stage
    (audit : GuestPublication.auditAt (FixedExecution.selection b) (OuterSource.program b m)
      log = true)
    (loc : Located log raw out c x) (ok : screen b m pre a raw x = true) :
    a.valid = true ∧ x.message = a.msg ∧ x.job.reduced = produce a.msg c.memory ∧
    ∃ (cfg : Config Request) (s : Schedule) (xs : List Input),
      FixedInputs.policy (OuterSource.program b m) pre = some (.search cfg s) ∧
      Observed.scan x.sid x.base 1 [] x.ops = some xs ∧
      let v := feed cfg [] xs
      let key := (x.job.final.args x.job.l).request
      let after := (key,Visible.word (x.job.final.output 0).toNat) :: v
      let p := HashRead.memoryValue (x.job.final.blocks 5)
      chosen cfg s v = some c.memory.toNat ∧
      CPU.Bridge.Worker.Events.next cfg s v = some (key,.probe) ∧
      delivered ((Stage.search cfg s).close after) = none ∧
      CPU.Bridge.Worker.Events.next cfg s after = some (key,.full) ∧
      delivered ((Stage.search cfg s).close ((key,.memory p) :: after)) =
        some (produce a.msg c.memory) := by
  obtain ⟨w,s,choice,test,last⟩ := screened ok
  obtain ⟨policy,slot,_,ext,xs,q,scan,_,hist,_,nonce,probe,step,no,yes⟩ :=
    registered audit loc choice test
  let cfg := Physical.config (OuterSource.program b m).book (Statement.digest a.seed) w
    raw.saved.deterministic
  have checks := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1)
  have agree : x.message = a.msg ∧ x.job.l.cores = w.val + 1 := of_decide_eq_true checks.2
  refine ⟨checks.1,agree.1,ext,cfg,s,xs,policy,scan,nonce,probe,no,?_,yes⟩
  have work : cfg.pass (x.job.final.output 0).toNat = true := by
    have tag : cfg.header.slot = .memory := slot
    rw [Config.pass,tag,decide_eq_true_eq]
    exact (block_words loc.passed).2.2.2.2.1
  have go : unlock cfg s ⟨c.memory.toNat,(x.job.final.output 0).toNat,q.history⟩ = true := by
    simp only [finishCheck,scan,decide_eq_true_eq,loc.nonce] at last
    simp only [unlock,Final.requested,hist,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨last.1,work⟩,last.2⟩
  exact step.trans (ite_eq_left go)

end Screen

/-- Actual consumer of a completed stage. Neither an observed report nor
a completed proof is used here. The function is only a projection.
Use full_stage to justify the particular history passed to it. -/
def forwardOpening (a : Commitment) (jobs : Masks.Jobs) (code : Nat)
    (f : Finished Blocks.Request) : Option (Nat × Opening) :=
  match f.replies with
  | [(key,.memory p)] =>
    some (key.2.val,⟨a.owner,a.witness,List.ofFn jobs,MemoryAttachment.external p.2,code⟩)
  | _ => none

def headCheck (b : FixedExecution.Bound U) (m : FixedExecution.Engine B K A)
    (pre : FixedExecution.Past) (a : Commitment) (raw : MemoryOccurrence.Bundle)
    (out : MemoryOccurrence.Output) : Bool :=
  match out.blocks with
  | [] => false
  | x :: _ => screen b m pre a raw x

section EndToEnd
open Blocks (Request)
open CPU.Bridge.Worker.RecordedRun (feed)
variable {bits : Nat} {bad : Adapter.Reader} {reg : SourceReadback.Log}
  {qs : List (GuestPublication.Command U)} {b : FixedExecution.Bound U}
  {m : FixedExecution.Engine B K A} {ev : Evidence Word} {src : SubmissionBinding.Source}
  {raw : MemoryOccurrence.Bundle} {out : MemoryOccurrence.Output}
  {pre : FixedExecution.Past} {a : Commitment}

/-- Source-level replay for the returned application profile. A prefix
plus the actual selected configuration determines the memory nonce.
The continuation can take the field directly from the full reply. The
independent column, cap and receipt checks remain separate. -/
theorem first_external
    (ok : MemoryOccurrence.check bits bad reg qs b m ev src raw = some out)
    (checked : headCheck b m pre a raw out = true) (jobs : Masks.Jobs) (code : Nat) :
    ∃ (obs : HistoryRead.Observation Word) (t : CPU.Reservation.Output Word)
        (c : CPU.Matches.Capture Word) (cs : List (CPU.Matches.Capture Word))
        (x : Block) (xs : List Block)
        (cfg : Config Request) (s : Schedule) (turns : List Input),
      ev.capture = some obs ∧ t ∈ CPU.Reservation.returned obs.attempts ∧
      t.runs = c :: cs ∧ out.blocks = x :: xs ∧ Located ev.journal raw out c x ∧
      ReleaseDebits.journalCost ev.journal = (obs.attempts.map ReleaseDebits.attemptCost).sum ∧
      a.valid = true ∧ x.message = a.msg ∧ x.job.reduced = produce a.msg c.memory ∧
      FixedInputs.policy (OuterSource.program b m) pre = some (.search cfg s) ∧
      Observed.scan x.sid x.base 1 [] x.ops = some turns ∧
      let v := feed cfg [] turns
      let key := (x.job.final.args x.job.l).request
      let stop := (key,Visible.word (x.job.final.output 0).toNat) :: v
      let done := (key,Visible.memory (HashRead.memoryValue (x.job.final.blocks 5))) :: stop
      let close := (Stage.search cfg s).close
      chosen cfg s v = some c.memory.toNat ∧
      CPU.Bridge.Worker.Events.next cfg s v = some (key,.probe) ∧
      CPU.Bridge.Worker.Events.next cfg s stop = some (key,.full) ∧
      forwardOpening a jobs code (close stop) = none ∧
      forwardOpening a jobs code (close done) =
        some (c.memory.toNat,a.opening c.memory jobs code) ∧
      (a.caps c = true → DenseFirstAdmission.proper (DenseFirstAdmission.recordedLayouts t) = true)
      := by
  obtain ⟨obs,t,c,cs,x,xs,cap,paid,hit,runs,blocks,_,audit,loc,_,cost,_⟩ := first_ticket ok
  rw [headCheck,blocks] at checked
  obtain ⟨valid,msg,ext,cfg,s,turns,choice,scan,nonce,probe,_,full,_⟩ :=
    full_stage (x := x) audit loc checked
  refine ⟨obs,t,c,cs,x,xs,cfg,s,turns,cap,hit,runs,blocks,loc,cost,valid,msg,ext,
    choice,scan,nonce,probe,full,?_,?_,fun caps => (dispatched paid hit runs caps).1⟩
  · have no := (disclosure cfg s turns (x.job.final.args x.job.l).request
      (x.job.final.output 0).toNat (HashRead.memoryValue (x.job.final.blocks 5))).2.1
    rw [forwardOpening,no]
  · have yes := (disclosure cfg s turns (x.job.final.args x.job.l).request
      (x.job.final.output 0).toNat (HashRead.memoryValue (x.job.final.blocks 5))).2.2.1
    have copy := (block_words loc.passed).2.2.2.2.2.2.2.2
    have key := (MemoryOccurrence.search loc.passed).2.1.request
    rw [forwardOpening,yes]
    change some ((x.job.final.args x.job.l).request.2.val,
      (⟨a.owner,a.witness,List.ofFn jobs,
        MemoryAttachment.external (HashRead.memoryValue (x.job.final.blocks 5)).2,code⟩ :
          Opening)) = _
    rw [copy,ext,key,loc.nonce]; rfl

end EndToEnd

/-! ## Every candidate and every cut

For an issued ordinal the candidate bytes are already fixed by the
preimage, core count and worker-local ordinal. The scheduling decisions
determine which of these ordinals occur. Pass, publication, winning the
atomic race and dispatch to a proof are separate events. -/

theorem all_probes {x : Block} {t : Observed.Capture} {det : Bool}
    (ok : x.accept t det = true) :
    x.job.ns.length = x.job.l.cores ∧
    (x.ps.map ProbePacket.Packet.value).Perm (NativeWorkSchedule.candidates x.job.ns) ∧
    ∀ (before : List ProbePacket.Packet) (p : ProbePacket.Packet) after,
      x.ps = before ++ p :: after →
      let i := ProbePacket.ordinal p.index before
      let n := (p.args x.job.l).nonce
      n.toNat = (p.index + i / 65536 * x.job.l.cores) * 65536 + i % 65536 ∧
      (p.args x.job.l).message = candidate x.message n ∧
      p.raw = root x.message n 0 ∧ (p.passed = true ↔ p.raw.toNat ≤ 8191) ∧
      (p.passed = true → x.job.ns[p.index]? = some (i+1)) := by
  have all := (MemoryOccurrence.search ok).1
  have width := (block_words ok).1
  have parallel : x.job.l.workers = x.job.l.cores := by
    rw [ProbePacket.Launch.workers,width,ite_eq_right (by decide : ¬ (19 ≤ 16))]
  refine ⟨all.width.trans parallel,all.order,?_⟩
  intro before p after pos i n
  obtain ⟨v,last⟩ := all.packets before p after pos
  have scheduled := v.scheduled
  rw [parallel] at scheduled
  have lo : p.lo = low n := BitVec.eq_of_toNat_eq (v.args.low.trans (limbs n).1.symm)
  have hi : p.hi = high n := BitVec.eq_of_toNat_eq (v.args.high.trans (limbs n).2.1.symm)
  have msg : (p.args x.job.l).message = candidate x.message n := by
    change List.ofFn x.job.l.seed ++ [p.lo,p.hi] = _
    rw [all.launch.seed,lo,hi]; rfl
  have pair : p.raw = (p.args x.job.l).root 0 ∧
      p.passed = HashRead.passes p.raw x.job.l.bits := v.probe
  refine ⟨scheduled,msg,?_,?_,last⟩
  · rw [pair.1,HashRead.Args.root,msg,← (nonce_input x.message n).1]
  · rw [pair.2,width,HashRead.passes,decide_eq_true_eq]
    all_goals rfl

section Ledger
variable (bits : Nat) (bad : Adapter.Reader) (reg : SourceReadback.Log)
  (qs : List (GuestPublication.Command U)) (b : FixedExecution.Bound U)
  (m : FixedExecution.Engine B K A) (ev : Evidence D) (src : SubmissionBinding.Source)
  (pre : FixedExecution.Past) (a : Commitment) (input : Option MemoryOccurrence.Bundle)

/-- Diagnostic partition only. Leave the entire original memory journal
in the first column if the profile, source or registered schedule fails.
With a match use the existing gaps, recheck/draw and worker partition.
A missing observation still requires external completeness evidence. -/
def partition :=
  let matched := input.bind fun raw =>
    (MemoryOccurrence.check bits bad reg qs b m ev src raw).map (headCheck b m pre a raw)
  if matched = some true then MemoryOccurrence.tally bits bad reg qs b m ev src input
  else (ev.journal.countP MemoryLabels.memory,0,0)

theorem preserved :
    let t := partition bits bad reg qs b m ev src pre a input
    t.1 + t.2.1 + t.2.2 = ev.journal.countP MemoryLabels.memory := by
  intro t
  simp only [t,partition]
  split
  · exact MemoryOccurrence.conserved (bits := bits) (bad := bad) (reg := reg) (qs := qs)
      (b := b) (m := m) (ev := ev) (src := src) input
  · rfl

theorem cancelled (missing : ev.capture = none ∨
    ∃ obs, ev.capture = some obs ∧ CPU.Reservation.returned obs.attempts = []) :
    partition bits bad reg qs b m ev src pre a input =
      (ev.journal.countP MemoryLabels.memory,0,0) := by
  simp only [partition]
  split
  · exact MemoryOccurrence.stopped (bits := bits) (bad := bad) (reg := reg) (qs := qs)
      (b := b) (m := m) (ev := ev) (src := src) input missing
  · rfl

theorem original (cs : Finset C) (scope : C → FixedExecution.Bound U)
    (evidence : C → Evidence D) (sources : C → SubmissionBinding.Source)
    (prior : C → FixedExecution.Past) (owner : C → Commitment)
    (archive : C → Option MemoryOccurrence.Bundle) :
    let t := fun i => partition bits bad reg qs (scope i) m (evidence i) (sources i)
      (prior i) (owner i) (archive i)
    (∑ i ∈ cs, (t i).1) + (∑ i ∈ cs, (t i).2.1) + (∑ i ∈ cs, (t i).2.2) =
      ∑ i ∈ cs, (evidence i).journal.countP MemoryLabels.memory := by
  intro t
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact preserved bits bad reg qs (scope i) m (evidence i) (sources i)
    (prior i) (owner i) (archive i)

end Ledger


/-! ## Independent prediction for the isolated 5757 CPU diagnostic

cpu_execution_prover/tests/registered_app.rs 29-134 configures the
two-thread Unrolled guest. It calls commit_memory, then the diagnostic
external_challenges entry at proof_artifacts.rs 14-31. That entry runs
derive_proof_artifacts with no caller batch comparison. The combined
entry at 283-307 passes Some(batch_id), calls prove_inner, and rechecks
the endpoints. See ownership.rs 54-69 for the binary, optional batch and
fresh snapshot comparison. With active audit the start is reserved at
transcript/src/pow.rs 151-187, 973-989 before work, even for an unowned
launch. A missing owner cannot be supplied by a later matching digest.

The test saves the snapshot and then the six coefficients of each
linear term and the additive term in LE order (lines 98-108). The
starts and events files are written later. The completion marker is
last. The diagnostic replay reads that saved vector in
jobs/baby_bear/standalone_replay.rs 77-99 and
dimension_reduction/app_reduction/causal.rs 237-250. The test is a
separate invocation. Its two-core deterministic model below requires
the corresponding feature and independent scheduler evidence. -/

section Isolated
open CPU.Bridge.Worker.Events
open CPU.Bridge.Worker.RecordedRun (feed)
open Observed (Observation Op)

/-- Prediction up to the recheck request only. Inputs exclude the
finalizer, report, digest, challenge file and later proof jobs. The
prediction grants no permission to skip either verification or draw. -/
def predict (s : Schedule) (v : App.View) (os : List Op) : Option (UInt64 × Words) := do
  let cfg := App.config (App.seed v)
  let xs ← Observed.scan 0 0 1 [] os
  let _ ← CPU.Bridge.Worker.RecordedRun.run cfg 1 (initial cfg) xs
  if App.allProbes (App.seed v) os && follows s [.start] xs then
    let i ← chosen cfg s (feed cfg [] xs)
    if h : i < 2^64 then
      let n := UInt64.ofNatLT i h
      some (n,produce (App.message v) n)
    else none
  else none

/-- For a decoded owner and a checked file, even the epilogue may be
removed before prediction. The file parser itself checks framing. -/
def fromBytes (s : Schedule) (owner operations : List Byte) : Option (UInt64 × Words) := do
  let ws ← wordsOf owner
  let v ← App.decode ws
  let obs ← ObservationWire.decode operations
  match obs with
  | .start 0 :: rest => predict s v (Observed.body rest)
  | _ => none

/-- Check the two independent metadata files, epilogue and every
probe with a newly computed output. The saved challenges are absent. -/
def diagnostic (v : App.View) (starts events : List Byte) (obs : List Observation) :=
  (App.readRun starts events).filter fun r =>
    App.replay (App.seed v) r starts events (produce (App.message v) r.winner) obs

theorem predict_worker {v : App.View} {r : App.Run} {os : List Op}
    (work : App.workers (App.seed v) r os = true)
    (hashes : App.allProbes (App.seed v) os = true) :
    ∃ xs, Observed.scan 0 0 1 [] os = some xs ∧
      (Observed.completions os).Nodup ∧ (Observed.completions os).Perm (Observed.issues 1 os) ∧
      ∀ s : Schedule, follows s [.start] xs = true →
        predict s v os = some (r.winner,produce (App.message v) r.winner) := by
  obtain ⟨nd,perm,_,xs,q,scan,ran,_,acc⟩ := App.exact_workers work
  refine ⟨xs,scan,nd,perm,?_⟩
  intro s pol
  let cfg := App.config (App.seed v)
  have start : boundary cfg s [] = some (settle cfg s (initial cfg)) := rfl
  obtain ⟨state,_,turn⟩ := replay_prefix cfg s (q := initial cfg) (xs := xs) pol ran start
  have win : demand cfg s q = .check r.winner.toNat := by
    rw [CPU.Bridge.Worker.RecordedRun.accept,ran,decide_eq_true_eq] at acc
    unfold demand at acc ⊢
    rw [turn]
    exact acc
  have pick : chosen cfg s (feed cfg [] xs) = some r.winner.toNat := by
    simp only [chosen,state,Option.bind_eq_bind,Option.bind,win]
  have bound : r.winner.toNat < 2^64 := r.winner.toBitVec.isLt
  have nat : UInt64.ofNatLT r.winner.toNat bound = r.winner := UInt64.toNat_inj.mp rfl
  unfold cfg at pick
  simp only [predict,scan,Option.bind_eq_bind,Option.bind,ran,hashes,pol,Bool.and_true,
    ↓reduceIte,pick,dite_eq_left bound,nat]


theorem isolated {owner operations st ev : List Byte} {ws : Words}
    {v : App.View} {obs : List Observation} {r : App.Run}
    (parseOwner : wordsOf owner = some ws) (dec : App.decode ws = some v)
    (wire : ObservationWire.decode operations = some obs)
    (record : diagnostic v st ev obs = some r) :
    App.readRun st ev = some r ∧
    ∃ (os : List Op) (xs : List Input), obs = .start 0 :: (os.map Observation.work ++ App.epilogue (App.seed v) r) ∧
      Observed.scan 0 0 1 [] os = some xs ∧
      (Observed.completions os).Nodup ∧ (Observed.completions os).Perm (Observed.issues 1 os) ∧
      (∀ s : Schedule, follows s [.start] xs = true →
        fromBytes s owner operations = some (r.winner,produce (App.message v) r.winner)) ∧
      ∀ file : List Byte, compareBytes (App.message v) r.winner file = true ↔
        file = bytesOf (produce (App.message v) r.winner) := by
  rw [diagnostic,Option.filter_eq_some_iff] at record
  obtain ⟨_,os,events,work,hashes⟩ := App.split_replay record.2
  obtain ⟨xs,scan,nd,perm,pred⟩ := predict_worker (v := v) work hashes
  refine ⟨record.1,os,xs,events,scan,nd,perm,?_,compare_exact _ _⟩
  intro s pol
  have strip (ops : List Op) :
      Observed.body (ops.map Observation.work ++ App.epilogue (App.seed v) r) = ops := by
    induction ops with
    | nil => rfl
    | cons u us ih => rw [List.map_cons,List.cons_append,Observed.body,ih]
  simp only [fromBytes,parseOwner,dec,wire,events,Option.bind_eq_bind,Option.bind,strip]
  exact pred s pol

end Isolated

/-!
Reproduction on a different, available fixture

At this revision the tracked file fixtures/native/erc20_320.le32
(blob bf6adf014c7d78ddc2e66bfb0f3317c539812b74) is a terminal Unified
case. Its setup prefix is 128 words. Its memory message has 400 words.
It has one machine, one delegation and 64 trailing chain words. Read
the nonce from the two words immediately preceding that tail. Compare
the independently computed 168 bytes with words [227,269). Neither the
application's 1712-word message nor its ticket can be taken from this
fixture. The expected comparison field is outside every input slice.

Run with a local checkout containing the pinned object

```sh
python3 -IB - /path/to/zksync-airbender <<'PY'
from hashlib import blake2s, sha256
from struct import pack, unpack, unpack_from
from subprocess import check_output
from sys import argv
rev="248be22672d23f8fe3ddb8d16d0486ca787368f7"
raw=check_output(["git","--no-optional-locks","-C",argv[1],
                             "show",rev+":fixtures/native/erc20_320.le32"])
assert sha256(raw).hexdigest()=="db83923d1011c2ed33ac5d75dde678899e0bcdbc493278efba0048e3e036ce94"
w=unpack("<351541I",raw)
msg=(w[128:227]+(0,)*13+(128,)+w[271:273]+(0,)*13+w[401:529]+
     (1991,)+(0,)*15+w[186274:186402])
seed=blake2s(pack("<400I",*msg)).digest()
nonce=raw[-264:-256]
chain=blake2s(seed+nonce).digest()
for _ in range(5):
    chain+=blake2s(chain[-32:]).digest()
data=pack("<42I",*(i%2013265921 for i in unpack_from("<42I",chain,4)))
assert data==raw[908:1076]
print(unpack("<Q",nonce)[0],nonce.hex(),unpack_from("<I",chain)[0])
print(seed.hex(),len(data),sha256(data).hexdigest())
PY
```

Observed output

```
327954 1201050000000000 1859
c3645f4e1b1ee7ed89c64f3813899d8aa0017744a73f417c6a37b4697368fc93 168 c8f6965bc699c8bcdec653f8c470e595783ff2e23f97427968eb0341f8a49d62
```

Scope of the cut

The initial 32 bytes of each candidate come from the same 6848 bytes
of commitment input in this profile. Its last eight bytes depend on
the scheduled ordinal. The work predicate uses only lane zero. With
pow_audit the Verify digest is recorded even before the threshold
assertion at transcript/src/blake2s.rs 410-424. At this point lanes
1 through 7 already suffice for the first seven reduced coefficients.
Given the seed and nonce one can compute the entire deterministic
vector independently. The staged reply theorem concerns the particular
caller interface, with no claim of secrecy until full disclosure.

In the MultipleChunks path the agreed external field precedes lookup
work. The specialized standalone input has eight top words, forty-two
challenge words and a 128-word cap. Do not apply this specialization
to a different circuit with setup or additional witness commitments
or to SingleChunk, which has its own derivation. The proof body order
is a serialization order. A completed ND stream need not be
available at search start. Success of the diagnostic on one file says
nothing about other attempts.

Rust blobs checked against the pinned tree, in addition to the fixture

a0907ac9197aa8b9abef5c6f4e173973a5855a4f  cpu_execution_prover/tests/registered_app.rs
38ebf1200cd16de77f7bf8f7c204c89127c3925f  execution_prover/src/prover/baby_bear/ownership.rs
e473ce0d5e8fe79f88ec5eaf27290cb5de10a661  jobs/baby_bear/standalone_replay.rs
0e578e7cfc6fb912f08c9feedb69b67c24675e5b  dimension_reduction/app_reduction/causal.rs
55fe28d2d728440d78af1626256867baa2fe6fe8  proof_artifacts.rs
60962355fdbf683c9e50a040a4e25052162feb5c  execution_prover/src/caps.rs
a5680378bc192918994cdd1962648352a16bdd1f  trace_and_split/src/lib.rs
3b48a1a0de1c59d881f6ec45a9d65095262eec1d  transcript/src/pow.rs
a1a27d1c9b1c5445b6d5b8ade6e7114ffb29084e  transcript/src/blake2s.rs
fb4760b569087ff6358aa8208226f514a1eeac11  prover/src/definitions/mod.rs
ec37aebf0f3bb77d2f00b5a0d0450437f961d396  field/src/baby_bear/base.rs
dc24a068fedfbb3fa0aa34a678187ccde5c4b9d0  field/src/baby_bear/ext6.rs
cf7fedafb3ad772df806ba9ea362dfc64a326d20  pipeline/cache_seed.rs
d87b21db0421bb616378605271fc353a9a9ace73  pipeline/results.rs
6d420d1ccdd2a072c002eea627b8612a4f6ae5d6  jobs/baby_bear/proof.rs
4d45d12e0eaa90671f4d9a1c8aa9fde734274343  prover/src/gkr/prover/mod.rs
40b4713f04e3bd2c55abcaa91e5b3b041e8971ba  prover_pipeline/src/lib.rs
e51923dabf566e05e8c544bbe1236157f44b5135  full_statement_verifier/src/program_proof.rs

The checked pin does not supply the actual 5757 application capture.
Needed for that instantiation are a same-invocation commitment and
witness comparison, raw CPU ticket and journal, starts, events, worker
operations, rechecks and host bytes, actual registered selector and
pre-stage history, the checked masks and the independent submitted
report and proof. Value agreement alone cannot identify a process.
The count equalities are diagnostics on the original population.
No new source-count, budget or fixed-hash conclusion follows.
-/

#print axioms low
#print axioms high
#print axioms root
#print axioms produce
#print axioms candidate
#print axioms limbs
#print axioms bytes_length
#print axioms nonce_input
#print axioms word_order
#print axioms digest_positions
#print axioms compareBytes
#print axioms compare_exact
#print axioms section_length
#print axioms Commitment
#print axioms Commitment.view
#print axioms Commitment.msg
#print axioms Commitment.seed
#print axioms Commitment.valid
#print axioms committed
#print axioms from_memory
#print axioms block_words
#print axioms worker_config
#print axioms Located
#print axioms first_ticket
#print axioms follows
#print axioms issue_private
#print axioms chosen
#print axioms replay_prefix
#print axioms transfer
#print axioms policyCheck
#print axioms replay_block
#print axioms any_cut
#print axioms final_gate
#print axioms delivered
#print axioms keep
#print axioms probes
#print axioms disclosure
#print axioms location_slot
#print axioms matchSource
#print axioms request_key
#print axioms registered
#print axioms Commitment.opening
#print axioms Commitment.caps
#print axioms read_opening
#print axioms dispatched
#print axioms admission
#print axioms sameReport
#print axioms reportedRun
#print axioms report_at
#print axioms same_run
#print axioms receipt
#print axioms slice
#print axioms body
#print axioms body_offsets
#print axioms compareBody
#print axioms body_test
#print axioms standalone_header
#print axioms finishCheck
#print axioms screen
#print axioms screened
#print axioms full_stage
#print axioms forwardOpening
#print axioms headCheck
#print axioms first_external
#print axioms all_probes
#print axioms partition
#print axioms preserved
#print axioms cancelled
#print axioms original
#print axioms predict
#print axioms fromBytes
#print axioms diagnostic
#print axioms predict_worker
#print axioms isolated

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstExternal
