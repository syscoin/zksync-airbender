import NativeWorkChunkEvidence
import NativeWorkObservationWire
import NativeWorkArchiveReader
import NativeWorkFixedExecution

/-!
CPU commitment to memory search, ac2ddba5c1c1e7d0a9b5682981ed896dc72a1a1c.
One successful memory_export scope, interleaved callback frames, separate
commitments only. Dispatch handles are allocated at columns(). An owner
identifies one commit_memory_inner invocation. Batches and caps can recur.
Reservation indices belong to the independent CPU recorder. The matching
decisions do not use a nonce or outcome.

External observations are the complete result/insertion sidecar, the
owner chosen at each search reservation (including no owner for non-memory
work), the layout and profile, original boundaries and the two raw streams.
This does not derive those observations from a proof or require hash
injectivity. An incomplete export cannot certify omission of any work.

Required private hooks (indices below are local to a joint capture).
* prover_pipeline/src/lib.rs:440–469,1309–1327 calls the combined CPU
  path. Allocate the owner at execution_prover/src/prover/baby_bear/
  pipeline.rs:257–288. Carry it through each MemoryCommitmentRequest
  and CommitMemoryResult. Bind it to the caller/program separately.
* cpu_execution_prover/src/jobs/baby_bear/memory.rs:33–70,334–343
  and circuit_defs/trace_and_split/src/memory_export.rs:220–249.
  Retain the occurrence returned through the dispatch guard, including
  the full layout. At pipeline/results.rs:412–460 record every insertion
  with this identity, owner, plan, compiled RAM and teardown counts,
  config lde_factor and cap_size and returned natural cosets. Reindex
  results by issued occurrence. Keep packet arrival order unchanged.
  Scope.issued is the count returned by successful memory_export::capture.
  Use the standard native140 separate mode with the generated descriptors
  in circuit_defs/{unrolled_circuits/unified_reduced_machine,
  blake2_with_compression}/generated/layout.json. The counts below check
  dimensions. The exact compiled expressions still need a source binding.
* pipeline/results.rs:276–293 and pipeline.rs:392–414. Preserve the
  Unified top bits at sequence zero and the original sequence keys
  before into_values. At proof_artifacts.rs:28–143,353–387 get Boundary
  from the actual borrowed result, including all bins and unsplit times.
  This covers external_challenges, prove and commit_memory_and_prove
  (lines 24,227,260). trace_and_split/src/lib.rs:511–585 absorbs them.
* At transcript/src/pow.rs:930–941 propagate Some(owner) to the start
  lock at lines 147–172, before evaluation of the components closure.
  Write its boundary at the newly allocated log.starts index, or None
  for other starts. Reject a missing owner on the memory path. Never
  infer this tag from the seed, role after unwind, or completion status.
  A repeated immutable owner may be encoded once and referenced by id.
  Build Roles in index order, including starts without later events.

The completed-wire specialization imports the R12 candidate
NativeWorkObservationWire separately from the pinned modules.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open DelegationCells (Job Frame Tape height blocks width)
open ChunkEvidence
open RetainedEpilogue.Unified
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

/-! prover/src/merkle_trees/mod.rs:46–68 splits a flat cap in bit-reversed
tree order into natural cosets. execution_prover/src/caps.rs:4–21 joins
them. The standard native140 constants give 16 digests, 8 words each.
Initial domain log minus claim capacity is 26-24 for Unified and 25-22
for extended-control BLAKE2s. See the two generated native140/whir.rs
and constants.rs files and prover_config/native140.rs:124–144. -/
def depth (u : Bool) := if u then 2 else 3
def count (u : Bool) := 2 ^ depth u
def span (u : Bool) := 128 / count u

def reverseLow : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => i % 2 * 2^n + reverseLow n (i/2)

def order (u : Bool) := (List.range (count u)).map (reverseLow (depth u))

theorem layout :
    order true = [0,2,1,3] ∧ order false = [0,4,2,6,1,5,3,7] ∧
    span true = 32 ∧ span false = 16 ∧
    blocks true * height = 2^24 ∧ blocks false * height = 2^20 ∧
    width true = 38 ∧ width false = 225 := by decide +kernel

def splitCap (u : Bool) (flat : Words) : List Words :=
  (order u).map fun i => (flat.drop (i * span u)).take (span u)

def joinCap (u : Bool) (cs : List Words) : Words :=
  (order u).flatMap fun i => cs[i]?.getD []

private theorem inverse (u : Bool) (i : Fin (count u)) :
    reverseLow (depth u) i.val < count u ∧
    reverseLow (depth u) (reverseLow (depth u) i.val) = i.val := by
  revert i
  cases u <;> decide +kernel

private theorem slices (ws : Words) (k n : Nat) :
    (List.range k).flatMap (fun i => (ws.drop (i*n)).take n) = ws.take (k*n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,ih,List.flatMap_singleton,Nat.succ_mul,List.take_add]

theorem rejoin (u : Bool) (ws : Words) (size : ws.length = 128) :
    joinCap u (splitCap u ws) = ws := by
  have h (i : Nat) (hi : i ∈ List.range (count u)) :
      ((splitCap u ws)[reverseLow (depth u) i]?).getD [] =
        (ws.drop (i * span u)).take (span u) := by
    obtain ⟨lt,eq⟩ := inverse u ⟨i,List.mem_range.mp hi⟩
    have m : reverseLow (depth u) i < (List.range (count u)).length := by
      rw [List.length_range]; exact lt
    change reverseLow (depth u) (reverseLow (depth u) i) = i at eq
    rw [splitCap,order,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem m,
      List.getElem_range,Option.map_some,Option.map_some,eq]
    rfl
  have n : count u * span u = 128 := by cases u <;> decide
  rw [joinCap,order,List.flatMap_map,List.flatMap_congr h,slices,n,← size,List.take_length]

/-- Raw endpoint from FinalRegisterValue or the final PC, before splitting
the scalar timestamp. cs/src/definitions/mod.rs:69–82. -/
structure EndPoint where
  value : Word
  time : Nat
  deriving DecidableEq

def EndPoint.emit (e : EndPoint) : Words :=
  [e.value,word (e.time % 524288),word (e.time / 524288)]

theorem time_exact (e : EndPoint) (ok : e.time < 2^38) :
    (word (e.time % 524288)).toNat + 524288 * (word (e.time / 524288)).toNat = e.time := by
  simp only [word,BitVec.toNat_ofNat]
  omega

/-- Sidecar at MemoryCommitmentResult, in issuance order. Preserve all
returned cosets at caps.insert (pipeline/results.rs:412–460), before
pipeline.rs:392–414 erases sequence keys. The actual compiled column
count and family are already required by Plan.read. -/
structure Delivery where
  owner : Nat
  plan : Plan
  ram : Nat
  sets : Nat
  lde : Nat
  capSize : Nat
  cosets : List Words

def Delivery.id (d : Delivery) := d.plan.occurrence
def Delivery.flat (d : Delivery) := joinCap d.plan.unified d.cosets
def Delivery.profile (d : Delivery) :=
  decide (d.plan.count = blocks d.plan.unified ∧
    d.ram = (if d.plan.unified then 3 else 43) ∧
    d.sets = (if d.plan.unified then 2 else 0) ∧
    d.lde = count d.plan.unified ∧ d.capSize = 16)

/-- The block reader checks every header of this occurrence, the active
count, the offsets and final flat cap. Bounded recorder samples can use
this check independently of profile and of the semantic tape checks. -/
def Delivery.test (d : Delivery) (xs : List Packet) :=
  match d.plan.read (project d.id xs) with
  | none => false
  | some s => decide (d.cosets = splitCap d.plan.unified s.cap)

structure Scope where
  issued : Nat
  jobs : List Delivery
  packets : List Packet

def Delivery.slot (d : Delivery) := (d.owner,d.plan.unified,d.plan.sequence)

def Scope.audit (s : Scope) :=
  decide (0 < s.issued ∧ (s.jobs.map fun d => d.id.toNat) = List.range s.issued ∧
    (s.jobs.map Delivery.slot).Nodup) &&
  s.packets.all (fun x => s.jobs.any (fun d => belongs d.id x)) &&
  s.jobs.all (fun d => d.test s.packets)

def Scope.standard (s : Scope) := s.audit && s.jobs.all Delivery.profile

variable {s : Scope} {d : Delivery}

theorem issued_exact (h : s.audit = true) :
    0 < s.issued ∧ s.jobs.length = s.issued ∧
    (s.jobs.map fun z => z.id.toNat) = List.range s.issued ∧
    ∀ x ∈ s.packets, ∃ z ∈ s.jobs, belongs z.id x = true := by
  simp only [Scope.audit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true] at h
  have n := congrArg List.length h.1.1.2.1
  rw [List.length_map,List.length_range] at n
  exact ⟨h.1.1.1,n,h.1.1.2.1,h.1.2⟩

theorem inserted_once (h : s.audit = true) :
    (s.jobs.map Delivery.slot).Nodup :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2.2

theorem index (h : s.audit = true) (m : d ∈ s.jobs) :
    d.id.toNat < s.issued ∧ s.jobs[d.id.toNat]? = some d := by
  obtain ⟨_,n,ids,_⟩ := issued_exact h
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp m
  have l : k < s.issued := by
    rw [← n]
    exact (List.getElem?_eq_some_iff.mp hk).choose
  have eq := congrArg (fun xs : List Nat => xs[k]?) ids
  rw [List.getElem?_map,hk,Option.map_some,List.getElem?_range l] at eq
  rw [Option.some.inj eq]
  exact ⟨l,hk⟩

/-- No unrelated callbacks are silently dropped from the scope, including
commitments that never reached a search. -/
theorem unique_owner (h : s.audit = true) (x : Packet) (hx : x ∈ s.packets) :
    ∃! d : Delivery, d ∈ s.jobs ∧ x ∈ project d.id s.packets := by
  obtain ⟨z,hz,hit⟩ := (issued_exact h).2.2.2 x hx
  refine ⟨z,⟨hz,List.mem_filter.mpr ⟨hx,hit⟩⟩,?_⟩
  rintro d ⟨hd,e⟩
  have eq : d.id = z.id :=
    Option.some.inj ((beq_iff_eq.mp (List.mem_filter.mp e).2).symm.trans (beq_iff_eq.mp hit))
  have same := (index h hd).2
  rw [eq,(index h hz).2] at same
  exact (Option.some.inj same).symm

theorem delivered (h : s.audit = true) (m : d ∈ s.jobs) :
    ∃ a : Piece, d.plan.read (project d.id s.packets) = some a ∧
      d.cosets = splitCap d.plan.unified a.cap ∧ d.flat = a.cap ∧
      project d.id s.packets = d.plan.encode a := by
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 d m
  unfold Delivery.test at test
  split at test
  · contradiction
  · rename_i a rd
    have eq := of_decide_eq_true test
    have k := read_iff.mp rd
    exact ⟨a,rd,eq,by rw [Delivery.flat,eq,rejoin _ _ k.1.2.2.2.2.2],k.2⟩

/-- Original CPU endpoints and the actual table sizes at derivation.
Standalone, machine and delegation sequence totals follow the order
of proof_artifacts.rs:115–141. This constructor handles a single
standard Unified and extended-control pair per commitment owner. -/
structure Boundary where
  owner : Nat
  batch : ChunkEvidence.Batch
  leading : Nat
  bins : List (Nat × Nat)
  tops : Words
  registers : List EndPoint
  pc : EndPoint
  deriving DecidableEq

def Boundary.terminal (b : Boundary) := (b.registers ++ [b.pc]).flatMap EndPoint.emit

def Boundary.valid (b : Boundary) :=
  decide (b.leading = 0 ∧ b.bins = [(0,0),(128,1),(1991,1)] ∧ b.tops.length = 2 ∧
    b.registers.length = 32 ∧ b.pc.time < 2^38) &&
    b.registers.all (fun r => decide (r.time < 2^38))

private theorem terminal_length {b : Boundary} (h : b.valid = true) :
    b.terminal.length = 99 := by
  have sz := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.2.1
  have len (rs : List EndPoint) : (rs.flatMap EndPoint.emit).length = 3*rs.length := by
    induction rs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      have hx : x.emit.length = 3 := rfl
      omega
  rw [Boundary.terminal,len,List.length_append,sz]
  rfl

/-- Use only the part of the header read by Statement.header. The
128-word prefix is ignored, and no purported opening is constructed. -/
def preamble (endpoints : Words) := List.replicate 128 (0 : Word) ++ endpoints

theorem projection (ws : Words) (len : ws.length = 99) :
    Statement.header (preamble ws) = ws ++ List.replicate 13 0 := by
  have cut : (preamble ws).drop 128 = ws :=
    List.drop_left' (List.length_replicate)
  have rest : (preamble ws).drop 224 = ws.drop 96 := by
    change (preamble ws).drop (128+96) = _
    rw [← List.drop_drop,cut]
  rw [Statement.header,cut,rest,← List.take_add,List.take_of_length_le (by omega)]

/-- Fetch members of each family by result owner, never by seed,
returned cap, completion order or a presumed unique batch number. -/
def group (s : Scope) (owner : Nat) (u : Bool) :=
  s.jobs.filter (fun d => d.owner == owner && d.plan.unified == u)

structure Pair where
  main : Delivery
  blake : Delivery

def Pair.ids (p : Pair) (b : Boundary) (issued : Nat) : PairId :=
  ⟨b.batch,p.main.id,p.blake.id,issued⟩

def choose (s : Scope) (b : Boundary) : Option Pair :=
  match group s b.owner true, group s b.owner false with
  | [m], [d] =>
    if b.valid && decide (m.plan.batch = b.batch ∧ d.plan.batch = b.batch ∧
        m.plan.sequence = 0 ∧ d.plan.sequence = 0) then some ⟨m,d⟩ else none
  | _, _ => none

variable {b : Boundary} {p : Pair}

theorem chosen (h : choose s b = some p) :
    group s b.owner true = [p.main] ∧ group s b.owner false = [p.blake] ∧
    b.valid = true ∧ p.main.plan.batch = b.batch ∧ p.blake.plan.batch = b.batch ∧
    p.main.plan.sequence = 0 ∧ p.blake.plan.sequence = 0 := by
  unfold choose at h
  split at h
  · rename_i m d hm hd
    rw [Option.ite_none_right_eq_some,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at h
    obtain ⟨⟨ok,bind⟩,rfl⟩ := h
    exact ⟨hm,hd,ok,bind⟩
  · contradiction

def Pair.get (p : Pair) (u : Bool) := if u then p.main else p.blake

theorem routing (h : choose s b = some p) (u : Bool) :
    p.get u ∈ s.jobs ∧ (p.get u).owner = b.owner ∧
    (p.get u).plan.unified = u ∧ (p.get u).plan.batch = b.batch ∧
    (p.get u).plan.sequence = 0 ∧
    ∀ z ∈ s.jobs, z.owner = b.owner → z.plan.unified = u → z = p.get u := by
  obtain ⟨a,c,_,m,d,i,j⟩ := chosen h
  have eq : group s b.owner u = [p.get u] := by cases u; exact c; exact a
  have mem : p.get u ∈ group s b.owner u := by rw [eq]; exact List.mem_singleton_self _
  simp only [group,List.mem_filter,Bool.and_eq_true,beq_iff_eq] at mem
  refine ⟨mem.1,mem.2.1,mem.2.2,by cases u; exact d; exact m,by cases u; exact j; exact i,?_⟩
  intro z hz ho hu
  have z' : z ∈ group s b.owner u := List.mem_filter.mpr
    ⟨hz,by simp only [ho,hu,beq_self_eq_true,Bool.and_self]⟩
  exact List.mem_singleton.mp (eq ▸ z')

theorem ids_good (ok : s.audit = true) (h : choose s b = some p) :
    (p.ids b s.issued).good = true := by
  have left := routing h true
  have right := routing h false
  have m := index ok left.1
  have d := index ok right.1
  rw [PairId.good,decide_eq_true_eq]
  refine ⟨?_,m.1,d.1⟩
  intro clash
  change (p.get true).id = (p.get false).id at clash
  have atM := m.2
  rw [clash,d.2] at atM
  exact Bool.false_ne_true (right.2.2.1.symm.trans
    ((congrArg (fun x : Delivery => x.plan.unified) (Option.some.inj atM)).trans left.2.2.1))

theorem compiled (ok : s.standard = true) (h : choose s b = some p) (u : Bool) :
    (p.get u).plan = standardPlan (p.ids b s.issued) u ∧
    (p.get u).ram = (if u then 3 else 43) ∧ (p.get u).sets = (if u then 2 else 0) ∧
    (p.get u).lde = count u ∧ (p.get u).capSize = 16 := by
  obtain ⟨m,_,hu,hb,hs,_⟩ := routing h u
  have prof := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ m
  rw [Delivery.profile,decide_eq_true_eq,hu] at prof
  refine ⟨?_,prof.2⟩
  have eq : (p.ids b s.issued).which u = (p.get u).plan.occurrence := by cases u <;> rfl
  rw [standardPlan,eq,show (p.ids b s.issued).batch = b.batch by rfl,← hb,← hs,← prof.1]
  exact congrArg (fun tag => { (p.get u).plan with unified := tag }) hu

def packets (s : Scope) (b : Boundary) (p : Pair) :=
  ChunkEvidence.slice (p.ids b s.issued) s.packets

private theorem selected (ok : s.standard = true) (h : choose s b = some p) (u : Bool) :
    let q := p.ids b s.issued
    ∃ a : Piece, (standardPlan q u).read (project (q.which u) (packets s b p)) = some a ∧
      (p.get u).flat = a.cap := by
  obtain ⟨a,rd,_,e,_⟩ := delivered (Bool.and_eq_true_iff.mp ok).1 (routing h u).1
  have id : (p.ids b s.issued).which u = (p.get u).id := by cases u <;> rfl
  refine ⟨a,?_,e⟩
  rw [packets,slice_exact,id,← (compiled ok h u).1]
  exact rd

/-- Derive the R8 pair from the global inventory. Both flat caps are
the rejoined CPU result slots, even if the callbacks interleaved. -/
theorem assembled (ok : s.standard = true) (h : choose s b = some p) :
    ∃ a : Pieces, readPair (p.ids b s.issued) (packets s b p) = some a ∧
      p.main.flat = a.main.cap ∧ p.blake.flat = a.blake.cap := by
  obtain ⟨m,rm,em⟩ := selected ok h true
  obtain ⟨d,rd,ed⟩ := selected ok h false
  refine ⟨⟨m,d⟩,pair_iff.mpr ⟨ids_good (Bool.and_eq_true_iff.mp ok).1 h,?_,?_⟩,em,ed⟩
  · intro x hx
    have y := (List.mem_filter.mp hx).2
    simpa only [Bool.or_eq_true,belongs,beq_iff_eq] using y
  · intro u
    cases u; exact rd; exact rm

def Boundary.top (b : Boundary) (n : Nat) := b.tops[n]?.getD (0 : Word)

def source (b : Boundary) (p : Pair) : HashRead.Source :=
  .memory (preamble b.terminal) 1
    ([128,b.top 0,b.top 1] ++ List.replicate 13 0 ++ p.main.flat) p.blake.flat

def frame (b : Boundary) (p : Pair) : Frame :=
  ⟨b.top 0,b.top 1,b.terminal,p.main.flat,p.blake.flat⟩

theorem message (h : b.valid = true) (p : Pair) :
    (source b p).message = InvocationJoin.message (frame b p) := by
  rw [source,HashRead.Source.message,projection _ (terminal_length h)]
  rfl

/-! The Rust reservation in transcript/src/pow.rs:147–172 appends
.start(index) to the unfiltered observation log under the start lock.
Compute its ticket from this log, independently of optional later events.
The length of the owner stream is checked even for abandoned starts. -/
abbrev Roles := List (Option Boundary)

def ordered (t : Observed.Capture) :=
  decide (t.obs.filter isStart = (List.range t.starts.length).map Observed.Observation.start)

def ticket (t : Observed.Capture) (i : Nat) :=
  t.obs.findIdx (· == Observed.Observation.start i)

variable {t : Observed.Capture} {i : Nat} {r : Observed.StartRow}

theorem located (ok : ordered t = true) (hi : i < t.starts.length) :
    t.obs[ticket t i]? = some (.start i) ∧
    ((t.obs.take (ticket t i)).filter isStart).length = i ∧
    t.obs.count (.start i) = 1 := by
  rw [ordered,decide_eq_true_eq] at ok
  have mem : Observed.Observation.start i ∈ t.obs.filter isStart := by
    rw [ok]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have lt : ticket t i < t.obs.length :=
    List.findIdx_lt_length_of_exists ⟨_,(List.mem_filter.mp mem).1,beq_self_eq_true _⟩
  have pos : t.obs[ticket t i] = .start i :=
    beq_iff_eq.mp (List.findIdx_getElem (w := lt))
  refine ⟨by rw [List.getElem?_eq_getElem lt,pos],?_,?_⟩
  · have split := List.take_append_drop (ticket t i) t.obs
    rw [List.drop_eq_getElem_cons lt,pos] at split
    rw [← split,List.filter_append,List.filter_cons_of_pos (show isStart (.start i) by rfl)] at ok
    let n := ((t.obs.take (ticket t i)).filter isStart).length
    have len := congrArg List.length ok
    rw [List.length_append,List.length_cons,List.length_map,List.length_range] at len
    have ub : n < t.starts.length := by unfold n; omega
    have nth := congrArg (fun z : List Observed.Observation => z[n]?) ok
    rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
      List.getElem?_map,List.getElem?_range ub,Option.map_some] at nth
    exact (Observed.Observation.start.inj (Option.some.inj nth)).symm
  · rw [← List.count_filter (show isStart (.start i) = true by rfl)]
    refine List.count_eq_one_of_mem ?_ mem
    rw [ok]
    exact List.nodup_range.map (by intro x y eq; exact Observed.Observation.start.inj eq)

def launch (b : Boundary) (p : Pair) (r : Observed.StartRow) : ProbePacket.Launch :=
  ⟨source b p,(source b p).seed.get,19,r.cores⟩

def request (b : Boundary) (p : Pair) (r : Observed.StartRow) :=
  decide (r.seed = List.ofFn (source b p).seed.get ∧ r.bits = 19 ∧
    0 < r.cores ∧ r.cores ≤ CPU.workers)

def anchor (s : Scope) (t : Observed.Capture) (b : Boundary) (p : Pair) (i : Nat) : Anchor :=
  ⟨p.ids b s.issued,b.leading,b.top 0,b.top 1,b.terminal,i,ticket t i⟩

theorem anchored (ok : ordered t = true) (row : t.starts[i]? = some r)
    (req : request b p r = true) (s : Scope) :
    atStart (anchor s t b p i) t (launch b p r) = true := by
  rw [request,decide_eq_true_eq] at req
  exact start_iff.mpr ⟨r,row,req.1,req.2.1,rfl,located ok
    (List.getElem?_eq_some_iff.mp row).choose⟩

/-- A lower level construction. The only expensive semantic predicate is
Job.check on the two recovered tapes. Neither an R8 anchor, a Launch,
a successful loadJob, nor a linked frame is an input. -/
structure Entry where
  use : Use
  job : Job

def entry (s : Scope) (t : Observed.Capture) (b : Boundary) (p : Pair)
    (i : Nat) (r : Observed.StartRow) (a : Pieces) : Entry :=
  ⟨⟨anchor s t b p i,launch b p r,packets s b p⟩,
    ⟨frame b p,a.main.tape,a.blake.tape⟩⟩

/-- Structural layer, useful without evaluating the full semantic check.
A hit alone is insufficient for installing an entry. -/
def inspect (s : Scope) (t : Observed.Capture) (os : Roles) (i : Nat) : Option Entry := do
  let b ← os[i]?.join
  let p ← choose s b
  let r ← t.starts[i]?
  let a ← readPair (p.ids b s.issued) (packets s b p)
  let e := entry s t b p i r a
  if request b p r then some e else none

def resolve (s : Scope) (t : Observed.Capture) (os : Roles) (i : Nat) :=
  (inspect s t os i).filter (fun e => e.job.check)

variable {os : Roles} {e : Entry}

theorem inspected (h : inspect s t os i = some e) :
    ∃ b p r a, os[i]?.join = some b ∧ choose s b = some p ∧ t.starts[i]? = some r ∧
      readPair (p.ids b s.issued) (packets s b p) = some a ∧
      request b p r = true ∧ e = entry s t b p i r a := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq] at h
  obtain ⟨b,hb,p,hp,r,hr,a,ha,req,eq⟩ := h
  exact ⟨b,p,r,a,hb,hp,hr,ha,req,eq.symm⟩

theorem ingredients (h : resolve s t os i = some e) :
    ∃ b p r a, os[i]?.join = some b ∧ choose s b = some p ∧ t.starts[i]? = some r ∧
      readPair (p.ids b s.issued) (packets s b p) = some a ∧
      request b p r = true ∧ e.job.check = true ∧ e = entry s t b p i r a := by
  rw [resolve,Option.filter_eq_some_iff] at h
  obtain ⟨b,p,r,a,hb,hp,hr,ha,req,eq⟩ := inspected h.1
  exact ⟨b,p,r,a,hb,hp,hr,ha,req,h.2,eq⟩

theorem resolved (ok : s.standard = true) (ord : ordered t = true)
    (h : resolve s t os i = some e) :
    e.use.anchor.start = i ∧ e.use.anchor.ticket = ticket t i ∧
    e.use.read t = some e.job := by
  obtain ⟨b,p,r,a,_,hp,hr,ha,req,hj,rfl⟩ := ingredients h
  obtain ⟨a',ha',hm,hd⟩ := assembled ok hp
  have same := Option.some.inj (ha.symm.trans ha')
  subst a'
  have vb := (chosen hp).2.2.1
  have zero := (of_decide_eq_true (Bool.and_eq_true_iff.mp vb).1).1
  have frameOK : (frame b p).ok = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hj).1).1
  refine ⟨rfl,rfl,bindLaunch_iff.mpr ⟨load_iff.mpr ⟨a,ha,zero,?_,hj⟩,?_,anchored ord hr req s⟩⟩
  · change Job.mk (frame b p) _ _ = (anchor s t b p i).job a
    rw [frame,hm,hd]
    rfl
  · change InvocationJoin.linked (frame b p) (launch b p r) = true
    rw [request,decide_eq_true_eq] at req
    rw [InvocationJoin.linked,Bool.and_eq_true,Bool.and_eq_true,ProbePacket.header_iff]
    refine ⟨⟨frameOK,⟨req.2.2,rfl,by change 19 ≤ 32; decide,rfl⟩⟩,?_⟩
    exact decide_eq_true ⟨rfl,projection _ (terminal_length vb),rfl,rfl⟩

def indices (os : Roles) :=
  (List.range os.length).filter (fun i => os[i]?.join.isSome)

/-- Multiple calls to derive_proof_artifacts on one immutable commitment
are possible. In particular external_challenges also uses this path. -/
def stable (os : Roles) :=
  decide ((os.filterMap id).Pairwise (fun a b => a.owner = b.owner → a = b))

def build (s : Scope) (t : Observed.Capture) (os : Roles) : Option (List Entry) :=
  if stable os && s.standard && ordered t && os.length == t.starts.length then do
    let es ← (indices os).mapM (resolve s t os)
    if consistent (es.map Entry.job) then some es else none
  else none

variable {es : List Entry}

theorem built (h : build s t os = some es) :
    s.standard = true ∧ ordered t = true ∧ os.length = t.starts.length ∧
    consistent (es.map Entry.job) = true ∧
    List.Forall₂ (fun n x => resolve s t os n = some x) (indices os) es := by
  simp only [build,Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨⟨⟨⟨_,ok⟩,ord⟩,len⟩,entries,rd,c,rfl⟩ := h
  refine ⟨ok,ord,len,c,?_⟩
  clear c
  generalize indices os = ns at *
  induction ns generalizing entries with
  | nil => simp [List.mapM_nil] at rd; subst entries; exact .nil
  | cons n ns ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      pure,Option.some.injEq] at rd
    obtain ⟨x,hx,xs,hxs,rfl⟩ := rd
    exact .cons hx (ih xs hxs)

theorem same_result (h : build s t os = some es)
    {a b : Boundary} (m : some a ∈ os) (n : some b ∈ os) (eq : a.owner = b.owner) : a = b := by
  have pairs : (os.filterMap id).Pairwise (fun x y => x.owner = y.owner → x = y) := by
    simp only [build,Option.ite_none_right_eq_some,Bool.and_eq_true,stable,
      decide_eq_true_eq] at h
    exact h.1.1.1.1
  have ma : a ∈ os.filterMap id := List.mem_filterMap.mpr ⟨_,m,rfl⟩
  have mb : b ∈ os.filterMap id := List.mem_filterMap.mpr ⟨_,n,rfl⟩
  clear h m n
  generalize os.filterMap id = bs at *
  induction bs with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp ma with rfl|ha <;> rcases List.mem_cons.mp mb with rfl|hb
    · rfl
    · exact first _ hb eq
    · exact (first _ ha eq.symm).symm
    · exact ih tail ha hb

private theorem associations {ns : List Nat} (ok : s.standard = true) (ord : ordered t = true)
    (rel : List.Forall₂ (fun n x => resolve s t os n = some x) ns es) :
    (es.map Entry.use).map (fun z => z.anchor.start) = ns ∧
    (es.map Entry.use).mapM (Use.read t) = some (es.map Entry.job) ∧
    ∀ x ∈ es, resolve s t os x.use.anchor.start = some x := by
  induction rel with
  | nil => simp
  | @cons n x ns xs hx _ ih =>
    obtain ⟨a,_,rd⟩ := resolved ok ord hx
    obtain ⟨eq,m,all⟩ := ih
    rw [List.map_cons,List.map_cons,List.map_cons,List.mapM_cons,eq,rd,m,a]
    refine ⟨rfl,rfl,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|tail
    · rw [a]; exact hx
    · exact all z tail

/-- Absolute reservation ordinals, preserving repeated calls exactly.
This is independent of which attempts ultimately returned a receipt. -/
theorem scheduled (h : build s t os = some es) :
    (es.map Entry.use).map (fun z => z.anchor.start) = indices os ∧
    (indices os).Pairwise (· < ·) ∧ ∀ x ∈ es, resolve s t os x.use.anchor.start = some x := by
  obtain ⟨ok,ord,_,_,rel⟩ := built h
  have steps := associations ok ord rel
  exact ⟨steps.1,List.pairwise_lt_range.filter _,steps.2.2⟩

theorem collected (h : build s t os = some es) :
    collect t (es.map Entry.use) = some (es.map Entry.job) := by
  obtain ⟨ok,ord,_,c,rel⟩ := built h
  obtain ⟨eq,sorted,_⟩ := scheduled h
  simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq]
  exact ⟨_,(associations ok ord rel).2.1,⟨eq.symm ▸ sorted,c⟩,rfl⟩

/-- The reverse index for any returned result. Empty means no associated
reservation. Repeated use of a pair is allowed. -/
def handles (d : Delivery) (es : List Entry) :=
  es.filterMap fun x =>
    if x.use.anchor.pair.which d.plan.unified == d.id then some x.use.anchor.start else none

def references (d : Delivery) (os : Roles) :=
  (indices os).filter (fun n => (os[n]?.join.map Boundary.owner) == some d.owner)

theorem by_occurrence (h : build s t os = some es) (hd : d ∈ s.jobs) :
    handles d es = references d os := by
  have ok := (Bool.and_eq_true_iff.mp (built h).1).1
  unfold handles references
  rw [← (scheduled h).1]
  have all := (scheduled h).2.2
  clear h
  induction es with
  | nil => rfl
  | cons x xs ih =>
    have he := (ingredients (all x List.mem_cons_self))
    obtain ⟨b',p',r,a,hb',hp',_,_,_,_,ex⟩ := he
    have rt := routing hp' d.plan.unified
    have eq : x.use.anchor.pair.which d.plan.unified = (p'.get d.plan.unified).id := by
      conv_lhs => rw [ex]
      cases d.plan.unified <;> rfl
    have same : (p'.get d.plan.unified).id = d.id ↔ b'.owner = d.owner := by
      constructor
      · intro e
        have loc := (index ok rt.1).2
        rw [e,(index ok hd).2] at loc
        exact rt.2.1.symm.trans (congrArg Delivery.owner (Option.some.inj loc).symm)
      · intro e
        exact congrArg Delivery.id (rt.2.2.2.2.2 d hd e.symm rfl).symm
    have tail := ih (fun z hz => all z (List.mem_cons_of_mem _ hz))
    rw [List.filterMap_cons,List.map_cons,List.map_cons,List.filter_cons,tail]
    by_cases own : b'.owner = d.owner <;>
      simp only [eq,hb',Option.map_some,beq_iff_eq,Option.some.injEq,same,own,↓reduceIte]

theorem accounting (h : build s t os = some es) (hd : d ∈ s.jobs) :
    d.profile = true ∧ (handles d es).Pairwise (· < ·) ∧
    (∀ n, n ∈ handles d es ↔ ∃ b, os[n]? = some (some b) ∧ b.owner = d.owner) ∧
    ∃ a : Piece, project d.id s.packets = d.plan.encode a ∧ d.flat = a.cap := by
  obtain ⟨ok,prof⟩ := Bool.and_eq_true_iff.mp (built h).1
  obtain ⟨a,_,_,eq,enc⟩ := delivered ok hd
  rw [by_occurrence h hd]
  refine ⟨List.all_eq_true.mp prof d hd,(scheduled h).2.1.filter _,?_,a,enc,eq⟩
  intro n
  simp only [references,indices,List.mem_filter,List.mem_range,beq_iff_eq,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,b,hb,eq⟩
    exact ⟨b,by cases k : os[n]? <;> simp [k] at hb ⊢; exact hb,eq⟩
  · rintro ⟨b,hb,ho⟩
    exact ⟨⟨(List.getElem?_eq_some_iff.mp hb).choose,by rw [hb]; rfl⟩,b,by rw [hb]; rfl,ho⟩


/-- At each tagged reservation, find its checked occurrence. No supplied
launch list or R8 collect hypothesis. -/
theorem find_entry (h : build s t os = some es) (tag : os[i]? = some (some b)) :
    ∃ e ∈ es, e.use.anchor.start = i ∧ resolve s t os i = some e := by
  have mem : i ∈ indices os := List.mem_filter.mpr
    ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp tag).choose,by rw [tag]; rfl⟩
  rw [← (scheduled h).1] at mem
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  exact ⟨x,hx,eq,eq ▸ (scheduled h).2.2 x hx⟩


/-- For every reference, pull the installed tape all the way back to
the scope-wide callbacks at this delivery's occurrence. In particular,
the body is the exact byte array sequence, not just a matching cap. -/
theorem dispatch (h : build s t os = some es) (hd : d ∈ s.jobs)
    (use : i ∈ handles d es) :
    ∃ e ∈ es, e.use.anchor.start = i ∧
      e.use.anchor.pair.which d.plan.unified = d.id ∧
      d.plan = standardPlan e.use.anchor.pair d.plan.unified ∧
      e.use.read t = some e.job ∧
      let a := piece e.job d.plan.unified
      project d.id s.packets = d.plan.encode a ∧
      a.tape.check d.plan.unified = true ∧
      d.cosets = splitCap d.plan.unified a.cap ∧ d.flat = a.cap := by
  obtain ⟨b,tag,own⟩ := ((accounting h hd).2.2.1 i).mp use
  obtain ⟨x,hx,st,rd⟩ := find_entry h tag
  obtain ⟨a,p,r,y,ha,hp,_,_,_,_,eq⟩ := ingredients rd
  rw [tag,Option.join_some] at ha
  cases Option.some.inj ha
  have same := (routing hp d.plan.unified).2.2.2.2.2 d hd own.symm rfl
  have pp : x.use.anchor.pair = p.ids b s.issued :=
    congrArg (fun x : Entry => x.use.anchor.pair) eq
  have pk : x.use.packets = ChunkEvidence.slice x.use.anchor.pair s.packets := by
    rw [pp]
    exact congrArg (fun x : Entry => x.use.packets) eq
  have which : x.use.anchor.pair.which d.plan.unified = d.id := by
    rw [pp]
    refine Eq.trans ?_ (congrArg Delivery.id same).symm
    cases d.plan.unified <;> rfl
  have planEq : d.plan = standardPlan x.use.anchor.pair d.plan.unified := by
    rw [pp]
    exact (congrArg Delivery.plan same).trans (compiled (built h).1 hp _).1
  have read := (resolved (built h).1 (built h).2.1 rd).2.2
  unfold Use.read at read
  obtain ⟨res,check⟩ := tapes (bindLaunch_iff.mp read).1 d.plan.unified
  rw [pk,slice_exact,which,← planEq] at res
  obtain ⟨z,hz,cs,flat,enc⟩ := delivered (Bool.and_eq_true_iff.mp (built h).1).1 hd
  have zz := Option.some.inj (hz.symm.trans res)
  subst z
  exact ⟨x,hx,st,which,planEq,read,enc,check,cs,flat⟩

/-- Optional R12 completed-wire specialization. Both physical records
are selected by ordinal. For incomplete starts use the raw Capture
interface above, since StartWire.inventory requires both later events. -/
theorem recorded {starts obs : List NC4.Sparse.Byte} {events : List Observed.Event}
    (wire : ObservationWire.capture starts events obs = some t)
    (h : build s t os = some es) (tag : os[i]? = some (some b)) :
    ∃ x ∈ es, ∃ r ws, x.use.anchor.start = i ∧ x.use.read t = some x.job ∧
      t.starts[i]? = some r ∧ r.seed = List.ofFn x.use.launch.seed ∧
      NC4.Sparse.wordsOf (StartWire.slice starts i) = some ws ∧
      StartWire.unpack i ws = some r ∧
      ∀ n, ObservationWire.At obs n (.start i) ↔ n = x.use.anchor.ticket := by
  obtain ⟨inv,_,enc⟩ := ObservationWire.capture_iff.mp wire
  have dec : StartWire.decode starts = some t.starts := (Option.filter_eq_some_iff.mp inv).1
  obtain ⟨x,hx,st,rd⟩ := find_entry h tag
  have read := (resolved (built h).1 (built h).2.1 rd).2.2
  unfold Use.read at read
  have hit := (bindLaunch_iff.mp read).2.2
  obtain ⟨r,z,se,_⟩ := start_iff.mp hit
  rw [st] at z
  obtain ⟨ws,_,byts,atI⟩ := StartWire.occurrence dec z
  refine ⟨x,hx,r,ws,st,read,z,se,byts,atI,?_⟩
  intro n
  rw [ObservationWire.at_iff (ObservationWire.decode_iff.mpr enc),← st]
  exact start_unique hit n

section Catalog
variable {S K : Type} {js : List Job}
abbrev Book := CPU.Bridge.Seed → Physical.Work Words
open InvocationJoin (seed)

/-- Finite compatibility check against the fixed caller's pre-existing
slot dimensions. No equality of traces, tests or prices is required. -/
def reserved (b : Book) (js : List Job) :=
  js.all fun j => (b (seed j.frame)).size == 2

theorem keep_header (b : Book) (h : reserved b js = true)
    (s : CPU.Bridge.Seed) (k : Nat → CPU.Bridge.Worker.Key) :
    Physical.header (extend b js) s k = Physical.header b s k := by
  unfold reserved at h
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    change Physical.header (InvocationJoin.book j (extend b js)) s k = _
    by_cases eq : s = seed j.frame
    · subst s
      have tag : (b (seed j.frame)).slot = .memory := by
        have z := h.1
        cases e : b (seed j.frame) with
        | lookup => rw [e] at z; contradiction
        | memory => rfl
      simp only [Physical.header,InvocationJoin.book,ite_true,tag,h.1]
      rfl
    · simp only [Physical.header,InvocationJoin.book,ite_eq_right eq]
      exact ih h.2

theorem keep_policy (p : FixedInputs.Program S K Words) (h : reserved p.book js = true) :
    FixedInputs.policy {p with book := extend p.book js} = FixedInputs.policy p := by
  funext pre
  change (p.select pre).map (Physical.part (extend p.book js)) = (p.select pre).map (Physical.part p.book)
  cases p.select pre with
  | none => rfl
  | some x =>
    cases x <;> simp only [Option.map_some,Physical.part,Physical.config,keep_header p.book h]

theorem checked_join {B : Type} (d : FixedExecution.Driver B K Words)
    (h : reserved d.book js = true) :
    Joined (FixedInputs.policy {FixedExecution.compile d with book := extend d.book js}) d.count [] := by
  rw [show FixedInputs.policy {FixedExecution.compile d with book := extend d.book js} =
      FixedInputs.policy (FixedExecution.compile d) from keep_policy (FixedExecution.compile d) h]
  exact FixedInputs.Issuing.joined (FixedExecution.compile d) (FixedExecution.choose d) rfl

attribute [local irreducible] NativeSampler.limit Fintype.card
private def mem : NativeAttempts.Slot → Bool
  | .memory => true
  | _ => false

private theorem sameMode (w : Physical.Work Words) (key : CPU.Bridge.Worker.Key)
    (fallback : NativeSampler.Memory.Trace) :
    Blocks.modeOf (w.test (w.rows fallback key) key) = mem w.slot := by
  cases w <;> rfl

attribute [local irreducible] Blocks.modeOf Physical.Work.test
theorem unchanged {J : Type} (s : Scenario Blocks.Request J) (b : Book)
    (h : reserved b js = true) :
    mode (Physical.model s (extend b js)) = mode (Physical.model s b) := by
  funext k
  have hs : (extend b js k.1).slot = (b k.1).slot :=
    congrArg CPU.Bridge.Header.slot (keep_header b h k.1 CPU.Bridge.Worker.encode)
  exact (sameMode (extend b js k.1) k.2 (s.trace k)).trans
    ((congrArg mem hs).trans (sameMode (b k.1) k.2 (s.trace k)).symm)

private theorem same_log {A : Type} (s t : Scenario Blocks.Request A)
    (f g : Policy Blocks.Request) (n : Nat)
    (hm : mode s = mode t) (hp : f = g) (z : Composition.VectorTable Blocks.Request) :
    CPU.Bridge.trace (gated Integrated.quota (plan f n) (scenario s f n)) z =
    CPU.Bridge.trace (gated Integrated.quota (plan g n) (scenario t g n)) z := by
  subst f
  have a : mode (gated Integrated.quota (plan g n) (scenario s g n)) =
      mode (gated Integrated.quota (plan g n) (scenario t g n)) := hm
  unfold CPU.Bridge.trace ask
  rw [a]
  rfl

/-- Scheduling and stopped query logs survive replacement on every table.
The actual row tests may change. No conclusion about residual rates. -/
theorem unchanged_log {W : Type} (i : FixedInputs.Selection W)
    (p : FixedInputs.Program S K Words) (h : reserved p.book js = true)
    (g : Composition.VectorTable Blocks.Request) :
    CPU.Bridge.trace (FixedInputs.stopped i {p with book := extend p.book js}) g =
      CPU.Bridge.trace (FixedInputs.stopped i p) g :=
  same_log
    (Physical.model (FixedInputs.template i {p with book := extend p.book js}) (extend p.book js))
    (Physical.model (FixedInputs.template i p) p.book)
    (FixedInputs.policy {p with book := extend p.book js}) (FixedInputs.policy p) p.count
    (unchanged (FixedInputs.template i p) p.book h) (keep_policy p h) g


/-- Pointwise SC interface keyed by an absolute start handle. Rebuild
the 400-word source and match all eight observed seed words. The selected
and discarded attempts use the same catalog. Scope.audit separately
accounts for commitments with no work start at all. -/
theorem catalog {W : Type} (sel : FixedInputs.Selection W) (prog : FixedInputs.Program S K Words)
    (h : build s t os = some es) (tag : os[i]? = some (some b)) (k : CPU.Bridge.Worker.Key) :
    ∃ p r, ∃ e ∈ es, ∃ ok : e.job.check = true,
      choose s b = some p ∧ t.starts[i]? = some r ∧
      e.use.anchor.start = i ∧ e.use.anchor.ticket = ticket t i ∧
      e.use.read t = some e.job ∧ e.job.frame = frame b p ∧
      r.seed = List.ofFn (source b p).seed.get ∧ r.bits = 19 ∧
      (source b p).message.length = 400 ∧
      let model := FixedInputs.stopped sel {prog with book := extend prog.book (es.map Entry.job)}
      let key : Blocks.Request := (seed (frame b p),k)
      model.trace key = e.job.trace ok ∧
      model.test key = NativeMemoryTrials.action (e.job.trace ok) ∧
      Geometry (model.trace key) 2 := by
  obtain ⟨x,hx,st,rd⟩ := find_entry h tag
  obtain ⟨a,p,r,y,ha,hp,hr,_,req,ok,eq⟩ := ingredients rd
  rw [tag,Option.join_some] at ha
  cases Option.some.inj ha
  have hf : x.job.frame = frame b p := congrArg (fun z : Entry => z.job.frame) eq
  obtain ⟨_,tk,read⟩ := resolved (built h).1 (built h).2.1 rd
  rw [request,decide_eq_true_eq] at req
  refine ⟨p,r,x,hx,ok,hp,hr,st,tk,read,hf,req.1,req.2.1,?_,?_⟩
  · rw [message (chosen hp).2.2.1,← hf]
    exact InvocationJoin.message_size (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  · obtain ⟨n,atN⟩ := List.mem_iff_getElem?.mp hx
    have nth : (es.map Entry.use)[n]? = some x.use := by rw [List.getElem?_map,atN]; rfl
    obtain ⟨j,hj,atJ,_,geom⟩ := ChunkEvidence.catalog sel prog (collected h) nth k
    rw [List.getElem?_map,atN,Option.map_some] at atJ
    cases Option.some.inj atJ
    have key := (ChunkEvidence.caps (show bindLaunch x.use.anchor t x.use.launch x.use.packets = some x.job from read)).2.2.2.2.1
    rw [hf] at key
    rw [key] at geom
    exact geom


/-- Remaining work evidence for a completed CPU hint. The configuration,
source, seed, cardinality and width are all constructed, independently of
this record. These fields remain subject to the worker and finalizer
replays. No such fields are needed for discarded-start accounting. -/
structure Completion where
  prefixes : List Nat
  winner : UInt64
  final : FinalizeRead.Row
  padded : Words
  reduced : Words
  last : HashRead.Block

def worker (e : Entry) (det : Bool) : CPU.Bridge.Worker.Config Blocks.Request :=
  let k := Statement.digest e.use.launch.src.seed
  ⟨⟨.memory,2,fun i => (k,CPU.Bridge.Worker.encode i)⟩,k,e.use.launch.cores,det,fun _ => 0⟩

def caller (e : Entry) (det : Bool) (c : Completion) : Observed.Job Blocks.Request :=
  ⟨worker e det,e.use.launch,c.prefixes,c.winner,c.final,c.padded,c.reduced,c.last⟩

private theorem installed (base : Book) (k : CPU.Bridge.Seed)
    (hit : ∃ j ∈ js, k = seed j.frame) :
    Physical.header (extend base js) k CPU.Bridge.Worker.encode =
      ⟨.memory,2,fun i => (k,CPU.Bridge.Worker.encode i)⟩ := by
  induction js with
  | nil => simp at hit
  | cons j js ih =>
    change Physical.header (InvocationJoin.book j (extend base js)) k _ = _
    by_cases eq : k = seed j.frame
    · simp only [Physical.header,InvocationJoin.book,ite_eq_left eq]
      rfl
    · obtain ⟨x,hx,ex⟩ := hit
      rcases List.mem_cons.mp hx with rfl|hx
      · exact (eq ex).elim
      · simp only [Physical.header,InvocationJoin.book,ite_eq_right eq]
        exact ih ⟨_,hx,ex⟩

/-- The actual worker configuration for a memory start on the extended
book. A common deterministic flag must come from the CPU run. -/
theorem configuration (h : build s t os = some es) (he : e ∈ es)
    (base : Book) (det : Bool) :
    e.use.launch.src.slot = .memory ∧
    ∃ w : Fin CPU.workers, worker e det =
      Physical.config (extend base (es.map Entry.job)) (Statement.digest e.use.launch.src.seed) w det := by
  have rd := (resolved (built h).1 (built h).2.1 ((scheduled h).2.2 e he)).2.2
  unfold Use.read at rd
  obtain ⟨v,slot,_,key,_⟩ := InvocationJoin.source (bindLaunch_iff.mp rd).2.1
  obtain ⟨pos,ub⟩ := v.cores
  let w : Fin CPU.workers := ⟨e.use.launch.cores - 1,by omega⟩
  have eq : w.val+1 = e.use.launch.cores := Nat.sub_add_cancel pos
  refine ⟨slot,w,?_⟩
  have hit : ∃ j ∈ es.map Entry.job, Statement.digest e.use.launch.src.seed = seed j.frame :=
    ⟨e.job,List.mem_map.mpr ⟨_,he,rfl⟩,key⟩
  rw [Physical.config,installed base _ hit,eq]
  rfl

theorem linked (h : build s t os = some es) (he : e ∈ es)
    (s₀ : Scenario Blocks.Request K) (base : Book) (det : Bool) (c : Completion) :
    (caller e det c).Linked (Physical.model s₀ (extend base (es.map Entry.job))) := by
  obtain ⟨slot,w,eq⟩ := configuration h he base det
  refine ⟨?_,slot.symm,rfl,rfl⟩
  change CPU.Bridge.Worker.Binding (worker e det) _ _
  rw [eq]
  exact Physical.binding _ _ _ _ _

/-- Fixed-driver handoff for SC and the CPU reader. The shape
compatibility test suffices for the original issue policy, including
all alternative prefixes. Only the emitted keys receive new tables. -/
theorem fixed {W B : Type} (sel : FixedInputs.Selection W)
    (driver : FixedExecution.Driver B K Words) (h : build s t os = some es)
    (fit : reserved driver.book (es.map Entry.job) = true) :
    let p := FixedExecution.compile driver
    let q := {p with book := extend p.book (es.map Entry.job)}
    Joined (FixedInputs.policy q) q.count [] ∧
    (∀ g, CPU.Bridge.trace (FixedInputs.stopped sel q) g =
      CPU.Bridge.trace (FixedInputs.stopped sel p) g) ∧
    ∀ x ∈ es, ∀ det c, (caller x det c).Linked (FixedInputs.stopped sel q) := by
  refine ⟨checked_join driver fit,unchanged_log sel (FixedExecution.compile driver) fit,?_⟩
  intro x hx det c
  let p := FixedExecution.compile driver
  let q := {p with book := extend p.book (es.map Entry.job)}
  obtain ⟨v,sl,k,cores⟩ := linked h hx (FixedInputs.template sel q) p.book det c
  exact ⟨⟨v.shape,v.positive,v.candidate,v.exhaustion⟩,sl,k,cores⟩

end Catalog

/-! A weaker comparison that can run without private columns or owner
metadata. It deliberately returns *all* matches and cannot assign an
owner. Use exact byte-equivalent archive fields, including both caps,
rather than relying on equality of message digests. -/
def candidates (b : Boundary) (p : Pair) (rs : List Observed.StartRow) :=
  let ws := List.ofFn (source b p).seed.get
  (List.range rs.length).filter fun n =>
    match rs[n]? with
    | none => false
    | some z => decide (z.seed = ws ∧ z.bits = 19 ∧ 0 < z.cores ∧ z.cores ≤ CPU.workers)

theorem candidate_iff (rs : List Observed.StartRow) :
    i ∈ candidates b p rs ↔ ∃ z, rs[i]? = some z ∧ request b p z = true := by
  simp only [candidates,List.mem_filter,List.mem_range]
  cases h : rs[i]? with
  | none => simp
  | some z =>
    have k := (List.getElem?_eq_some_iff.mp h).choose
    simp only [k,true_and,Option.some.injEq,exists_eq_left',request]

open DelegationCells
def same_fields (w : Words) (b : Boundary) (p : Pair) :=
  Archive.shape w && b.valid && decide (b.terminal = (Archive.frame w).terminal ∧
    b.top 0 = (Archive.frame w).top0 ∧ b.top 1 = (Archive.frame w).top1 ∧
    p.main.flat = (Archive.frame w).mainCap ∧ p.blake.flat = (Archive.frame w).blakeCap)

theorem same_message {w : Words} (h : same_fields w b p = true) :
    frame b p = Archive.frame w ∧
    (source b p).message = (Archive.memory w).message ∧
    (source b p).message.length = 400 := by
  simp only [same_fields,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨shape,v⟩,a,c,d,e,f⟩ := h
  have eq : frame b p = Archive.frame w := by rw [frame,a,c,d,e,f]
  have hdr : Statement.header (Archive.header w) =
      (Archive.frame w).terminal ++ List.replicate 13 0 := by
    change _ = ((Archive.header w).drop 128).take (96+3) ++ _
    rw [Statement.header,List.take_add,List.drop_drop]
  have sh := Archive.shape_exact shape
  rw [message v,eq]
  refine ⟨rfl,?_,InvocationJoin.message_size sh.2.2.2.2.1⟩
  rw [Archive.memory,HashRead.Source.message,sh.2.2.2.1,hdr]
  rfl

/-- Positive comparison to the public start bytes. The verification
and report index requirements come only from the completed-start codec.
There is no such requirement for build, find_entry or catalog. -/
theorem compared {w : Words} {rs : List Observed.StartRow} {bs : List NC4.Sparse.Byte}
    {events : Nat} (h : same_fields w b p = true) (inv : StartWire.inventory events bs = some rs)
    (hit : i ∈ candidates b p rs) :
    ∃ z words, rs[i]? = some z ∧ z.seed = List.ofFn (Archive.memory w).seed.get ∧
      z.bits = 19 ∧ 0 < z.cores ∧ z.cores ≤ CPU.workers ∧
      NC4.Sparse.wordsOf (StartWire.slice bs i) = some words ∧ StartWire.unpack i words = some z := by
  obtain ⟨z,hz,q⟩ := (candidate_iff rs).mp hit
  rw [request,decide_eq_true_eq,HashRead.Source.seed,(same_message h).2.1] at q
  have dec : StartWire.decode bs = some rs := (Option.filter_eq_some_iff.mp inv).1
  obtain ⟨ws,_,bytes,rd⟩ := StartWire.occurrence dec hz
  exact ⟨z,ws,hz,q.1,q.2.1,q.2.2.1,q.2.2.2,bytes,rd⟩

/-! Executable controls. No witness material or private logs are bundled.
The three comparisons below are independent. -/
section Public

private def result (owner occ seq : Nat) (u : Bool) (n : Nat) (cap : Words) : Delivery :=
  ⟨owner,⟨⟨19,0⟩,word seq,word occ,u,n⟩,if u then 3 else 43,
    if u then 2 else 0,count u,16,splitCap u cap⟩

private def boundary (f : Frame) : Boundary :=
  let endpoint := fun n =>
    let a := MemoryCells.triple f.terminal n
    EndPoint.mk a.word (a.low.toNat + 524288*a.high.toNat)
  ⟨0,⟨19,0⟩,0,[(0,0),(128,1),(1991,1)],[f.top0,f.top1],
    (List.range 32).map endpoint,endpoint 32⟩

private def modelPair (f : Frame) : Pair :=
  ⟨result 0 0 0 true (blocks true) f.mainCap,result 0 1 0 false (blocks false) f.blakeCap⟩

private def readTest (dir : System.FilePath) (i : Nat) : IO (Delivery × Packet × Packet × Packet) := do
  let read := fun (name : String) => do
    return splitPacket (← IO.FS.readBinFile (dir / s!"{i}-{name}.bin"))
  let a ← read "0-0"
  let c ← read "0-4096"
  let z ← read "1-0"
  let seq := if i == 1 then 1 else 0
  let d := result (i / 2) i seq (i != 1) 2 (List.replicate 128 (word seq))
  let some x := d.plan.read [a,c,z] | throw (IO.userError "unexpected test block")
  unless x.tape.used == 8191 && x.cap == d.flat do throw (IO.userError "active rows or cap")
  -- memory_export.rs:284–304. Read every physical cell, including
  -- both sides of the chunk boundary and the final inactive row.
  for row in [:8192] do
    let rawRow := x.tape.row d.plan.unified row
    for col in [:width d.plan.unified] do
      let expected := (((col+1)*65537 + 17*row) * 2^32) % 2013265921
      unless (MemoryCells.load rawRow col).val == expected do
        throw (IO.userError s!"sample {i} at {row}/{col}")
  return (d,a,c,z)

/-- Structural standard-height simulation only. The single test block
is shared at every chunk position. This deliberately invalid witness
must fail the semantic layer. The two equal requests are separated by
a non-memory reservation. Neither has a verification or report. -/
private def mock (m d : ByteArray) : IO Unit := do
  let f : Frame := ⟨0,1,List.replicate 99 0,(List.range 128).map word,
    ((List.range 128).map fun x => word (128+x))⟩
  let p := modelPair f
  let b := boundary f
  let encode := fun (z : Delivery) (chunk : ByteArray) =>
    z.plan.encode ⟨⟨8191,Array.replicate z.plan.count chunk⟩,z.flat⟩
  let s : Scope := ⟨2,[p.main,p.blake],encode p.main m ++ encode p.blake d⟩
  let z : Observed.StartRow := ⟨List.ofFn (source b p).seed.get,19,1,none,none⟩
  let os : Roles := [some b,none,some b]
  let t : Observed.Capture := ⟨[z,{z with bits := 16},z],[],
    [.start 0,.work (.poll 0 0 0 0),.start 1,.start 2]⟩
  unless s.standard && stable os && indices os == [0,2] && ordered t && s.packets.length == 4354 do
    throw (IO.userError "standard structural simulation")
  let some x := inspect s t os 0 | throw (IO.userError "missing first")
  let some y := inspect s t os 2 | throw (IO.userError "missing repeat")
  let es := [x,y]
  unless (inspect s t os 1).isNone && handles p.main es == [0,2] &&
      handles p.blake es == references p.blake os && x.use.anchor.ticket == 0 &&
      y.use.anchor.ticket == 3 && atStart x.use.anchor t x.use.launch &&
      atStart y.use.anchor t y.use.launch do throw (IO.userError "repeat binding")
  let wrong := {p.main with cosets := p.main.cosets.reverse}
  if stable [some b,some {b with tops := [0,2]}] ||
      ordered {t with obs := [.start 0,.start 2,.start 1]} ||
      ordered {t with obs := [.start 0,.start 1,.start 1,.start 2]} ||
      ({s with jobs := [wrong,p.blake]} : Scope).standard ||
      ({s with jobs := [p.main,{p.blake with ram := 42}]} : Scope).standard ||
      (choose s {b with owner := 1}).isSome || (choose s {b with leading := 1}).isSome ||
      (inspect s t [some {b with tops := [0,2]}] 0).isSome ||
      (build s t os).isSome then throw (IO.userError "accepted a simulated negative")
  IO.println "PASS synthetic 4354 frames, 0/2 share seed, tickets 0/3, semantic rejection"

/-- R12 Layout::write_record samples. The third occurrence has the same
family, sequence, batch and cap as the first. The delegation sequence
is 1. This bounded fixture is intentionally outside standard admission. -/
def publicCells (dir : System.FilePath) : IO Unit := do
  let (u,a,b,c) ← readTest dir 0
  let (v,d,e,f) ← readTest dir 1
  let (w,g,h,i) ← readTest dir 2
  let s : Scope := ⟨3,[u,v,w],[g,d,a,b,h,e,f,i,c]⟩
  unless s.audit && !s.standard && u.flat == w.flat && u.id != w.id do
    throw (IO.userError "scope inventory")
  let bad := {v with cosets := splitCap false u.flat}
  for z in [{s with jobs := [u,v]}, {s with jobs := [u,v,u]},
      {s with jobs := [u,v,{w with owner := u.owner}]},
      {s with jobs := [u,bad,w]}, {s with issued := 4},
      {s with packets := [g,d,a,b,h,e,f,c]}, {s with packets := g :: s.packets},
      {s with packets := [g,d,b,a,h,e,f,i,c]},
      {s with packets := [g,d,a,b,h,e,f,{i with payload := i.payload.extract 0 511},c]}] do
    if z.audit then throw (IO.userError "accepted altered scope")
  IO.println "PASS nine R12 frames, 2465792 physical cells, duplicate key and eight other rejections"
  mock a.payload d.payload

/-- Public terminal vs combined completed-start capture. The two result
slots here are reconstructed solely for comparing messages. Synthetic
owner, batch and occurrence numbers are never offered as evidence. -/
def publicArchive (le starts : System.FilePath) : IO Unit := do
  let some w := ArchiveReader.streamWords (← IO.FS.readBinFile le)
    | throw (IO.userError "archive length")
  let bs := (← IO.FS.readBinFile starts).data.toList.map UInt8.toBitVec
  let some rs := StartWire.inventory 316 bs | throw (IO.userError "start bytes")
  let f := Archive.frame w
  let p := modelPair f
  let b := boundary f
  let some z := rs[56]? | throw (IO.userError "no historical start")
  unless rs.length == 124 && same_fields w b p && candidates b p rs == [56] &&
      z.cores == 1 && z.verification == some 112 && z.report == some 113 &&
      (source b p).message == (Archive.memory w).message &&
      (source b p).message.length == 400 do throw (IO.userError "terminal comparison")
  if request {b with tops := b.tops.reverse} p z ||
      request b {p with main := {p.main with cosets := p.main.cosets.reverse}} z ||
      request b {p with blake := {p.blake with cosets := p.blake.cosets.reverse}} z ||
      request {b with pc := {b.pc with time := b.pc.time + 1}} p z ||
      request b p {z with bits := 18} || request b p {z with cores := 0} then
    throw (IO.userError "accepted altered terminal input")
  IO.println "PASS historical 400 words, one of 124 starts at 56, events 112/113, six rejections"

end Public

#print axioms layout
#print axioms rejoin
#print axioms time_exact
#print axioms issued_exact
#print axioms inserted_once
#print axioms index
#print axioms unique_owner
#print axioms delivered
#print axioms projection
#print axioms chosen
#print axioms routing
#print axioms ids_good
#print axioms compiled
#print axioms assembled
#print axioms message
#print axioms located
#print axioms anchored
#print axioms inspected
#print axioms ingredients
#print axioms resolved
#print axioms built
#print axioms same_result
#print axioms scheduled
#print axioms collected
#print axioms by_occurrence
#print axioms accounting
#print axioms find_entry
#print axioms dispatch
#print axioms recorded
#print axioms keep_header
#print axioms keep_policy
#print axioms checked_join
#print axioms unchanged
#print axioms unchanged_log
#print axioms catalog
#print axioms configuration
#print axioms linked
#print axioms fixed
#print axioms candidate_iff
#print axioms same_message
#print axioms compared

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
