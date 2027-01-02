import NativeWorkReducedContinuation
import NativeWorkSourceReadback
import NativeWorkDispatchExit
import NativeWorkAppDenseWhir
import NativeWorkSlots

/-!
FF09 v33, reduced bridge observation, Lean 4.35.0.
Proof snapshot 7eda3f0f8f344af48acf363a8bbe32857a44739f.
Target c24714aa30227cbb8cf1ebeaddaa60a051df80ac.

The private host snapshots are in dispatch order, before any program
deduplication. A host has a separate channel for the bridge's reduced
I/T callbacks. The channel contains entry, observed byte buffers and
exit, in that order, for every occurrence. All cursors are byte offsets
in the host's original ND tape. An empty channel on another host makes
no statement about its own proving work or other verification paths.

The six buffers and the empty completion file correspond to
cpu_execution_prover/src/jobs/baby_bear/standalone_replay.rs. Start and
event buffers use that recorder's component-local numbering. The envelopes,
absolute positions and independently observed return fields below describe
additional evidence. They are not a claimed Rust serialization. Missing,
failed and incomplete observations cannot stand in for a completed one.

The producer's lookup table is in the reservation for the preceding
dispatch. Its jobs may run in a different order from the consumer's
component reader. Here a CPU cap is represented by its raw Words, with
one list of coset caps per sequence. For standalone, the two 64-word
cosets are in natural order as in App.pair in NativeWorkAppCommitment.
No field or table is inferred from a successful comparison with a
different occurrence.

All conclusions concern these checked observations. Authentic capture,
synchronization across the processes, the loaded programs, actual issue,
the ground trial and the separate settlement evidence remain external.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.LogReadback

open NativeChain NativeReceiptBudget
open NC4.Sidecar (Word Words stream Walk run_complete)
open NC4.Sparse (wordsOf bytesOf)
open V33.Guest (Buf)
open V33.NativeRoute.Settlement (cache)
open RetainedEpilogue.Counted (Call)
open RetainedEpilogue.Unified
open OpeningTrace (Book Frame)
open Ledger.NativeAdaptiveOracle.WorkStops
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open FixedExecution (Engine)
open GuestPublication (Command)

attribute [local irreducible] Blake.hashes Statement.hash V33.Pinned.digest V33.Pinned.imageHash
  V33.Pinned.Unrolled.words V33.Pinned.Bridge.words V33.Pinned.Unified.words
  FixedExecution.driver FixedExecution.compile
  GuestPublication.replay GuestPublication.publication ReleaseStream.check

/-! ### Raw inputs and an optional lookup with no size parameter -/

inductive Status where
  | returned | rejected | aborted | truncated | missing
  deriving DecidableEq

structure BeginCall where
  host : Nat
  index : Nat
  slot : Nat
  pos : Nat
  deriving DecidableEq

structure Files where
  proof : Buf
  requests : Buf
  reads : Buf
  actions : Buf
  starts : Buf
  events : Buf
  complete : Option Buf
  deriving DecidableEq

structure Output where
  tops : Buf
  memory : Buf
  rd : Buf
  wr : Buf
  deriving DecidableEq

def output (p : Piece) : Output :=
  ⟨bytesOf p.tops, bytesOf p.memory, bytesOf (Ext.toList p.rd), bytesOf (Ext.toList p.wr)⟩

structure EndCall where
  host : Nat
  index : Nat
  pos : Nat
  status : Status
  value : Option Output
  deriving DecidableEq

inductive Mark where
  | enter (x : BeginCall)
  | trace (x : Files)
  | leave (x : EndCall)
  deriving DecidableEq

structure Packet where
  first : BeginCall
  files : Files
  last : EndCall

structure Host where
  number : Nat
  header : Buf
  bin : ByteArray
  text : ByteArray
  tape : Buf
  launch : Buf
  caps : Buf
  registers : Buf
  status : Status
  marks : List Mark

structure Capture where
  command : Nat
  hosts : List Host

/-- An empty or short capture has no valid bridge. The archive check
rules out saturation of either reverse index before accepting a result. -/
def consumer (c : Capture) (r : Nat) := c.hosts.length - 1 - r
def producer (c : Capture) (r : Nat) := c.hosts.length - 1 - (r+1)

def channel (c : Capture) (h : Nat) : List Mark :=
  ((c.hosts[h]?).map Host.marks).getD []

def packetAt (ms : List Mark) (i : Nat) : Option Packet :=
  match ms[3*i]?, ms[3*i+1]?, ms[3*i+2]? with
  | some (.enter a), some (.trace f), some (.leave b) => some ⟨a,f,b⟩
  | _, _, _ => none

theorem packet_iff {ms : List Mark} {i : Nat} {p : Packet} :
    packetAt ms i = some p ↔
      ms[3*i]? = some (.enter p.first) ∧ ms[3*i+1]? = some (.trace p.files) ∧
      ms[3*i+2]? = some (.leave p.last) := by
  constructor
  · intro h
    unfold packetAt at h
    split at h
    · cases Option.some.inj h
      exact ⟨by assumption,by assumption,by assumption⟩
    · contradiction
  · rintro ⟨a,f,b⟩
    rw [packetAt,a,f,b]

def ready (h i : Nat) (p : Packet) : Prop :=
  p.first.host = h ∧ p.last.host = h ∧ p.first.index = i ∧ p.last.index = i ∧
  p.last.status = .returned ∧ p.files.complete = some [] ∧ p.last.value.isSome = true

instance readyDecidable (h i : Nat) (p : Packet) : Decidable (ready h i p) := by
  unfold ready
  infer_instance

/-- Byte counts and complete data come from four LE32 decodes. In
particular the proof extent is never a separately supplied number. -/
def extract (f : Files) : Option Standalone := do
  let ws ← ReleaseStream.le32 f.proof
  let cs ← ReleaseStream.le32 f.requests
  let rs ← ReleaseStream.le32 f.reads
  let acts ← ReleaseStream.le32 f.actions
  return ⟨ws.length,cs,rs,acts⟩

theorem extract_iff {f : Files} {v : Standalone} :
    extract f = some v ↔ ∃ ws : Words,
      f.proof = bytesOf ws ∧ v.size = ws.length ∧
      f.requests = bytesOf v.calls ∧ f.reads = bytesOf v.reads ∧
      f.actions = bytesOf v.actions := by
  constructor
  · intro ok
    simp only [extract,ReleaseStream.le32_eq,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨ws,hw,cs,hc,rs,hr,acts,ha,ret⟩ := ok
    cases Option.some.inj ret
    exact ⟨ws,(NC4.Sparse.bytes_words hw).symm,rfl,(NC4.Sparse.bytes_words hc).symm,
      (NC4.Sparse.bytes_words hr).symm,(NC4.Sparse.bytes_words ha).symm⟩
  · rintro ⟨ws,hw,size,hc,hr,ha⟩
    unfold extract
    refine Option.bind_eq_some_iff.mpr ⟨ws,?_,?_⟩
    · rw [hw,ReleaseStream.le32_eq,NC4.Sparse.words_bytes]
    refine Option.bind_eq_some_iff.mpr ⟨v.calls,?_,?_⟩
    · rw [hc,ReleaseStream.le32_eq,NC4.Sparse.words_bytes]
    refine Option.bind_eq_some_iff.mpr ⟨v.reads,?_,?_⟩
    · rw [hr,ReleaseStream.le32_eq,NC4.Sparse.words_bytes]
    refine Option.bind_eq_some_iff.mpr ⟨v.actions,?_,?_⟩
    · rw [ha,ReleaseStream.le32_eq,NC4.Sparse.words_bytes]
    change some (Standalone.mk ws.length v.calls v.reads v.actions) = some v
    rw [← size]

def lookup (ms : List Mark) (h i : Nat) : Option Standalone := do
  let p ← packetAt ms i
  if ready h i p then extract p.files else none

theorem lookup_iff {ms : List Mark} {h i : Nat} {v : Standalone} :
    lookup ms h i = some v ↔
      ∃ p, packetAt ms i = some p ∧ ready h i p ∧ extract p.files = some v := by
  unfold lookup
  constructor
  · intro ok
    obtain ⟨p,atP,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · exact ⟨p,atP,by assumption,rest⟩
    · contradiction
  · rintro ⟨p,atP,yes,hit⟩
    refine Option.bind_eq_some_iff.mpr ⟨p,atP,?_⟩
    rw [ite_eq_left yes,hit]

def logs (c : Capture) (r : Nat) : Continuation.Logs :=
  lookup (channel c (consumer c r)) (consumer c r)

def program (c : Capture) (r : Nat) : Code := Continuation.code (logs c r)

theorem unavailable {ms : List Mark} {h i : Nat}
    (miss : packetAt ms i = none ∨
      ∃ p, packetAt ms i = some p ∧ (¬ ready h i p ∨ extract p.files = none)) :
    lookup ms h i = none := by
  rcases miss with no | ⟨p,hit,bad⟩
  · simp only [lookup,no,Bind.bind,Option.bind_none]
  · simp only [lookup,hit,Bind.bind,Option.bind_some]
    rcases bad with err | err
    · exact ite_eq_right err
    · rw [err,ite_self]

theorem outside {ms : List Mark} {h i n : Nat} (size : ms.length = 3*n) (le : n ≤ i) :
    lookup ms h i = none := by
  apply unavailable
  left
  simp [packetAt,List.getElem?_eq_none (show ms.length ≤ 3*i by omega)]

theorem no_step {ms : List Mark} {h i : Nat} {headerWords src : Words}
    (fail : lookup ms h i = none) :
    NC4.Sidecar.run cache true
      (itReader (Continuation.code (lookup ms h)) headerWords i) src = none := by
  simp only [itReader,Continuation.code,fail,NC4.Sidecar.run]


/-! ### Ordered component positions in the host input -/

def preceding (g : Frame) (q : Readout) : Words :=
  g.call.result.caps ++ g.call.result.registers ++ q.ext ++
    OpeningTrace.block q.cuts.add ++ OpeningTrace.block q.cuts.jump ++
    OpeningTrace.block q.cuts.shift ++ OpeningTrace.block q.cuts.mem ++
    [BitVec.ofNat 32 q.cuts.it.length]

def following (q : Readout) := OpeningTrace.block q.cuts.blake ++ q.last.source

def beforeWords (g : Frame) (q : Readout) (i : Nat) :=
  preceding g q ++ (q.cuts.it.take i).flatten

def afterWords (q : Readout) (i : Nat) :=
  (q.cuts.it.drop (i+1)).flatten ++ following q

def offset (g : Frame) (q : Readout) (i : Nat) := (bytesOf (beforeWords g q i)).length

def payload (x : Call Piece) := stream true x.events

private theorem encode_append (xs ys : Words) :
    bytesOf (xs ++ ys) = bytesOf xs ++ bytesOf ys := List.flatMap_append

private theorem encode_length (ws : Words) : (bytesOf ws).length = 4*ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (NC4.Sparse.le x ++ bytesOf xs).length = _
    rw [List.length_append,show (NC4.Sparse.le x).length = 4 from rfl,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem source_partition (g : Frame) (q : Readout) :
    framed g q = preceding g q ++ (q.cuts.it.flatten ++ following q) := by
  simp only [framed,preceding,following,Readout.cuts,OpeningTrace.Segments.middle,
    OpeningTrace.block,Last.source,List.append_assoc,List.cons_append,List.nil_append]

variable {f g : Frame} {q : Readout} {i j h r : Nat} {x y : Call Piece}
  {c : Capture} {ms : List Mark} {d : CPU.Matches.Capture Words}

theorem table_at (hit : q.body.it[i]? = some x) :
    q.cuts.groups[4]? = some (.inits_and_teardowns,q.cuts.it) ∧
    q.cuts.it[i]? = some (payload x) ∧
    q.body.order[q.body.machines+i]? = some x ∧
    (CPU.indices q.cuts.bins)[q.body.machines+i]? = some (.inits_and_teardowns,i) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  refine ⟨rfl,?_,?_,?_⟩
  · change (blocks q.body.it)[i]? = _
    rw [blocks,List.getElem?_map,hit,Option.map_some,payload]
  · let a := q.body.add ++ q.body.jump ++ q.body.shift ++ q.body.mem
    have len : a.length = q.body.machines := by
      simp only [a,Body.machines,List.length_append]
    change ((a ++ q.body.it) ++ q.body.blake)[q.body.machines+i]? = _
    rw [List.append_assoc,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,
      List.getElem?_append_left lt,hit]
  · let bin := fun (k : Kind) (n : Nat) => (List.range n).map (Prod.mk k)
    let a := bin .add_sub_lui_auipc_mop q.cuts.add.length ++
      bin .jump_branch_slt q.cuts.jump.length ++ bin .shift_binop q.cuts.shift.length ++
      bin .mem_word_only q.cuts.mem.length
    have len : a.length = q.body.machines := by
      simp only [a,bin,List.length_append,List.length_map,List.length_range,
        Readout.cuts,blocks,Body.machines]
    let b := bin .inits_and_teardowns q.cuts.it.length
    have small : i < b.length := by
      simpa only [b,bin,List.length_map,List.length_range,Readout.cuts,blocks] using lt
    let tail : List (Kind × Nat) := [(.blake2_with_extended_control,q.cuts.blake.length),
      (.bigint_with_extended_control,0),(.keccak_special5,0),
      (.keccak_theta_rho,0),(.keccak_column_parity,0),(.keccak_chi5,0)]
    have eq : CPU.indices q.cuts.bins = a ++ (b ++ CPU.indices tail) := by
      simp only [a,b,bin,tail,CPU.indices,OpeningTrace.Segments.bins,List.flatMap_cons,
        List.flatMap_nil,List.append_assoc]
    rw [eq,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,
      List.getElem?_append_left small]
    have inside : i < q.cuts.it.length := by
      simpa only [Readout.cuts,blocks,List.length_map] using lt
    simp only [b,bin,List.getElem?_map,List.getElem?_range inside,Option.map_some]

theorem bytes_at {v : Code} (ev : Evidence v f g q) (hit : q.body.it[i]? = some x) :
    f.call.input.tape = bytesOf (beforeWords g q i) ++
      (bytesOf (payload x) ++ bytesOf (afterWords q i)) ∧
    (f.call.input.tape.drop (offset g q i)).take (bytesOf (payload x)).length =
      bytesOf (payload x) ∧
    offset g q (i+1) = offset g q i + 4*(payload x).length ∧
    offset g q i < offset g q (i+1) := by
  have atI := (table_at hit).2.1
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atI
  have splitIT : q.cuts.it = q.cuts.it.take i ++ payload x :: q.cuts.it.drop (i+1) := by
    rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have flat := congrArg List.flatten splitIT
  rw [List.flatten_append,List.flatten_cons] at flat
  have cut : framed g q = beforeWords g q i ++ (payload x ++ afterWords q i) := by
    rw [source_partition,flat]
    simp only [beforeWords,afterWords,List.append_assoc]
  have bs := ev.bytes.trans (congrArg bytesOf cut)
  rw [encode_append,encode_append (payload x)] at bs
  have inc : offset g q (i+1) = offset g q i + 4*(payload x).length := by
    have next : beforeWords g q (i+1) = beforeWords g q i ++ payload x := by
      rw [beforeWords,beforeWords,List.take_add_one,atI,Option.toList_some,
        List.flatten_append,List.flatten_singleton,List.append_assoc]
    rw [offset,offset,next,encode_append (beforeWords g q i),List.length_append,
      encode_length (payload x)]
  obtain ⟨tops,_,_,len⟩ := ev.memory.caps.it x (List.mem_of_getElem? hit)
  have size : ((payload x).take 8).length = 8 := (congrArg List.length tops).trans len
  rw [List.length_take] at size
  refine ⟨bs,?_,inc,by omega⟩
  rw [bs,offset,List.drop_left,List.take_left]

/-! ### Two independent order checks

The first check consumes the bridge's original event stream with the
derived code. This second pass indexes the proof by its *parsed* call,
uses the parsed challenge, and compares the independent worker and
return records. It cannot choose a different occurrence on a mismatch.
-/

def nonceOK (d : CPU.Matches.Capture Words) (i : Nat) (ws : Words) : Bool :=
  match ws[136]? with
  | none => false
  | some lo =>
    match ws[137]? with
    | none => false
    | some hi => decide (((.inits_and_teardowns,i),SuffixWire.nonce lo hi) ∈ d.lookups)

def verifyFiles (e ws : Words) (p : Packet) : Bool :=
  match extract p.files with
  | none => false
  | some z =>
    DenseWhir.accepted (itView ws) e (itEvals ws) ws z.calls z.reads z.actions
      p.files.starts p.files.events

/-- The standalone initial cap uses the two natural cosets of the
first DenseWhir round. App.pair serializes each as eight digests.
Checking both halves also rejects a moved boundary within a flat cap. -/
def cosets (ws : Words) : List Words := [ws.take 64,ws.drop 64]

def linked (g : Frame) (q : Readout) (d : CPU.Matches.Capture Words)
    (h i : Nat) (x : Call Piece) (p : Packet) : Bool :=
  decide (ready h i p ∧ p.first.slot = q.body.machines+i ∧
    p.first.pos = offset g q i ∧ p.last.pos = offset g q (i+1) ∧
    p.files.proof = bytesOf (payload x) ∧ p.last.value = some (output x.after) ∧
    d.dispatch.caps.standalone[i]? = some (cosets x.after.memory)) &&
  nonceOK d i (payload x) && verifyFiles q.ext (payload x) p

def row (g : Frame) (q : Readout) (d : CPU.Matches.Capture Words)
    (ms : List Mark) (h i : Nat) : Bool :=
  match q.body.it[i]?, packetAt ms i with
  | some x, some p => linked g q d h i x p
  | _, _ => false

def inventory (q : Readout) (d : CPU.Matches.Capture Words) : Bool :=
  CPU.slotsOK (CPU.Matches.results d) (CPU.indices q.cuts.bins) &&
  decide (d.dispatch.caps.standalone.length = q.body.it.length ∧
    d.memory = SuffixWire.nonce q.last.lo q.last.hi)

def scan (g : Frame) (q : Readout) (d : CPU.Matches.Capture Words)
    (ms : List Mark) (h : Nat) : Bool :=
  decide (ms.length = 3*q.body.it.length) && inventory q d &&
    (List.range q.body.it.length).all (row g q d ms h)

structure Scanned (g : Frame) (q : Readout) (d : CPU.Matches.Capture Words)
    (ms : List Mark) (h : Nat) : Prop where
  size : ms.length = 3*q.body.it.length
  table : inventory q d = true
  entries : ∀ i, i < q.body.it.length → row g q d ms h i = true

theorem scan_iff : scan g q d ms h = true ↔ Scanned g q d ms h := by
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  exact ⟨fun a => ⟨a.1.1,a.1.2,a.2⟩,fun a => ⟨⟨a.size,a.table⟩,a.entries⟩⟩

theorem present (s : Scanned g q d ms h) (hit : q.body.it[i]? = some x) :
    ∃ p, packetAt ms i = some p ∧ linked g q d h i x p = true := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  have ok := s.entries i lt
  rw [row,hit] at ok
  cases atP : packetAt ms i with
  | none => rw [atP] at ok; contradiction
  | some p => rw [atP] at ok; exact ⟨p,rfl,ok⟩

structure MatchAt (g : Frame) (q : Readout) (d : CPU.Matches.Capture Words)
    (h i : Nat) (x : Call Piece) (p : Packet) : Prop where
  live : ready h i p
  position : p.first.slot = q.body.machines+i
  start : p.first.pos = offset g q i
  stop : p.last.pos = offset g q (i+1)
  proof : p.files.proof = bytesOf (payload x)
  returned : p.last.value = some (output x.after)
  cap : d.dispatch.caps.standalone[i]? = some (cosets x.after.memory)
  nonce : nonceOK d i (payload x) = true
  trace : verifyFiles q.ext (payload x) p = true

theorem matched {p : Packet} (ok : linked g q d h i x p = true) :
    MatchAt g q d h i x p := by
  simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨a,b,u,v,e,t,k⟩,n⟩,f⟩ := ok
  exact ⟨a,b,u,v,e,t,k,n,f⟩

theorem at_packet {p : Packet} (s : Scanned g q d ms h)
    (hit : q.body.it[i]? = some x) (loc : packetAt ms i = some p) :
    MatchAt g q d h i x p := by
  obtain ⟨u,atU,ok⟩ := present s hit
  cases Option.some.inj (atU.symm.trans loc)
  exact matched ok


def WinnerAt (d : CPU.Matches.Capture Words) (i : Nat) (x : Call Piece) : Prop :=
    let k : CPU.Matches.Key := (.inits_and_teardowns,i)
    (d.dispatch.cached ++ d.dispatch.replay).count k = 1 ∧
    (CPU.Matches.results d).count k = 1 ∧ (CPU.indices d.dispatch.caps.bins).count k = 1 ∧
    ((d.events.filterMap CPU.Matches.winner).map Prod.fst).count k = 1 ∧
    ∃ lo hi, (payload x)[136]? = some lo ∧ (payload x)[137]? = some hi ∧
      (k,SuffixWire.nonce lo hi) ∈ d.lookups ∧
      CPU.Matches.Event.lookup k (SuffixWire.nonce lo hi) ∈ d.events

/-- The producer has exactly one matching result and lookup event key.
The chronological position of that event need not be its result index. -/
theorem worker {l : Layer} {p : Packet} (m : MatchAt g q d h i x p)
    (stage : CPU.Matches.stageOK d = true)
    (jobs : CPU.dispatchOK d.dispatch (CPU.Matches.results d) l = true) :
    WinnerAt d i x := by
  let k : CPU.Matches.Key := (.inits_and_teardowns,i)
  have n := m.nonce
  unfold nonceOK at n
  split at n
  · contradiction
  rename_i lo low
  split at n
  · contradiction
  · rename_i hi high
    have mem : (k,SuffixWire.nonce lo hi) ∈ d.lookups := of_decide_eq_true n
    have presentKey : k ∈ CPU.Matches.results d :=
      List.mem_map.mpr ⟨_,mem,rfl⟩
    have need := ((CPU.dispatch_spec _ _ _).mp jobs).2.2.2.mem_iff.mp presentKey
    obtain ⟨a,b,e⟩ := CPU.exactly_once jobs need
    have perm := (CPU.Matches.stage_matches stage jobs).2.1
    have cnt := (perm.map Prod.fst).count_eq k
    refine ⟨a,b,e,cnt.trans b,lo,hi,low,high,mem,?_⟩
    obtain ⟨evt,atE,matchE⟩ := List.mem_filterMap.mp (perm.mem_iff.mpr mem)
    cases evt with
    | memory => simp [CPU.Matches.winner] at matchE
    | whir => simp [CPU.Matches.winner] at matchE
    | lookup key winner =>
      change some (key,winner) = some (k,SuffixWire.nonce lo hi) at matchE
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj matchE)
      exact atE

/-- Negative checks at a known occurrence do not depend on another
matching proof elsewhere in the record. -/
theorem wrong_row (hit : q.body.it[i]? = some x)
    (bad : packetAt ms i = none ∨
      ∃ p, packetAt ms i = some p ∧ ¬ MatchAt g q d h i x p) :
    scan g q d ms h = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have s := scan_iff.mp pass
  rcases bad with miss | ⟨p,loc,no⟩
  · obtain ⟨p,loc,_⟩ := present s hit
    rw [miss] at loc
    contradiction
  · exact no (at_packet s hit loc)

theorem wrong_size (bad : ms.length ≠ 3*q.body.it.length) :
    scan g q d ms h = false :=
  Bool.eq_false_iff.mpr (fun ok => bad (scan_iff.mp ok).size)

theorem duplicate_index {p u : Packet} (left : q.body.it[i]? = some x)
    (right : q.body.it[j]? = some y) (a : packetAt ms i = some p)
    (b : packetAt ms j = some u) (same : p.first.index = u.first.index)
    (diff : i ≠ j) : scan g q d ms h = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have s := scan_iff.mp ok
  have one := (at_packet s left a).live.2.2.1
  have two := (at_packet s right b).live.2.2.1
  exact diff (one.symm.trans (same.trans two))

theorem rejected_call {p : Packet} (hit : q.body.it[i]? = some x)
    (loc : packetAt ms i = some p) (no : p.last.status ≠ .returned) :
    scan g q d ms h = false :=
  wrong_row hit (.inr ⟨p,loc,fun m => no m.live.2.2.2.2.1⟩)

/-- Distinct successful windows at one bridge cannot reuse the same
proof buffer. Strict ordering is proved from the memory check. No such
restriction is made across attempts or on equal transcript data alone. -/
theorem separate {v : Code} (ev : Evidence v f g q)
    (a : q.body.it[i]? = some x) (b : q.body.it[j]? = some y) (lt : i < j) :
    payload x ≠ payload y := by
  have order := ev.memory.sorted
  rw [Body.tops,List.pairwise_flatMap] at order
  obtain ⟨hi,xi⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj,yj⟩ := List.getElem?_eq_some_iff.mp b
  have cross := List.pairwise_iff_getElem.mp order.2 i j hi hj lt
  rw [xi,yj] at cross
  obtain ⟨tx,_,_,len⟩ := ev.memory.caps.it x (List.mem_of_getElem? a)
  have ty := (ev.memory.caps.it y (List.mem_of_getElem? b)).1
  intro eq
  have same : x.after.tops = y.after.tops :=
    tx.symm.trans ((congrArg (List.take 8) eq).trans ty)
  have pos : 0 < x.after.tops.length := by omega
  have mem := List.getElem_mem pos
  have other : x.after.tops[0] ∈ y.after.tops := by rw [← same]; exact mem
  exact (Nat.lt_irrefl _) (cross _ mem _ other)

/-! ### The derived log and the actual reader event at every index -/

def Replay (q : Readout) (x : Call Piece) (p : Packet) (z : Standalone) : Prop :=
  let ws := payload x
  ∃ start finish rs es,
    DenseWhir.front (itView ws) q.ext (itEvals ws) ws z.calls z.reads z.actions = some start ∧
    start.rest.pos = 9294 ∧ start.rest.tape = ws.drop 9294 ∧
    start.rest.calls = z.calls.drop 4788 ∧
    replayIT z q.ext ws = some finish ∧ finish.s.c.tape = [] ∧
    finish.s.c.calls = [] ∧ finish.s.c.reads = [] ∧ finish.s.c.actions = [] ∧
    finish.s.c.prior = 173 ∧
    finish.s.history.reverse.map DenseWhir.Work.bits =
      0 :: CPU.Widths.ff09 .inits_and_teardowns ∧
    CPU.Bridge.Sequence.EventWire.checkPair p.files.starts p.files.events = some (rs,es) ∧
    rs.length = 36 ∧ es.length = 72 ∧
    ∀ k w, finish.s.history.reverse[k]? = some w →
      ∃ a b e, rs[k]? = some a ∧ es[2*k]? = some b ∧ es[2*k+1]? = some e ∧
        DenseWhir.recordOK (w,a,b,e) k = true

structure Occurrence (f g : Frame) (q : Readout) (d : CPU.Matches.Capture Words)
    (ms : List Mark) (h i : Nat) (x : Call Piece) (p : Packet) (z : Standalone) : Prop where
  entry : packetAt ms i = some p
  observed : MatchAt g q d h i x p
  decoded : lookup ms h i = some z
  size : z.size = (payload x).length
  requests : p.files.requests = bytesOf z.calls
  reads : p.files.reads = bytesOf z.reads
  actions : p.files.actions = bytesOf z.actions
  source : (f.call.input.tape.drop p.first.pos).take p.files.proof.length = p.files.proof
  extent : p.last.pos = p.first.pos + p.files.proof.length
  positive : p.first.pos < p.last.pos
  index : x.index = i
  slot : q.body.order[p.first.slot]? = some x
  key : (CPU.indices q.cuts.bins)[p.first.slot]? = some (.inits_and_teardowns,i)
  challenge : externalWords (header g q.ext) = q.ext
  answer : x.after = factors ((payload x).take 8)
    (((payload x).drop 8).take 128) (itEvals (payload x))
  run : ∀ suffix, NC4.Sidecar.run cache true
    (itReader (Continuation.code (lookup ms h)) (header g q.ext) i)
      (payload x ++ suffix) = some ⟨x.after,x.events,suffix⟩
  replay : Replay q x p z

theorem occurrence
    (ev : Evidence (Continuation.code (lookup ms h)) f g q)
    (s : Scanned g q d ms h) (hit : q.body.it[i]? = some x) :
    ∃ p z, Occurrence f g q d ms h i x p z := by
  obtain ⟨p,atP,pass⟩ := present s hit
  have m := matched pass
  have tr := m.trace
  unfold verifyFiles at tr
  split at tr
  · contradiction
  rename_i z dec
  have chosen := lookup_iff.mpr ⟨p,atP,m.live,dec⟩
  obtain ⟨ws,tape,size,cs,rs,acts⟩ := extract_iff.mp dec
  have same := congrArg wordsOf (tape.symm.trans m.proof)
  rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes,Option.some.injEq] at same
  subst ws
  obtain ⟨_,slice,inc,lt⟩ := bytes_at ev hit
  obtain ⟨_,_,slot,key⟩ := table_at hit
  obtain ⟨_,seq⟩ := ev.split.loops.it
  obtain ⟨idx,walk⟩ := call_index seq hit
  rw [Nat.zero_add] at idx
  rw [idx] at walk
  have w : Walk cache (itReader (Continuation.code (lookup ms h)) (header g q.ext) i)
      x.events x.after := walk
  have ans : x.after = factors ((payload x).take 8)
      (((payload x).drop 8).take 128) (itEvals (payload x)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,result⟩ := it_walk w
    exact result
  refine ⟨p,z,atP,m,chosen,size,cs,rs,acts,?_,?_,?_,idx,?_,?_,
    header_external ev.split.caps ev.split.bank ev.split.width,ans,run_complete w true,
    DenseWhir.coverage tr⟩
  · rw [m.start,m.proof]
    exact slice
  · rw [m.start,m.stop,m.proof,encode_length,inc]
  · rw [m.start,m.stop]
    exact lt
  · rw [m.position]
    exact slot
  · rw [m.position]
    exact key


/-! ### One command, one chronological archive, no user-selected slot -/

def Host.entry (u : Host) : DispatchExit.Entry :=
  ⟨⟨(ReleaseStream.le32 u.header).getD [],u.bin,u.text,u.tape⟩,
   ⟨(ReleaseStream.le32 u.caps).getD [],(ReleaseStream.le32 u.registers).getD []⟩⟩

def entries (c : Capture) := c.hosts.map Host.entry

/-- A failed LE32 decode cannot be hidden by the default in Host.entry. -/
def HostOK (h i : Nat) (u : Host) : Prop :=
  u.number = i ∧ u.status = .returned ∧
  u.header = bytesOf u.entry.input.header ∧ u.caps = bytesOf u.entry.result.caps ∧
  u.registers = bytesOf u.entry.result.registers ∧ (i ≠ h → u.marks = [])

instance hostDecidable (h i : Nat) (u : Host) : Decidable (HostOK h i u) := by
  unfold HostOK
  infer_instance

def hostsOK (c : Capture) (r : Nat) : Bool :=
  (List.range c.hosts.length).all fun i =>
    match c.hosts[i]? with
    | none => false
    | some u => decide (HostOK (consumer c r) i u)

theorem host_at {u : Host} (ok : hostsOK c r = true) (loc : c.hosts[i]? = some u) :
    HostOK (consumer c r) i u := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp loc
  have yes := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  rw [loc] at yes
  exact of_decide_eq_true yes

variable {U B K A : Type}

/-- Every input except the new capture is an existing input of the
release, driver or opening model. The reader receives no extra trace
function, program list, result table or selected dispatch number. -/
structure Context (U B K A : Type) where
  bits : Nat
  bad : Adapter.Reader
  reg : SourceReadback.Log
  commands : List (Command U)
  bound : FixedExecution.Bound U
  engine : Engine B K A
  evidence : BudgetProjection.Evidence Words
  src : SubmissionBinding.Source
  original : Book
  trial : Trial Nat

def depth (w : Context U B K A) := w.trial.record.answer.wire.unified

def inputs (w : Context U B K A) (c : Capture) : Inputs U B :=
  ⟨w.bound.app,w.engine.fsv,
    (FixedExecution.atView (FixedExecution.driver w.bound.app w.engine)
      (Chronology.seen w.evidence.journal)).state.frames.reverse,
    c.hosts.map Host.launch,c.hosts.length-1⟩

def anchor (w : Context U B K A) (c : Capture) (v : SubmissionBinding.Row U Words) : Prop :=
  depth w + 1 < c.hosts.length ∧
  SubmissionBinding.index w.commands w.bound.app.scope = some c.command ∧
  w.trial.wire = w.src.wire ∧ c.hosts.map Host.launch = v.observed.frames ∧
  hostsOK c (depth w) = true

instance anchorDecidable (w : Context U B K A) (c : Capture) (v : SubmissionBinding.Row U Words) :
    Decidable (anchor w c v) := by
  unfold anchor
  infer_instance

def read (w : Context U B K A) (c : Capture) :=
  ReducedReader.audit (program c (depth w)) w.original (inputs w c) (entries c) w.trial

def markers (w : Context U B K A) (c : Capture) := channel c (consumer c (depth w))

def child (w : Context U B K A) := w.original.frame (depth w+1)

abbrev Result (U : Type) := SubmissionBinding.Row U Words × Readout × CPU.Matches.Capture Words

variable {w : Context U B K A} {v : SubmissionBinding.Row U Words}

section Check

variable [DecidableEq U]

def source (w : Context U B K A) :=
  SourceReadback.certify w.bits w.bad w.reg w.commands w.bound w.engine w.evidence w.src

def inspect (w : Context U B K A) (c : Capture) : Option (Result U) := do
  let v ← source w
  if anchor w c v then
    let q ← read w c
    let d ← v.ticket.runs[producer c (depth w)]?
    if scan (child w) q d (markers w c) (consumer c (depth w)) then some (v,q,d)
    else none
  else none

structure Passed (w : Context U B K A) (c : Capture) (v : SubmissionBinding.Row U Words)
    (q : Readout) (d : CPU.Matches.Capture Words) : Prop where
  release : source w = some v
  bound : anchor w c v
  parsed : read w c = some q
  produced : v.ticket.runs[producer c (depth w)]? = some d
  scanned : Scanned (child w) q d (markers w c) (consumer c (depth w))

theorem inspect_iff : inspect w c = some (v,q,d) ↔ Passed w c v q d := by
  unfold inspect
  constructor
  · intro ok
    obtain ⟨u,rel,more⟩ := Option.bind_eq_some_iff.mp ok
    split at more
    · rename_i bound
      obtain ⟨x,parsed,next⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨y,got,test⟩ := Option.bind_eq_some_iff.mp next
      split at test
      · rename_i checked
        obtain ⟨e,f⟩ := Prod.mk.inj (Option.some.inj test)
        obtain ⟨e',f'⟩ := Prod.mk.inj f
        subst u
        subst x
        subst y
        exact ⟨rel,bound,parsed,got,scan_iff.mp checked⟩
      · contradiction
    · contradiction
  · intro ok
    refine Option.bind_eq_some_iff.mpr ⟨v,ok.release,?_⟩
    rw [ite_eq_left ok.bound]
    refine Option.bind_eq_some_iff.mpr ⟨q,ok.parsed,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨d,ok.produced,?_⟩
    exact ite_eq_left (scan_iff.mpr ok.scanned)

theorem inspect_none : inspect w c = none ↔ ¬ ∃ v q d, Passed w c v q d := by
  constructor
  · rintro no ⟨v,q,d,yes⟩
    have got := inspect_iff.mpr yes
    rw [no] at got
    contradiction
  · intro no
    cases eq : inspect w c with
    | none => rfl
    | some t =>
      obtain ⟨v,q,d⟩ := t
      exact (no ⟨v,q,d,inspect_iff.mp eq⟩).elim

theorem failed_host {u : Host} (loc : c.hosts[i]? = some u)
    (bad : u.status ≠ .returned ∨ u.number ≠ i ∨
      (i ≠ consumer c (depth w) ∧ u.marks ≠ [])) :
    inspect w c = none := by
  apply inspect_none.mpr
  rintro ⟨v,q,d,p⟩
  obtain ⟨num,st,_,_,_,silent⟩ := host_at p.bound.2.2.2.2 loc
  rcases bad with a | a | ⟨diff,a⟩
  · exact a st
  · exact a num
  · exact a (silent diff)

theorem failed_read (no : read w c = none) : inspect w c = none := by
  apply inspect_none.mpr
  rintro ⟨v,q,d,p⟩
  have eq := p.parsed
  rw [no] at eq
  contradiction

theorem failed_scan (rel : source w = some v) (atQ : read w c = some q)
    (atD : v.ticket.runs[producer c (depth w)]? = some d)
    (no : scan (child w) q d (markers w c) (consumer c (depth w)) = false) :
    inspect w c = none := by
  apply inspect_none.mpr
  rintro ⟨u,x,y,p⟩
  have a := Option.some.inj (p.release.symm.trans rel)
  have b := Option.some.inj (p.parsed.symm.trans atQ)
  subst u
  subst x
  have e := Option.some.inj (p.produced.symm.trans atD)
  subst y
  have ok := scan_iff.mpr p.scanned
  rw [no] at ok
  contradiction

/-- Optional batch view keeps even an absent capture, with its original
position. The release evidence inside each context is left intact. -/
def record (a : Context U B K A × Option Capture) :=
  (a, a.2.bind (inspect a.1))

theorem retained (xs : List (Context U B K A × Option Capture)) (i : Nat) :
    (xs.map record).length = xs.length ∧ (xs.map record).map Prod.fst = xs ∧
    (xs.map record)[i]? = (xs[i]?).map record := by
  refine ⟨by rw [List.length_map],?_,by rw [List.getElem?_map]⟩
  rw [List.map_map]
  change xs.map id = xs
  exact List.map_id xs

end Check


/-! ### What the original driver actually reached -/

private theorem dispatch_rows (ok : read w c = some q) :
    DispatchExit.audit (entries c) = true ∧
    ∀ i, i ≤ depth w+1 →
      (entries c)[c.hosts.length-1-i]? = some (w.original.frame i).call := by
  dsimp only [read,ReducedReader.audit] at ok
  split at ok
  · rename_i test
    have rows := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).2
    simp only [ReducedReader.dispatchOK,Bool.and_eq_true,decide_eq_true_eq,
      List.all_eq_true,List.mem_range] at rows
    obtain ⟨⟨⟨_,audit⟩,_⟩,each⟩ := rows
    refine ⟨audit,fun i hi => ?_⟩
    unfold depth at hi
    exact (row_sound (each i (by omega))).1
  · contradiction

def rank : FixedExecution.Task B → Nat
  | .app => 0
  | .unrolled _ => 1
  | .bridge _ => 2
  | .loop n _ _ => n+3

open FixedExecution (Phase Chain frontier after)

private theorem next_rank {xs : List (FixedExecution.Row B)} {t : FixedExecution.Task B}
    (chain : Chain xs) (edge : frontier xs = .proving t) : rank t = xs.length := by
  induction chain generalizing t with
  | nil =>
    have eq : (FixedExecution.Task.app : FixedExecution.Task B) = t := Phase.proving.inj edge
    subst t
    rfl
  | @cons rs y _ step ih =>
    have prev := ih step
    change after y = .proving t at edge
    rw [List.length_cons,← prev]
    cases h : y.task with
    | app =>
      simp only [after,h,Phase.proving.injEq] at edge
      subst t
      rfl
    | unrolled a =>
      simp only [after,h,Phase.proving.injEq] at edge
      subst t
      rfl
    | bridge a =>
      simp only [after,h,Phase.proving.injEq] at edge
      subst t
      rfl
    | loop n prior a =>
      simp only [after,h] at edge
      split at edge
      · contradiction
      split at edge
      · have ht := Phase.proving.inj edge
        subst t
        rfl
      · contradiction

private theorem rank_at {xs : List (FixedExecution.Row B)} {y : FixedExecution.Row B}
    (chain : Chain xs) (hit : xs.reverse[i]? = some y) : rank y.task = i := by
  induction chain with
  | nil => simp at hit
  | @cons rs z old step ih =>
    rw [List.reverse_cons] at hit
    by_cases small : i < rs.reverse.length
    · rw [List.getElem?_append_left small] at hit
      exact ih hit
    · obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hit
      rw [List.length_append,List.length_singleton] at bound
      have eq : i = rs.reverse.length := by omega
      rw [eq,List.getElem?_append_right (le_refl _),Nat.sub_self,
        List.getElem?_cons_zero] at hit
      cases Option.some.inj hit
      rw [eq,List.length_reverse]
      exact next_rank old step

/-- The two request positions are positions before any deduplication.
The raw ND, executable, text and request header are tied to that same
completed engine row. Issued here is the fixed interpreter's predicate. -/
def AtHost (w : Context U B K A) (c : Capture) (i : Nat) : Prop :=
  let k := c.hosts.length-1-i
  let f := w.original.frame i
  ∃ u y, c.hosts[k]? = some u ∧ HostOK (consumer c (depth w)) k u ∧
    u.entry = f.call ∧ u.tape = f.call.input.tape ∧
    (inputs w c).rows[k]? = some y ∧ rank y.task = k ∧
    u.launch = FixedExecution.Row.frame w.bound.app.id y ∧
    SourceReadback.frameId u.launch = some w.bound.app.id ∧
    u.entry.input = DispatchRecord.row w.bound.app w.engine.fsv y ∧
    wordsOf u.tape = some (FixedExecution.request w.bound.app w.engine.fsv y.task).nd ∧
    DispatchRecord.good w.bound.app w.engine.fsv y = true ∧
    ∃ pre, FixedExecution.Reached (FixedExecution.driver w.bound.app w.engine) pre ∧
      (FixedExecution.atView (FixedExecution.driver w.bound.app w.engine)
        (Chronology.seen w.evidence.journal)).state =
         FixedExecution.pipeline w.bound.app w.engine pre ∧
      GuestPublication.Issued w.bound.app w.engine pre y

theorem at_host (ok : read w c = some q) (bound : anchor w c v)
    (le : i ≤ depth w+1) (here : (inputs w c).atCall i (w.original.frame i).call) :
    AtHost w c i := by
  have loc := (dispatch_rows ok).2 i le
  rw [entries,List.getElem?_map,Option.map_eq_some_iff] at loc
  obtain ⟨u,whereU,eq⟩ := loc
  obtain ⟨y,whereY,atFrame,request,nd,valid⟩ := here
  change (c.hosts.map Host.launch)[c.hosts.length-1-i]? =
    some (FixedExecution.Row.frame w.bound.app.id y) at atFrame
  rw [List.getElem?_map,whereU,Option.map_some,Option.some.injEq] at atFrame
  have tape : u.tape = (w.original.frame i).call.input.tape :=
    congrArg (fun a : DispatchExit.Entry => a.input.tape) eq
  let drv := FixedExecution.driver w.bound.app w.engine
  let seen := Chronology.seen w.evidence.journal
  obtain ⟨pre,path,e⟩ := FixedExecution.reached drv drv.count [] seen .start
  have reached : (FixedExecution.atView drv seen).state =
      FixedExecution.pipeline w.bound.app w.engine pre :=
    e.trans (FixedExecution.pipeline_eq ..)
  have chain := (FixedExecution.handoff w.bound drv seen).1.1
  have mem : y ∈ (FixedExecution.pipeline w.bound.app w.engine pre).frames := by
    rw [← reached,← List.mem_reverse]
    exact List.mem_of_getElem? whereY
  refine ⟨u,y,whereU,host_at bound.2.2.2.2 whereU,eq,tape,whereY,rank_at chain whereY,
    atFrame,?_,?_,?_,valid,pre,path,reached,GuestPublication.issued path mem⟩
  · rw [atFrame,SourceReadback.fixed_id]
  · rw [eq]
    exact request
  · rw [tape]
    exact nd

private theorem reverse_at {T : Type} {xs : List T} {a : T}
    (lt : i < xs.length) (loc : xs[xs.length-1-i]? = some a) :
    xs.reverse[i]? = some a := by
  induction xs with
  | nil => simp at lt
  | cons b bs ih =>
    rw [List.reverse_cons]
    rw [List.length_cons] at lt loc
    by_cases small : i < bs.length
    · have back : i < bs.reverse.length := by rw [List.length_reverse]; exact small
      rw [List.getElem?_append_left back]
      apply ih small
      rw [show bs.length+1-1-i = (bs.length-1-i)+1 by omega,
        List.getElem?_cons_succ] at loc
      exact loc
    · have same : i = bs.length := by omega
      have back : bs.reverse.length ≤ i := by rw [List.length_reverse]; omega
      rw [List.getElem?_append_right back,List.length_reverse,same,Nat.sub_self]
      rw [show bs.length+1-1-i = 0 by omega] at loc
      exact loc

private theorem active {cs : List (CPU.Matches.Capture Words)} {ls : List Layer}
    (chain : CPU.chainOK (cs.map CPU.Matches.Capture.dispatch)
      (cs.map CPU.Matches.results) ls = true) (loc : cs[i]? = some d) :
    ∃ l, ls[i]? = some l ∧ CPU.dispatchOK d.dispatch (CPU.Matches.results d) l = true := by
  induction cs generalizing ls i with
  | nil => simp at loc
  | cons a cs ih =>
    cases ls with
    | nil => simp [CPU.chainOK] at chain
    | cons l ls =>
      simp only [List.map_cons,CPU.chainOK,Bool.and_eq_true] at chain
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero,Option.some.injEq] at loc
        subst a
        exact ⟨l,rfl,chain.1⟩
      | succ i => exact ih (ls := ls) (i := i) chain.2 loc


private theorem launch_at {id : BitVec 64} {bs : Buf} {fs : List Buf}
    {cs : List (CPU.Matches.Capture Words)} {ls : List Layer} {l : Layer}
    (archive : HistoryRead.framesOK id fs ls cs = true)
    (a : fs[i]? = some bs) (b : ls[i]? = some l) (e : cs[i]? = some d) :
    HistoryRead.Launched id bs (l,d) := by
  induction fs generalizing i ls cs with
  | nil => simp at a
  | cons x xs ih =>
    cases ls with
    | nil => simp at b
    | cons y ys =>
      cases cs with
      | nil => simp at e
      | cons z zs =>
        obtain ⟨now,rest⟩ := Bool.and_eq_true_iff.mp archive
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at a b e
          subst x
          subst y
          subst z
          exact HistoryRead.launch now
        | succ i => exact ih rest a b e

/-- We keep the command archive, interpreter, observed launches, CPU
dispatch and verified receipt in their respective native orders. -/
structure Binding (w : Context U B K A) (c : Capture) (v : SubmissionBinding.Row U Words)
    (q : Readout) (d : CPU.Matches.Capture Words) : Prop where
  certificate : SourceReadback.Certificate w.bits w.bad w.reg w.commands
    w.bound w.engine w.evidence w.src v
  command : w.commands[c.command]? = some v.command.cmd
  unique : ∀ i cmd, w.commands[i]? = some cmd → cmd.scope = w.bound.app.scope → i = c.command
  request : v.observed.call.requestId = w.bound.app.id
  receipt : w.trial.record = v.report.tr
  rounds : depth w = v.report.rounds
  length : c.hosts.length = depth w + 3
  parentAt : consumer c (depth w) = 2
  childAt : producer c (depth w) = 1
  joined : ∃ ws, DispatchExit.next (child w).call (w.original.frame (depth w)).call ws
  stage : CPU.Matches.stageOK d = true
  ordered : v.ticket.runs.reverse[depth w+1]? = some d
  table : ∃ l u, v.ticket.layers[depth w+1]? = some l ∧
    c.hosts[producer c (depth w)]? = some u ∧
    HistoryRead.Launched w.bound.app.id u.launch (l,d) ∧
    CPU.dispatchOK d.dispatch (CPU.Matches.results d) l = true ∧
    (CPU.indices l.bins).Perm (CPU.indices q.cuts.bins)

variable {valid : Digest → Prop}

private theorem dimensions
    (p : SourceReadback.Certificate w.bits w.bad w.reg w.commands
      w.bound w.engine w.evidence w.src v)
    (bound : anchor w c v)
    (acc : NativeReceiptBudget.accepted (ReleaseReadback.model valid) w.trial) :
    w.trial.record = v.report.tr ∧ depth w = v.report.rounds ∧
    c.hosts.length = depth w + 3 ∧ c.hosts.length = v.ticket.runs.length := by
  have rel := (OuterSource.inspect_iff.mp (OuterSource.entry_parts p.source.entry).1).1
  have pass : ReleaseStream.check w.src.wire v.observed.files = some v.report :=
    (Option.filter_eq_some_iff.mp rel).1
  have checked := ReleaseStream.verified pass
  have seen : NC4.Wire.verify (ReleaseReadback.model valid).setup
      (ReleaseReadback.model valid).reader w.src.wire = some v.report.tr :=
    (RetainedEpilogue.FinalImage.to_checked checked.source).1
  rw [← bound.2.2.1] at seen
  have same := Option.some.inj (acc.2.1.symm.trans seen)
  have rounds : depth w = v.report.rounds := by
    rw [depth,same]
    exact congrArg NC1.Regs.unified ((NC1.decode_spec ..).mp checked.profile.2).1
  obtain ⟨paid,hit,frames⟩ := SourceReadback.recorded_cpu p.source
  obtain ⟨ls,cs,_⟩ := HistoryRead.frames frames
  rw [List.length_reverse] at ls
  rw [List.length_reverse,List.length_reverse] at cs
  have count := congrArg List.length bound.2.2.2.1
  rw [List.length_map] at count
  refine ⟨same,rounds,?_,count.trans cs⟩
  have cpu := p.source.cpu
  unfold OuterSource.cpuSide at cpu
  obtain ⟨t,_,more⟩ := Option.bind_eq_some_iff.mp cpu
  obtain ⟨h,_,test⟩ := Option.bind_eq_some_iff.mp more
  split at test
  · rename_i yes
    obtain ⟨_,_,_,_,align,_⟩ := yes
    have eq := (Prod.mk.inj (Option.some.inj test)).1
    subst t
    rw [rounds]
    exact count.trans (ls.trans (HistoryRead.aligned pass paid hit align).2.1)
  · contradiction

variable [DecidableEq U]

theorem binding (ok : Passed w c v q d)
    (acc : NativeReceiptBudget.accepted (ReleaseReadback.model valid) w.trial) :
    Binding w c v q d := by
  have cert := SourceReadback.certify_iff.mp ok.release
  obtain ⟨same,rounds,len,nruns⟩ := dimensions cert ok.bound acc
  obtain ⟨⟨j,idx,cmd,unique⟩,_⟩ := SourceReadback.original ok.release
  have equal := Option.some.inj (idx.symm.trans ok.bound.2.1)
  subst j
  have req := (SourceReadback.request cert).2.2.2
  have two : consumer c (depth w) = 2 := by unfold consumer; omega
  have one : producer c (depth w) = 1 := by unfold producer; omega
  obtain ⟨paid,hit,frames⟩ := SourceReadback.recorded_cpu cert.source
  obtain ⟨_,_,_,_,_,matchedRun,_⟩ := CPU.Reservation.sole_output paid hit
  obtain ⟨allStages,jobs⟩ := Bool.and_eq_true_iff.mp matchedRun
  have stage := List.all_eq_true.mp allStages d (List.mem_of_getElem? ok.produced)
  have rev : v.ticket.runs.reverse[depth w+1]? = some d := by
    apply reverse_at
    · omega
    · rw [← nruns]
      exact ok.produced
  have chain := ((CPU.run_spec _ _ _ _ _).mp jobs).1
  rw [← List.map_reverse,← List.map_reverse] at chain
  obtain ⟨l,atL,dispatch⟩ := active chain rev
  have toL := ((CPU.dispatch_spec _ _ _).mp dispatch).2.2.2
  have toQ := ((CPU.slots_spec _ _).mp
    (Bool.and_eq_true_iff.mp ok.scanned.table).1).2
  refine ⟨cert,cmd,unique,req,same,rounds,len,two,one,?_,stage,rev,?_⟩
  · obtain ⟨audit,rows⟩ := dispatch_rows ok.parsed
    have left : (entries c)[producer c (depth w)]? = some (child w).call :=
      rows _ le_rfl
    have right : (entries c)[consumer c (depth w)]? =
        some (w.original.frame (depth w)).call :=
      rows _ (Nat.le_succ _)
    rw [show consumer c (depth w) = producer c (depth w)+1 by omega] at right
    exact DispatchExit.adjacent audit left right
  · have first : producer c (depth w) < c.hosts.length := by omega
    let u := c.hosts[producer c (depth w)]
    have atU : c.hosts[producer c (depth w)]? = some u := List.getElem?_eq_getElem first
    have forward : v.observed.frames.reverse[depth w+1]? = some u.launch := by
      rw [← ok.bound.2.2.2.1]
      apply reverse_at
      · rw [List.length_map]
        exact ok.bound.1
      · rw [List.length_map,List.getElem?_map]
        change (c.hosts[producer c (depth w)]?).map Host.launch = _
        rw [atU,Option.map_some]
    rw [req] at frames
    exact ⟨l,u,atL,atU,launch_at frames forward atL rev,dispatch,toL.symm.trans toQ⟩


omit [DecidableEq U] in
theorem stages (b : Binding w c v q d)
    (bridge : AtHost w c (depth w)) (unrolled : AtHost w c (depth w+1)) :
    ∃ a e x y, (inputs w c).rows[1]? = some a ∧ (inputs w c).rows[2]? = some e ∧
      a.task = .unrolled x ∧ e.task = .bridge y := by
  obtain ⟨_,a,_,_,_,_,pa,ra,_⟩ := unrolled
  obtain ⟨_,e,_,_,_,_,pe,re,_⟩ := bridge
  change (inputs w c).rows[producer c (depth w)]? = some a at pa
  change rank a.task = producer c (depth w) at ra
  change (inputs w c).rows[consumer c (depth w)]? = some e at pe
  change rank e.task = consumer c (depth w) at re
  rw [b.childAt] at pa ra
  rw [b.parentAt] at pe re
  have left : ∃ x, a.task = .unrolled x := by
    cases h : a.task with
    | unrolled x => exact ⟨x,rfl⟩
    | loop n prev body => rw [h,rank] at ra; omega
    | app => rw [h,rank] at ra; contradiction
    | bridge x => rw [h,rank] at ra; contradiction
  have right : ∃ y, e.task = .bridge y := by
    cases h : e.task with
    | bridge y => exact ⟨y,rfl⟩
    | loop n prev body => rw [h,rank] at re; omega
    | app => rw [h,rank] at re; contradiction
    | unrolled y => rw [h,rank] at re; contradiction
  obtain ⟨x,hx⟩ := left
  obtain ⟨y,hy⟩ := right
  exact ⟨a,e,x,y,pa,pe,hx,hy⟩

/-- Exact domain, including the empty tail. No occurrence outside the
table can be obtained by looking up an earlier matching payload. -/
theorem domain (ok : Passed w c v q d) (i : Nat) :
    (∃ z, logs c (depth w) i = some z) ↔ i < q.body.it.length := by
  constructor
  · rintro ⟨z,got⟩
    by_contra no
    have absent : logs c (depth w) i = none :=
      outside ok.scanned.size (Nat.le_of_not_lt no)
    rw [absent] at got
    contradiction
  · intro lt
    obtain ⟨p,atP,yes⟩ := present ok.scanned (List.getElem?_eq_getElem lt)
    have m := matched yes
    have tr := m.trace
    unfold verifyFiles at tr
    split at tr
    · contradiction
    · rename_i z dec
      exact ⟨z,lookup_iff.mpr ⟨p,atP,m.live,dec⟩⟩

theorem wrong_order {p : Packet} (hit : q.body.it[i]? = some x)
    (loc : packetAt ms i = some p)
    (no : p.first.host ≠ h ∨ p.last.host ≠ h ∨ p.first.index ≠ i ∨ p.last.index ≠ i ∨
      p.first.slot ≠ q.body.machines+i ∨ p.first.pos ≠ offset g q i ∨
      p.last.pos ≠ offset g q (i+1)) :
    scan g q d ms h = false := by
  apply wrong_row hit
  refine .inr ⟨p,loc,fun a => ?_⟩
  obtain ⟨h₁,h₂,i₁,i₂,_⟩ := a.live
  rcases no with n | n | n | n | n | n | n
  · exact n h₁
  · exact n h₂
  · exact n i₁
  · exact n i₂
  · exact n a.position
  · exact n a.start
  · exact n a.stop

theorem wrong_return {p : Packet} (hit : q.body.it[i]? = some x)
    (loc : packetAt ms i = some p)
    (no : p.files.complete ≠ some [] ∨ p.last.value ≠ some (output x.after) ∨
      p.files.proof ≠ bytesOf (payload x) ∨ verifyFiles q.ext (payload x) p = false) :
    scan g q d ms h = false := by
  apply wrong_row hit
  refine .inr ⟨p,loc,fun a => ?_⟩
  rcases no with n | n | n | n
  · exact n a.live.2.2.2.2.2.1
  · exact n a.returned
  · exact n a.proof
  · have eq := a.trace
    rw [n] at eq
    contradiction

theorem rejected_transition {n : Nat} {src : Words} {a : Piece}
    (bad : lookup ms h i = none) :
    many (step (Continuation.code (lookup ms h)) g q.ext .inits_and_teardowns)
      (n+1) i a src = none :=
  failed_step (f := step (Continuation.code (lookup ms h)) g q.ext .inits_and_teardowns)
    (n := n) (i := i) (a := a) (src := src) (no_step (headerWords := header g q.ext) bad)

/-- A decoded occurrence can still fail. This uses the actual remaining
input, even if the requested extent exceeds it. No transition to the
next index is possible on either failure branch. -/
theorem failed_replay {n : Nat} {src : Words} {a : Piece} {z : Standalone}
    (loc : lookup ms h i = some z)
    (bad : src.length < z.size ∨
      itOK z (externalWords (header g q.ext)) (src.take z.size) = false) :
    many (step (Continuation.code (lookup ms h)) g q.ext .inits_and_teardowns)
      (n+1) i a src = none := by
  apply failed_step
  change NC4.Sidecar.run cache true
    (itReader (Continuation.code (lookup ms h)) (header g q.ext) i) src = none
  cases hr : NC4.Sidecar.run cache true
      (itReader (Continuation.code (lookup ms h)) (header g q.ext) i) src with
  | none => rfl
  | some r =>
    obtain ⟨walk,tape⟩ := NC4.Sidecar.run_sound hr
    simp only [itReader,Continuation.code,loc] at walk
    obtain ⟨ws,tail,len,es,rest⟩ := RetainedEpilogue.splitRead walk
    have checked := (RetainedEpilogue.splitGuard rest).1
    rw [← NC4.Sidecar.stream_eq,es,stream_cat,RetainedEpilogue.Counted.explicit_stream,
      List.append_assoc] at tape
    rcases bad with short | reject
    · rw [tape,List.length_append] at short
      omega
    · rw [tape,List.take_left' len,checked] at reject
      contradiction

theorem rejected_bridge (rom : Loaded (w.original.frame (depth w)))
    (no : ¬ ∃ q, Evidence (program c (depth w)) (w.original.frame (depth w)) (child w) q) :
    inspect w c = none := by
  apply failed_read
  have fail := (ReducedReader.rejection (v := program c (depth w)) (g := child w) rom).mpr no
  dsimp only [read,ReducedReader.audit]
  split
  · exact fail
  · rfl

/-- Every physical mark has a unique position within one parsed triple.
In particular there is no unmatched prefix, gap or trailing channel data. -/
theorem mark_coverage (s : Scanned g q d ms h) (lt : j < ms.length) :
    ∃ x p, q.body.it[j/3]? = some x ∧ packetAt ms (j/3) = some p ∧
      MatchAt g q d h (j/3) x p ∧
      ((j = 3*(j/3) ∧ ms[j]? = some (.enter p.first)) ∨
       (j = 3*(j/3)+1 ∧ ms[j]? = some (.trace p.files)) ∨
       (j = 3*(j/3)+2 ∧ ms[j]? = some (.leave p.last))) ∧
      ∀ k, 3*k ≤ j → j < 3*k+3 → k = j/3 := by
  have size := s.size
  have inside : j/3 < q.body.it.length := by omega
  have a : q.body.it[j/3]? = some q.body.it[j/3] := List.getElem?_eq_getElem inside
  obtain ⟨p,loc,ok⟩ := present s a
  obtain ⟨en,tr,ex⟩ := packet_iff.mp loc
  refine ⟨_,p,a,loc,matched ok,?_,by intro k lo hi; omega⟩
  by_cases first : j = 3*(j/3)
  · exact .inl ⟨first,(congrArg (fun k : Nat => ms[k]?) first).trans en⟩
  by_cases mid : j = 3*(j/3)+1
  · exact .inr (.inl ⟨mid,(congrArg (fun k : Nat => ms[k]?) mid).trans tr⟩)
  have last : j = 3*(j/3)+2 := by omega
  exact .inr (.inr ⟨last,(congrArg (fun k : Nat => ms[k]?) last).trans ex⟩)

/-- Direct statement on the archived host buffers. The positions 2
and 1 in this section are consequences of the verified depth and the
original dispatch order, never indices accepted from an exporter. -/
def BridgeBytes (w : Context U B K A) (c : Capture) (q : Readout)
    (d : CPU.Matches.Capture Words) : Prop :=
  ∃ u, c.hosts[2]? = some u ∧ u.number = 2 ∧ u.status = .returned ∧
    u.tape = bytesOf (framed (child w) q) ∧
    Scanned (child w) q d u.marks 2 ∧
    (∀ (i : Nat) x, q.body.it[i]? = some x →
      ∃ p z, Occurrence (w.original.frame (depth w)) (child w) q d u.marks 2 i x p z ∧
        (u.tape.drop p.first.pos).take (p.last.pos-p.first.pos) = p.files.proof) ∧
    (∀ (i j : Nat) x y, q.body.it[i]? = some x → q.body.it[j]? = some y → i < j →
      bytesOf (payload x) ≠ bytesOf (payload y))

theorem archived (p : Passed w c v q d) (b : Binding w c v q d)
    (a : AtHost w c (depth w))
    (ev : Evidence (program c (depth w)) (w.original.frame (depth w)) (child w) q) :
    BridgeBytes w c q d := by
  obtain ⟨u,_,atU,ok,_,tape,_⟩ := a
  change c.hosts[consumer c (depth w)]? = some u at atU
  change HostOK (consumer c (depth w)) (consumer c (depth w)) u at ok
  have scans := p.scanned
  change Evidence (Continuation.code (lookup (markers w c) (consumer c (depth w))))
    (w.original.frame (depth w)) (child w) q at ev
  have chan : markers w c = u.marks := by
    rw [markers,channel,atU,Option.map_some,Option.getD_some]
  rw [chan,b.parentAt] at scans ev
  rw [b.parentAt] at atU ok
  refine ⟨u,atU,ok.1,ok.2.1,tape.trans ev.bytes,scans,?_,?_⟩
  · intro i x hit
    obtain ⟨r,z,o⟩ := occurrence ev scans hit
    refine ⟨r,z,o,?_⟩
    rw [tape,o.extent,Nat.add_sub_cancel_left]
    exact o.source
  · intro i j x y left right lt eq
    have same := congrArg wordsOf eq
    rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes,Option.some.injEq] at same
    exact separate ev left right lt same

/-- All original machine and opening conclusions, with a derived
standalone table and independently checked raw evidence. In particular
the source certificate is not an invocation of a settlement verdict. -/
theorem audited_machines
    (good : OpeningMass.Ground (ReleaseReadback.model valid)
      (OpeningTrace.install (book (program c (depth w)) w.original (inputs w c) (depth w) q)
        w.trial))
    (origin : ∀ i, i ≤ depth w+1 →
      w.original.issued i (w.original.frame i).call (w.original.frame i).entry)
    (rom : ∀ i, i ≤ depth w → Loaded (w.original.frame i))
    (ok : inspect w c = some (v,q,d)) :
    let r := depth w
    let obs := book (program c r) w.original (inputs w c) r q
    let u := OpeningTrace.install obs w.trial
    Passed w c v q d ∧ Binding w c v q d ∧ BridgeBytes w c q d ∧
    (∀ i, i ≤ r+1 → OpeningTrace.Here obs i ∧
      (inputs w c).atCall i (w.original.frame i).call ∧ AtHost w c i) ∧
    (∃ a e x y, (inputs w c).rows[1]? = some a ∧ (inputs w c).rows[2]? = some e ∧
      a.task = .unrolled x ∧ e.task = .bridge y) ∧
    (∀ i, (∃ z, logs c r i = some z) ↔ i < q.body.it.length) ∧
    (∀ (i : Nat) x, q.body.it[i]? = some x →
      WinnerAt d i x ∧ ∃ p z, Occurrence (w.original.frame r) (child w) q d
        (markers w c) (consumer c r) i x p z) ∧
    Evidence (program c r) (w.original.frame r) (w.original.frame (r+1)) q ∧
    Continuation.AllMachines (logs c r) (w.original.frame (r+1)) q ∧
    Below (checks (ReleaseReadback.model valid) u) u.projected u.root (r+2) (r+2) ∧
    (∀ i : Fin 10, i.val < r+2 →
      OpeningMass.Pass (ReleaseReadback.model valid) u (OpeningMass.readback u) i) ∧
    ∃ N k, RetainedEpilogue.coreProfile u.record.answer r N ∧
      NC1.decode (u.projected.receipt (r+2)).wire = some (NC1.start,k) ∧
      0 < k ∧ r+3 ≤ 10 ∧ N ≤ 4095 ∧
      N = k + (components (layers u.projected (r+2) u.root)).length := by
  have pass := inspect_iff.mp ok
  have link := binding (valid := valid) pass good.1
  obtain ⟨here,ev,machines,rest⟩ :=
    Continuation.audited_machines (logs := logs c (depth w)) (valid := valid)
      (t := w.trial) (orig := w.original) (j := inputs w c) (q := q) (xs := entries c)
      good origin rom pass.parsed
  have actual (i : Nat) (le : i ≤ depth w+1) :=
    at_host pass.parsed pass.bound le (here i le).2
  refine ⟨pass,link,archived pass link (actual _ (Nat.le_succ _)) ev,
    fun i le => ⟨(here i le).1,(here i le).2,actual i le⟩,
    stages link (actual _ (Nat.le_succ _)) (actual _ le_rfl),domain pass,?_,ev,machines,rest⟩
  intro i x hit
  obtain ⟨p,z,observed⟩ := occurrence (ms := markers w c) (h := consumer c (depth w))
    (g := child w) (f := w.original.frame (depth w)) ev pass.scanned hit
  obtain ⟨_,_,_,_,_,dispatch,_⟩ := link.table
  exact ⟨worker observed.observed link.stage dispatch,p,z,observed⟩

#print axioms packet_iff
#print axioms extract_iff
#print axioms lookup_iff
#print axioms rejected_transition
#print axioms failed_replay
#print axioms table_at
#print axioms bytes_at
#print axioms scan_iff
#print axioms worker
#print axioms duplicate_index
#print axioms wrong_size
#print axioms wrong_row
#print axioms wrong_order
#print axioms rejected_call
#print axioms wrong_return
#print axioms separate
#print axioms occurrence
#print axioms inspect_iff
#print axioms inspect_none
#print axioms failed_host
#print axioms failed_read
#print axioms failed_scan
#print axioms rejected_bridge
#print axioms retained
#print axioms at_host
#print axioms binding
#print axioms stages
#print axioms domain
#print axioms mark_coverage
#print axioms archived
#print axioms audited_machines

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.LogReadback
