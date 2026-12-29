import NativeWorkInvocationJoin
import NativeWorkObservedSequence
import NativeWorkFixedInputs

/-!
Private callback adapter for 1510d192d7c56debba093abbcaaba86f89155b5e
plus the round10 separate-commitment recorder in
circuit_defs/trace_and_split/src/memory_export.rs (Layout, Part, columns,
Pending.finish). lib.rs:294–314 and 380–400 pass the column slices used
in the commitment and the returned flat cap. The dispatch key comes from
cpu_execution_prover/src/jobs/baby_bear/memory.rs:55–70.

This module specifies an optional serialization of those callbacks.
Each Packet is ONE framed record. The first 40 bytes are ten LE32 words
[batchLow, batchHigh, sequence, family, occurrence, activeRows, rows,
 columns, part, start]. Family is 128 or 1991. Part 0 has the original
Cells start in rows and 4 * 4096 * columns bytes. Part 1 has start 0
and 16 consecutive eight-word digests, LE32, in returned order.
Reject narrowing overflow, wrong record boundaries, truncation and
unconsumed input in the transport. Only small headers and caps become
lists of bytes. Cells payloads stay as ByteArrays throughout.

Scope-wide occurrence numbers are independent of callback arrival.
Project a pair by stable filtering, never by sorting callbacks.
A standard admitted pair has sequence zero in each family and no leading
dummy. The two top words and 99 ordinary terminal words come from the
caller. Pass a successful capture's issued count and the caller's selected
occurrences, start index and absolute observation ticket as Anchor data.
The process-scope and program/attempt association and the correspondence
of this callback log to the exact commitment inputs are external.
Do not use the bounded recorder's test sequence as a production sequence.
No private output or production capture is embedded here.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1900000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.ChunkEvidence
open DelegationCells
open Blocks.Concrete
open CPU.Bridge.Sequence
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf words_bytes bytes_words)
open RetainedEpilogue.Unified

structure Packet where
  header : List Byte
  payload : ByteArray

def word (n : Nat) : Word := BitVec.ofNat 32 n
def raw (b : ByteArray) := b.data.toList.map UInt8.toBitVec
def pack (bs : List Byte) : ByteArray := ⟨(bs.map UInt8.ofBitVec).toArray⟩

private theorem pack_raw (b : ByteArray) : pack (raw b) = b := by
  cases b
  simp [pack, raw, List.map_map, Function.comp_def]

private theorem raw_pack (bs : List Byte) : raw (pack bs) = bs := by
  simp [pack, raw, List.map_map, Function.comp_def]

/-- Alternative to handing the checker the header and payload separately.
Call once per transport frame. No size-prefixed witness list is required. -/
def splitPacket (b : ByteArray) : Packet :=
  ⟨raw (b.extract 0 40), b.extract 40 b.size⟩

def Packet.wire (x : Packet) := pack x.header ++ x.payload

private theorem size_raw (b : ByteArray) : (raw b).length = b.size := by
  simp only [raw,List.length_map,Array.length_toList]
  rfl

theorem split_exact (b : ByteArray) (h : 40 ≤ b.size) :
    (splitPacket b).header.length = 40 ∧ (splitPacket b).wire = b := by
  simp only [Packet.wire,splitPacket,size_raw,ByteArray.size_extract,min_eq_left h,
    pack_raw,ByteArray.extract_append_extract,Nat.zero_min,max_eq_right h,
    ByteArray.extract_zero_size]
  decide

private theorem append_raw (a b : ByteArray) : raw (a ++ b) = raw a ++ raw b := by
  rw [raw,ByteArray.data_append,Array.toList_append,List.map_append]
  rfl

theorem split_wire (x : Packet) (h : x.header.length = 40) : splitPacket x.wire = x := by
  have hd : raw (x.wire.extract 0 40) = x.header := by
    rw [raw,ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,
      List.drop_zero,Nat.sub_zero,List.map_take]
    change (raw x.wire).take 40 = _
    rw [Packet.wire,append_raw,raw_pack,List.take_left' h]
  have size : 40 ≤ x.wire.size := by
    rw [← size_raw,Packet.wire,append_raw,raw_pack,List.length_append,h]
    omega
  have full := congrArg raw (split_exact x.wire size).2
  rw [Packet.wire,append_raw,raw_pack,splitPacket,hd] at full
  conv_rhs at full => rw [Packet.wire,append_raw,raw_pack]
  have right := List.append_cancel_left full
  have eq := congrArg pack right
  rw [pack_raw,pack_raw] at eq
  change x.wire.extract 40 x.wire.size = x.payload at eq
  rw [splitPacket,hd,eq]

def Packet.field (x : Packet) (i : Nat) : Option Word :=
  (wordsOf x.header).bind fun ws => ws[i]?

structure Batch where
  lo : Word
  hi : Word
  deriving DecidableEq

def Batch.id (b : Batch) : BitVec 64 := b.hi ++ b.lo

/-- A plan can also exercise a bounded number of complete chunks.
Only standardPlan below can enter the production geometry theorem. -/
structure Plan where
  batch : Batch
  sequence : Word
  occurrence : Word
  unified : Bool
  count : Nat

def Plan.rows (p : Plan) := p.count * height
def Plan.bytes (p : Plan) := 4 * (width p.unified * height)
def Plan.stamp (p : Plan) (used tag start : Nat) : List Byte :=
  bytesOf [p.batch.lo,p.batch.hi,p.sequence,if p.unified then 128 else 1991,
    p.occurrence,word used,word p.rows,word (width p.unified),word tag,word start]

def Plan.cell (p : Plan) (n k : Nat) (d : ByteArray) : Packet :=
  ⟨p.stamp n 0 (k * height),d⟩

def Plan.last (p : Plan) (n : Nat) (cap : Words) : Packet :=
  ⟨p.stamp n 1 0,pack (bytesOf cap)⟩

structure Piece where
  tape : Tape
  cap : Words

def Plan.encode (p : Plan) (s : Piece) : List Packet :=
  (s.tape.chunks.toList.zipIdx.map fun x => p.cell s.tape.used x.2 x.1) ++
    [p.last s.tape.used s.cap]

def Plan.valid (p : Plan) (s : Piece) : Prop :=
  0 < p.count ∧ p.count ≤ blocks p.unified ∧ s.tape.used ≤ p.rows ∧
  s.tape.chunks.size = p.count ∧
  (∀ b ∈ s.tape.chunks.toList, b.size = p.bytes) ∧ s.cap.length = 128

private theorem rows_lt (p : Plan) (h : p.count ≤ blocks p.unified) :
    p.rows < 2^32 := by
  have z : blocks p.unified ≤ 4096 := by cases p.unified <;> decide
  unfold Plan.rows height
  omega

private theorem word_val {n : Nat} (h : n < 2^32) : (word n).toNat = n := by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

private theorem le_size (ws : Words) : (bytesOf ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (NC4.Sparse.le w ++ bytesOf ws).length = _
    rw [List.length_append,ih,List.length_cons]
    have h : (NC4.Sparse.le w).length = 4 := rfl
    omega

private theorem cap_size {ws : Words} (h : ws.length = 128) :
    (pack (bytesOf ws)).size = 512 := by
  change ((bytesOf ws).map UInt8.ofBitVec).toArray.size = _
  rw [List.size_toArray,List.length_map,le_size,h]

/-- Test only the metadata and lengths here. Payloads are shared with
the tape. Checking equality of two copies of the witness is unnecessary. -/
def Plan.fit (p : Plan) (used : Nat) (cs : List Packet) : Bool :=
  decide (0 < p.count ∧ p.count ≤ blocks p.unified ∧ used ≤ p.rows ∧ cs.length = p.count) &&
  cs.zipIdx.all (fun z => decide (z.1.header = p.stamp used 0 (z.2*height) ∧
    z.1.payload.size = p.bytes))

private def mkPiece (n : Nat) (cs : List Packet) (ws : Words) : Piece :=
  ⟨⟨n,(cs.map Packet.payload).toArray⟩,ws⟩

/-- Decode active length from the final callback, cross-check it against
every Cells callback. Never decode the bulk payload as a linked list. -/
def Plan.read (p : Plan) (xs : List Packet) : Option Piece := do
  match xs.reverse with
  | [] => none
  | last :: rev =>
    let n ← last.field 5
    let cs := rev.reverse
    if last.payload.size == 512 && last.header == p.stamp n.toNat 1 0 &&
        p.fit n.toNat cs then
      let ws ← wordsOf (raw last.payload)
      if ws.length == 128 then some (mkPiece n.toNat cs ws) else none
    else none

variable {p : Plan} {xs : List Packet} {s : Piece}

private theorem cell_list {n : Nat} {cs : List Packet} (h : p.fit n cs = true) :
    ((cs.map Packet.payload).zipIdx.map fun x => p.cell n x.2 x.1) = cs ∧
    ∀ b ∈ cs.map Packet.payload, b.size = p.bytes := by
  rw [Plan.fit,Bool.and_eq_true,List.all_eq_true] at h
  have atIndex (i : Nat) (hi : i < cs.length) :
      (cs[i]).header = p.stamp n 0 (i * height) ∧ (cs[i]).payload.size = p.bytes := by
    have z : i < (cs.zipIdx).length := by simpa using hi
    have e := h.2 _ (List.getElem_mem z)
    simpa only [List.getElem_zipIdx,Nat.zero_add,decide_eq_true_eq] using e
  constructor
  · apply List.ext_getElem
    · simp
    · intro i _ hi
      simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add,Plan.cell,← (atIndex i hi).1]
  · intro b hb
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
    exact (atIndex i hi).2

private theorem read_sound (h : p.read xs = some s) :
    p.valid s ∧ xs = p.encode s := by
  unfold Plan.read at h
  cases hx : xs.reverse with
  | nil => rw [hx] at h; contradiction
  | cons x rs =>
    rw [hx] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some,
      Bool.and_eq_true,beq_iff_eq,Option.some.injEq] at h
    obtain ⟨n,_,⟨⟨_,header⟩,fit⟩,ws,hws,len,rfl⟩ := h
    have test := (Bool.and_eq_true_iff.mp fit).1
    rw [decide_eq_true_eq] at test
    obtain ⟨cells,sizes⟩ := cell_list fit
    refine ⟨⟨test.1,test.2.1,test.2.2.1,?_,?_,len⟩,?_⟩
    · simp only [mkPiece,List.size_toArray,List.length_map,test.2.2.2]
    · simpa only [mkPiece,List.toList_toArray] using sizes
    · rw [List.reverse_eq_iff.mp hx,List.reverse_cons]
      simp only [Plan.encode,mkPiece,List.toList_toArray,cells,Plan.last,bytes_words hws,
        pack_raw,← header]

private theorem fits_encoded (h : p.valid s) :
    p.fit s.tape.used (s.tape.chunks.toList.zipIdx.map fun x =>
      p.cell s.tape.used x.2 x.1) = true := by
  obtain ⟨pos,lim,sz,len,all,_⟩ := h
  rw [Plan.fit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨pos,lim,sz,by simp [len]⟩,?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  simp only [List.getElem_zipIdx,List.getElem_map,Nat.zero_add,
    decide_eq_true_eq,Plan.cell,true_and]
  apply all
  exact List.getElem_mem _

private theorem payloads (p : Plan) (s : Piece) :
    mkPiece s.tape.used
      (s.tape.chunks.toList.zipIdx.map fun x => p.cell s.tape.used x.2 x.1) s.cap = s := by
  have eq : (s.tape.chunks.toList.zipIdx.map fun z => z.1) = s.tape.chunks.toList := by
    apply List.ext_getElem <;> simp
  simp only [mkPiece,List.map_map,Function.comp_def,Plan.cell,eq,Array.toArray_toList]

theorem read_iff : p.read xs = some s ↔ p.valid s ∧ xs = p.encode s := by
  refine ⟨read_sound,?_⟩
  rintro ⟨h,rfl⟩
  have bound := lt_of_le_of_lt h.2.2.1 (rows_lt p h.2.1)
  have field : (p.last s.tape.used s.cap).field 5 = some (word s.tape.used) := by
    rw [Packet.field,Plan.last,Plan.stamp,words_bytes]
    rfl
  rw [Plan.read,Plan.encode,List.reverse_append,List.reverse_singleton,List.singleton_append]
  simp only [field,Option.bind_eq_bind,Option.bind_some,word_val bound,List.reverse_reverse,
    fits_encoded h]
  simp only [Plan.last,cap_size h.2.2.2.2.2,beq_self_eq_true,Bool.and_self,↓reduceIte,
    raw_pack,words_bytes,Option.bind_some,h.2.2.2.2.2,payloads]

theorem lengths (h : p.read xs = some s) :
    s.tape.chunks.size = p.count ∧ xs.length = p.count + 1 ∧
    s.tape.used ≤ p.count * height ∧ s.cap.length = 128 := by
  obtain ⟨⟨_,_,used,sz,_,cap⟩,rfl⟩ := read_iff.mp h
  exact ⟨sz,by simp [Plan.encode,sz],used,cap⟩

theorem cells (h : p.read xs = some s) (k : Nat) (hk : k < p.count) :
    xs[k]? = some (p.cell s.tape.used k (s.tape.chunk k)) ∧
    (s.tape.chunk k).size = p.bytes := by
  obtain ⟨⟨_,_,_,sz,all,_⟩,rfl⟩ := read_iff.mp h
  have l : k < s.tape.chunks.size := by omega
  constructor
  · rw [Plan.encode,List.getElem?_append_left (by simp [l]),List.getElem?_map,
      List.getElem?_zipIdx,Array.getElem?_toList,Tape.chunk,Array.getElem?_eq_getElem l,
      Nat.zero_add]
    rfl
  · apply all
    apply List.mem_iff_getElem?.mpr
    exact ⟨k,by rw [Array.getElem?_toList,Tape.chunk,Array.getElem?_eq_getElem l]; rfl⟩

theorem returned (h : p.read xs = some s) :
    xs[p.count]? = some (p.last s.tape.used s.cap) := by
  obtain ⟨⟨_,_,_,sz,_,_⟩,rfl⟩ := read_iff.mp h
  rw [Plan.encode,List.getElem?_append_right (by simp [sz])]
  simp [sz]

private theorem stamp_eq {n a b i j : Nat}
    (h : p.stamp n a i = p.stamp n b j) : word a = word b ∧ word i = word j := by
  have g := congrArg wordsOf h
  simp only [Plan.stamp,words_bytes,Option.some.injEq,List.cons.injEq,true_and,
    and_true] at g
  exact g

/-- Equal payloads at different offsets are allowed. A duplicate header
cannot stand in for any other chunk, or for the final cap. -/
theorem unique (h : p.read xs = some s) (i j : Nat) (hi : i ≤ p.count) (hj : j ≤ p.count)
    (same : xs[i]?.map Packet.header = xs[j]?.map Packet.header) : i = j := by
  have fits := (read_iff.mp h).1.2.1
  have lt (k : Nat) (e : k < p.count) : k * height < 2^32 :=
    lt_trans (Nat.mul_lt_mul_of_pos_right e (by decide : 0 < height)) (rows_lt p fits)
  rcases hi.eq_or_lt with rfl|li <;> rcases hj.eq_or_lt with rfl|lj
  · rfl
  · rw [returned h,(cells h j lj).1] at same
    have g := (stamp_eq (p := p) (n := s.tape.used) (a := 1) (b := 0)
      (i := 0) (j := j * height) (Option.some.inj same)).1
    exact (by decide : word 1 ≠ word 0) g |>.elim
  · rw [(cells h i li).1,returned h] at same
    have g := (stamp_eq (p := p) (n := s.tape.used) (a := 0) (b := 1)
      (i := i * height) (j := 0) (Option.some.inj same)).1
    exact (by decide : word 0 ≠ word 1) g |>.elim
  · rw [(cells h i li).1,(cells h j lj).1] at same
    have g := (stamp_eq (p := p) (n := s.tape.used) (a := 0) (b := 0)
      (i := i * height) (j := j * height) (Option.some.inj same)).2
    have e := congrArg BitVec.toNat g
    rw [word_val (lt _ li),word_val (lt _ lj)] at e
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < height) e

theorem no_duplicates (h : p.read xs = some s) :
    (xs.map Packet.header).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j eq
  have len : (xs.map Packet.header).length = p.count + 1 :=
    by rw [List.length_map,(lengths h).2.1]
  have a := lt_of_lt_of_eq i.isLt len
  have b := lt_of_lt_of_eq j.isLt len
  apply Fin.ext
  apply unique h _ _ (by omega) (by omega)
  dsimp only at eq
  rw [← List.getElem?_map,← List.getElem?_map,List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem j.isLt,eq]

/-- The two occurrences need not have adjacent IDs in a larger scope.
The caller supplies a stable slice containing just these two occurrences
and the successful capture's actual issued count. -/
structure PairId where
  batch : Batch
  main : Word
  blake : Word
  issued : Nat

def PairId.good (q : PairId) :=
  decide (q.main ≠ q.blake ∧ q.main.toNat < q.issued ∧ q.blake.toNat < q.issued)

def PairId.which (q : PairId) (u : Bool) := if u then q.main else q.blake

def standardPlan (q : PairId) (u : Bool) : Plan :=
  ⟨q.batch,0,q.which u,u,blocks u⟩

def belongs (id : Word) (x : Packet) := x.field 4 == some id
def project (id : Word) (xs : List Packet) := xs.filter (belongs id)

structure Pieces where
  main : Piece
  blake : Piece

def Pieces.get (a : Pieces) (u : Bool) := if u then a.main else a.blake

/-- Reject foreign callbacks within a presented pair. Concurrent callbacks
from distinct occurrences may arrive in either order. -/
def assemble (q : PairId) (u b : Plan) (xs : List Packet) : Option Pieces := do
  if q.good && xs.all (fun x => belongs q.main x || belongs q.blake x) then
    let a ← u.read (project q.main xs)
    let d ← b.read (project q.blake xs)
    some ⟨a,d⟩
  else none

def readPair (q : PairId) := assemble q (standardPlan q true) (standardPlan q false)

variable {q : PairId} {a : Pieces}

theorem pair_iff : readPair q xs = some a ↔
    q.good = true ∧ (∀ x ∈ xs, x.field 4 = some q.main ∨ x.field 4 = some q.blake) ∧
    ∀ u, (standardPlan q u).read (project (q.which u) xs) = some (a.get u) := by
  simp only [readPair,assemble,Option.ite_none_right_eq_some,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.some.injEq,Bool.and_eq_true,List.all_eq_true,
    Bool.or_eq_true,belongs,beq_iff_eq]
  constructor
  · rintro ⟨⟨good,all⟩,m,mu,b,bb,rfl⟩
    exact ⟨good,all,by intro u; cases u; exact bb; exact mu⟩
  · rintro ⟨good,all,h⟩
    exact ⟨⟨good,all⟩,_,h true,_,h false,rfl⟩

private theorem partitioned {α : Type} {f g : α → Bool} {l : List α}
    (cover : ∀ x ∈ l, f x = true ∨ g x = true) (apart : ∀ x, f x = true → g x = false)
    (a : (l.filter f).Nodup) (b : (l.filter g).Nodup) :
    l.Nodup ∧ l.length = (l.filter f).length + (l.filter g).length := by
  induction l with
  | nil => exact ⟨List.nodup_nil,rfl⟩
  | cons x l ih =>
    have rest := ih (fun y hy => cover y (List.mem_cons_of_mem _ hy))
    rcases cover x (by simp) with e|e
    · have ng := apart x e
      simp only [List.filter_cons,e,ng,Bool.false_eq_true,↓reduceIte,List.nodup_cons,List.length_cons] at a b ⊢
      obtain ⟨free,num⟩ := rest a.2 b
      exact ⟨⟨fun h => a.1 (List.mem_filter.mpr ⟨h,e⟩),free⟩,by omega⟩
    · have nf : f x = false := Bool.eq_false_iff.mpr (fun t => by rw [apart x t] at e; contradiction)
      simp only [List.filter_cons,e,nf,Bool.false_eq_true,↓reduceIte,List.nodup_cons,List.length_cons] at a b ⊢
      obtain ⟨free,num⟩ := rest a b.2
      exact ⟨⟨fun h => b.1 (List.mem_filter.mpr ⟨h,e⟩),free⟩,by omega⟩

theorem inventory (h : readPair q xs = some a) :
    (xs.map Packet.header).Nodup ∧ xs.length = 4354 ∧
    q.main ≠ q.blake ∧ q.main.toNat < q.issued ∧ q.blake.toNat < q.issued := by
  obtain ⟨g,cover,read⟩ := pair_iff.mp h
  rw [PairId.good,decide_eq_true_eq] at g
  let atId (w : Word) (bs : List Byte) := ((wordsOf bs).bind fun ws => ws[4]?) == some w
  have valid : ∀ x ∈ xs.map Packet.header, atId q.main x = true ∨ atId q.blake x = true := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    simp only [atId,beq_iff_eq]
    exact cover _ hy
  have sep : ∀ x, atId q.main x = true → atId q.blake x = false := by
    intro x t
    simp only [atId,beq_iff_eq] at t
    simp [atId,t,g.1]
  have nodup (u : Bool) :
      ((xs.map Packet.header).filter (atId (q.which u))).Nodup := by
    rw [List.filter_map]
    exact no_duplicates (read u)
  obtain ⟨d,n⟩ := partitioned valid sep (nodup true) (nodup false)
  rw [List.filter_map,List.filter_map,List.length_map,List.length_map,List.length_map] at n
  change xs.length = (project (q.which true) xs).length + (project (q.which false) xs).length at n
  rw [(lengths (read true)).2.1,(lengths (read false)).2.1] at n
  exact ⟨d,n,g⟩

/-- No position is selected by matching its data. A capture of a larger
scope can be sliced by the supplied IDs without losing or reordering
any callbacks of either occurrence. -/
def slice (q : PairId) (xs : List Packet) :=
  xs.filter fun x => belongs q.main x || belongs q.blake x

theorem slice_exact (q : PairId) (xs : List Packet) (u : Bool) :
    project (q.which u) (slice q xs) = project (q.which u) xs := by
  unfold project slice
  rw [List.filter_filter]
  congr 1
  funext x
  cases u <;> cases e : belongs q.main x <;> cases d : belongs q.blake x <;>
    simp only [PairId.which,Bool.false_eq_true,↓reduceIte,e,d] <;> rfl

/-- Caller-supplied join. The counters below index Capture.starts and
Capture.obs respectively. Neither is a verification/report index. The
original top words and terminal triples are supplied before the draw. -/
structure Anchor where
  pair : PairId
  leading : Nat
  top0 : Word
  top1 : Word
  terminal : Words
  start : Nat
  ticket : Nat

def Anchor.frame (v : Anchor) (a : Pieces) : Frame :=
  ⟨v.top0,v.top1,v.terminal,a.main.cap,a.blake.cap⟩

def Anchor.job (v : Anchor) (a : Pieces) : Job :=
  ⟨v.frame a,a.main.tape,a.blake.tape⟩

def isStart : Observed.Observation → Bool
  | .start _ => true
  | _ => false

/-- Exact chronological occurrence even for identical seeds. An absent
verification or report is deliberately allowed. -/
def atStart (v : Anchor) (t : Observed.Capture) (l : ProbePacket.Launch) :=
  match t.starts[v.start]? with
  | none => false
  | some r =>
    decide (r.seed = List.ofFn l.seed ∧ r.bits = l.bits ∧ r.cores = l.cores ∧
      t.obs[v.ticket]? = some (Observed.Observation.start v.start) ∧
      ((t.obs.take v.ticket).filter isStart).length = v.start ∧
      t.obs.count (Observed.Observation.start v.start) = 1)

variable {v : Anchor} {t : Observed.Capture} {l : ProbePacket.Launch}

theorem start_iff : atStart v t l = true ↔
    ∃ r : Observed.StartRow, t.starts[v.start]? = some r ∧
      r.seed = List.ofFn l.seed ∧ r.bits = l.bits ∧ r.cores = l.cores ∧
      t.obs[v.ticket]? = some (Observed.Observation.start v.start) ∧
      ((t.obs.take v.ticket).filter isStart).length = v.start ∧
      t.obs.count (Observed.Observation.start v.start) = 1 := by
  unfold atStart
  cases t.starts[v.start]? <;> simp

private theorem only_at {α : Type} [DecidableEq α] {x : α} {ys : List α}
    (h : ys.count x = 1) {i j : Nat} (a : ys[i]? = some x) (b : ys[j]? = some x) :
    i = j := by
  induction ys generalizing i j with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.count_cons] at h
    by_cases e : y = x
    · subst y
      simp only [beq_self_eq_true,↓reduceIte] at h
      have z : ys.count x = 0 := by omega
      have absent := List.count_eq_zero.mp z
      cases i with
      | succ i => exact (absent (List.mem_iff_getElem?.mpr ⟨i,a⟩)).elim
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact (absent (List.mem_iff_getElem?.mpr ⟨j,b⟩)).elim
    · have z : ys.count x = 1 := by simpa [e] using h
      cases i with
      | zero => exact (e (Option.some.inj a)).elim
      | succ i =>
        cases j with
        | zero => exact (e (Option.some.inj b)).elim
        | succ j => exact congrArg Nat.succ (ih z a b)

/-- The ticket is unique in the observed stream, even when another
start has the exact same seed, bit width and worker count. -/
theorem start_unique (ok : atStart v t l = true) (i : Nat) :
    t.obs[i]? = some (Observed.Observation.start v.start) ↔ i = v.ticket := by
  obtain ⟨_,_,_,_,_,e,_,c⟩ := start_iff.mp ok
  exact ⟨fun h => only_at c h e, fun h => h.symm ▸ e⟩

/-- Read any pair directly from the sequence of individual raw frames. -/
def readFrames (q : PairId) (fs : List ByteArray) := readPair q (fs.map splitPacket)

theorem frame_bytes {fs : List ByteArray} (h : readFrames q fs = some a) (u : Bool) :
    fs.filter (fun f => belongs (q.which u) (splitPacket f)) =
      ((standardPlan q u).encode (a.get u)).map Packet.wire := by
  have rel := (read_iff.mp ((pair_iff.mp h).2.2 u)).2
  rw [← rel,project,List.filter_map,List.map_map]
  symm
  trans (fs.filter (belongs (q.which u) ∘ splitPacket)).map id
  · apply List.map_congr_left
    intro b hb
    have hb' := (List.mem_filter.mp hb).2
    have n : 40 ≤ b.size := by
      by_contra! lt
      have inproj : splitPacket b ∈ project (q.which u) (fs.map splitPacket) :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨b,(List.mem_filter.mp hb).1,rfl⟩,hb'⟩
      rw [rel,Plan.encode] at inproj
      have z : (splitPacket b).header.length = 40 := by
        rcases List.mem_append.mp inproj with c|c
        · obtain ⟨y,_,e⟩ := List.mem_map.mp c
          rw [← e,Plan.cell,Plan.stamp,le_size]
          rfl
        · have e := List.mem_singleton.mp c
          rw [e,Plan.last,Plan.stamp,le_size]
          rfl
      rw [splitPacket,size_raw,ByteArray.size_extract] at z
      omega
    exact (split_exact _ n).2
  · exact List.map_id _

/-- Keep the two steps separate. An already materialized memory job
can be charged even when its cross-family invocation test fails. -/
def loadJob (v : Anchor) (xs : List Packet) : Option Job := do
  let pair ← readPair v.pair xs
  let job := v.job pair
  if v.leading == 0 && job.check then some job else none

def bindLaunch (v : Anchor) (t : Observed.Capture) (l : ProbePacket.Launch)
    (xs : List Packet) : Option Job := do
  let job ← loadJob v xs
  if InvocationJoin.linked job.frame l && atStart v t l then some job else none

variable {j : Job}

theorem load_iff : loadJob v xs = some j ↔
    ∃ a : Pieces, readPair v.pair xs = some a ∧ v.leading = 0 ∧
      j = v.job a ∧ j.check = true := by
  simp only [loadJob,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq,Option.some.injEq]
  constructor
  · rintro ⟨a,ha,⟨zero,ok⟩,rfl⟩
    exact ⟨a,ha,zero,rfl,ok⟩
  · rintro ⟨a,ha,zero,rfl,ok⟩
    exact ⟨a,ha,⟨zero,ok⟩,rfl⟩

theorem bindLaunch_iff : bindLaunch v t l xs = some j ↔
    loadJob v xs = some j ∧ InvocationJoin.linked j.frame l = true ∧ atStart v t l = true := by
  simp only [bindLaunch,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Bool.and_eq_true,Option.some.injEq]
  constructor
  · rintro ⟨_,h,ok,rfl⟩
    exact ⟨h,ok⟩
  · exact fun h => ⟨_,h.1,h.2,rfl⟩

theorem checked (h : loadJob v xs = some j) : j.check = true := by
  obtain ⟨_,_,_,_,ok⟩ := load_iff.mp h
  exact ok

def piece (j : Job) (u : Bool) : Piece :=
  if u then ⟨j.main,j.frame.mainCap⟩ else ⟨j.blake,j.frame.blakeCap⟩

theorem tapes (h : loadJob v xs = some j) (u : Bool) :
    (standardPlan v.pair u).read (project (v.pair.which u) xs) = some (piece j u) ∧
    (piece j u).tape.check u = true := by
  obtain ⟨a,ha,_,rfl,ok⟩ := load_iff.mp h
  have e := (pair_iff.mp ha).2.2 u
  simp only [Job.check,Bool.and_eq_true] at ok
  cases u
  · exact ⟨e,ok.2⟩
  · exact ⟨e,ok.1.2⟩

/-- The returned flat cap is the final record of this occurrence and
its raw bytes reappear in the source checked against the launch. -/
theorem caps (h : bindLaunch v t l xs = some j) :
    j.frame.top0 = v.top0 ∧ j.frame.top1 = v.top1 ∧ j.frame.terminal = v.terminal ∧
    l.src.message = InvocationJoin.message j.frame ∧
    Statement.digest l.src.seed = InvocationJoin.seed j.frame ∧
    ∀ u, (project (v.pair.which u) xs)[blocks u]? =
      some ((standardPlan v.pair u).last (piece j u).tape.used (piece j u).cap) := by
  obtain ⟨good,link,_⟩ := bindLaunch_iff.mp h
  obtain ⟨_,_,msg,key,_⟩ := InvocationJoin.source link
  obtain ⟨a,_,_,rfl,_⟩ := load_iff.mp good
  exact ⟨rfl,rfl,rfl,msg,key,fun u => returned (tapes good u).1⟩

/-- Every physical column read comes from the named packet, not a
separately supplied matrix. Coordinates are local to a 4096-row block. -/
theorem physical (h : loadJob v xs = some j) (u : Bool)
    (k : Fin (blocks u)) (r : Fin height) (c : Fin (width u)) :
    let b := (piece j u).tape
    let d := b.chunk k.val
    let m := b.row u (k.val * height + r.val)
    let i := 4 * (c.val * height + r.val)
    (project (v.pair.which u) xs)[k.val]? =
      some ((standardPlan v.pair u).cell b.used k.val d) ∧
    ∃ w : Word, m[c.val]? = some w ∧ NC4.Raw.check w = true ∧
      (MemoryCells.load m c.val).val = w.toNat ∧
      ∃ l : i+3 < d.size, NC4.Sparse.le w =
        [(d[i]'(by omega)).toBitVec,(d[i+1]'(by omega)).toBitVec,
         (d[i+2]'(by omega)).toBitVec,(d[i+3]'l).toBitVec] := by
  obtain ⟨rd,ok⟩ := tapes h u
  have scanOK := ((tape_iff _ _).mp ok).2 _ k.isLt
  have idx : (k.val*height+r.val)/height = k.val ∧
      (k.val*height+r.val)%height = r.val := by
    have hr : r.val < 4096 := r.isLt
    unfold height
    omega
  refine ⟨(cells rd _ k.isLt).1,?_⟩
  dsimp only [Tape.row]
  rw [idx.1,idx.2]
  exact bytes_at scanOK r c

/-- Join just the active prefixes after the physical checks. -/
def matchCalls (j : Job) :=
  InvocationJoin.matchesRows j.piece.row (j.blake.row false) j.main.used j.blake.used

theorem joined (h : loadJob v xs = some j) (ok : matchCalls j = true) :
    InvocationJoin.check j = true :=
  Bool.and_eq_true_iff.mpr ⟨checked h,ok⟩

theorem geometry (h : loadJob v xs = some j) : Geometry (j.trace (checked h)) 2 :=
  InvocationJoin.geometry_two (checked h)

theorem residual (h : loadJob v xs = some j) (ok : matchCalls j = true)
    (d : NativeMemoryTrials.Draw) :
    d ∈ NativeSampler.Memory.bad (j.trace (checked h)) ↔ InvocationJoin.residual j d :=
  InvocationJoin.bad_iff (joined h ok) d

/-! A single fixed physical book for this pair at all keys. A successful
start, accepted receipt, or a matchCalls result is not required to price
work. The external selection and the dispatched batch must be related
by the caller, independently of the eventual outcome. -/
section Catalog
open InvocationJoin (book seed)
variable {S K W : Type} (i : FixedInputs.Selection W) (p : FixedInputs.Program S K Words)

noncomputable def install (p : FixedInputs.Program S K Words) (j : Job) :=
  { p with book := book j p.book }

theorem stopped (h : loadJob v xs = some j) (k : CPU.Bridge.Worker.Key) :
    let model := FixedInputs.stopped i (install p j)
    let key : Blocks.Request := (seed j.frame,k)
    model.trace key = j.trace (checked h) ∧
    model.test key = NativeMemoryTrials.action (j.trace (checked h)) ∧
    Geometry (model.trace key) 2 :=
  InvocationJoin.installed (FixedInputs.template i (install p j)) p.book (checked h) k

theorem launched (h : bindLaunch v t l xs = some j) (k : CPU.Bridge.Worker.Key) :
    let model := FixedInputs.stopped i (install p j)
    let key : Blocks.Request := (Statement.digest l.src.seed,k)
    model.trace key = j.trace (checked (bindLaunch_iff.mp h).1) ∧
    model.test key = NativeMemoryTrials.action (j.trace (checked (bindLaunch_iff.mp h).1)) ∧
    Geometry (model.trace key) 2 := by
  rw [(caps h).2.2.2.2.1]
  exact stopped i p (bindLaunch_iff.mp h).1 k

/-- Adapter for a recorded job when one actually exists. Only the
configuration is supplied here. The finalizer and scheduler still
require their own recorded events. -/
theorem observed (r : Observed.Job Blocks.Request) (h : bindLaunch v t r.l xs = some j)
    (det : Bool) :
    ∃ w : Fin CPU.workers,
      let c := Physical.config (install p j).book (seed j.frame) w det
      Observed.Job.Linked (FixedInputs.stopped i (install p j)) {r with c := c} := by
  obtain ⟨w,b,slot,s,c⟩ := InvocationJoin.binding
    (FixedInputs.template i (install p j)) p.book (a := j) (bindLaunch_iff.mp h).2.1 det
  exact ⟨w,⟨b.shape,b.positive,b.candidate,b.exhaustion⟩,slot,s,c⟩

end Catalog


/-! Build a single catalog for several starts of this shape, without
overwriting an earlier source by a later one. This check is sufficient:
two uses of a seed may recur, but in this adapter they must have identical
frame and tape data. Occurrence numbers stay in the inputs. No result
status is inspected. Rejecting a catalog supplies no accounting evidence
for omitting any of its attempts. -/
section Many
open InvocationJoin (book seed work)
structure Use where
  anchor : Anchor
  launch : ProbePacket.Launch
  packets : List Packet

def Use.read (t : Observed.Capture) (e : Use) :=
  bindLaunch e.anchor t e.launch e.packets

private def data (j : Job) :=
  ((j.frame.top0,j.frame.top1,j.frame.terminal),(j.frame.mainCap,j.frame.blakeCap),
    (j.main.used,j.main.chunks),(j.blake.used,j.blake.chunks))

private theorem data_inj : Function.Injective data := by
  rintro ⟨⟨_,_,_,_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ ⟨⟨_,_,_,_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
  simp only [data,Prod.mk.injEq,DelegationCells.Job.mk.injEq,
    DelegationCells.Frame.mk.injEq,Tape.mk.injEq]
  tauto

def compatible (x y : Job) : Bool :=
  if seed x.frame = seed y.frame then decide (data x = data y) else true

def consistent : List Job → Bool
  | [] => true
  | a :: as => as.all (compatible a) && consistent as

/-- The list of Use records is in chronological start order. Intervening
starts from other families need not be adjacent to these. -/
def collect (t : Observed.Capture) (es : List Use) : Option (List Job) := do
  let js ← es.mapM (Use.read t)
  if decide ((es.map fun e => e.anchor.start).Pairwise (· < ·)) && consistent js then
    some js
  else none

noncomputable def extend (base : CPU.Bridge.Seed → Physical.Work Words) (js : List Job) :=
  js.foldr book base

private theorem present {js : List Job} (ok : consistent js = true) (mem : j ∈ js)
    (base : CPU.Bridge.Seed → Physical.Work Words) :
    extend base js (seed j.frame) = work j := by
  induction js with
  | nil => contradiction
  | cons x xs ih =>
    rw [consistent,Bool.and_eq_true,List.all_eq_true] at ok
    change book x (extend base xs) (seed j.frame) = work j
    rcases List.mem_cons.mp mem with rfl|m
    · exact ite_eq_left rfl
    by_cases e : seed x.frame = seed j.frame
    · have rel := ok.1 j m
      rw [compatible,ite_eq_left e,decide_eq_true_eq] at rel
      rw [data_inj rel]
      exact ite_eq_left rfl
    · rw [book,ite_eq_right (Ne.symm e)]
      exact ih ok.2 m

variable {es : List Use} {js : List Job} {e : Use} {n : Nat}

private theorem parsed {es : List Use} {js : List Job}
    (h : es.mapM (Use.read t) = some js) :
    List.Forall₂ (fun e j => Use.read t e = some j) es js := by
  induction es generalizing js with
  | nil => simp [List.mapM_nil] at h; subst js; exact .nil
  | cons a es ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      pure,Option.some.injEq] at h
    obtain ⟨x,xh,ys,yh,rfl⟩ := h
    exact .cons xh (ih yh)

theorem collected (h : collect t es = some js) :
    (es.map fun z => z.anchor.start).Pairwise (· < ·) ∧ consistent js = true ∧
    List.Forall₂ (fun z j => Use.read t z = some j) es js := by
  simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at h
  obtain ⟨_,x,⟨y,z⟩,rfl⟩ := h
  exact ⟨y,z,parsed x⟩

theorem catalog {W S K : Type} (i : FixedInputs.Selection W)
    (p : FixedInputs.Program S K Words) (h : collect t es = some js) (atN : es[n]? = some e)
    (k : CPU.Bridge.Worker.Key) :
    ∃ j : Job, ∃ ok : j.check = true, js[n]? = some j ∧ e.read t = some j ∧
      let model := FixedInputs.stopped i {p with book := extend p.book js}
      let key : Blocks.Request := (Statement.digest e.launch.src.seed,k)
      model.trace key = j.trace ok ∧ model.test key = NativeMemoryTrials.action (j.trace ok) ∧
      Geometry (model.trace key) 2 := by
  obtain ⟨_,con,rel⟩ := collected h
  obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp atN
  have z := lt_of_lt_of_eq b rel.length_eq
  have rd := rel.get b z
  rw [List.get_eq_getElem,List.get_eq_getElem] at rd
  have link := bindLaunch_iff.mp rd
  have ok := checked link.1
  have src := present con (List.getElem_mem z) p.book
  refine ⟨_,ok,List.getElem?_eq_getElem z,rd,?_⟩
  exact InvocationJoin.catalog
    (FixedInputs.template i {p with book := extend p.book js})
    (extend p.book js) ok link.2.1 src k

end Many

/-! Bounded callback regressions. Match the Rust send() dimensions
(two chunks per occurrence, last row inactive) and its delegation sequence
1. The repeated job 2 is selected in a second test. These are transport
controls only. Synthetic data here is never a production witness. -/
namespace Controls

def ids : PairId := ⟨⟨19,0⟩,0,1,3⟩
def u : Plan := ⟨ids.batch,0,0,true,2⟩
def b : Plan := ⟨ids.batch,1,1,false,2⟩
def cap (w : Word) : Words := List.replicate 128 w

def bounded (u0 u1 b0 b1 : ByteArray) : Bool :=
  let uc := u.last 8191 (cap 0)
  let bc := b.last 8191 (cap 1)
  let x := u.cell 8191 0 u0
  let y := u.cell 8191 1 u1
  let z := b.cell 8191 0 b0
  let w := b.cell 8191 1 b1
  let packets := [z,x,w,y,bc,uc]
  let shifted := {y with header := u.stamp 8191 0 4097}
  let changed := {y with header := u.stamp 8190 0 4096}
  let short := {w with payload := b1.extract 0 (b1.size - 1)}
  let again := {u with occurrence := 2}
  let retry := again.encode ⟨⟨8191,#[u0,u1]⟩,cap 0⟩
  let all := packets ++ retry
  let second := {ids with main := 2}
  let run := assemble ids u b
  let wire := (packets.map Packet.wire).map splitPacket
  let observed :=
    match run wire with
    | none => false
    | some p =>
      p.main.tape.used == 8191 && p.blake.tape.used == 8191 &&
      p.main.tape.chunks.size == 2 && p.blake.tape.chunks.size == 2 &&
      p.main.cap == cap 0 && p.blake.cap == cap 1
  observed && (run (slice ids all)).isSome &&
    (assemble second again b (slice second all)).isSome &&
    (run all).isNone && (readPair ids packets).isNone &&
    (run [z,x,w,x,bc,uc]).isNone && (run [z,x,w,bc,uc]).isNone &&
    (run [z,y,w,x,bc,uc]).isNone && (run [z,x,w,shifted,bc,uc]).isNone &&
    (run [z,x,w,changed,bc,uc]).isNone && (run [z,x,short,y,bc,uc]).isNone &&
    (run [z,x,w,y,bc]).isNone && (run [z,x,bc,w,y,uc]).isNone &&
    (run [z,x,w,y,uc,uc]).isNone && (run [z,x,w,y,bc,uc,uc]).isNone &&
    (run [z,x,w,y,bc,u.last 8191 (List.replicate 127 0)]).isNone &&
    (run [z,x,w,y,bc,again.last 8191 (cap 0)]).isNone &&
    (assemble {ids with blake := 0} u b packets).isNone

private def blank (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- Repeated payloads are intentional. The index checks concern the
headers, never the values of entries in the memory multisets. -/
def regression (_ : Unit) : Bool :=
  let m := blank u.bytes
  let d := blank b.bytes
  bounded m m d d

theorem sizes : u.bytes = 622592 ∧ b.bytes = 3686400 ∧
    (standardPlan ids true).rows = 16777216 ∧
    (standardPlan ids false).rows = 1048576 ∧
    (u.last 8191 (cap 0)).header.length = 40 := by
  decide +kernel

#guard regression ()

end Controls

#print axioms split_exact
#print axioms split_wire
#print axioms read_iff
#print axioms lengths
#print axioms cells
#print axioms returned
#print axioms unique
#print axioms no_duplicates
#print axioms pair_iff
#print axioms inventory
#print axioms slice_exact
#print axioms start_iff
#print axioms start_unique
#print axioms frame_bytes
#print axioms load_iff
#print axioms bindLaunch_iff
#print axioms checked
#print axioms tapes
#print axioms caps
#print axioms physical
#print axioms joined
#print axioms geometry
#print axioms residual
#print axioms stopped
#print axioms launched
#print axioms observed
#print axioms collected
#print axioms catalog
#print axioms Controls.sizes

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.ChunkEvidence
