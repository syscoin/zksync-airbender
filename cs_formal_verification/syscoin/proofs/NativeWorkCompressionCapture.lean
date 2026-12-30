import NativeWorkCompressionStops
import NativeWorkCompressionOrder
import NativeWorkActionReadback
import NativeWorkMerkleReadback
import NativeWorkConcreteActions
import NativeWorkConcreteBlocks
import NativeWorkQuantumConcreteGate
import NativeWorkReleaseStream
import NativeWorkArchiveReader
import NativeWorkSuffixWire

/-!
FF09 CPU invocation readback at 1a86b32b1099ea76786ff6da7c40691664047dc5.
Companion patch ff09-compression-capture.patch. The new input is a separate
little-endian file from the synchronous standalone native140 verifier test.
It contains neither references supplied by the comparator nor a worker log.

The 38-word header contains B9C1, version 1, stride 72, driver stage,
submitted tape length, component 255 and two 13-word directories.
The final six words hold one error triple per pass. Zero triples denote no returned error. The
indices are copied from the public VerificationError, with no panic text.
Each directory contains status, proof cursor, round-function entries,
completed rows, incoming seed sightings and eight returned seed words.
Status 0 means no pass, 1 Ok, 2 Err and 3 unwind. Stage 0 is before the
plain invocation. Stages 1/3 enter plain/Reader, 2/4 record their exit
and 5 means that the enclosing host test returned normally. Failure before
Reader can leave genuine plain rows and no Reader observations.

Each pass has its own time origin. Each record contains an absolute
zero-based row within the pass, local block number, source site, rounds,
previous counter, live bytes, new low counter, last, CV[8], message[16],
prepared[16], mixed[16], output[8]. The CV is copied before feed-forward.
For a Merkle parent it is the configured IV and the prior digest is a
message half. Neither raw digest copies nor deferred children add rows.
There is no sorting, first-match search or removal of repeated inputs.

The framing parser retains even unknown stages and mismatched counters.
Semantic checks are separate. The two passes never supply each other's
missing rows. The caller must establish origin, completeness of the
recording process, fixture identity, public inputs and execution scope.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionCapture
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf bytes_words words_bytes)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence
open ActionReadback (Data Sample)
open CompressionOrder (Book Move)
open ConcreteBlocks (ordinaryLog as32)
open CompressionStops (Halt)
attribute [local irreducible] Blake.hashes Statement.hash DenseWhir.replay
  CompressionStops.read CompressionOrder.check

abbrev Bytes := List Byte
abbrev Records := List Words

def num (ws : Words) (i : Nat) := (atWord ws i).toNat
def slice (ws : Words) (i n : Nat) := (ws.drop i).take n
def lanes (ws : Words) (i n : Nat) := ((slice ws i n).map as32).toArray

structure Journal where
  header : Words
  plain : Records
  reader : Records

def signature (h : Words) : Bool :=
  h.length == 38 && num h 0 == 0x31433942 && num h 1 == 1 &&
  num h 2 == 72 && num h 5 == 255

def Fixed (rs : Records) : Prop := ∀ r ∈ rs, r.length = 72

structure Framed (j : Journal) : Prop where
  header : signature j.header = true
  plainCount : j.plain.length = num j.header 9
  readerCount : j.reader.length = num j.header 22
  plainRows : Fixed j.plain
  readerRows : Fixed j.reader

def Journal.words (j : Journal) := j.header ++ (j.plain.flatten ++ j.reader.flatten)
def Journal.bytes (j : Journal) := bytesOf j.words

/-- Tail recursive, without allocating from a declared count. A short
record is rejected before the next iteration. -/
def scan : Nat → Words → Records → Option (Records × Words)
  | 0,ws,acc => some (acc.reverse,ws)
  | n+1,ws,acc =>
    let r := ws.take 72
    if r.length = 72 then scan n (ws.drop 72) (r::acc) else none

variable {n : Nat} {ws tail : Words} {rs acc : Records} {j : Journal} {bs : Bytes}

theorem scan_sound (ok : scan n ws acc = some (rs,tail)) :
    ∃ xs : Records, xs.length = n ∧ Fixed xs ∧
      ws = xs.flatten ++ tail ∧ rs = acc.reverse ++ xs := by
  induction n generalizing ws acc with
  | zero =>
    change some (acc.reverse,ws) = some (rs,tail) at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨[],rfl,by simp [Fixed],rfl,(List.append_nil _).symm⟩
  | succ n ih =>
    simp only [scan] at ok
    split at ok <;> try contradiction
    rename_i len
    obtain ⟨xs,count,fixed,cut,order⟩ := ih ok
    refine ⟨ws.take 72 :: xs,by rw [List.length_cons,count],?_,?_,?_⟩
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact len
      · exact fixed r rest
    · rw [List.flatten_cons,List.append_assoc,← cut,List.take_append_drop]
    · rw [order,List.reverse_cons,List.append_assoc]
      all_goals rfl

theorem scan_complete (good : Fixed rs) (rest : Words) (a : Records) :
    scan rs.length (rs.flatten ++ rest) a = some (a.reverse ++ rs,rest) := by
  induction rs generalizing a with
  | nil => simp [scan]
  | cons r rs ih =>
    have len := good r (by simp)
    have tailOK : Fixed rs := fun w mem => good w (List.mem_cons_of_mem _ mem)
    rw [List.length_cons,List.flatten_cons,List.append_assoc,scan]
    simp only [List.take_left' len,List.drop_left' len,len,↓reduceIte,ih tailOK,
      List.reverse_cons,List.append_assoc,List.singleton_append]

def parse (w : Words) : Option Journal := do
  let h := w.take 38
  guard (signature h)
  let (xs,rest) ← scan (num h 9) (w.drop 38) []
  let (ys,last) ← scan (num h 22) rest []
  guard last.isEmpty
  return ⟨h,xs,ys⟩

theorem head_size {h : Words} (ok : signature h = true) : h.length = 38 := by
  simp only [signature,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1.1.1.1

theorem parse_sound (ok : parse ws = some j) : Framed j ∧ ws = j.words := by
  simp only [parse,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,header,⟨xs,rest⟩,plain,⟨ys,last⟩,reader,_,eof,out⟩ := ok
  split at header <;> try contradiction
  rename_i valid
  split at eof <;> try contradiction
  rename_i ended
  have empty := List.isEmpty_iff.mp ended
  change last = [] at empty
  subst last
  cases out
  obtain ⟨us,sizeA,rowsA,cutA,rfl⟩ := scan_sound plain
  obtain ⟨vs,sizeB,rowsB,cutB,rfl⟩ := scan_sound reader
  rw [List.append_nil] at cutB
  refine ⟨⟨valid,sizeA,sizeB,rowsA,rowsB⟩,?_⟩
  change ws = ws.take 38 ++ (xs.flatten ++ ys.flatten)
  rw [← cutB,← cutA,List.take_append_drop]

theorem parse_complete (h : Framed j) : parse j.words = some j := by
  have len := head_size h.header
  have a := scan_complete h.plainRows j.reader.flatten []
  have b := scan_complete h.readerRows [] []
  rw [List.append_nil] at b
  simp only [parse,Journal.words,List.take_left' len,List.drop_left' len,h.header,
    guard,↓reduceIte,pure,Bind.bind,Option.bind_some,← h.plainCount,← h.readerCount,a,b,
    List.isEmpty_nil,List.reverse_nil,List.nil_append]


def decode (raw : Bytes) : Option Journal := do
  let w ← ReleaseStream.le32 raw
  parse w

def decodeFile (raw : ByteArray) := decode (ArchiveReader.bytes raw)

theorem decode_iff : decode bs = some j ↔ Framed j ∧ bs = j.bytes := by
  simp only [decode,ReleaseStream.le32_eq,Bind.bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨w,read,ok⟩
    obtain ⟨h,rfl⟩ := parse_sound ok
    exact ⟨h,(bytes_words read).symm⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,words_bytes _,parse_complete h⟩

theorem file_iff {b : ByteArray} :
    decodeFile b = some j ↔ Framed j ∧ b = SuffixWire.toArray j.bytes := by
  rw [decodeFile,decode_iff]
  constructor
  · rintro ⟨h,eq⟩
    exact ⟨h,by rw [← eq,SuffixWire.toArray_bytes]⟩
  · rintro ⟨h,rfl⟩
    exact ⟨h,SuffixWire.bytes_toArray _⟩

theorem fixed_size (h : Fixed rs) : rs.flatten.length = 72 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have len := h r (by simp)
    rw [List.flatten_cons,List.length_append,len,ih (fun x m => h x (List.mem_cons_of_mem _ m)),
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem byte_width (xs : Words) : (bytesOf xs).length = xs.length * 4 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (NC4.Sparse.le x ++ bytesOf xs).length = _
    rw [List.length_append,ih,List.length_cons,show (NC4.Sparse.le x).length = 4 from rfl]
    omega

theorem exact_size (ok : decode bs = some j) :
    bs.length = 152 + 288 * (j.plain.length + j.reader.length) := by
  obtain ⟨h,rfl⟩ := decode_iff.mp ok
  rw [Journal.bytes,byte_width,Journal.words,List.length_append,List.length_append,
    head_size h.header,fixed_size h.plainRows,fixed_size h.readerRows]
  omega

theorem recorded_size (ok : decode bs = some j) (p : j.plain.length = 13697)
    (r : j.reader.length = 13697) : bs.length = 7889624 := by
  rw [exact_size ok,p,r]


/-- The selected pass determines the absolute file offset. -/
inductive Pass where
  | plain | reader
  deriving DecidableEq

def records (j : Journal) : Pass → Records
  | .plain => j.plain
  | .reader => j.reader

def directory : Pass → Nat
  | .plain => 6
  | .reader => 19

def offset (j : Journal) : Pass → Nat
  | .plain => 38
  | .reader => 38 + 72 * j.plain.length

theorem separated (i k : Nat) (inside : i < j.plain.length) :
    offset j .plain + 72*i + 72 ≤ offset j .reader + 72*k := by
  simp only [offset]
  omega

theorem records_fixed (h : Framed j) (p : Pass) : Fixed (records j p) := by
  cases p
  · exact h.plainRows
  · exact h.readerRows

theorem split_at_pass (h : Framed j) (p : Pass) :
    ∃ suffix, j.words.drop (offset j p) = (records j p).flatten ++ suffix := by
  have len := head_size h.header
  cases p with
  | plain =>
    refine ⟨j.reader.flatten,?_⟩
    rw [Journal.words,offset,List.drop_left' len,records]
  | reader =>
    refine ⟨[],?_⟩
    rw [Journal.words,offset,← List.drop_drop,List.drop_left' len,
      List.drop_left' (fixed_size h.plainRows),records,List.append_nil]

theorem row_slice (h : Framed j) (p : Pass) (pre post : Records) (r : Words)
    (pos : records j p = pre ++ r::post) :
    slice j.words (offset j p + 72*pre.length) 72 = r := by
  have good := records_fixed h p
  rw [pos] at good
  have left : Fixed pre := fun x mem => good x (List.mem_append.mpr (.inl mem))
  have len := good r (by simp)
  obtain ⟨suffix,cut⟩ := split_at_pass h p
  rw [slice,← List.drop_drop,cut,pos,List.flatten_append,List.flatten_cons,
    List.append_assoc,List.drop_left' (fixed_size left),List.append_assoc,List.take_left' len]

theorem occurrence (ok : decode bs = some j) (p : Pass) (i : Nat) (r : Words)
    (hit : (records j p)[i]? = some r) :
    ReleaseStream.le32 bs = some j.words ∧ r.length = 72 ∧
    slice j.words (offset j p + 72*i) 72 = r := by
  obtain ⟨h,eq⟩ := decode_iff.mp ok
  refine ⟨?_,records_fixed h p r (List.mem_iff_getElem?.mpr ⟨i,hit⟩),?_⟩
  · rw [eq,Journal.bytes,ReleaseStream.le32_eq,words_bytes]
  · obtain ⟨l,eqAt⟩ := List.getElem?_eq_some_iff.mp hit
    have split : records j p = (records j p).take i ++ r :: (records j p).drop (i+1) := by
      have cut := (List.take_append_drop i (records j p)).symm
      rw [List.drop_eq_getElem_cons l,eqAt] at cut
      exact cut
    have takeLen : ((records j p).take i).length = i := by
      rw [List.length_take,Nat.min_eq_left (show i ≤ (records j p).length from Nat.le_of_lt l)]
    simpa only [takeLen] using row_slice h p _ _ _ split

/-! Every argument below is selected from the supplied record. The
one CV field supplies the address lanes and the typed pre-state.
The actual prepared and mixed vectors are separate fields. -/

def sample (r : Words) : Sample :=
  ⟨num r 0,num r 1,num r 5 / 4,num r 6,
    (slice r 8 8).map BitVec.toNat,(slice r 16 16).map BitVec.toNat,
    num r 6,num r 7 == 1,lanes r 8 8,lanes r 32 16,lanes r 48 16,lanes r 64 8⟩

def samples (j : Journal) (p : Pass) := (records j p).map sample
def site (r : Words) := num r 2
def sites (j : Journal) (p : Pass) := (records j p).map site

def valid (r : Words) : Bool :=
  decide (r.length = 72 ∧ 1 ≤ site r ∧ site r ≤ 7 ∧ num r 3 = 10 ∧
    num r 4 = 64 * num r 1 ∧ num r 5 ≤ 64 ∧ num r 5 % 4 = 0 ∧
    num r 6 = num r 4 + num r 5 ∧ num r 7 ≤ 1 ∧
    (num r 7 = 0 → num r 5 = 64))

theorem controls {r : Words} (h : valid r = true) :
    num r 3 = 10 ∧ num r 5 = 4 * (sample r).liveWords ∧
    (sample r).lowCounter = 64 * (sample r).blockNo + num r 5 ∧
    ((sample r).last = true ↔ num r 7 = 1) ∧
    ((sample r).last = false → num r 5 = 64) := by
  unfold valid at h
  obtain ⟨_,_,_,ten,prev,_,aligned,ctr,flag,nonlast⟩ := of_decide_eq_true h
  refine ⟨ten,?_,?_,?_,?_⟩
  · change num r 5 = 4 * (num r 5 / 4)
    omega
  · change num r 6 = 64 * num r 1 + num r 5
    rw [ctr,prev]
  · exact beq_iff_eq
  · intro last
    change (num r 7 == 1) = false at last
    have ne := beq_eq_false_iff_ne.mp last
    exact nonlast (by omega)

theorem lane_sizes {r : Words} (len : r.length = 72) :
    (sample r).chaining.length = 8 ∧ (sample r).message.length = 16 ∧
    (sample r).cv.size = 8 ∧ (sample r).input.size = 16 ∧
    (sample r).mixed.size = 16 ∧ (sample r).output.size = 8 := by
  simp only [sample,lanes,slice,List.size_toArray,List.length_map,List.length_take,
    List.length_drop,len]
  all_goals decide

/-- Can also be run on a failed plain pass with no request file.
All three predictions depend only on the submitted physical arguments.
No success or provenance follows from this test. -/
def recomputed (r : Words) :=
  ConcreteBlocks.evaluate (lanes r 8 8) (ConcreteGate.at32 (lanes r 16 16))
    (num r 6) (num r 7 == 1)

def localCheck (r : Words) : Bool :=
  let s := recomputed r
  valid r && decide ((sample r).input = s.input ∧ (sample r).mixed = s.mixed ∧
    (sample r).output = s.output)

theorem local_sound {r : Words} (ok : localCheck r = true) :
    valid r = true ∧ (sample r).input = (recomputed r).input ∧
    (sample r).mixed = (recomputed r).mixed ∧ (sample r).output = (recomputed r).output := by
  simpa only [localCheck,Bool.and_eq_true,decide_eq_true_eq] using ok

def status (j : Journal) (p : Pass) := num j.header (directory p)
def used (j : Journal) (p : Pass) := num j.header (directory p + 1)
def entered (j : Journal) (p : Pass) := num j.header (directory p + 2)
def sightings (j : Journal) (p : Pass) := num j.header (directory p + 4)
def seed (j : Journal) (p : Pass) := lanes j.header (directory p + 5) 8
def stage (j : Journal) := num j.header 3
def submitted (j : Journal) := num j.header 4

/-- Each triple has an explicit variant code and the two numeric slots
of the host error. GKR failures (5 through 12) are observable but have
no stopped reference in this reader. A panic has no typed error. -/
abbrev ErrorFields := Nat × Nat × Nat

def errorFields (j : Journal) (p : Pass) : ErrorFields :=
  let i := if p = .plain then 32 else 35
  (num j.header i,num j.header (i+1),num j.header (i+2))

/-- The Merkle loop passes perm[j] to the error constructor. Agreement
checks the stored folded values after the batch and passes j itself.
The sumcheck index starts again at zero in each new round. -/
def expectedError : CompressionStops.Site → ErrorFields
  | .endpoint _ fold => (1,fold,0)
  | .merkle _ _ q => (2,q.input,0)
  | .agreement _ sorted _ => (3,sorted,0)
  | .constraint _ => (4,0,0)
  | .eof .. | .unknown .. => (0,0,0)

/-- Consecutive rows within an unfinished compression chain must link.
Allow a failed pass to end before its next block. The first local index
is zero. Which seed belongs at each reset needs the separate replay. -/
def adjacent (r s : Words) : Bool :=
  if num r 7 = 0 then
    decide (num s 1 = num r 1 + 1 ∧ site s = site r ∧
      (sample s).cv = (sample r).output ∧ num s 4 = num r 6)
  else num s 1 == 0

def links (xs : Records) : Bool :=
  (match xs with
    | [] => true
    | r::_ => num r 1 == 0) &&
  ((xs.zip xs.tail).all fun t => adjacent t.1 t.2)

/-- The entry count comes from the two round functions, independently
of insertion after feed-forward. Unknown sites or reduced calls fail. -/
def selfCheck (j : Journal) (p : Pass) : Bool :=
  decide (1 ≤ status j p ∧ status j p ≤ 3 ∧ used j p ≤ submitted j ∧
    entered j p = (records j p).length ∧ 0 < entered j p) &&
    (records j p).all localCheck &&
    ((records j p).zipIdx.all fun a => num a.1 0 == a.2) && links (records j p)

theorem self_sound (p : Pass) (ok : selfCheck j p = true) :
    entered j p = (records j p).length ∧ 0 < entered j p ∧
    ∀ i r, (records j p)[i]? = some r →
      num r 0 = i ∧ valid r = true ∧
      (sample r).input = (recomputed r).input ∧
      (sample r).mixed = (recomputed r).mixed ∧ (sample r).output = (recomputed r).output := by
  simp only [selfCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,_,_,count,nonzero⟩,checked⟩,order⟩,_⟩ := ok
  refine ⟨count,nonzero,?_⟩
  intro i r hit
  have member : (r,i) ∈ (records j p).zipIdx := by
    apply List.mem_iff_getElem?.mpr
    refine ⟨i,?_⟩
    rw [List.getElem?_zipIdx,hit]
    all_goals simp
  exact ⟨beq_iff_eq.mp (List.all_eq_true.mp order _ member),
    local_sound (List.all_eq_true.mp checked _ (List.mem_iff_getElem?.mpr ⟨i,hit⟩))⟩

theorem consecutive (p : Pass) (ok : selfCheck j p = true) {i : Nat} {r s : Words}
    (left : (records j p)[i]? = some r) (right : (records j p)[i+1]? = some s) :
    (num r 7 = 0 → num s 1 = num r 1 + 1 ∧ site s = site r ∧
      (sample s).cv = (sample r).output ∧ num s 4 = num r 6) ∧
    (num r 7 ≠ 0 → num s 1 = 0) := by
  have linked : links (records j p) = true := (Bool.and_eq_true_iff.mp ok).2
  have pairs := (Bool.and_eq_true_iff.mp linked).2
  have tailAt : (records j p).tail[i]? = some s := by
    cases hx : records j p with
    | nil => simp [hx] at right
    | cons x xs =>
      rw [hx,List.getElem?_cons_succ] at right
      exact right
  have hit := CompressionOrder.zipped left tailAt
  have mem := List.mem_iff_getElem?.mpr ⟨i,hit⟩
  have okPair : adjacent r s = true := List.all_eq_true.mp pairs _ mem
  constructor
  · intro h
    simpa only [adjacent,h,↓reduceIte,decide_eq_true_eq] using okPair
  · intro h
    simpa only [adjacent,h,↓reduceIte,beq_iff_eq] using okPair

/-! Source sites. 1 initial GKR, 2 commitment, 3 draw/advance,
4 nonce verification, 5 leaf, 6 current node on left, 7 on right.
The site tags come from the call sites. A comparison checks them
against the pinned schedule separately from all Sample fields. -/

def leaf (data : Words) := List.replicate (ordinaryLog data).length 5
def direction (e : MerkleReadback.Edge) : Nat := if e.node.index % 2 = 0 then 6 else 7
def parents (xs : List MerkleReadback.Edge) :=
  xs.flatMap fun e => List.replicate e.rows.length (direction e)

def siteOf : ConcreteActions.Event → Nat
  | .fresh _ => 3
  | .commit .. => 2
  | .work .. => 4

def turn (reads : Words) (base : Nat) : Move → List Nat
  | .tx e =>
    List.replicate e.rows.length (siteOf e) ++
      List.replicate (CompressionOrder.workRows e).length 4 ++
      List.replicate (CompressionOrder.moreRows reads base e).length 3
  | .auth v => leaf v.data ++ parents v.nodes

def plan (reads : Words) : Nat → List Move → List Nat
  | _,[] => []
  | base,m::ms => turn reads base m ++ plan reads (base+m.width) ms

def lastSites : MerkleReadback.Attempt → List Nat
  | .guardFailed => []
  | .cacheFailed xs => leaf xs
  | .followed xs walk => leaf xs ++ parents walk.nodes

def stopSites (d : Halt) :=
  match d.partialAuth with
  | none => []
  | some (_,_,a) => lastSites a

def bookSites (b : CompressionOrder.Book) :=
  List.replicate (ordinaryLog b.incoming).length 1 ++ plan b.reads 0 b.moves

def stoppedSites (x : Data) (v : View) (ms : List Move) (d : Halt) :=
  List.replicate (ordinaryLog (CompressionStops.incoming x v)).length 1 ++
    plan x.reads 0 ms ++ stopSites d

theorem parents_length (xs : List MerkleReadback.Edge) :
    (parents xs).length = (MerkleReadback.internal xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [parents,MerkleReadback.internal,List.flatMap_cons,List.length_append,
      List.length_replicate] at ih ⊢
    rw [ih]

theorem turn_length (reads : Words) (base : Nat) (m : Move) :
    (turn reads base m).length = (Move.rows reads base m).length := by
  cases m <;> simp only [turn,Move.rows,leaf,MerkleReadback.Visit.rows,
    List.length_append,List.length_replicate,parents_length]

theorem plan_length (reads : Words) (base : Nat) (ms : List Move) :
    (plan reads base ms).length = (CompressionOrder.blocks reads base ms).length := by
  induction ms generalizing base with
  | nil => rfl
  | cons m ms ih =>
    rw [plan,CompressionOrder.blocks,List.length_append,List.length_append,turn_length,ih]

theorem book_sites_size (b : CompressionOrder.Book) : (bookSites b).length = b.rows.length := by
  rw [bookSites,Book.rows,List.length_append,List.length_append,List.length_replicate,plan_length]

theorem last_sites_size (a : MerkleReadback.Attempt) :
    (lastSites a).length = a.rows.length := by
  cases a with
  | guardFailed => rfl
  | cacheFailed _ =>
    simp only [lastSites,MerkleReadback.Attempt.rows,leaf,List.length_replicate]
  | followed _ _ =>
    simp only [lastSites,MerkleReadback.Attempt.rows,leaf,List.length_replicate,
      List.length_append,parents_length]

theorem stop_sites_size (d : Halt) : (stopSites d).length = d.rows.length := by
  unfold stopSites Halt.rows
  cases d.partialAuth with
  | none => rfl
  | some p => obtain ⟨_,_,a⟩ := p; exact last_sites_size a

theorem stopped_sites_size (x : Data) (v : View) (ms : List Move) (d : Halt) :
    (stoppedSites x v ms d).length = (CompressionStops.rows x v ms d).length := by
  simp only [stoppedSites,CompressionStops.rows,List.length_append,List.length_replicate,
    plan_length,stop_sites_size]

/-- This is the actual returned initial seed field in the directory.
Compare all eight words to the output for the registered input. -/
def expectedSeed (input : Words) :=
  ConcreteBlocks.finish WorkQuantum.initial (ordinaryLog input)

theorem expected_seed (input : Words) :
    ConcreteBlocks.asSeed (expectedSeed input) = Blake.hashes.hash input :=
  ConcreteBlocks.ordinary_eq input

def agrees (j : Journal) (p : Pass) (input : Words) (tags : List Nat)
    (result cursor : Nat) (err : ErrorFields) : Bool :=
  selfCheck j p && decide (status j p = result ∧ errorFields j p = err ∧ used j p = cursor ∧
    sightings j p = 1 ∧ seed j p = expectedSeed input ∧ sites j p = tags)

def completePass (j : Journal) (p : Pass) (b : CompressionOrder.Book) : Bool :=
  agrees j p b.incoming (bookSites b) 1 (submitted j) (0,0,0) &&
    CompressionOrder.compare b (samples j p)

/-- Only the successful books have an existing compare function.
Use its very same numbering and packing also at a stop. -/
def packed (entries : List ConcreteBlocks.Entry) :=
  entries.zipIdx.map fun q => ActionReadback.pack q.2 q.1 q.1.states

theorem original (b : CompressionOrder.Book) : packed b.rows = CompressionOrder.samples b := rfl

def stopCode : CompressionStops.Site → Nat
  | .eof .. => 3
  | .unknown .. => 0
  | _ => 2

def stoppedPass (j : Journal) (x : Data) (v : View) (ms : List Move) (d : Halt) : Bool :=
  agrees j .plain (CompressionStops.incoming x v) (stoppedSites x v ms d)
    (stopCode d.site) d.state.c.pos (expectedError d.site) &&
    decide (samples j .plain = packed (CompressionStops.rows x v ms d))

def absent (j : Journal) (p : Pass) : Bool :=
  decide (status j p = 0 ∧ used j p = 0 ∧ entered j p = 0 ∧
    records j p = [] ∧ sightings j p = 0 ∧ seed j p = Array.replicate 8 0 ∧
    errorFields j p = (0,0,0))

def both (j : Journal) (x : Data) (b : CompressionOrder.Book) : Bool :=
  stage j == 5 && submitted j == x.proof.length &&
    completePass j .plain b && completePass j .reader b

def early (j : Journal) (x : Data) (v : View) (ms : List Move) (d : Halt) : Bool :=
  stage j == 2 && submitted j == x.proof.length && d.site.known &&
    absent j .reader && stoppedPass j x v ms d

/-- A position-addressed result. The record and tag at an occurrence
are fetched by index, even for identical messages and identical outputs. -/
structure Corresponds (j : Journal) (p : Pass) (input : Words) (tags : List Nat)
    (result cursor : Nat) (err : ErrorFields) (entries : List ConcreteBlocks.Entry) : Prop where
  outcome : status j p = result
  reason : errorFields j p = err
  position : used j p = cursor
  seen : sightings j p = 1
  initial : seed j p = expectedSeed input
  chronology : sites j p = tags
  calls : entered j p = entries.length
  consumed : (records j p).length = entries.length
  row : ∀ i e, entries[i]? = some e →
    ∃ r, (records j p)[i]? = some r ∧ num r 0 = i ∧ tags[i]? = some (site r) ∧
      valid r = true ∧ sample r = ActionReadback.pack i e (ConcreteBlocks.execute e.address)

theorem mapped_record {p : Pass} {i : Nat} {a : Sample}
    (hit : (samples j p)[i]? = some a) :
    ∃ r, (records j p)[i]? = some r ∧ sample r = a := by
  rw [samples,List.getElem?_map] at hit
  exact Option.map_eq_some_iff.mp hit

theorem corresponds {p : Pass} {input : Words} {tags : List Nat}
    {result cursor : Nat} {err : ErrorFields} {entries : List ConcreteBlocks.Entry}
    (h : agrees j p input tags result cursor err = true)
    (count : (samples j p).length = entries.length)
    (indexed : ∀ i e, entries[i]? = some e →
      (samples j p)[i]? = some (ActionReadback.pack i e (ConcreteBlocks.execute e.address))) :
    Corresponds j p input tags result cursor err entries := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨localOK,outcome,why,pos,sightingsOK,init,order⟩ := h
  obtain ⟨calls,_,checked⟩ := self_sound p localOK
  rw [samples,List.length_map] at count
  refine ⟨outcome,why,pos,sightingsOK,init,order,calls.trans count,count,?_⟩
  intro i e hit
  obtain ⟨r,atR,eq⟩ := mapped_record (indexed i e hit)
  obtain ⟨ordinal,ok,_⟩ := checked i r atR
  refine ⟨r,atR,ordinal,?_,ok,eq⟩
  rw [← order,sites,List.getElem?_map,atR]
  all_goals rfl

theorem complete_rows {p : Pass} {b : CompressionOrder.Book} (ok : completePass j p b = true) :
    Corresponds j p b.incoming (bookSites b) 1 (submitted j) (0,0,0) b.rows := by
  obtain ⟨head,comparison⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨count,indexed⟩ := CompressionOrder.compare_sound b (samples j p) comparison
  exact corresponds head count indexed

theorem stopped_rows {x : Data} {v : View} {ms : List Move} {d : Halt}
    (ok : stoppedPass j x v ms d = true) :
    Corresponds j .plain (CompressionStops.incoming x v) (stoppedSites x v ms d)
      (stopCode d.site) d.state.c.pos (expectedError d.site) (CompressionStops.rows x v ms d) := by
  unfold stoppedPass at ok
  obtain ⟨head,comp⟩ := Bool.and_eq_true_iff.mp ok
  have eq := of_decide_eq_true comp
  apply corresponds head
  · rw [eq,packed]
    simp
  · intro i e hit
    have mem := List.mem_iff_getElem?.mpr ⟨i,hit⟩
    rw [eq,packed,CompressionStops.replay_rows x v ms d mem,
      List.getElem?_map,List.getElem?_zipIdx,hit]
    all_goals simp

theorem Corresponds.address {p : Pass} {input : Words} {tags : List Nat}
    {result cursor : Nat} {err : ErrorFields} {entries : List ConcreteBlocks.Entry}
    (h : Corresponds j p input tags result cursor err entries) (decoded : decode bs = some j)
    {i : Nat} {e : ConcreteBlocks.Entry} (hit : entries[i]? = some e) :
    let r := slice j.words (offset j p + 72*i) 72
    ReleaseStream.le32 bs = some j.words ∧ r.length = 72 ∧
      num r 0 = i ∧ tags[i]? = some (site r) ∧ num r 3 = 10 ∧
      sample r = ActionReadback.pack i e (ConcreteBlocks.execute e.address) := by
  obtain ⟨r,atR,ordinal,tag,ok,eq⟩ := h.row i e hit
  obtain ⟨read,len,cut⟩ := occurrence decoded p i r atR
  dsimp only
  rw [cut]
  exact ⟨read,len,ordinal,tag,(controls ok).1,eq⟩

/-! The driver can reach a complete match only through the original
CompressionStops reader. A panic in a post-check is not a completed
host verification. A plain verifier rejection can never count as a
recorded second pass. -/
inductive Verdict where
  | bothMatched | plainStopped | mismatch | unresolved
  deriving DecidableEq

def classify (x : Data) (j : Journal) : CompressionStops.Verdict → Verdict
  | .complete b =>
    if both j x b then .bothMatched
    else if stage j == 5 then .mismatch else .unresolved
  | .rejected v ms d =>
    if early j x v ms d then .plainStopped
    else if stage j == 2 || stage j == 5 then .mismatch else .unresolved
  | _ => .unresolved

def assess (x : Data) (j : Journal) := classify x j (CompressionStops.read x)

def check (x : Data) (raw : Bytes) : Verdict :=
  match decode raw with
  | none => .unresolved
  | some journal => assess x journal

theorem success_iff (x : Data) (a : Journal) :
    assess x a = .bothMatched ↔
      ∃ b, CompressionStops.read x = .complete b ∧ both a x b = true := by
  unfold assess
  generalize CompressionStops.read x = result
  constructor
  · intro h
    cases result with
    | unavailable _ => simp [classify] at h
    | unresolved _ _ _ => simp [classify] at h
    | rejected _ _ _ =>
      simp only [classify] at h
      split at h
      · contradiction
      · split at h <;> contradiction
    | complete b =>
      simp only [classify] at h
      split at h
      · exact ⟨b,rfl,by assumption⟩
      · split at h <;> contradiction
  · rintro ⟨b,rfl,ok⟩
    simp only [classify,ok,↓reduceIte]

theorem stop_iff (x : Data) (a : Journal) :
    assess x a = .plainStopped ↔
      ∃ v ms d, CompressionStops.read x = .rejected v ms d ∧ early a x v ms d = true := by
  unfold assess
  generalize CompressionStops.read x = result
  constructor
  · intro h
    cases result with
    | unavailable _ => simp [classify] at h
    | unresolved _ _ _ => simp [classify] at h
    | complete _ =>
      simp only [classify] at h
      split at h
      · contradiction
      · split at h <;> contradiction
    | rejected v ms d =>
      simp only [classify] at h
      split at h
      · exact ⟨v,ms,d,rfl,by assumption⟩
      · split at h <;> contradiction
  · rintro ⟨v,ms,d,rfl,ok⟩
    simp only [classify,ok,↓reduceIte]

theorem before_plain (x : Data) (h : stage j = 0) :
    assess x j = .unresolved := by
  unfold assess
  cases CompressionStops.read x <;> simp [classify,both,early,h]

theorem after_reader_failure (x : Data) (h : stage j = 4) :
    assess x j = .unresolved := by
  unfold assess
  cases CompressionStops.read x <;> simp [classify,both,early,h]

/-- End-to-end success on the supplied bytes requires two separate
observations. There is one logical book. -/
theorem accepted {x : Data} (ok : check x bs = .bothMatched) :
    ∃ a b, decode bs = some a ∧ Framed a ∧ bs = a.bytes ∧
      CompressionStops.read x = .complete b ∧
      (∃ p es, ActionReadback.Bound x p es ∧ CompressionOrder.check x p = some b) ∧
      stage a = 5 ∧ submitted a = x.proof.length ∧
      ∀ p, Corresponds a p b.incoming (bookSites b) 1 x.proof.length (0,0,0) b.rows := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i a dec
  obtain ⟨frame,eq⟩ := decode_iff.mp dec
  obtain ⟨b,read,h⟩ := (success_iff x a).mp ok
  simp only [both,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨st,len⟩,pl⟩,rd⟩ := h
  refine ⟨a,b,dec,frame,eq,read,CompressionStops.complete_sound read,st,len,?_⟩
  intro p
  rw [← len]
  cases p
  · exact complete_rows pl
  · exact complete_rows rd

theorem rejected {x : Data} (ok : check x bs = .plainStopped) :
    ∃ a v ms d, decode bs = some a ∧ Framed a ∧ bs = a.bytes ∧
      CompressionStops.read x = .rejected v ms d ∧
      CompressionStops.Cut v x ms d ∧ d.site.known = true ∧
      stage a = 2 ∧ submitted a = x.proof.length ∧
      status a .reader = 0 ∧ entered a .reader = 0 ∧ a.reader = [] ∧
      Corresponds a .plain (CompressionStops.incoming x v) (stoppedSites x v ms d)
        (stopCode d.site) d.state.c.pos (expectedError d.site) (CompressionStops.rows x v ms d) := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i a dec
  obtain ⟨frame,eq⟩ := decode_iff.mp dec
  obtain ⟨v,ms,d,read,h⟩ := (stop_iff x a).mp ok
  obtain ⟨_,_,_,cut,_⟩ := CompressionStops.rejection read
  simp only [early,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨st,len⟩,known⟩,missing⟩,pl⟩ := h
  unfold absent at missing
  obtain ⟨noneSeen,_,noCalls,noRows,_⟩ := of_decide_eq_true missing
  exact ⟨a,v,ms,d,dec,frame,eq,read,cut,known,st,len,noneSeen,noCalls,noRows,stopped_rows pl⟩

/-- Under the existing full worker evidence the very same book is
selected, including its original jobs, ticks and discarded observations.
A positive physical comparison is still needed. -/
theorem with_worker {x : Data} {wire : ActionReadback.Bytes} {y : ActionReadback.Result}
    {es : List ConcreteActions.Event} {os : List Observed.Observation}
    (ev : ActionReadback.Evidence x wire y es os) (ok : check x bs = .bothMatched) :
    ∃ a b, decode bs = some a ∧ CompressionOrder.Verified x wire y es os b ∧
      ∀ p, Corresponds a p b.incoming (bookSites b) 1 x.proof.length (0,0,0) b.rows ∧
        ConcreteBlocks.asSeed (seed a p) = DenseGkr.incoming y.plan.view x.challenges := by
  obtain ⟨a,b,dec,_,_,read,_,_,_,passes⟩ := accepted ok
  obtain ⟨c,same,verified⟩ := CompressionStops.full ev
  have eq : b = c := CompressionStops.Verdict.complete.inj (read.symm.trans same)
  subst c
  refine ⟨a,b,dec,verified,?_⟩
  intro p
  refine ⟨passes p,?_⟩
  rw [(passes p).initial,(CompressionOrder.initial_message verified).1]
  all_goals rfl

theorem stage_two_no_second_pass {x : Data} (ok : check x bs = .plainStopped)
    (seen : decode bs = some j) :
    status j .reader = 0 ∧ entered j .reader = 0 ∧ j.reader = [] := by
  obtain ⟨a,_,_,_,dec,_,_,_,_,_,_,_,no,zero,empty,_⟩ := rejected ok
  have eq : a = j := Option.some.inj (dec.symm.trans seen)
  subst a
  exact ⟨no,zero,empty⟩

/-! Original attempt indexing. Use none for an unavailable or unsealed
channel. Keep the entire external record (including incomplete files)
in the caller's payload. No filtering by the result of a decode. -/

structure Attempt (α : Type) where
  source : α
  reference : Option ActionReadback.Raw
  sealedBytes : Option Bytes

variable {α : Type}

def outcome (t : Attempt α) : Verdict :=
  match t.sealedBytes with
  | none => .unresolved
  | some raw =>
    match t.reference.bind ActionReadback.unpack with
    | none => .unresolved
    | some x => check x raw

def history (xs : List (Attempt α)) := xs.map fun t => (t,outcome t)

theorem retained (xs : List (Attempt α)) :
    (history xs).map Prod.fst = xs ∧ (history xs).length = xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    change (t :: (history ts).map Prod.fst = t :: ts) ∧
      (history ts).length + 1 = ts.length + 1
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem at_ordinal {xs : List (Attempt α)} {t : Attempt α} {i : Nat}
    (hit : xs[i]? = some t) : (history xs)[i]? = some (t,outcome t) := by
  rw [history,List.getElem?_map,hit]
  all_goals rfl

theorem available {t : Attempt α} (ok : outcome t ≠ .unresolved) :
    ∃ raw, ∃ (x : Data), ∃ a, t.sealedBytes = some raw ∧
      t.reference = some (x.map bytesOf) ∧ decode raw = some a ∧
      Framed a ∧ raw = a.bytes ∧ outcome t = check x raw := by
  unfold outcome at ok
  split at ok <;> try contradiction
  rename_i raw submittedBytes
  split at ok <;> try contradiction
  rename_i x read
  obtain ⟨ref,had,unpacked⟩ := Option.bind_eq_some_iff.mp read
  have bound := ActionReadback.unpack_iff.mp unpacked
  unfold check at ok
  split at ok <;> try contradiction
  rename_i a dec
  obtain ⟨framed,same⟩ := decode_iff.mp dec
  refine ⟨raw,x,a,submittedBytes,had.trans (congrArg some bound),dec,framed,same,?_⟩
  simp only [outcome,submittedBytes,read]

theorem unavailable {t : Attempt α}
    (missing : t.sealedBytes = none ∨ t.reference = none) : outcome t = .unresolved := by
  rcases missing with no | no
  · simp [outcome,no]
  · cases h : t.sealedBytes <;> simp [outcome,h,no]

/-! Read-only server entry. The seal records completion of journal I/O
even if the test rethrew. An attempt directory without the marker remains
unresolved. Only print metadata and checks, never words or panic payloads.
A diagnostic invocation does not assign a replay verdict. -/

private def fileBytes (path : System.FilePath) : IO Bytes := do
  unless ← path.pathExists do
    throw (IO.userError s!"UNKNOWN missing input {path.fileName.getD ""}")
  return ArchiveReader.bytes (← IO.FS.readBinFile path)

private def referenceFiles (app products dir : System.FilePath) : IO ActionReadback.Raw := do
  unless (← (dir/"complete").pathExists) && (← (app/"complete").pathExists) do
    throw (IO.userError "UNKNOWN missing saved reference marker")
  let owner ← fileBytes (app/"owner.le32")
  let ms ← fileBytes (app/"starts.le32")
  let me ← fileBytes (app/"events.le32")
  let ch ← fileBytes (app/"challenges.le32")
  let xs ← fileBytes products
  let tape ← fileBytes (dir/"proof.le32")
  let req ← fileBytes (dir/"requests.le32")
  let reads ← fileBytes (dir/"reads.le32")
  let actions ← fileBytes (dir/"actions.le32")
  let starts ← fileBytes (dir/"starts.le32")
  let events ← fileBytes (dir/"events.le32")
  let advances ← fileBytes (dir/"advances.le32")
  return ⟨owner,ms,me,ch,xs,tape,req,reads,actions,starts,events,advances⟩

def inspect (capture : System.FilePath) : IO Journal := do
  unless ← (capture/"sealed").pathExists do
    throw (IO.userError "UNKNOWN unsealed attempt")
  let some j := decode (← fileBytes (capture/"journal.le32"))
    | throw (IO.userError "UNKNOWN journal framing, record count or EOF")
  IO.println s!"stage {stage j}, submitted proof words {submitted j}"
  for p in [Pass.plain,Pass.reader] do
    let label := if p = .plain then "plain" else "Reader"
    let count := (records j p).length
    let rowTest := if absent j p then "absent" else if selfCheck j p then "pass" else "incomplete or inconsistent"
    IO.println (s!"{label} status {status j p}, error {reprStr (errorFields j p)}, proof cursor {used j p}, " ++
      s!"round entries {entered j p}, completed {count}, seed sightings {sightings j p}, " ++
      s!"local row check {rowTest}")
  return j

def runFiles (app products dir capture : System.FilePath) : IO UInt32 := do
  let j ← inspect capture
  let some x := ActionReadback.unpack (← referenceFiles app products dir)
    | throw (IO.userError "UNKNOWN unaligned reference file")
  let result := CompressionStops.read x
  match result with
  | .complete b => IO.println (CompressionOrder.summary b)
  | .rejected v ms d =>
    IO.println (s!"reference stop {CompressionStops.diagnostic x ms d}, " ++
      s!"rows {(CompressionStops.rows x v ms d).length}")
  | .unavailable why | .unresolved _ _ why =>
    throw (IO.userError s!"UNKNOWN {why}")
  match classify x j result with
  | .bothMatched =>
    IO.println "MATCH both physical passes against one complete reconstruction"
    return 0
  | .plainStopped =>
    IO.println "MATCH stopped plain prefix only. Verifier failed before Reader."
    return 2
  | .mismatch =>
    IO.eprintln "MISMATCH outcome, error, cursor, seed, phase or compression rows"
    return 1
  | .unresolved =>
    IO.eprintln "UNKNOWN invocation or host exit outside the comparison scope"
    return 4

def run (args : List String) : IO UInt32 := do
  try
    match args with
    | [capture] =>
      let _ ← inspect capture
      IO.println "DIAGNOSTIC ONLY. No reference comparison."
      return 4
    | [app,products,dir,capture] => runFiles app products dir capture
    | _ =>
      IO.eprintln "expected [APP_DIR PRODUCTS_FILE COMPONENT_DIR] CAPTURE_DIR"
      return 3
  catch err =>
    IO.eprintln s!"UNRESOLVED {err}"
    return 4

/-- The count test comes from the existing checker. The pop count
is read from the reconstructed visits. No fixture total is assumed. -/
theorem checked_count {x : Data} {b : CompressionOrder.Book}
    (refRun : CompressionStops.read x = .complete b) :
    b.rows.length = 13228 + MerkleReadback.reused (CompressionOrder.visits b.moves) := by
  obtain ⟨_,_,_,ok⟩ := CompressionStops.complete_sound refRun
  unfold CompressionOrder.check at ok
  simp only [Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,last⟩ := ok
  split at last <;> try contradiction
  rename_i good
  cases Option.some.inj last
  simp only [CompressionOrder.consistent,Bool.and_eq_true,beq_iff_eq] at good
  exact good.1.2

theorem pass_totals {x : Data} {b : CompressionOrder.Book} (ok : check x bs = .bothMatched)
    (seen : decode bs = some j) (reference : CompressionStops.read x = .complete b) :
    (∀ p, entered j p = 13228 + MerkleReadback.reused (CompressionOrder.visits b.moves) ∧
      (records j p).length = entered j p) ∧
    bs.length = 152 + 576 * b.rows.length := by
  obtain ⟨a,c,dec,_,_,refRun,_,_,_,passes⟩ := accepted ok
  have eq : a = j := Option.some.inj (dec.symm.trans seen)
  have same : c = b := CompressionStops.Verdict.complete.inj (refRun.symm.trans reference)
  subst a
  subst c
  constructor
  · intro p
    exact ⟨(passes p).calls.trans (checked_count reference),
      (passes p).consumed.trans (passes p).calls.symm⟩
  · have pl : j.plain.length = b.rows.length := (passes .plain).consumed
    have rd : j.reader.length = b.rows.length := (passes .reader).consumed
    rw [exact_size seen,pl,rd]
    omega

/-- Two invocations in the ignored host test, each compared to the one
logical verifier reconstruction. The file length includes both passes. -/
theorem fixture {x : Data} {b : CompressionOrder.Book} (ok : check x bs = .bothMatched)
    (seen : decode bs = some j) (reference : CompressionStops.read x = .complete b)
    (pops : MerkleReadback.reused (CompressionOrder.visits b.moves) = 469) :
    entered j .plain = 13697 ∧ entered j .reader = 13697 ∧
    j.plain.length = 13697 ∧ j.reader.length = 13697 ∧ bs.length = 7889624 := by
  obtain ⟨totals,_⟩ := pass_totals ok seen reference
  have count (p : Pass) : entered j p = 13697 := by
    rw [(totals p).1,pops]
  have pl : j.plain.length = 13697 := (totals .plain).2.trans (count .plain)
  have rd : j.reader.length = 13697 := (totals .reader).2.trans (count .reader)
  exact ⟨count .plain,count .reader,pl,rd,recorded_size seen pl rd⟩

/-!
Server recipe. Use a clean disposable worktree at
1a86b32b1099ea76786ff6da7c40691664047dc5 on the dedicated CPU host.
Keep input files immutable, use absolute paths and reserve a fresh directory
per attempt. Use only approved nonsecret verifier inputs. Restrict access to
the outputs as for the proof, since the rows contain challenges, commitment
data, nonces and Merkle payloads. The observer does not dump witnesses, keys,
environment variables or panic payloads. The host panic hook can print its
own diagnostics. Do not upload the journal or the saved fixture.

PATCH is the supplied patch. FF09_ALL_CAPS is the 3085 word file.
FF09_PRODUCTS is the 2112 word file. Set FF09_APP_OUTPUT and FF09_STANDALONE
as for the saved component test. FF09_COMPRESSION_OUT must not yet exist.
All five FF09 paths must be exported. Use the pinned normal unwind test profile.

    umask 077
    test "$(git rev-parse HEAD)" = 1a86b32b1099ea76786ff6da7c40691664047dc5
    git apply --check "$PATCH" && git apply "$PATCH"
    export RUST_MIN_STACK=1073741824 RAYON_NUM_THREADS=2 CARGO_PROFILE_TEST_OPT_LEVEL=2
    export FF09_APP_OUTPUT FF09_ALL_CAPS FF09_PRODUCTS FF09_STANDALONE FF09_COMPRESSION_OUT
    cargo +nightly-2026-08-09 test --locked -p cpu_execution_prover --features ff09-compression-test --lib jobs::baby_bear::standalone_replay::physical::hermetic -- --exact --test-threads=1
    cargo +nightly-2026-08-09 test --locked -p cpu_execution_prover --features ff09-compression-test --lib jobs::baby_bear::standalone_replay::physical::capture_component -- --exact --ignored --nocapture --test-threads=1

The hermetic test needs no files. It exercises the pinned leaf vector,
the two parent directions, an advance, returned errors in both pass slots,
a preflight failure and an unwind. Its controlled failures are caught.
The ignored test executes the original saved_component checks without
running the prover. It seals the journal before propagating ordinary
failure. Preserve the Rust exit independently. A fresh log belongs to
this invocation of the test, never to a historical producer run.

Use Lean 4.35.0 with the checked project modules and this module's olean
on LEAN_PATH. From the syscoin formal verification directory, run

    lean -j1 -s524288 --run inspect_compression_capture.lean "$FF09_APP_OUTPUT" "$FF09_PRODUCTS" "$FF09_STANDALONE" "$FF09_COMPRESSION_OUT"

For a diagnostic alone, supply only "$FF09_COMPRESSION_OUT". It still
checks framing, entry totals, local states, ordinals and within-chain
links, including on incomplete paths with no available reference.
The driver reads no worker file. Exit 0 requires both matches, 1 marks
a comparison disagreement, 2 a matching plain stop, 3 usage and 4 an
unresolved input, host exit or diagnostic. A match for modeled EOF
checks an unwind at the exhausted cursor. Its cause remains external.

Optional failure control on a separate disposable copy of the successful
fixture. Keep the original immutable. Change only the last word of the
first WHIR quadratic in the copy, index 9313, to (word+1) mod 2013265921.
Use the copy as FF09_STANDALONE and a new FF09_COMPRESSION_OUT. Expect
Rust to exit unsuccessfully, with stage 2, plain Err (1,0,0), cursor 9314
and Reader absent. Compare against the unchanged earlier auxiliary files
in the copy as prefix references only. No Reader was run on the bad tape.
Deleting a byte from a copy of a sealed journal should give code 4.
Changing one bit of the last output word in an otherwise complete good
copy preserves framing and should give code 1.

Source limits. The hooks bracket the two synchronous calls in
cpu_execution_prover/src/jobs/baby_bear/standalone_replay.rs. The seed
is observed at verifier_common/src/gkr/mod.rs before reset. The phases
come from transcript/src/blake2s.rs, verifier_common/src/whir/mod.rs
and the node direction in blake2s_u32/src/state_with_extended_control/
baseline_impl.rs. Each pass has one entry counter covering calls
through blake2s_u32/src/mixing_function.rs on this thread. A caller
bypassing the three completed-row hooks may contribute only an entry.
The error projection follows verifier_common/src/errors.rs and the
native140 generated common and inits_and_teardowns verifier loops.
No capture of a direct draw_digest copy, skipped child or deferred push
is expected, since none invokes compression. Worker probes, hash calls
outside verify, other threads, custom instructions and alternative backends
are outside the recording. On unwind the separate transcript collector
need not return its buffers. There is no substitute evidence for missing
requests, a missing submission, a lost host process, a hard abort, failed
output I/O or an unsealed attempt. Retain those records externally.
No file or marker authenticates the run, establishes completeness of an
external population, or transfers a measured result to another execution.
-/

#print axioms scan_sound
#print axioms scan_complete
#print axioms head_size
#print axioms parse_sound
#print axioms parse_complete
#print axioms decode_iff
#print axioms file_iff
#print axioms fixed_size
#print axioms byte_width
#print axioms exact_size
#print axioms recorded_size
#print axioms separated
#print axioms records_fixed
#print axioms split_at_pass
#print axioms row_slice
#print axioms occurrence
#print axioms controls
#print axioms lane_sizes
#print axioms local_sound
#print axioms self_sound
#print axioms consecutive
#print axioms parents_length
#print axioms turn_length
#print axioms plan_length
#print axioms book_sites_size
#print axioms last_sites_size
#print axioms stop_sites_size
#print axioms stopped_sites_size
#print axioms expected_seed
#print axioms original
#print axioms mapped_record
#print axioms corresponds
#print axioms complete_rows
#print axioms stopped_rows
#print axioms Corresponds.address
#print axioms success_iff
#print axioms stop_iff
#print axioms before_plain
#print axioms after_reader_failure
#print axioms accepted
#print axioms rejected
#print axioms with_worker
#print axioms stage_two_no_second_pass
#print axioms retained
#print axioms at_ordinal
#print axioms available
#print axioms unavailable
#print axioms checked_count
#print axioms pass_totals
#print axioms fixture

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.CompressionCapture
