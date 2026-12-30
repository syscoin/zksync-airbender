import GuestABI
import NativeReceipt
import NativeRoute
import NativeRouteIndex
import NativeRouteHistory
import NativeWorkSubmissionBinding
import NativeWorkSourceReadback
import NativeWorkSourceHistory

/-!
FF09 v33. Decode the live membership index from raw user records.

The modeled layouts use Sysgeth e0c5eb3adcc0f66334bf8226d4622fb4053586be,
core/rawdb/{schema,accessors_chain,accessors_execution}.go and
rlp/{encode,encbuffer}.go, with syscoinwire 13f91732a860.
Equivalence of the running storage implementation remains external.

Capture is a projection of database API observations. No file envelope,
new commitment, or synthetic deployment record is introduced. The ordered
w records are full ethdb user keys and values, without internal trailers.
Counts and height markers share this prefix. A point read reported missing
is distinct from a failed read. The latter cannot supply a Capture.
An absent capture, error or failed check keeps the original review path.

The decoded finite index is total. A finite input alone cannot show that
a real iterator reached the end. The separate cursor theorem makes the
necessary stable snapshot, gap and exhaustion evidence explicit.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.SourceLiveIndex

open NativeChain.Boundary (Hash typed)
open V33.Guest (Buf number be receiptId)
open V33.NativeRoute (Block Index)
open V33.NativeRoute.History (Policy State Carrier Trace Persisted)
open SourceHistory (Book Record Interprets)
open FixedExecution (Bound Engine selection)
open GuestPublication (Command)
open BudgetProjection (Evidence Result)
open ReleaseIndependent (Readback)
open SubmissionBinding (verdict answer)
open WorkStops.CPU

attribute [local irreducible] V33.NativeRoute.Release.output
  V33.Guest.keccak V33.Pinned.digest ReleaseStream.check ReleaseStream.readWire
  GuestPublication.replay GuestPublication.publication ReleaseReadback.model

abbrev KV := Buf × Buf
abbrev JournalRow := List Buf

/-! ## Strict binary order on complete user keys -/

def before : Buf → Buf → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x = y then before xs ys else decide (x.toNat < y.toNat)

theorem irreflexive (k : Buf) : before k k = false := by
  induction k with
  | nil => rfl
  | cons x xs ih => simp [before, ih]

theorem transitive {i j k : Buf} (a : before i j = true) (b : before j k = true) :
    before i k = true := by
  induction i generalizing j k with
  | nil =>
    cases j with
    | nil => simp [before] at a
    | cons y ys =>
      cases k with
      | nil => simp [before] at b
      | cons z zs => rfl
  | cons x xs ih =>
    cases j with
    | nil => simp [before] at a
    | cons y ys =>
      cases k with
      | nil => simp [before] at b
      | cons z zs =>
        rw [before] at a b ⊢
        by_cases xy : x = y
        · subst y
          rw [ite_eq_left rfl] at a
          by_cases xz : x = z
          · subst z
            rw [ite_eq_left rfl] at b ⊢
            exact ih (j := ys) (k := zs) a b
          · rw [ite_eq_right xz] at b ⊢
            exact b
        · rw [ite_eq_right xy] at a
          by_cases yz : y = z
          · subst z
            rw [ite_eq_right xy]
            exact a
          · rw [ite_eq_right yz] at b
            have lt := Nat.lt_trans (of_decide_eq_true a) (of_decide_eq_true b)
            have ne : x ≠ z := fun eq => (Nat.ne_of_lt lt) (congrArg BitVec.toNat eq)
            rw [ite_eq_right ne, decide_eq_true lt]

def ordered : List KV → Bool
  | [] => true
  | p :: ps => (match ps with
      | [] => true
      | q :: _ => before p.1 q.1) && ordered ps

theorem follows {p q : KV} {ps : List KV}
    (ok : ordered (p :: ps) = true) (mem : q ∈ ps) : before p.1 q.1 = true := by
  induction ps generalizing p with
  | nil => simp at mem
  | cons y ys ih =>
    rw [ordered, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with eq | tail
    · subst q
      exact ok.1
    · exact transitive ok.1 (ih (p := y) ok.2 tail)

private theorem ordered_tail {p : KV} {ps : List KV} (h : ordered (p :: ps) = true) :
    ordered ps = true := by
  cases ps with
  | nil => rfl
  | cons q qs =>
    rw [ordered, Bool.and_eq_true] at h
    exact h.2

theorem unique_keys {ps : List KV} (ok : ordered ps = true) :
    (ps.map Prod.fst).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    have rest : ordered ps = true := ordered_tail ok
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih rest⟩
    intro mem
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp mem
    have bad := follows ok hq
    rw [eq, irreflexive] at bad
    contradiction

/-! ## Raw key spaces, counts and retained history rows -/

def legal (e : Buf) : Bool :=
  decide (e.length = 32 ∨ (e.length = 33 ∧ e.head? = some 2))

theorem legal_typed (q : Hash) : legal (typed q) = true := by
  simp [legal, typed]

def liveKey (e : Buf) : Buf := 0x77 :: e

def marker (e : Buf) (n : Nat) : KV :=
  (liveKey (if e.length = 32 then 0 :: e else e) ++ be 8 n, [1])

theorem marker_length {e : Buf} (valid : legal e = true) (n : Nat) :
    (marker e n).1.length = 42 := by
  unfold legal at valid
  rcases of_decide_eq_true valid with ord | tag
  · simp [marker, liveKey, ord]
  · simp [marker, liveKey, tag.1]

theorem separate {e t : Buf} (a : legal e = true) (b : legal t = true) (n : Nat) :
    (marker e n).1 ≠ liveKey t := by
  intro eq
  have size := marker_length a n
  rw [eq, liveKey, List.length_cons] at size
  unfold legal at b
  rcases of_decide_eq_true b with h | h <;> omega

theorem ordinary_separate (q : Hash) (e : Buf) (len : e.length = 32) :
    liveKey e ≠ liveKey (typed q) := by
  intro eq
  have size := congrArg List.length eq
  simp [liveKey, typed, len] at size

/-- The next eight bytes after the fixed 34-byte prefix are the height.
These projections are used only with an exact key and value comparison. -/
def heightOf (p : KV) := number (p.1.drop 34)

def ownerOf (p : KV) : Buf :=
  let body := p.1.tail.take 33
  if body.head? = some 0 then body.tail else body

def metaKey : Buf :=
  [0x64,0x61,0x74,0x61,0x68,0x61,0x73,0x68,0x2d,0x69,0x6e,0x64,0x65,0x78,0x2d,0x73,0x74,0x61,0x74,0x65]

def canonicalKey (n : Nat) : Buf := 0x68 :: (be 8 n ++ [0x6e])

def journalKey (n : Nat) : Buf :=
  0x79 :: (toString n).toList.map (fun ch => BitVec.ofNat 8 ch.toNat)

/-- Only the two short string lengths admitted by validPoDAEntry.
Fuel is the actual byte length. Truncation, invalid items and trailing
bytes fail the exact re-encoding check below. -/
def payloadRows : Nat → Buf → JournalRow
  | 0, _ => []
  | _+1, [] => []
  | fuel+1, t :: tail =>
    if t = 0xa0 then tail.take 32 :: payloadRows fuel (tail.drop 32)
    else if t = 0xa1 then tail.take 33 :: payloadRows fuel (tail.drop 33)
    else []

def payload (es : JournalRow) : Buf :=
  es.flatMap fun e => BitVec.ofNat 8 (0x80 + e.length) :: e

def rlpList (es : JournalRow) : Buf :=
  let body := payload es
  let n := body.length
  if n < 56 then BitVec.ofNat 8 (0xc0 + n) :: body
  else
    let size := (be 8 n).dropWhile (fun b => b == 0)
    BitVec.ofNat 8 (0xf7 + size.length) :: (size ++ body)

def parseRow (bs : Buf) : JournalRow :=
  let t := (bs.head?.getD 0).toNat
  let skip := if t < 0xf8 then 1 else 1 + (t - 0xf7)
  payloadRows bs.length (bs.drop skip)

def rowOK (n : Nat) (raw : Option KV) (es : JournalRow) : Bool :=
  es.all legal && decide ((payload es).length < 2^64 ∧
    (n = 0 → es = []) ∧
    (raw = some (journalKey n, rlpList es) ∨ (n = 0 ∧ raw = none)))

theorem row_spec {n : Nat} {raw : Option KV} {es : JournalRow}
    (ok : rowOK n raw es = true) :
    (∀ e ∈ es, legal e = true) ∧ (payload es).length < 2^64 ∧
    (n = 0 → es = []) ∧
    (raw = some (journalKey n, rlpList es) ∨ (n = 0 ∧ raw = none)) := by
  simpa only [rowOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using ok

/-- The freezer read is an observation from Ancient("hashes", n).
Hot rows use headerHashKey. A bare hash from an unspecified table does
not choose between the two. -/
inductive Canonical where
  | ancient (height : Nat) (value : Buf)
  | hot (pair : KV)
  deriving DecidableEq

structure Frame where
  canon : Canonical
  journal : Option KV

def Frame.block (f : Frame) : Block :=
  let bs := match f.canon with
    | .ancient _ v => v
    | .hot p => p.2
  BitVec.ofNat 256 (number bs)

def Frame.entries (f : Frame) : JournalRow :=
  match f.journal with
  | none => []
  | some p => parseRow p.2

def canonicalAt (frozen n : Nat) (h : Block) : Canonical :=
  if n < frozen then .ancient n (be 32 h.toNat)
  else .hot (canonicalKey n, be 32 h.toNat)

/-- Point reads are in chronological order starting at the retained
floor. The w iterator is in database order. The frozen count is zero
when the store has no freezer. No missing live entry is filled from
the journal, even for the receipt of interest. -/
structure Capture where
  metadata : KV
  frozen : Nat
  frames : List Frame
  space : List KV

def Capture.head (c : Capture) := number ((c.metadata.2.drop 1).take 8)
def Capture.floor (c : Capture) := number (c.metadata.2.drop 9)

def Capture.cell (c : Capture) (n : Nat) : Option Frame :=
  if c.floor ≤ n then c.frames[n - c.floor]? else none

def Capture.block (c : Capture) (n : Nat) : Block :=
  ((c.cell n).map Frame.block).getD 0

def Capture.journal (c : Capture) (n : Nat) : JournalRow :=
  ((c.cell n).map Frame.entries).getD []

def metadata (c : Capture) : Bool :=
  decide (c.metadata = (metaKey, 1 :: (be 8 c.head ++ be 8 c.floor)) ∧
    c.head < 2^64 ∧ c.floor ≤ V33.NativeRoute.start c.head ∧
    c.floor ≤ c.head ∧ c.frozen < 2^64 ∧
    c.frames.length = c.head + 1 - c.floor)

/-- Require the complete canonical interval and both directions of
marker coverage. Journal rows may contain repeated ordinary entries. -/
def frameOK (c : Capture) (n : Nat) : Bool :=
  match c.cell n with
  | none => false
  | some f =>
    decide (f.block ≠ 0 ∧ f.canon = canonicalAt c.frozen n f.block) &&
      rowOK n f.journal f.entries &&
      f.entries.all (fun e => decide (marker e n ∈ c.space))

def windowOK (c : Capture) : Bool :=
  (List.range c.frames.length).all fun i => frameOK c (c.floor + i)

def counterOK (p : KV) : Bool :=
  decide (p.1 = liveKey p.1.tail ∧ p.2.length = 8 ∧ 0 < number p.2)

def heightOK (c : Capture) (p : KV) : Bool :=
  legal (ownerOf p) && decide (p = marker (ownerOf p) (heightOf p) ∧
    0 < heightOf p ∧ c.floor ≤ heightOf p ∧ heightOf p ≤ c.head ∧
    ownerOf p ∈ c.journal (heightOf p))

def recordOK (c : Capture) (p : KV) : Bool :=
  if legal p.1.tail then counterOK p else heightOK c p

def valid (c : Capture) : Bool :=
  metadata c && windowOK c && ordered c.space && c.space.all (recordOK c)

variable {c : Capture} {n : Nat} {e val : Buf} {p : KV}

theorem parts (ok : valid c = true) :
    metadata c = true ∧ windowOK c = true ∧ ordered c.space = true ∧
    ∀ p ∈ c.space, recordOK c p = true := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at ok
  exact ⟨ok.1.1.1, ok.1.1.2, ok.1.2, ok.2⟩

theorem boundaries (ok : valid c = true) :
    c.metadata = (metaKey, 1 :: (be 8 c.head ++ be 8 c.floor)) ∧
    c.head < 2^64 ∧ c.floor ≤ V33.NativeRoute.start c.head ∧
    c.floor ≤ c.head ∧ c.frozen < 2^64 ∧
    c.frames.length = c.head + 1 - c.floor := by
  have h := (parts ok).1
  unfold metadata at h
  exact of_decide_eq_true h

theorem retained (ok : valid c = true) (lo : c.floor ≤ n) (hi : n ≤ c.head) :
    ∃ f, c.cell n = some f ∧ c.block n = f.block ∧ c.journal n = f.entries ∧
      f.block ≠ 0 ∧ f.canon = canonicalAt c.frozen n f.block ∧
      rowOK n f.journal f.entries = true ∧
      ∀ e ∈ f.entries, marker e n ∈ c.space := by
  have len := (boundaries ok).2.2.2.2.2
  have rows := (parts ok).2.1
  unfold windowOK at rows
  have read := List.all_eq_true.mp rows (n - c.floor) (List.mem_range.mpr (by omega))
  change frameOK c (c.floor + (n - c.floor)) = true at read
  rw [Nat.add_sub_of_le lo, frameOK] at read
  cases get : c.cell n with
  | none =>
    rw [get] at read
    contradiction
  | some f =>
    rw [get] at read
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at read
    exact ⟨f, rfl, by simp [Capture.block, get], by simp [Capture.journal, get],
      read.1.1.1, read.1.1.2, read.1.2, read.2⟩

theorem count_bytes (ok : valid c = true) (mem : p ∈ c.space) (kind : legal p.1.tail = true) :
    p.1 = liveKey p.1.tail ∧ p.2.length = 8 ∧ 0 < number p.2 ∧
    number p.2 < 2^64 ∧ be 8 (number p.2) = p.2 := by
  have one := (parts ok).2.2.2 p mem
  rw [recordOK, ite_eq_left kind, counterOK, decide_eq_true_eq] at one
  have fit := V33.NativeRoute.bytes_number p.2
  rw [one.2.1] at fit
  exact ⟨one.1, one.2.1, one.2.2, fit.2, fit.1⟩

theorem classify (ok : valid c = true) (mem : p ∈ c.space) :
    (∃ e m, legal e = true ∧ p = (liveKey e, be 8 m) ∧ 0 < m ∧ m < 2^64) ∨
    (∃ e h, legal e = true ∧ p = marker e h ∧ 0 < h ∧ c.floor ≤ h ∧
      h ≤ c.head ∧ e ∈ c.journal h) := by
  by_cases kind : legal p.1.tail = true
  · obtain ⟨key, _, pos, fit, enc⟩ := count_bytes ok mem kind
    exact Or.inl ⟨p.1.tail, number p.2, kind, Prod.ext key enc.symm, pos, fit⟩
  · have one := (parts ok).2.2.2 p mem
    rw [recordOK, ite_eq_right kind, heightOK, Bool.and_eq_true, decide_eq_true_eq] at one
    exact Or.inr ⟨ownerOf p, heightOf p, one⟩

theorem marker_iff (ok : valid c = true) (kind : legal e = true) (fit : n < 2^64) :
    marker e n ∈ c.space ↔
      0 < n ∧ c.floor ≤ n ∧ n ≤ c.head ∧ e ∈ c.journal n := by
  constructor
  · intro mem
    have one := (parts ok).2.2.2 _ mem
    have size := marker_length kind n
    have invalid : ¬ legal (marker e n).1.tail = true := by
      rw [legal, decide_eq_true_eq, List.length_tail, size]
      omega
    rw [recordOK, ite_eq_right invalid, heightOK, Bool.and_eq_true, decide_eq_true_eq] at one
    have h : heightOf (marker e n) = n := by
      have len : (liveKey (if e.length = 32 then 0 :: e else e)).length = 34 := by
        simp only [marker, List.length_append, V33.Guest.be_size] at size
        omega
      change number ((liveKey (if e.length = 32 then 0 :: e else e) ++ be 8 n).drop 34) = n
      rw [List.drop_left' len, V33.Guest.number_be 8 n fit]
    have who : ownerOf (marker e n) = e := by
      have body : (marker e n).1.tail =
          (if e.length = 32 then 0 :: e else e) ++ be 8 n := rfl
      unfold ownerOf
      rw [body]
      unfold legal at kind
      rcases of_decide_eq_true kind with ord | tag
      · have len : ((0 : BitVec 8) :: e).length = 33 := by rw [List.length_cons, ord]
        simp only [ite_eq_left ord, List.take_left' len, List.head?_cons, ↓reduceIte,
          List.tail_cons]
      · have ne : e.length ≠ 32 := by omega
        rw [ite_eq_right ne, List.take_left' tag.1]
        have nz : e.head? ≠ some 0 := by rw [tag.2]; decide
        exact ite_eq_right nz
    rw [h, who] at one
    exact one.2.2
  · rintro ⟨_, lo, hi, mem⟩
    obtain ⟨f, _, _, row, _, _, _, all⟩ := retained ok lo hi
    rw [row] at mem
    exact all e mem

/-! ## Materialize the index solely from the supplied reads -/

def table (ps : List KV) : List (Buf × Nat) :=
  (ps.filter fun p => legal p.1.tail).map (fun p => (p.1.tail, number p.2))

def seek (e : Buf) (lo : Nat) : List KV → Option { h : Nat // lo ≤ h }
  | [] => none
  | p :: ps =>
    if h : lo ≤ heightOf p ∧ heightOf p < 2^64 ∧ p = marker e (heightOf p) then
      some ⟨heightOf p, h.1⟩
    else seek e lo ps

def Capture.index (c : Capture) : Index :=
  ⟨c.head, c.floor, c.block, c.journal,
    fun k => SourceHistory.lookup k (table c.space), fun k lo => seek k lo c.space⟩

def decode (c : Capture) : Option Index :=
  if valid c then some c.index else none

variable {db : Index}

theorem decode_iff : decode c = some db ↔ valid c = true ∧ c.index = db := by
  unfold decode
  split <;> simp_all

theorem no_duplicates (ok : decode c = some db) : (c.space.map Prod.fst).Nodup :=
  unique_keys (parts (decode_iff.mp ok).1).2.2.1

theorem seek_record {ps : List KV} {lo : Nat} {h : { n : Nat // lo ≤ n }}
    (ok : seek e lo ps = some h) : h.val < 2^64 ∧ marker e h.val ∈ ps := by
  induction ps with
  | nil => simp [seek] at ok
  | cons p ps ih =>
    rw [seek] at ok
    split at ok
    · rename_i found
      cases Option.some.inj ok
      exact ⟨found.2.1, List.mem_cons.mpr (Or.inl found.2.2.symm)⟩
    · exact ⟨(ih ok).1, List.mem_cons_of_mem _ (ih ok).2⟩

theorem seek_authorized (ok : decode c = some db) (kind : legal e = true)
    {lo : Nat} {h : { n : Nat // lo ≤ n }} (get : db.seek e lo = some h) :
    h.val ≤ db.head ∧ e ∈ db.journal h.val := by
  obtain ⟨good, rfl⟩ := decode_iff.mp ok
  obtain ⟨fit, seen⟩ := seek_record (ps := c.space) (e := e) (lo := lo) (h := h) get
  obtain ⟨_, _, hi, mem⟩ := (marker_iff good kind fit).mp seen
  exact ⟨hi, mem⟩

private theorem hit {ps : List KV} (strict : ordered ps = true)
    (keys : ∀ p ∈ ps, legal p.1.tail = true → p.1 = liveKey p.1.tail)
    (kind : legal e = true) (mem : (liveKey e, val) ∈ ps) :
    SourceHistory.lookup e (table ps) = number val := by
  induction ps with
  | nil => simp at mem
  | cons p ps ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst p
      have test : legal (liveKey e).tail = true := kind
      rw [table, List.filter_cons, ite_eq_left test, List.map_cons, SourceHistory.lookup]
      exact ite_eq_left rfl
    · have rest : ordered ps = true := ordered_tail strict
      have prior := follows strict tail
      change before p.1 (liveKey e) = true at prior
      have suffix := ih rest (fun t ht => keys t (List.mem_cons_of_mem _ ht)) tail
      rw [table, List.filter_cons]
      split
      · rename_i keep
        have ne : p.1.tail ≠ e := by
          intro eq
          have same := (keys p (List.mem_cons_self ..) keep).trans (congrArg liveKey eq)
          rw [same, irreflexive] at prior
          contradiction
        rw [List.map_cons, SourceHistory.lookup, ite_eq_right ne]
        exact suffix
      · exact suffix

/-- Only a legal complete user key contributes a count. The full
positive BE64 value is used, including any leading zeros. -/
theorem present (ok : decode c = some db) (kind : legal e = true)
    (mem : (liveKey e, val) ∈ c.space) :
    val.length = 8 ∧ 0 < db.live e ∧ db.live e < 2^64 ∧
    db.live e = number val ∧ val = be 8 (db.live e) := by
  obtain ⟨good, rfl⟩ := decode_iff.mp ok
  have eq : c.index.live e = number val :=
    hit (parts good).2.2.1 (fun _ h k => (count_bytes good h k).1) kind mem
  obtain ⟨_, size, pos, fit, enc⟩ := count_bytes good mem kind
  rw [eq]
  exact ⟨size, pos, fit, rfl, enc.symm⟩

/-- The positive-key domain is computed, including unqueried keys. -/
theorem support (ok : decode c = some db) (pos : 0 < db.live e) :
    e ∈ (table c.space).map Prod.fst ∧ legal e = true ∧
    (liveKey e, be 8 (db.live e)) ∈ c.space := by
  obtain ⟨good, eq⟩ := decode_iff.mp ok
  have dom : e ∈ (table c.space).map Prod.fst := by
    rw [← eq] at pos
    exact SourceHistory.support (e := e) (entries := table c.space) pos
  obtain ⟨t, ht, key⟩ := List.mem_map.mp dom
  unfold table at ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  obtain ⟨mem, legalKey⟩ := List.mem_filter.mp hp
  change p.1.tail = e at key
  have kind : legal e = true := key ▸ legalKey
  have actual := (count_bytes good mem legalKey).1.trans (congrArg liveKey key)
  have found : (liveKey e, p.2) ∈ c.space := by
    rw [← actual]
    exact mem
  have bytes := (present ok kind found).2.2.2.2
  exact ⟨dom, kind, by rw [← bytes]; exact found⟩

theorem zero_iff (ok : decode c = some db) (kind : legal e = true) :
    db.live e = 0 ↔ ∀ v, (liveKey e, v) ∉ c.space := by
  constructor
  · intro zero v mem
    have pos := (present ok kind mem).2.1
    omega
  · intro absent
    by_contra ne
    exact absent _ (support ok (Nat.pos_of_ne_zero ne)).2.2

theorem typed_lookup (ok : decode c = some db) (q : Hash) :
    (db.live (typed q) = 0 ↔ ∀ v, (liveKey (typed q), v) ∉ c.space) ∧
    (0 < db.live (typed q) ↔ ∃ v, (liveKey (typed q), v) ∈ c.space) := by
  refine ⟨zero_iff ok (legal_typed q), ?_⟩
  exact ⟨fun pos => ⟨_, (support ok pos).2.2⟩,
    fun ⟨_, mem⟩ => (present ok (legal_typed q) mem).2.1⟩

/-! ## The snapshot boundary

These functions specify outcomes of the existing prefix iterator and
point reads at one stable database version. The outer none is an I/O
error. For next, the inner none is clean exhaustion. The argument is
the previous user key, or none before the first Next. This is a model
of successive calls, not an encoding added to the database.
-/

structure Cursor where
  next : Option Buf → Option (Option KV)
  get : Buf → Option (Option Buf)

def later : Option Buf → Buf → Prop
  | none, _ => True
  | some prev, k => before prev k = true

/-- The storage obligations are local to an iterator step, independent
of the supplied list, the folded state, and the chosen receipt. A first
successor has no other visible user key between it and the cursor.
The exhaustion rule is essential even for a nonempty prefix. -/
structure Stable (io : Cursor) : Prop where
  value : ∀ prev p, io.next prev = some (some p) → io.get p.1 = some (some p.2)
  gap : ∀ prev p, io.next prev = some (some p) →
    ∀ suffix, later prev (liveKey suffix) → p.1 ≠ liveKey suffix →
      before p.1 (liveKey suffix) ≠ true → io.get (liveKey suffix) = some none
  exhausted : ∀ prev, io.next prev = some none →
    ∀ suffix, later prev (liveKey suffix) → io.get (liveKey suffix) = some none

def walk (io : Cursor) : Option Buf → List KV → Bool
  | prev, [] => decide (io.next prev = some none)
  | prev, p :: ps =>
    decide (io.next prev = some (some p)) && walk io (some p.1) ps

variable {io : Cursor} {prev : Option Buf} {ps : List KV}

theorem seen_value (stable : Stable io) (done : walk io prev ps = true) (mem : p ∈ ps) :
    io.get p.1 = some (some p.2) := by
  induction ps generalizing prev with
  | nil => simp at mem
  | cons x xs ih =>
    rw [walk, Bool.and_eq_true, decide_eq_true_eq] at done
    rcases List.mem_cons.mp mem with eq | tail
    · subst p
      exact stable.value _ _ done.1
    · exact ih (prev := some x.1) done.2 tail

theorem seen_absent (stable : Stable io) (done : walk io prev ps = true)
    (start : later prev (liveKey e)) (absent : ∀ v, (liveKey e, v) ∉ ps) :
    io.get (liveKey e) = some none := by
  induction ps generalizing prev with
  | nil =>
    rw [walk, decide_eq_true_eq] at done
    exact stable.exhausted _ done _ start
  | cons x xs ih =>
    rw [walk, Bool.and_eq_true, decide_eq_true_eq] at done
    have ne : x.1 ≠ liveKey e := by
      intro eq
      apply absent x.2
      rw [← eq]
      exact List.mem_cons_self ..
    by_cases next : before x.1 (liveKey e) = true
    · exact ih (prev := some x.1) done.2 next (fun v hv => absent v (List.mem_cons_of_mem _ hv))
    · exact stable.gap _ _ done.1 _ start ne next

theorem ended (done : walk io prev ps = true) :
    ∃ last, io.next last = some none := by
  induction ps generalizing prev with
  | nil =>
    rw [walk, decide_eq_true_eq] at done
    exact ⟨prev, done⟩
  | cons x xs ih =>
    rw [walk, Bool.and_eq_true] at done
    exact ih (prev := some x.1) done.2

/-- readPoDARefCount distinguishes key-not-found from storage failure,
bad length and a stored zero. -/
def readRef : Option (Option Buf) → Option Nat
  | none => none
  | some none => some 0
  | some (some bs) =>
    if bs.length = 8 ∧ 0 < number bs then some (number bs) else none

theorem physical_read (stable : Stable io) (done : walk io none c.space = true)
    (ok : decode c = some db) (kind : legal e = true) :
    readRef (io.get (liveKey e)) = some (db.live e) := by
  by_cases zero : db.live e = 0
  · have miss := seen_absent stable done (e := e) trivial ((zero_iff ok kind).mp zero)
    rw [miss, readRef, zero]
  · have mem := (support ok (Nat.pos_of_ne_zero zero)).2.2
    have get : io.get (liveKey e) = some (some (be 8 (db.live e))) :=
      seen_value stable done mem
    obtain ⟨size, pos, _, exactCount, _⟩ := present ok kind mem
    have nz : 0 < number (be 8 (db.live e)) := by rw [← exactCount]; exact pos
    rw [get, readRef, ite_eq_left (And.intro size nz), ← exactCount]

/-! ## Compare the decoded table in both directions -/

variable {s : State} {policy : Policy} {older : List Carrier}

/-- The history test alone checks keys present in retained rows.
Compare every decoded count as well, including any extra positive. -/
def matchesState (s : State) (c : Capture) (db : Index) : Bool :=
  SourceHistory.stored s db &&
    (table c.space).all (fun pair => decide (db.live pair.1 = s.live pair.1))

theorem matched (ok : matchesState s c db = true) :
    SourceHistory.stored s db = true ∧
    ∀ e ∈ (table c.space).map Prod.fst, db.live e = s.live e := by
  unfold matchesState at ok
  obtain ⟨rows, extra⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨rows, ?_⟩
  intro k mem
  obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp mem
  exact of_decide_eq_true (List.all_eq_true.mp extra pair hp)

theorem persisted (run : Trace policy s older) (ok : decode c = some db)
    (agree : matchesState s c db = true) : Persisted s db := by
  obtain ⟨stored, extra⟩ := matched agree
  refine SourceHistory.persisted run stored ((table c.space).map Prod.fst)
    (fun _ pos => (support ok pos).1) (List.all_eq_true.mpr ?_)
  exact fun k hk => decide_eq_true (extra k hk)

/-- Stronger than Persisted.refs. It includes ordinary entries and
zero outside both key spaces. No enumerator or lookup law is a premise. -/
theorem all_live (run : Trace policy s older) (ok : decode c = some db)
    (agree : matchesState s c db = true) (k : Buf) : db.live k = s.live k := by
  obtain ⟨stored, extra⟩ := matched agree
  by_cases positive : 0 < db.live k
  · exact extra k (support ok positive).1
  by_cases used : 0 < s.live k
  · exact (SourceHistory.live_cell run stored used).1
  omega

theorem physical_total (stable : Stable io) (done : walk io none c.space = true)
    (run : Trace policy s older) (ok : decode c = some db)
    (agree : matchesState s c db = true) (q : Hash) :
    readRef (io.get (liveKey (typed q))) =
      some (V33.NativeRoute.History.total s.journal s.head (typed q)) := by
  rw [physical_read stable done ok (legal_typed q), (persisted run ok agree).refs,
    (V33.NativeRoute.History.sound run).counts]

theorem extra_rejected (ok : decode c = some db) (kind : legal e = true)
    (mem : (liveKey e, val) ∈ c.space) (wrong : number val ≠ s.live e) :
    matchesState s c db ≠ true := by
  intro agree
  obtain ⟨_, pos, _, eq, _⟩ := present ok kind mem
  exact wrong (eq.symm.trans ((matched agree).2 e (support ok pos).1))

theorem missing_rejected (run : Trace policy s older) (ok : decode c = some db)
    (kind : legal e = true) (absent : ∀ v, (liveKey e, v) ∉ c.space) (needed : 0 < s.live e) :
    matchesState s c db ≠ true := by
  intro agree
  have eq := all_live run ok agree e
  have zero := (zero_iff ok kind).mpr absent
  omega

/-! ## Compose the two finite read checks

The decoded index supplies all lookups for the concrete history proof.
The fixed execution retains its own input. Compare the visible cells used
by the history reader, without assuming anything about arbitrary extra
keys, off-window reads or the seek function of the preselected CPU input.
-/

def stateOf (db : Index) : State :=
  ⟨db.head, db.floor, db.canonical, db.journal, db.live⟩

private theorem stored_intro
    (head : db.head = s.head) (floor : db.floor = s.floor)
    (rows : ∀ n, s.floor ≤ n → n ≤ s.head →
      db.canonical n = s.canonical n ∧ db.journal n = s.journal n ∧
      ∀ e ∈ s.journal n, db.live e = s.live e) :
    SourceHistory.stored s db = true := by
  unfold SourceHistory.stored
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨head, floor⟩, List.all_eq_true.mpr ?_⟩
  intro i mem
  have bound := List.mem_range.mp mem
  split
  · rename_i lo
    obtain ⟨canon, row, counts⟩ := rows i lo (by omega)
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨canon, row⟩,
      List.all_eq_true.mpr (fun k hk => decide_eq_true (counts k hk))⟩
  · rfl

theorem stored_trans {cpu : Index} (left : SourceHistory.stored s db = true)
    (right : SourceHistory.stored (stateOf db) cpu = true) :
    SourceHistory.stored s cpu = true := by
  obtain ⟨head, floor, rows⟩ := SourceHistory.stored_cells left
  obtain ⟨top, base, seen⟩ := SourceHistory.stored_cells right
  refine stored_intro (top.trans head) (base.trans floor) ?_
  intro i lo hi
  obtain ⟨canon, row, counts⟩ := rows i lo hi
  have l : db.floor ≤ i := by rw [floor]; exact lo
  have h : i ≤ db.head := by rw [head]; exact hi
  obtain ⟨block, journal, live⟩ := seen i l h
  refine ⟨block.trans canon, journal.trans row, ?_⟩
  intro k mem
  have stored : k ∈ db.journal i := by rw [row]; exact mem
  exact (live k stored).trans (counts k mem)

open Ledger.NativeReceiptBudget.Machine (Input)
variable {U B K A D : Type} {bits : Nat} {env : Policy} {book : Book}
  {a : Record} {x : Input K}

def atIndex (x : Input K) (db : Index) : Input K := {x with db := db}

def joined (bits : Nat) (env : Policy) (book : Book) (a : Record)
    (x : Input K) (c : Capture) (db : Index) : Bool :=
  SourceHistory.gate bits env book a (atIndex x db) &&
    (table c.space).all (fun pair => decide (db.live pair.1 = (SourceHistory.after book a).live pair.1)) &&
    SourceHistory.stored (stateOf db) x.db

theorem joined_reads (link : joined bits env book a x c db = true) :
    SourceHistory.gate bits env book a (atIndex x db) = true ∧
    matchesState (SourceHistory.after book a) c db = true ∧
    SourceHistory.gate bits env book a x = true := by
  unfold joined at link
  obtain ⟨pair, seen⟩ := Bool.and_eq_true_iff.mp link
  obtain ⟨fresh, values⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨hist, pick, snap, ctx⟩ := SourceHistory.gate_parts fresh
  have stored := stored_trans (db := db) snap seen
  refine ⟨fresh, Bool.and_eq_true_iff.mpr ⟨snap, values⟩, ?_⟩
  simp only [SourceHistory.gate, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hist, pick⟩, stored⟩, ctx⟩

theorem folded (link : joined bits env book a x c db = true) :
    Trace (V33.NativeRoute.Release.policy bits (SourceHistory.recordedPolicy env book))
      (SourceHistory.after book a) (a.current.block :: SourceHistory.archive a.past) := by
  have pass := (joined_reads link).2.2
  have checked := (SourceHistory.gate_recorded bits env book a x).trans pass
  exact (SourceHistory.transitions (SourceHistory.recorded_interprets env book)
    (SourceHistory.gate_parts checked).1).2.2.2.1

theorem full_snapshot (ok : decode c = some db) (link : joined bits env book a x c db = true) :
    let s := SourceHistory.after book a
    Persisted s db ∧ (∀ k, db.live k = s.live k) ∧
    (∀ q, 0 < s.live (typed q) ↔ ∃ v, (liveKey (typed q), v) ∈ c.space) ∧
    (∀ q, s.live (typed q) = 0 ↔ ∀ v, (liveKey (typed q), v) ∉ c.space) := by
  intro s
  have run := folded link
  have agree := (joined_reads link).2.1
  have same : ∀ k, db.live k = s.live k := all_live run ok agree
  refine ⟨persisted run ok agree, same, ?_, ?_⟩
  · intro q
    rw [← same]
    exact (typed_lookup ok q).2
  · intro q
    rw [← same]
    exact (typed_lookup ok q).1

variable {qs : List (Command U)} {b : Bound U} {m : Engine B K A} {ev : Evidence D}
  {log : SourceReadback.Log} {v : SubmissionBinding.Row U D} {r : Readback}

variable [DecidableEq U]

/-- The chronology is checked on the decoded database. The CPU capture,
commands and preselected authority are the original ones. In particular
the sender does not supply the index or choose a different authority. -/
def check (bits : Nat) (env : Policy) (book : Book) (a : Record) (c : Capture)
    (log : SourceReadback.Log) (qs : List (Command U)) (b : Bound U)
    (m : Engine B K A) (ev : Evidence D) : Option (Index × SubmissionBinding.Row U D) := do
  let db ← decode c
  let v ← SourceReadback.certify bits env.bad log qs b m ev (SourceHistory.source book a)
  if joined bits env book a (SubmissionBinding.atHistory b m ev) c db then
    some (db, v)
  else none

theorem check_iff :
    check bits env book a c log qs b m ev = some (db, v) ↔
    decode c = some db ∧
    joined bits env book a (SubmissionBinding.atHistory b m ev) c db = true ∧
    SourceHistory.check bits env book a log qs b m ev = some v := by
  unfold check
  constructor
  · intro ok
    obtain ⟨d, parsed, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨row, cert, test⟩ := Option.bind_eq_some_iff.mp rest
    split at test
    · rename_i link
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj test)
      exact ⟨parsed, link, SourceHistory.check_iff.mpr ⟨(joined_reads link).2.2, cert⟩⟩
    · contradiction
  · rintro ⟨parsed, link, ok⟩
    refine Option.bind_eq_some_iff.mpr ⟨db, parsed, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨v, (SourceHistory.check_iff.mp ok).2, ?_⟩
    exact ite_eq_left link

theorem readback (ok : check bits env book a c log qs b m ev = some (db, v)) :
    let x := SubmissionBinding.atHistory b m ev
    let tag := typed (receiptId x.batch)
    let s := SourceHistory.after book a
    SourceHistory.check bits env book a log qs b m ev = some v ∧
    Persisted s db ∧ (∀ k, db.live k = s.live k) ∧
    0 < db.live tag ∧ x.db.live tag = db.live tag ∧
    (liveKey tag, be 8 (db.live tag)) ∈ c.space ∧
    V33.NativeRoute.readAt db (V33.NativeRoute.prior x.ctx) tag = some true ∧
    V33.NativeRoute.readAt x.db (V33.NativeRoute.prior x.ctx) tag = some true := by
  intro x tag s
  obtain ⟨parsed, link, original⟩ := check_iff.mp ok
  obtain ⟨stored, same, _⟩ := full_snapshot parsed link
  obtain ⟨fresh, _, fixedGate⟩ := joined_reads link
  have facts := SourceHistory.recorded_interprets env book
  have dec := SourceHistory.source_cells facts
    ((SourceHistory.gate_recorded bits env book a (atIndex x db)).trans fresh)
  have cpu := SourceHistory.source_cells facts
    ((SourceHistory.gate_recorded bits env book a x).trans fixedGate)
  have pos : 0 < db.live tag := dec.2.1
  have prior : 0 < s.live tag := Nat.lt_of_lt_of_le pos (same tag).le
  have counts := (SourceHistory.live_cell (folded link)
    (SourceHistory.gate_parts fixedGate).2.2.1 prior).1
  exact ⟨original, stored, same, pos, counts.trans (same tag).symm,
    (support parsed pos).2.2, dec.2.2.2, cpu.2.2.2⟩

/-- The full historical backing needed by OuterSource, now on the
decoded index. Only selected-chain interpretation remains as a policy
premise. Physical capture fidelity is separate. -/
theorem backed (facts : Interprets book env)
    (ok : check bits env book a c log qs b m ev = some (db, v)) :
    let src := SourceHistory.source book a
    let x := atIndex (SubmissionBinding.atHistory b m ev) db
    OuterSource.Backed bits env src.previous src.older x src.block := by
  intro src x
  obtain ⟨_, link, original⟩ := check_iff.mp ok
  have auth := (SourceHistory.readback facts original).1
  obtain ⟨_, _, _, active, numberEq, parent⟩ := SourceHistory.gate_parts (joined_reads link).1
  refine ⟨auth.old, auth.link, auth.attached, (readback ok).2.1, ?_, active⟩
  change V33.NativeRoute.prior (atIndex (SubmissionBinding.atHistory b m ev) db).ctx =
    ⟨a.current.block.height, a.current.block.nevm⟩
  rw [V33.NativeRoute.prior, numberEq, parent, Nat.add_sub_cancel]

theorem origin (facts : Interprets book env) (width : 32 ≤ bits)
    (ok : check bits env book a c log qs b m ev = some (db, v)) :
    let src := SourceHistory.source book a
    let x := atIndex (SubmissionBinding.atHistory b m ev) db
    OuterSource.Origin bits env src.older x src.block a.wire v.observed.files.carrier ∧
    (liveKey v.observed.files.carrier, be 8 (db.live v.observed.files.carrier)) ∈ c.space := by
  intro src x
  have cert := (SourceHistory.check_iff.mp (readback ok).1).2
  have p := SourceReadback.certify_iff.mp cert
  obtain ⟨seen, pick, all⟩ := OuterSource.entry_parts p.source.entry
  have batch : x.batch = (selection b).batch :=
    OuterSource.batch_at (selection b) (OuterSource.program b m) ev.journal
  rw [← batch] at seen
  obtain ⟨rel, up, _⟩ := OuterSource.inspect_iff.mp seen
  have bound := OuterSource.bind_bytes rel up
  refine ⟨OuterSource.origin width (backed facts ok) bound pick all, ?_⟩
  rw [bound.tag]
  exact (readback ok).2.2.2.2.2.1

/-- Any mismatched counter fails the chronological check, including
a well-encoded positive for a key that does not occur in the window. -/
theorem inconsistent (kind : legal e = true) (mem : (liveKey e, val) ∈ c.space)
    (wrong : number val ≠ (SourceHistory.after book a).live e) :
    check bits env book a c log qs b m ev = none := by
  cases eq : check bits env book a c log qs b m ev with
  | none => rfl
  | some result =>
    obtain ⟨db, row⟩ := result
    obtain ⟨parsed, link, _⟩ := check_iff.mp eq
    exact (extra_rejected parsed kind mem wrong (joined_reads link).2.1).elim

theorem omitted (kind : legal e = true) (absent : ∀ v, (liveKey e, v) ∉ c.space)
    (need : 0 < (SourceHistory.after book a).live e) :
    check bits env book a c log qs b m ev = none := by
  cases eq : check bits env book a c log qs b m ev with
  | none => rfl
  | some result =>
    obtain ⟨db, row⟩ := result
    obtain ⟨parsed, link, _⟩ := check_iff.mp eq
    exact (missing_rejected (folded link) parsed kind absent need (joined_reads link).2.1).elim

theorem malformed (bad : valid c ≠ true) : check bits env book a c log qs b m ev = none := by
  simp [check, decode, bad]

theorem physical_receipt (stable : Stable io) (done : walk io none c.space = true)
    (ok : check bits env book a c log qs b m ev = some (db, v)) (q : Hash) :
    let s := SourceHistory.after book a
    readRef (io.get (liveKey (typed q))) =
      some (V33.NativeRoute.History.total s.journal s.head (typed q)) := by
  obtain ⟨parsed, link, _⟩ := check_iff.mp ok
  exact physical_total stable done (folded link) parsed (joined_reads link).2.1 q

/-! ## Independent API observations for a single version

The cursor semantics and actual provenance of these calls cannot be
established by re-encoding the same supplied rows. The point reads are
checked at their real user keys. Ancient values are exclusively the
hashes table. The frozen count must come from the same observation.
-/

theorem partial_rejected {tail : List KV}
    (more : walk io prev (ps ++ (p :: tail)) = true) : walk io prev ps ≠ true := by
  induction ps generalizing prev with
  | nil =>
    intro cut
    rw [walk, decide_eq_true_eq] at cut
    rw [List.nil_append, walk, Bool.and_eq_true, decide_eq_true_eq] at more
    have bad := more.1
    rw [cut] at bad
    cases Option.some.inj bad
  | cons y ys ih =>
    intro cut
    rw [List.cons_append, walk, Bool.and_eq_true] at more
    rw [walk, Bool.and_eq_true] at cut
    exact ih (prev := some y.1) more.2 cut.2

structure Reads where
  cursor : Cursor
  frozen : Option Nat
  ancientHash : Nat → Option Buf

def hashRead (reads : Reads) (frozen n : Nat) : Option (Option Buf) :=
  if n < frozen then (reads.ancientHash n).map some
  else reads.cursor.get (canonicalKey n)

def points (reads : Reads) (c : Capture) (n : Nat) : Bool :=
  decide (hashRead reads c.frozen n = some (some (be 32 (c.block n).toNat)) ∧
    reads.cursor.get (journalKey n) =
      some ((c.cell n).bind fun f => f.journal.map Prod.snd))

def observed (reads : Reads) (c : Capture) : Bool :=
  decide (reads.frozen = some c.frozen ∧
    reads.cursor.get metaKey = some (some c.metadata.2)) &&
  walk reads.cursor none c.space &&
  (List.range c.frames.length).all (fun i => points reads c (c.floor + i))

variable {reads : Reads}

theorem observed_parts (ok : observed reads c = true) :
    reads.frozen = some c.frozen ∧ reads.cursor.get metaKey = some (some c.metadata.2) ∧
    walk reads.cursor none c.space = true ∧
    ∀ i ∈ List.range c.frames.length, points reads c (c.floor + i) = true := by
  simp only [observed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  exact ⟨ok.1.1.1, ok.1.1.2, ok.1.2, ok.2⟩

theorem observed_row (seen : observed reads c = true) (ok : valid c = true)
    (lo : c.floor ≤ n) (hi : n ≤ c.head) :
    hashRead reads c.frozen n = some (some (be 32 (c.block n).toNat)) ∧
    (reads.cursor.get (journalKey n) = some (some (rlpList (c.journal n))) ∨
      (n = 0 ∧ c.journal n = [] ∧ reads.cursor.get (journalKey n) = some none)) := by
  have len := (boundaries ok).2.2.2.2.2
  have h := (observed_parts seen).2.2.2 (n - c.floor) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo, points, decide_eq_true_eq] at h
  obtain ⟨f, get, _, row, _, _, accepted, _⟩ := retained ok lo hi
  obtain ⟨_, _, gen, raw⟩ := row_spec accepted
  refine ⟨h.1, ?_⟩
  have read := h.2
  rw [get, Option.bind_some] at read
  rcases raw with presentRow | missing
  · left
    rw [row, read, presentRow, Option.map_some]
  · right
    refine ⟨missing.1, row.trans (gen missing.1), ?_⟩
    simp [read, missing.2]

/-- A stricter entry point for independently available API observations.
It additionally requires clean iterator termination and all point reads.
The logical decoder alone carries no claim about a physical database. -/
def witnessed (bits : Nat) (env : Policy) (book : Book) (a : Record) (c : Capture)
    (reads : Reads) (log : SourceReadback.Log) (qs : List (Command U)) (b : Bound U)
    (m : Engine B K A) (ev : Evidence D) : Option (Index × SubmissionBinding.Row U D) :=
  if observed reads c then check bits env book a c log qs b m ev else none

theorem witnessed_iff :
    witnessed bits env book a c reads log qs b m ev = some (db, v) ↔
    observed reads c = true ∧ check bits env book a c log qs b m ev = some (db, v) := by
  unfold witnessed
  split
  · rename_i seen
    exact ⟨fun ok => ⟨seen, ok⟩, fun h => h.2⟩
  · rename_i miss
    exact ⟨fun no => by contradiction, fun h => (miss h.1).elim⟩

theorem witnessed_snapshot (stable : Stable reads.cursor)
    (ok : witnessed bits env book a c reads log qs b m ev = some (db, v)) :
    let s := SourceHistory.after book a
    SourceHistory.check bits env book a log qs b m ev = some v ∧ Persisted s db ∧
    reads.frozen = some c.frozen ∧
    reads.cursor.get metaKey = some (some (1 :: (be 8 s.head ++ be 8 s.floor))) ∧
    (∀ n, s.floor ≤ n → n ≤ s.head →
      hashRead reads c.frozen n = some (some (be 32 (s.canonical n).toNat)) ∧
      (reads.cursor.get (journalKey n) = some (some (rlpList (s.journal n))) ∨
        (n = 0 ∧ s.journal n = [] ∧ reads.cursor.get (journalKey n) = some none))) ∧
    ∀ q, readRef (reads.cursor.get (liveKey (typed q))) =
      some (V33.NativeRoute.History.total s.journal s.head (typed q)) := by
  intro s
  obtain ⟨seen, checkOK⟩ := witnessed_iff.mp ok
  obtain ⟨frozen, metadata, walkOK, _⟩ := observed_parts seen
  obtain ⟨good, eq⟩ := decode_iff.mp (check_iff.mp checkOK).1
  obtain ⟨original, stored, _⟩ := readback checkOK
  have top : c.head = s.head := (congrArg Index.head eq).trans stored.head
  have base : c.floor = s.floor := (congrArg Index.floor eq).trans stored.floor
  refine ⟨original, stored, frozen, ?_, ?_, physical_receipt stable walkOK checkOK⟩
  · rw [metadata, (boundaries good).1, ← top, ← base]
  · intro i lo hi
    have lower : c.floor ≤ i := by rw [base]; exact lo
    have upper : i ≤ c.head := by rw [top]; exact hi
    have low : db.floor ≤ i := by rw [stored.floor]; exact lo
    have high : i ≤ db.head := by rw [stored.head]; exact hi
    have canon : c.block i = s.canonical i :=
      (congrArg (fun d : Index => d.canonical i) eq).trans (stored.canonical i low high)
    have journal : c.journal i = s.journal i :=
      (congrArg (fun d : Index => d.journal i) eq).trans (stored.rows i low high)
    rw [← canon, ← journal]
    exact observed_row seen good lower upper

/-- Use this projection with review and audit_eq for the stricter path.
An incomplete observation becomes a missing evidence case in the same
population. It never removes the job, its attempts or its report. -/
def observedCapture (reads : Reads) (capture : Option (Record × Capture)) :
    Option (Record × Capture) :=
  match capture with
  | none => none
  | some pair => if observed reads pair.2 then some pair else none

/-! ## The independent outcome is never an input to the storage check -/

theorem failed (width : 32 ≤ bits)
    (bad : r.returned = false ∨ SubmissionBinding.resolve r = none)
    (ok : check bits env book a c log qs b m ev = some (db, v)) :
    Persisted (SourceHistory.after book a) db ∧
    SubmissionBinding.examine bits env.bad qs b m ev (SourceHistory.source book a) r = none ∧
    (∀ z, (verdict bits env.bad qs b m ev r z).covered ≠ true) ∧
    ReleaseDebits.journalCost ev.journal =
      (v.observed.attempts.map ReleaseDebits.attemptCost).sum ∧
    ReleaseDebits.journalCost ev.journal ≤ ReleaseDebits.cpuLimit := by
  obtain ⟨history, stored, _⟩ := readback ok
  obtain ⟨noneSeen, no, cost⟩ := SourceHistory.unresolved width bad history
  exact ⟨stored, noneSeen, no, cost, (SourceHistory.stopped width history).2.2.2.2⟩

theorem negative (width : 32 ≤ bits) (flag : r.returned = false)
    (ok : check bits env book a c log qs b m ev = some (db, v)) :
    let report := verdict bits env.bad qs b m ev r none
    SubmissionBinding.recover r = some none ∧
    report.recorded = true ∧ report.review = false ∧ report.covered = false ∧
    (report.onWire = true ↔
      r.sent = none ∨ ∃ w, r.sent = some w ∧ SubmissionBinding.readNative w = none) ∧
    (∀ z, (verdict bits env.bad qs b m ev r z).covered ≠ true) ∧
    ReleaseDebits.journalCost ev.journal =
      (v.observed.attempts.map ReleaseDebits.attemptCost).sum :=
  SourceHistory.negative width flag (readback ok).1

theorem selected (validClaim : NativeChain.Digest → Prop) (facts : Interprets book env)
    (width : 32 ≤ bits) (ok : check bits env book a c log qs b m ev = some (db, v))
    (returned : r.returned = true) (bytes : r.registers = v.observed.files.registers)
    (tested : SubmissionBinding.reference bits env.bad r = true) :
    let x := SubmissionBinding.atHistory b m ev
    let tag := v.observed.files.carrier
    let z := answer r.sent
    (liveKey tag, be 8 (db.live tag)) ∈ c.space ∧
    (verdict bits env.bad qs b m ev r z).covered = true ∧
    (verdict bits env.bad qs b m ev r z).review ≠ true ∧
    r.registers.length = 64 ∧
    v.observed.call.core = r.registers.drop 32 ++ r.registers.take 32 ∧
    ∃ w tr, r.sent = some w ∧
      V33.NativeRoute.Release.accepts bits env.bad w tag = true ∧
      OuterDelivery.Selected validClaim bits env.bad (OuterDelivery.atWire x w) tr ∧
      some (OuterDelivery.pair tr) = z ∧
      (NC4.Sparse.ManyPilot.decode (w.drop 4) = some v.report.tr.retained ↔
        (book.raw a.current.block.source).bind (fun ps => ps[a.ordinal]?) = some (w, tag)) := by
  obtain ⟨covered, clear, _, _, size, core, w, tr, sent, acc, sel, pair, same, _⟩ :=
    SourceHistory.selected validClaim facts width (readback ok).1 returned bytes tested
  exact ⟨(origin facts width ok).2, covered, clear, size, core, w, tr, sent, acc, sel, pair, same⟩

/-- Missing evidence, iterator errors, duplicate scopes, rejected
commands, malformed records and failed comparisons all keep the same
independent verdict. No entry is removed from the experiment. -/
def review (bits : Nat) (env : Policy) (book : Book) (capture : Option (Record × Capture))
    (log : SourceReadback.Log) (qs : List (Command U)) (b : Bound U)
    (m : Engine B K A) (ev : Evidence D) (r : Readback) (z : Result) : Bool :=
  match capture.bind (fun pair => check bits env book pair.1 pair.2 log qs b m ev) with
  | none => (verdict bits env.bad qs b m ev r z).review
  | some (_, row) =>
    z.isSome && decide (z.map ReleaseIndependent.native ≠ some row.observed.files.registers)

/-- The observed path falls back on the unmodified verdict if the
cursor or a point read fails, even with an otherwise usable history. -/
theorem observation_failure (error : observed reads c ≠ true) (z : Result) :
    review bits env book (observedCapture reads (some (a, c))) log qs b m ev r z =
      (verdict bits env.bad qs b m ev r z).review := by
  have drop : observedCapture reads (some (a, c)) = none := ite_eq_right error
  exact congrArg (fun item => review bits env book item log qs b m ev r z) drop

theorem review_exact (width : 32 ≤ bits) (capture : Option (Record × Capture)) (z : Result) :
    review bits env book capture log qs b m ev r z = true ↔
    (verdict bits env.bad qs b m ev r z).review = true := by
  unfold review
  cases eq : capture.bind (fun pair => check bits env book pair.1 pair.2 log qs b m ev) with
  | none => rfl
  | some result =>
    obtain ⟨db, row⟩ := result
    obtain ⟨pair, _, pass⟩ := Option.bind_eq_some_iff.mp eq
    have prior := (check_iff.mp pass).2.2
    have old := SourceHistory.review_exact (env := env) (book := book) (log := log)
      (qs := qs) (b := b) (m := m) (ev := ev) (r := r) width (some pair.1) z
    unfold SourceHistory.review at old
    rw [Option.bind_some, prior] at old
    exact old

section Population

open Finset
variable {C T : Type} (labels : C → T) (jobs : T → Bound U)
  (build : C → FixedExecution.App U → Engine B K A) (obs : C → Evidence D)
  (commands : List (Command U)) (logs : C → SourceReadback.Log)
  (books : C → Book) (captures : C → Option (Record × Capture))
  (records : C → Readback) (result : C → Result) (cs : Finset C)

theorem audit_eq (width : 32 ≤ bits) :
    (cs.filter fun i => review bits env (books i) (captures i) (logs i) commands
      (jobs (labels i)) (build i (jobs (labels i)).app) (obs i) (records i) (result i) = true) =
    AcceptedClasses.audit (FixedExecution.family labels jobs build) obs cs
      (AcceptedClasses.collect commands) result := by
  rw [← ReleaseIndependent.audit_eq labels jobs build obs
    (fun i => SubmissionBinding.index commands (jobs (labels i)).app.scope)
    bits env.bad records result commands cs]
  ext i
  rw [mem_filter, mem_filter]
  exact and_congr_right fun _ => review_exact width (captures i) (result i)

theorem observed_audit_eq (width : 32 ≤ bits) (api : C → Reads) :
    (cs.filter fun i => review bits env (books i) (observedCapture (api i) (captures i))
      (logs i) commands (jobs (labels i)) (build i (jobs (labels i)).app)
      (obs i) (records i) (result i) = true) =
    AcceptedClasses.audit (FixedExecution.family labels jobs build) obs cs
      (AcceptedClasses.collect commands) result :=
  audit_eq (env := env) labels jobs build obs commands logs books
    (fun i => observedCapture (api i) (captures i)) records result cs width

end Population

#print axioms KV
#print axioms JournalRow
#print axioms before
#print axioms irreflexive
#print axioms transitive
#print axioms ordered
#print axioms follows
#print axioms unique_keys
#print axioms legal
#print axioms legal_typed
#print axioms liveKey
#print axioms marker
#print axioms marker_length
#print axioms separate
#print axioms ordinary_separate
#print axioms heightOf
#print axioms ownerOf
#print axioms metaKey
#print axioms canonicalKey
#print axioms journalKey
#print axioms payloadRows
#print axioms payload
#print axioms rlpList
#print axioms parseRow
#print axioms rowOK
#print axioms row_spec
#print axioms Canonical
#print axioms Frame
#print axioms Frame.block
#print axioms Frame.entries
#print axioms canonicalAt
#print axioms Capture
#print axioms Capture.head
#print axioms Capture.floor
#print axioms Capture.cell
#print axioms Capture.block
#print axioms Capture.journal
#print axioms metadata
#print axioms frameOK
#print axioms windowOK
#print axioms counterOK
#print axioms heightOK
#print axioms recordOK
#print axioms valid
#print axioms parts
#print axioms boundaries
#print axioms retained
#print axioms count_bytes
#print axioms classify
#print axioms marker_iff
#print axioms table
#print axioms seek
#print axioms Capture.index
#print axioms decode
#print axioms decode_iff
#print axioms no_duplicates
#print axioms seek_record
#print axioms seek_authorized
#print axioms hit
#print axioms present
#print axioms support
#print axioms zero_iff
#print axioms typed_lookup
#print axioms Cursor
#print axioms later
#print axioms Stable
#print axioms walk
#print axioms seen_value
#print axioms seen_absent
#print axioms ended
#print axioms readRef
#print axioms physical_read
#print axioms matchesState
#print axioms matched
#print axioms persisted
#print axioms all_live
#print axioms physical_total
#print axioms extra_rejected
#print axioms missing_rejected
#print axioms stateOf
#print axioms stored_intro
#print axioms stored_trans
#print axioms atIndex
#print axioms joined
#print axioms joined_reads
#print axioms folded
#print axioms full_snapshot
#print axioms check
#print axioms check_iff
#print axioms readback
#print axioms backed
#print axioms origin
#print axioms inconsistent
#print axioms omitted
#print axioms malformed
#print axioms physical_receipt
#print axioms partial_rejected
#print axioms Reads
#print axioms hashRead
#print axioms points
#print axioms observed
#print axioms observed_parts
#print axioms observed_row
#print axioms witnessed
#print axioms witnessed_iff
#print axioms witnessed_snapshot
#print axioms observedCapture
#print axioms failed
#print axioms negative
#print axioms selected
#print axioms review
#print axioms observation_failure
#print axioms review_exact
#print axioms audit_eq
#print axioms observed_audit_eq

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.SourceLiveIndex
