import NativeWorkArchiveReader
import NativeWorkVerifierSuffix
import NativeWorkTranscriptSteps

/-!
FF09 terminal suffix. The first argument to run is the complete reader
file. The second is the independent 1433-word CPU suffix. Both use LE32.

The structural codec preserves both recorded IDs and both cursors,
including disagreements. The checked decoder requires the terminal range
and every absolute ID in order. The joint check compares all work words
with the independently audited reader. No prefix is created by decoding.
Relating the two supplied files to one actual execution is external.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.SuffixWire
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf words_bytes bytes_words)
open HashRead (Block)
open VerifierSuffix (Window Trace Marker Event Obs Work window compact rows)
open VerifierReads (Entry)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

def wordCount := 5 + 68 * 11 + 68 * 10
def byteCount := 4 * wordCount

theorem sizes : wordCount = 1433 ∧ byteCount = 5732 := ⟨rfl,rfl⟩

def toArray (bs : List Byte) : ByteArray := ⟨(bs.map UInt8.ofBitVec).toArray⟩

theorem bytes_toArray (xs : List Byte) : ArchiveReader.bytes (toArray xs) = xs := by
  simp [ArchiveReader.bytes,toArray,List.map_map,Function.comp_def]

theorem toArray_bytes (b : ByteArray) : toArray (ArchiveReader.bytes b) = b := by
  cases b
  simp [ArchiveReader.bytes,toArray,List.map_map,Function.comp_def]

private theorem bytes_length (b : ByteArray) : (ArchiveReader.bytes b).length = b.size := by
  rw [ArchiveReader.bytes,List.length_map,Array.length_toList]
  rfl

private theorem bytesOf_length (ws : Words) : (bytesOf ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (NC4.Sparse.le x ++ bytesOf xs).length = _
    rw [List.length_append,show (NC4.Sparse.le x).length = 4 from rfl,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- Rust's checked narrowing for counts, marker cursors and absolute IDs. -/
def narrow (i : Nat) : Option Word :=
  if i < 2^32 then some (BitVec.ofNat 32 i) else none

theorem narrow_iff (i : Nat) (x : Word) : narrow i = some x ↔ x.toNat = i := by
  rw [narrow,Option.ite_none_right_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨h,rfl⟩
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  · rintro rfl
    exact ⟨x.isLt,by simp⟩

def nonce (lo hi : Word) : UInt64 :=
  UInt64.ofNatLT (Statement.packedNonce lo hi) (Statement.limbs lo hi).1

theorem nonce_iff (lo hi : Word) (n : UInt64) :
    nonce lo hi = n ↔
    BitVec.ofNat 32 n.toNat = lo ∧ BitVec.ofNat 32 (n.toNat / 2^32) = hi := by
  constructor
  · rintro rfl
    let b : Block := fun _ => 0
    have h := VerifierSuffix.row_nonce ⟨b,lo,hi,0,b⟩
    exact ⟨h.1.symm,h.2.symm⟩
  · rintro ⟨rfl,rfl⟩
    let b : Block := fun _ => 0
    exact VerifierSuffix.packed b n 0 b

private def block (ws : Words) : Option (Block × Words) :=
  let front := ws.take 8
  if h : front.length = 8 then
    some (fun j => front[j.val]'(by rw [h]; exact j.isLt),ws.drop 8)
  else none

private theorem block_iff (ws : Words) (b : Block) (tail : Words) :
    block ws = some (b,tail) ↔ ws = List.ofFn b ++ tail := by
  constructor
  · intro ok
    simp only [block] at ok
    split at ok
    · rename_i h
      cases Option.some.inj ok
      have eq : ws.take 8 = List.ofFn (fun j : Fin 8 =>
          (ws.take 8)[j.val]'(by rw [h]; exact j.isLt)) := by
        apply List.ext_getElem
        · rw [List.length_ofFn,h]
        intro i _ _
        rw [List.getElem_ofFn]
      exact (List.take_append_drop 8 ws).symm.trans (congrArg (· ++ ws.drop 8) eq)
    contradiction
  · rintro rfl
    simp only [block,List.take_left' List.length_ofFn,List.drop_left' List.length_ofFn,
      List.length_ofFn,dite_true,Option.some.injEq,Prod.mk.injEq,and_true]
    funext j
    rw [List.getElem_ofFn]

/-- The event section contains no digest. Its remaining input is
precisely the unconsumed observation section. -/
def putEvents : Nat → List Event → Words → Option Words
  | 0,[],tail => some tail
  | n+1,.verification b id bits :: es,tail => do
    let rest ← putEvents n es tail
    return List.ofFn b ++ BitVec.ofNat 32 id.toNat ::
      BitVec.ofNat 32 (id.toNat / 2^32) :: bits :: rest
  | _,_,_ => none

def getEvents : Nat → Words → Option (List Event × Words)
  | 0,ws => some ([],ws)
  | n+1,ws => do
    let (b,more) ← block ws
    let lo :: hi :: bits :: rest := more | none
    let (es,tail) ← getEvents n rest
    return (.verification b (nonce lo hi) bits :: es,tail)

theorem events_iff (n : Nat) (ws : Words) (es : List Event) (tail : Words) :
    getEvents n ws = some (es,tail) ↔ putEvents n es tail = some ws := by
  induction n generalizing ws es with
  | zero => cases es <;> simp [getEvents,putEvents,eq_comm]
  | succ n ih =>
    constructor
    · intro h
      rw [getEvents,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨⟨b,xs⟩,hb,h⟩ := h
      rw [(block_iff ..).mp hb]
      dsimp only at h
      split at h
      · rename_i lo hi bits rest
        rw [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨⟨ys,zs⟩,hy,h⟩ := h
        cases Option.some.inj h
        have limbs := (nonce_iff lo hi _).mp rfl
        rw [putEvents,(ih ..).mp hy]
        simp only [Option.bind_eq_bind,Option.bind_some,limbs.1,limbs.2]
        rfl
      contradiction
    · intro h
      cases es with
      | nil => contradiction
      | cons e es =>
        cases e with
        | search => contradiction
        | verification b id bits =>
          rw [putEvents,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
          obtain ⟨rest,more,h⟩ := h
          cases Option.some.inj h
          rw [getEvents,Option.bind_eq_bind,(block_iff _ b _).mpr rfl,Option.bind_some]
          simp only [Option.bind_eq_bind,(ih ..).mpr more,Option.bind_some,
            (nonce_iff _ _ id).mpr ⟨rfl,rfl⟩]
          rfl

theorem events_size {n : Nat} {es : List Event} {ws tail : Words}
    (ok : putEvents n es tail = some ws) :
    es.length = n ∧ ws.length = 11*n + tail.length := by
  induction n generalizing es ws with
  | zero =>
    cases es with
    | nil => cases Option.some.inj ok; simp
    | cons => contradiction
  | succ n ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      cases e with
      | search => contradiction
      | verification =>
        rw [putEvents,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
        obtain ⟨rest,h,ok⟩ := ok
        cases Option.some.inj ok
        obtain ⟨len,size⟩ := ih h
        simp only [List.length_append,List.length_ofFn,List.length_cons,len,size]
        exact ⟨trivial,by omega⟩

/-- Each group is the unfiltered Event immediately followed by Digest.
The two ids are serialized independently, even if they disagree. -/
def putObs : Nat → List Obs → Option Words
  | 0,[] => some []
  | 0,_ :: _ => none
  | n+1,zs => match zs with
    | .event i :: .digest j b :: os => do
      let x ← narrow i
      let y ← narrow j
      let tail ← putObs n os
      return x :: y :: (List.ofFn b ++ tail)
    | _ => none

def getObs : Nat → Words → Option (List Obs)
  | 0,[] => some []
  | n+1,x :: y :: ws => do
    let (b,tail) ← block ws
    let os ← getObs n tail
    return .event x.toNat :: .digest y.toNat b :: os
  | _,_ => none

theorem obs_iff (n : Nat) (ws : Words) (os : List Obs) :
    getObs n ws = some os ↔ putObs n os = some ws := by
  induction n generalizing ws os with
  | zero => cases os <;> cases ws <;> simp [getObs,putObs]
  | succ n ih =>
    constructor
    · intro h
      cases ws with
      | nil => contradiction
      | cons x ws =>
        cases ws with
        | nil => contradiction
        | cons y ws =>
          rw [getObs,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
          obtain ⟨⟨b,tail⟩,hb,h⟩ := h
          rw [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
          obtain ⟨ys,hy,h⟩ := h
          cases Option.some.inj h
          rw [putObs,(block_iff ..).mp hb]
          simp only [Option.bind_eq_bind,(narrow_iff _ x).mpr rfl,(narrow_iff _ y).mpr rfl,
            Option.bind_some,(ih ..).mp hy]
          rfl
    · intro h
      cases os with
      | nil => contradiction
      | cons a os =>
        cases a <;> try contradiction
        cases os with
        | nil => contradiction
        | cons b os =>
          cases b <;> try contradiction
          rename_i i j b
          rw [putObs] at h
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,narrow_iff] at h
          obtain ⟨x,rfl,y,rfl,tail,rest,h⟩ := h
          cases Option.some.inj h
          rw [getObs,Option.bind_eq_bind,(block_iff _ b _).mpr rfl,Option.bind_some]
          simp only [Option.bind_eq_bind,Option.bind_some,(ih ..).mpr rest]
          rfl

theorem obs_size {n : Nat} {os : List Obs} {ws : Words} (ok : putObs n os = some ws) :
    os.length = 2*n ∧ ws.length = 10*n := by
  induction n generalizing os ws with
  | zero =>
    cases os with
    | nil => cases Option.some.inj ok; exact ⟨rfl,rfl⟩
    | cons => contradiction
  | succ n ih =>
    cases os with
    | nil => contradiction
    | cons a os =>
      cases a <;> try contradiction
      cases os with
      | nil => contradiction
      | cons b os =>
        cases b <;> try contradiction
        rw [putObs] at ok
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,_,_,tail,h,ok⟩ := ok
        cases Option.some.inj ok
        obtain ⟨len,size⟩ := ih h
        simp only [List.length_cons,List.length_append,List.length_ofFn,len,size,Nat.mul_succ]
        exact ⟨trivial,by omega⟩

/-- Literal Rust layout. Neither a cursor nor an observation id is
replaced with an expected value. Unsupported shapes have no encoding. -/
def putWords (w : Window) : Option Words :=
  match w.markers with
  | [.finish start,.verified stop] => do
    let total ← narrow w.total
    let first ← narrow start
    let last ← narrow stop
    let obs ← putObs 68 w.observations
    let body ← putEvents 68 w.events obs
    return total :: 0 :: first :: 1 :: last :: body
  | _ => none

def getWords (ws : Words) : Option Window :=
  match ws with
  | total :: tag :: first :: flag :: last :: body =>
    if tag = 0 ∧ flag = 1 then do
      let (es,tail) ← getEvents 68 body
      let os ← getObs 68 tail
      return ⟨total.toNat,[.finish first.toNat,.verified last.toNat],es,os⟩
    else none
  | _ => none

theorem words_iff (ws : Words) (w : Window) :
    getWords ws = some w ↔ putWords w = some ws := by
  constructor
  · intro h
    unfold getWords at h
    split at h <;> try contradiction
    rename_i total tag first flag last body
    simp only [Option.ite_none_right_eq_some,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨rfl,rfl⟩,⟨es,tail⟩,ev,os,obs,h⟩ := h
    cases Option.some.inj h
    have e := (events_iff ..).mp ev
    have o := (obs_iff ..).mp obs
    simp only [putWords,Option.bind_eq_bind,Option.bind_some,(narrow_iff _ total).mpr rfl,
      (narrow_iff _ first).mpr rfl,(narrow_iff _ last).mpr rfl,o,e]
    rfl
  · intro h
    unfold putWords at h
    split at h <;> try contradiction
    rename_i start stop tags
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,narrow_iff] at h
    obtain ⟨total,ht,first,hf,last,hl,tail,obs,body,ev,h⟩ := h
    cases Option.some.inj h
    have e := (events_iff ..).mpr ev
    have o := (obs_iff ..).mpr obs
    simp only [getWords,and_self,ite_true,Option.bind_eq_bind,e,Option.bind_some,o,
      ht,hf,hl,← tags]
    rfl

theorem put_size {ws : Words} {w : Window} (ok : putWords w = some ws) :
    w.total < 2^32 ∧ w.events.length = 68 ∧ w.observations.length = 136 ∧
    ws.length = wordCount := by
  unfold putWords at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,narrow_iff] at ok
  obtain ⟨x,hx,_,_,_,_,tail,obs,body,ev,ok⟩ := ok
  cases Option.some.inj ok
  obtain ⟨a,len⟩ := events_size ev
  obtain ⟨b,k⟩ := obs_size obs
  refine ⟨hx ▸ x.isLt,a,b,?_⟩
  rw [k] at len
  simp only [List.length_cons,len]
  rfl

/-- Structural serialization with checked narrowing, independent of the
reader. Useful also for testing inconsistent, representable counters. -/
def encode (w : Window) : Option ByteArray :=
  (putWords w).map fun ws => toArray (bytesOf ws)

/-- Check the exact size before allocating lists. -/
def parse (data : ByteArray) : Option Window :=
  if data.size = byteCount then (wordsOf (ArchiveReader.bytes data)).bind getWords else none

variable {w : Window} {reader suffix : ByteArray} {es : List Entry} {mem : Entry}

theorem encode_size (ok : encode w = some suffix) :
    suffix.size = byteCount ∧ w.total < 2^32 ∧ w.events.length = 68 ∧
    w.observations.length = 136 := by
  obtain ⟨ws,data,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨lt,ev,obs,len⟩ := put_size data
  refine ⟨?_,lt,ev,obs⟩
  rw [← bytes_length,bytes_toArray,bytesOf_length,len]
  rfl

theorem parse_iff (suffix : ByteArray) (w : Window) :
    parse suffix = some w ↔ encode w = some suffix := by
  rw [parse,Option.ite_none_right_eq_some,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,ws,le,h⟩
    exact Option.map_eq_some_iff.mpr ⟨ws,(words_iff ..).mp h,
      by rw [bytes_words le,toArray_bytes]⟩
  · intro h
    refine ⟨(encode_size h).1,?_⟩
    obtain ⟨ws,data,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨ws,by rw [bytes_toArray,words_bytes],(words_iff ..).mpr data⟩

theorem unique {v : Window} (a : encode w = some suffix) (b : encode v = some suffix) :
    w = v := Option.some.inj (((parse_iff ..).mpr a).symm.trans ((parse_iff ..).mpr b))

/-- Both ids refer to the same absolute event, increasing by one per
pair. Duplicate verification values still consume distinct positions. -/
def ordered : Nat → List Obs → Bool
  | _,[] => true
  | i,.event j :: .digest k _ :: os =>
    decide (j = i) && decide (k = i) && ordered (i+1) os
  | _,_ => false

theorem ordered_at {start : Nat} {os : List Obs} (ok : ordered start os = true)
    (i : Nat) (bound : 2*i < os.length) :
    os[2*i]? = some (.event (start+i)) ∧
    ∃ b, os[2*i+1]? = some (.digest (start+i) b) := by
  induction i generalizing os start with
  | zero =>
    cases os with
    | nil => contradiction
    | cons x os =>
      cases x <;> try contradiction
      cases os with
      | nil => contradiction
      | cons y os =>
        cases y <;> try contradiction
        simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨rfl,rfl⟩,_⟩ := ok
        exact ⟨rfl,_,rfl⟩
  | succ i ih =>
    cases os with
    | nil => contradiction
    | cons x os =>
      cases x <;> try contradiction
      cases os with
      | nil => contradiction
      | cons y os =>
        cases y <;> try contradiction
        rw [ordered,Bool.and_eq_true] at ok
        rw [List.length_cons,List.length_cons,Nat.mul_succ] at bound
        have h := ih ok.2 (by omega)
        rw [show start + 1 + i = start + (i+1) by omega] at h
        rw [Nat.mul_succ]
        exact h

private theorem ordered_pairs (start : Nat) (rs : List Work) :
    ordered start (VerifierSuffix.pairs start rs) = true := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih => simp only [VerifierSuffix.pairs,ordered,decide_true,ih,Bool.and_self]

def proper (w : Window) : Bool :=
  match w.markers with
  | [.finish first,.verified last] =>
    decide (first + 68 = w.total) && decide (last = w.total) && ordered first w.observations
  | _ => false

/-- Check structure, exact length, marker arithmetic and both absolute
ids without consulting a reader. Use run for event and digest contents. -/
def decode (suffix : ByteArray) : Option Window :=
  (parse suffix).filter proper

theorem decode_iff (suffix : ByteArray) (w : Window) :
    decode suffix = some w ↔ encode w = some suffix ∧ proper w = true := by
  rw [decode,Option.filter_eq_some_iff,parse_iff]

theorem decoded (ok : decode suffix = some w) :
    let first := w.total - 68
    encode w = some suffix ∧ suffix.size = 5732 ∧ 68 ≤ w.total ∧ w.total < 2^32 ∧
    w.markers = [.finish first,.verified w.total] ∧ w.events.length = 68 ∧
    w.observations.length = 136 ∧
    ∀ i, i < 68 → w.observations[2*i]? = some (.event (first+i)) ∧
      ∃ b, w.observations[2*i+1]? = some (.digest (first+i) b) := by
  obtain ⟨wire,valid⟩ := (decode_iff ..).mp ok
  obtain ⟨size,lt,es,os⟩ := encode_size wire
  unfold proper at valid
  split at valid <;> try contradiction
  rename_i start stop tags
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨a,b⟩,ids⟩ := valid
  dsimp only
  rw [show w.total - 68 = start by omega]
  rw [b] at tags
  exact ⟨wire,size,by omega,lt,tags,es,os,fun i hi => ordered_at ids i (by omega)⟩

/-- The actual window a matching reader determines, up to its external
event count. Work rows are in verification order, with all repeats. -/
def expected (total : Nat) (rs : List Work) : Window :=
  let first := total - rs.length
  ⟨total,[.finish first,.verified total],rs.map VerifierSuffix.eventOf,
    VerifierSuffix.pairs first rs⟩

theorem window_eq (w : Window) (rs : List Work) :
    w.check rs = true ↔
      0 < rs.length ∧ rs.length ≤ w.total ∧ w = expected w.total rs := by
  rw [VerifierSuffix.window_exact]
  dsimp only
  constructor
  · rintro ⟨pos,h,m,e,o⟩
    refine ⟨pos,by omega,?_⟩
    cases w
    exact Window.mk.injEq .. |>.mpr ⟨rfl,m,e,o⟩
  · rintro ⟨pos,h,eq⟩
    refine ⟨pos,by omega,congrArg Window.markers eq,congrArg Window.events eq,
      congrArg Window.observations eq⟩

private theorem row_count (ok : VerifierReads.audit es mem (ArchiveReader.bytes reader) = true) :
    (rows es mem).length = 68 := by
  simp [VerifierSuffix.rows,(VerifierReads.accounted ok).1]

theorem compact_proper (ok : compact w es mem (ArchiveReader.bytes reader) = true) :
    proper w = true := by
  rw [VerifierSuffix.compact,Bool.and_eq_true,window_eq] at ok
  obtain ⟨audit,_,le,eq⟩ := ok
  rw [eq,proper,expected]
  have len := row_count audit
  simp only [Bool.and_eq_true,decide_eq_true_eq,ordered_pairs]
  exact ⟨⟨by omega,trivial⟩,trivial⟩

/-- Read the fixed-size suffix first. The independent file is the full
reader, with every verification, raw copy and iterator block. -/
def check (reader suffix : ByteArray) : Option (Window × List Entry × Entry) := do
  let w ← decode suffix
  let (es,mem) ← ArchiveReader.decode reader
  if compact w es mem (ArchiveReader.bytes reader) then some (w,es,mem) else none

/-- CLI entry point. Arguments are reader bytes followed by suffix bytes. -/
def run (reader suffix : ByteArray) : Bool := (check reader suffix).isSome

theorem check_iff :
    check reader suffix = some (w,es,mem) ↔
    encode w = some suffix ∧ ArchiveReader.decode reader = some (es,mem) ∧
      compact w es mem (ArchiveReader.bytes reader) = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨v,hv,⟨xs,m⟩,data,ok⟩
    rw [Option.ite_none_right_eq_some] at ok
    obtain ⟨yes,eq⟩ := ok
    cases Option.some.inj eq
    exact ⟨((decode_iff ..).mp hv).1,data,yes⟩
  · rintro ⟨wire,data,yes⟩
    exact ⟨w,(decode_iff ..).mpr ⟨wire,compact_proper yes⟩,(es,mem),data,
      Option.ite_none_right_eq_some.mpr ⟨yes,rfl⟩⟩

theorem run_iff (reader suffix : ByteArray) :
    run reader suffix = true ↔
      ∃ w es mem, encode w = some suffix ∧ ArchiveReader.decode reader = some (es,mem) ∧
        compact w es mem (ArchiveReader.bytes reader) = true := by
  rw [run,Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨v,xs,m⟩,ok⟩
    exact ⟨v,xs,m,check_iff.mp ok⟩
  · rintro ⟨v,xs,m,h⟩
    exact ⟨(v,xs,m),check_iff.mpr h⟩

theorem checked (ok : check reader suffix = some (w,es,mem)) :
    decode suffix = some w ∧ encode w = some suffix ∧
    ArchiveReader.decode reader = some (es,mem) ∧
    ArchiveReader.bytes reader = VerifierReads.wire es mem ∧
    VerifierSuffix.checks (VerifierSuffix.terminal es mem) = rows es mem ∧
    (rows es mem).length = 68 ∧
    w = expected w.total (rows es mem) := by
  obtain ⟨wire,data,cmp⟩ := check_iff.mp ok
  obtain ⟨valid,exactWindow⟩ := Bool.and_eq_true_iff.mp cmp
  exact ⟨(decode_iff ..).mpr ⟨wire,compact_proper cmp⟩,wire,data,
    (ArchiveReader.wire_exact data).2,VerifierSuffix.terminal_checks _ _,
    row_count valid,((window_eq ..).mp exactWindow).2.2⟩

variable {t : Trace}

/-- Relate the two-file check to the full trace. The only link to the
Rust suffix is its exact structural encoding. No assumption about the
correctness of any digest, id or cursor occurs in this premise. -/
theorem trace_iff (emitted : encode (window t 68) = some suffix) :
    run reader suffix = true ↔
      ∃ es mem, ArchiveReader.decode reader = some (es,mem) ∧
        VerifierSuffix.audit t es mem (ArchiveReader.bytes reader) = true := by
  rw [run_iff]
  constructor
  · rintro ⟨v,xs,m,wire,data,cmp⟩
    rw [unique wire emitted] at cmp
    exact ⟨xs,m,data,(VerifierSuffix.compact_iff ..).mp cmp⟩
  · rintro ⟨xs,m,data,valid⟩
    exact ⟨_,xs,m,emitted,data,(VerifierSuffix.compact_iff ..).mpr valid⟩

/-- With faithful independent exports, the two executable tests agree
with the existing archive decoder and R7's model of check_verifier_work. -/
theorem rust_iff {reads : List VerifierSuffix.Read}
    (events : encode (window t 68) = some suffix)
    (raw : VerifierSuffix.encode reads = ArchiveReader.bytes reader) :
    run reader suffix = true ↔
      (ArchiveReader.decode reader).isSome = true ∧
      VerifierSuffix.checkVerifierWork t reads = true := by
  rw [trace_iff events,Option.isSome_iff_exists]
  constructor
  · rintro ⟨xs,m,data,h⟩
    rw [← raw,VerifierSuffix.rust_iff] at h
    exact ⟨⟨_,data⟩,h.2⟩
  · rintro ⟨⟨⟨xs,m⟩,data⟩,h⟩
    have valid := ArchiveReader.decoded data
    rw [← raw] at valid
    exact ⟨xs,m,data,by rw [← raw,VerifierSuffix.rust_iff]; exact ⟨valid,h⟩⟩

theorem actual_window (ok : check reader suffix = some (w,es,mem))
    (emitted : encode (window t 68) = some suffix) :
    w = window t 68 ∧
    VerifierSuffix.audit t es mem (ArchiveReader.bytes reader) = true ∧
    VerifierSuffix.recover t 68 = some (rows es mem) := by
  obtain ⟨wire,_,cmp⟩ := check_iff.mp ok
  have same := unique wire emitted
  rw [same] at cmp
  have full := (VerifierSuffix.compact_iff ..).mp cmp
  exact ⟨same,full,(VerifierSuffix.terminal_exact full).2.2.2.2.2.2.2⟩

/- A second characterization in literal wire order. It also proves
that narrowing always succeeds on a matching representable terminal
window, including the largest possible u32 total. -/
def eventWords (r : Work) : Words :=
  List.ofFn r.seed ++ [r.lo,r.hi,r.bits]

def observationWords (start : Nat) : List Work → Words
  | [] => []
  | r :: rs =>
    let id := BitVec.ofNat 32 start
    id :: id :: (List.ofFn r.output ++ observationWords (start+1) rs)

/-- Reference bytes for a matching terminal window. This is a value
specification, never used as an input to the executable check. Only use
with the proved u32 bound and the schedule length below. -/
def reference (total : Nat) (rs : List Work) : ByteArray :=
  let first := total - 68
  let last := BitVec.ofNat 32 total
  toArray (bytesOf (last :: 0 :: BitVec.ofNat 32 first :: 1 :: last ::
    (rs.flatMap eventWords ++ observationWords first rs)))

private theorem put_events (rs : List Work) (tail : Words) :
    putEvents rs.length (rs.map VerifierSuffix.eventOf) tail =
      some (rs.flatMap eventWords ++ tail) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨lo,hi⟩ := VerifierSuffix.row_nonce r
    rw [List.length_cons,List.map_cons,VerifierSuffix.eventOf,putEvents,ih]
    simp only [Option.bind_eq_bind,Option.bind_some,← lo,← hi,List.flatMap_cons,
      eventWords,List.append_assoc,List.cons_append,List.nil_append]
    rfl

private theorem put_pairs (start : Nat) (rs : List Work)
    (bound : start + rs.length ≤ 2^32) :
    putObs rs.length (VerifierSuffix.pairs start rs) = some (observationWords start rs) := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons] at bound
    have id : narrow start = some (BitVec.ofNat 32 start) := by
      rw [narrow,ite_eq_left (by omega)]
    rw [List.length_cons,VerifierSuffix.pairs,putObs]
    simp only [Option.bind_eq_bind,id,Option.bind_some,ih (start+1) (by omega),
      observationWords]
    rfl

theorem expected_wire {total : Nat} {rs : List Work}
    (len : rs.length = 68) (min : 68 ≤ total) (fits : total < 2^32) :
    encode (expected total rs) = some (reference total rs) := by
  have ids := put_pairs (total-68) rs (by omega)
  have es := put_events rs (observationWords (total-68) rs)
  rw [len] at ids es
  have start : total-68 < 2^32 := by omega
  simp only [encode,expected,putWords,len,narrow,ite_eq_left fits,ite_eq_left start,
    Option.bind_eq_bind,Option.bind_some,ids,es]
  rfl

theorem accepted (ok : run reader suffix = true) :
    ∃ w es mem, check reader suffix = some (w,es,mem) ∧
      encode w = some suffix ∧ ArchiveReader.bytes reader = VerifierReads.wire es mem ∧
      suffix.size = 5732 ∧ 68 ≤ w.total ∧ w.total < 2^32 ∧
      w = expected w.total (rows es mem) ∧ suffix = reference w.total (rows es mem) := by
  obtain ⟨⟨v,xs,m⟩,out⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨parsed,wire,_,data,_,len,eq⟩ := checked out
  obtain ⟨_,size,lo,hi,_⟩ := decoded parsed
  have serial := expected_wire len lo hi
  have same : encode v = some (reference v.total (rows xs m)) :=
    (congrArg encode eq).trans serial
  exact ⟨v,xs,m,out,wire,data,size,lo,hi,eq,Option.some.inj (wire.symm.trans same)⟩

/-- Exact image of the two-file test. The earlier event count is not
authenticated by the reader. A coordinated shift of all absolute ids
requires a separate check against the actual CPU log. -/
theorem reference_iff (reader suffix : ByteArray) :
    run reader suffix = true ↔
      ∃ es mem total, ArchiveReader.decode reader = some (es,mem) ∧
        68 ≤ total ∧ total < 2^32 ∧ suffix = reference total (rows es mem) := by
  constructor
  · intro ok
    obtain ⟨v,xs,m,out,_,_,_,lo,hi,_,eq⟩ := accepted ok
    exact ⟨xs,m,v.total,(check_iff.mp out).2.1,lo,hi,eq⟩
  · rintro ⟨xs,m,n,data,lo,hi,rfl⟩
    have valid := ArchiveReader.decoded data
    have len := row_count valid
    refine (run_iff ..).mpr ⟨_,xs,m,expected_wire len lo hi,data,?_⟩
    rw [VerifierSuffix.compact,Bool.and_eq_true,window_eq]
    exact ⟨valid,by omega,show (rows xs m).length ≤ n by omega,rfl⟩

/-- Completeness at the extraction boundary. For a real matching trace
the u32 bound on its total event count suffices for every narrowing. -/
theorem exportable (data : ArchiveReader.decode reader = some (es,mem))
    (ok : VerifierSuffix.audit t es mem (ArchiveReader.bytes reader) = true)
    (fits : t.events.length < 2^32) :
    ∃ buf, encode (window t 68) = some buf ∧ run reader buf = true := by
  have cmp := (VerifierSuffix.compact_iff ..).mpr ok
  obtain ⟨valid,wmatch⟩ := Bool.and_eq_true_iff.mp cmp
  obtain ⟨_,lo,eq⟩ := (window_eq ..).mp wmatch
  have len := row_count valid
  rw [len] at lo
  have wire : encode (window t 68) = some (reference t.events.length (rows es mem)) :=
    (congrArg encode eq).trans (expected_wire len lo fits)
  exact ⟨_,wire,(trace_iff wire).mpr ⟨es,mem,data,ok⟩⟩

/- Optional join to the coordinator's step replay on the same reader
bytes. The two-argument run above does not need a step file. A step
action cannot be mistaken for a verification or consume a reader row. -/
section Steps

open TranscriptSteps (Action)
open VerifierSuffix (Read)

def work : Action → Option Work
  | .verify r => some r
  | _ => none

def action : Read → Action
  | .verify r => .verify r
  | .raw i n b => .raw i n (List.ofFn b)
  | .next i b => .iter i (List.ofFn b)

private theorem work_action (x : Read) : work (action x) = x.work := by
  cases x <;> rfl

def retain : Action → Option Action
  | .commit .. | .digest .. | .advance .. => none
  | a => some a

private theorem retain_action (x : Read) : retain (action x) = some (action x) := by
  cases x <;> rfl

private theorem take_read (x : Read) (tail : Words) :
    TranscriptSteps.takeRead (x.words ++ tail) = some (action x,tail) := by
  cases x with
  | verify r =>
    have len := (FinalizeRead.size r).1
    change ((FinalizeRead.unpack ((r.words ++ tail).take 19)).bind fun t =>
      some (Action.verify t,(r.words ++ tail).drop 19)) = _
    rw [List.take_left' len,List.drop_left' len,(FinalizeRead.unpack_iff _ r).mpr rfl]
    rfl
  | raw => rfl
  | next => rfl

private theorem step_skips {pos : Nat} {ss tail : Words} {a : Action}
    (ok : TranscriptSteps.takeStep pos ss = some (a,tail)) : retain a = none := by
  unfold TranscriptSteps.takeStep at ok
  split at ok <;> try contradiction
  simp only [guard,Option.bind_eq_bind] at ok
  split at ok
  · split at ok <;> try contradiction
    all_goals cases Option.some.inj ok; rfl
  contradiction

private theorem reader_empty (xs : List Read)
    (h : (xs.flatMap Read.words).isEmpty = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs => cases x <;> contradiction

private theorem parsed (fuel pos : Nat) (xs : List Read) (ss : Words) (as : List Action)
    (ok : TranscriptSteps.parse fuel pos (xs.flatMap Read.words) ss = some as) :
    as.filterMap retain = xs.map action := by
  induction fuel generalizing pos xs ss as with
  | zero =>
    rw [TranscriptSteps.parse,Option.ite_none_right_eq_some,Bool.and_eq_true] at ok
    cases Option.some.inj ok.2
    rw [reader_empty _ ok.1.1]
    rfl
  | succ fuel ih =>
    rw [TranscriptSteps.parse] at ok
    split at ok
    · rename_i done
      cases Option.some.inj ok
      rw [reader_empty _ (Bool.and_eq_true_iff.mp done).1]
      rfl
    split at ok
    · rw [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨⟨a,tail⟩,h,ok⟩ := ok
      rw [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨rest,go,ok⟩ := ok
      cases Option.some.inj ok
      simpa only [List.filterMap_cons,step_skips h] using ih _ xs _ _ go
    · cases xs with
      | nil => contradiction
      | cons x xs =>
        rw [List.flatMap_cons,take_read,Option.bind_eq_bind,Option.bind_some] at ok
        rw [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
        obtain ⟨rest,go,ok⟩ := ok
        cases Option.some.inj ok
        simp only [List.filterMap_cons,retain_action,ih _ xs _ _ go,List.map_cons]

variable {input final : Words} {steps : ByteArray} {as pre post : List Action}

/-- All verification and draw actions in reader order. Keeping the draw
metadata and all eight words also distinguishes repeated offsets. -/
theorem step_reads (out : check reader suffix = some (w,es,mem))
    (ok : TranscriptSteps.check input reader steps = some (as,final)) :
    as.filterMap retain = (VerifierSuffix.terminal es mem).map action := by
  obtain ⟨_,_,data,_,_,_,_⟩ := checked out
  obtain ⟨_,_,six,last,wire,_⟩ := VerifierReads.accounted (ArchiveReader.decoded data)
  have exactReader : ArchiveReader.bytes reader =
      bytesOf ((VerifierSuffix.terminal es mem).flatMap Read.words) :=
    wire.trans (VerifierSuffix.terminal_wire _ _ six last).symm
  simp only [TranscriptSteps.check,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some] at ok
  obtain ⟨_,_,r,raw,s,_,actions,go,_,_,_,eq⟩ := ok
  cases Option.some.inj eq
  rw [exactReader,words_bytes] at raw
  cases Option.some.inj raw
  exact parsed _ _ _ _ _ go

theorem step_rows (out : check reader suffix = some (w,es,mem))
    (ok : TranscriptSteps.check input reader steps = some (as,final)) :
    as.filterMap work = rows es mem := by
  have keep : (fun x => (retain x).bind work) = work := by
    funext x
    cases x <;> rfl
  have test : work ∘ action = Read.work := funext work_action
  have same := congrArg (List.filterMap work) (step_reads out ok)
  rw [List.filterMap_filterMap,keep,List.filterMap_map,test] at same
  exact same.trans (VerifierSuffix.terminal_checks _ _)

theorem step_window (out : check reader suffix = some (w,es,mem))
    (ok : TranscriptSteps.check input reader steps = some (as,final)) :
    (as.filterMap work).length = 68 ∧
    w = expected w.total (as.filterMap work) ∧
    suffix = reference w.total (as.filterMap work) := by
  rw [step_rows out ok]
  obtain ⟨d,wire,_,_,_,len,eq⟩ := checked out
  obtain ⟨_,_,lo,hi,_⟩ := decoded d
  exact ⟨len,eq,Option.some.inj (wire.symm.trans
    ((congrArg encode eq).trans (expected_wire len lo hi)))⟩

/-- Locate a particular Verify action by its ordinal among work checks.
The work ordinal counts only preceding Verify actions, whereas
the CPU id and the observation position include their respective prefixes. -/
theorem step_occurrence {r : Work} (out : check reader suffix = some (w,es,mem))
    (emitted : encode (window t 68) = some suffix)
    (ok : TranscriptSteps.check input reader steps = some (pre ++ .verify r :: post,final)) :
    let i := (pre.filterMap work).length
    let j := VerifierSuffix.firstEvent t 68 + i
    let k := VerifierSuffix.firstObs t 68 + 2*i
    i < 68 ∧ t.events[j]? = some (VerifierSuffix.eventOf r) ∧
    t.observations[k]? = some (.event j) ∧ t.observations[k+1]? = some (.digest j r.output) ∧
    VerifierSuffix.verification t (k+1) = some r.words := by
  intro i j k
  have full := (actual_window out emitted).2.1
  have aligned := (VerifierSuffix.audit_iff.mp full).2
  have eq := (step_rows out ok).symm
  simp only [List.filterMap_append,List.filterMap_cons,work] at eq
  have get : (rows es mem)[i]? = some r := by
    rw [eq,List.getElem?_append_right (le_refl i)]
    dsimp only [i]
    rw [Nat.sub_self]; rfl
  obtain ⟨lt,same⟩ := List.getElem?_eq_some_iff.mp get
  have h := VerifierSuffix.occurrence aligned i lt
  have len := (checked out).2.2.2.2.2.1
  dsimp only at h
  rw [same,len] at h
  exact ⟨len ▸ lt,h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

end Steps

#print axioms sizes
#print axioms bytes_toArray
#print axioms toArray_bytes
#print axioms narrow_iff
#print axioms nonce_iff
#print axioms events_iff
#print axioms events_size
#print axioms obs_iff
#print axioms obs_size
#print axioms words_iff
#print axioms put_size
#print axioms encode_size
#print axioms parse_iff
#print axioms unique
#print axioms ordered_at
#print axioms decode_iff
#print axioms decoded
#print axioms window_eq
#print axioms compact_proper
#print axioms check_iff
#print axioms run_iff
#print axioms checked
#print axioms trace_iff
#print axioms rust_iff
#print axioms actual_window
#print axioms expected_wire
#print axioms accepted
#print axioms reference_iff
#print axioms exportable
#print axioms step_reads
#print axioms step_rows
#print axioms step_window
#print axioms step_occurrence

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.SuffixWire
