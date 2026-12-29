import NativeWorkVerifierReads
import NativeWorkRepeatReads

/-!
FF09. Terminal verifier work, following ProbeCapture::check_verifier_work
and ProbeCapture::verification in the round8 CPU recorder. Lean imports
are from 7fef656f93016532307450d84bb11b13e45da03b.

The two recorders must refer to the same isolated run. Preserve each
position, including non-work observations and repeated equal calls.
Only the marker tags and event cursors used by this Rust check are needed.
Stage contents, start cursors, register values, job inventory and all
earlier execution belong to other checks. No conclusion about an earlier
prefix, the verifier's success or the provenance of an input is inferred
from agreement of the two logs.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.VerifierSuffix
open RetainedEpilogue.Unified
open VerifierReads (Entry Extra)
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf words_bytes)
open HashRead (Block)
open ProbePacket (Launch)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

abbrev Work := FinalizeRead.Row

/-- Use the checked u32 serialization of the reader's block/count/offset.
The 19 words of Verify are the lossless low/high representation of u64. -/
inductive Read where
  | verify (row : Work)
  | raw (block count : Word) (words : Block)
  | next (offset : Word) (words : Block)

def Read.work : Read → Option Work
  | .verify r => some r
  | _ => none

def checks (rs : List Read) := rs.filterMap Read.work

inductive Marker where
  | finish (cursor : Nat)
  | verified (cursor : Nat)
  | other

inductive Event where
  | verification (seed : Block) (nonce : UInt64) (bits : Word)
  | search

inductive Obs where
  | event (id : Nat)
  | digest (id : Nat) (words : Block)
  | other

structure Trace where
  markers : List Marker
  events : List Event
  observations : List Obs

def eventOf (r : Work) := Event.verification r.seed r.nonce r.bits

def assemble (seed : Block) (n : UInt64) (bits : Word) (out : Block) : Work :=
  ⟨seed,BitVec.ofNat 32 n.toNat,BitVec.ofNat 32 (n.toNat / 2^32),bits,out⟩

theorem row_nonce (r : Work) :
    r.lo = BitVec.ofNat 32 r.nonce.toNat ∧
    r.hi = BitVec.ofNat 32 (r.nonce.toNat / 2^32) := by
  obtain ⟨_,lo,hi⟩ := Statement.limbs r.lo r.hi
  change r.lo = BitVec.ofNat 32 (Statement.packedNonce r.lo r.hi) ∧
    r.hi = BitVec.ofNat 32 (Statement.packedNonce r.lo r.hi / 2^32)
  constructor <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat]
  · exact lo.symm
  · rw [hi,Nat.mod_eq_of_lt r.hi.isLt]

theorem assembled (r : Work) : assemble r.seed r.nonce r.bits r.output = r := by
  rw [assemble,← (row_nonce r).1,← (row_nonce r).2]

theorem packed (seed : Block) (n : UInt64) (bits : Word) (out : Block) :
    (assemble seed n bits out).nonce = n := by
  apply UInt64.toNat_inj.mp
  change Statement.packedNonce (BitVec.ofNat 32 n.toNat)
    (BitVec.ofNat 32 (n.toNat / 2^32)) = n.toNat
  have lt : n.toNat < 2^64 := n.toFin.isLt
  rw [Statement.packedNonce,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n.toNat / 2^32 < 2^32 from by omega),Nat.mul_comm _ (2^32)]
  exact Nat.mod_add_div _ _

/-- ProbeCapture::verification is indexed by *observation*. A Digest
names its event by a second, absolute index. -/
def verification (t : Trace) (pos : Nat) : Option Words := do
  let some (.digest idx out) := t.observations[pos]? | none
  let some (.verification seed n bits) := t.events[idx]? | none
  return (assemble seed n bits out).words

def compareAt (i : Nat) (r : Work) (e : Event) (d o : Obs) : Bool :=
  match e,d,o with
  | .verification seed n bits,.digest k words,.event id =>
    decide (k = i) && decide (id = i) && ReadCheck.block words r.output &&
    ReadCheck.block seed r.seed && decide (n = r.nonce) && decide (bits = r.bits)
  | _,_,_ => false

theorem compareAt_iff (i : Nat) (r : Work) (e : Event) (d o : Obs) :
    compareAt i r e d o = true ↔
      e = eventOf r ∧ d = .digest i r.output ∧ o = .event i := by
  cases e <;> cases d <;> cases o <;>
    simp only [compareAt,eventOf,ReadCheck.block,List.ofFn_inj,Bool.and_eq_true,decide_eq_true_eq,
      Event.verification.injEq,Obs.digest.injEq,Obs.event.injEq,reduceCtorEq,
      Bool.false_eq_true,false_and,and_false]
  tauto

/-- n remaining loop iterations, all lists presented newest first.
Rust stops reading the observation prefix when the event range runs out.
The iterator over filtered verification calls must then be empty. -/
def walk (first : Nat) : Nat → List Work → List Event → List Obs → Bool
  | 0,rs,_,_ => rs.isEmpty
  | n+1,r :: rs,e :: es,d :: o :: os =>
    compareAt (first+n) r e d o && walk first n rs es os
  | _+1,_,_,_ => false

def compareRows (t : Trace) (rows : List Work) : Bool :=
  match t.markers.reverse with
  | .verified stop :: .finish first :: _ =>
    decide (first < stop) && decide (stop = t.events.length) &&
    walk first (stop-first) rows.reverse t.events.reverse t.observations.reverse
  | _ => false

def checkVerifierWork (t : Trace) (rs : List Read) := compareRows t (checks rs)

def pairs (first : Nat) : List Work → List Obs
  | [] => []
  | r :: rs => .event first :: .digest first r.output :: pairs (first+1) rs

theorem pairs_length (first : Nat) (rows : List Work) :
    (pairs first rows).length = 2 * rows.length := by
  induction rows generalizing first with
  | nil => rfl
  | cons r rs ih => simp only [pairs,List.length_cons,ih,Nat.mul_succ]

theorem pairs_append (first : Nat) (xs ys : List Work) :
    pairs first (xs ++ ys) = pairs first xs ++ pairs (first + xs.length) ys := by
  induction xs generalizing first with
  | nil => simp [pairs]
  | cons r rs ih =>
    simp only [List.cons_append,pairs,ih,List.length_cons]
    rw [show first + 1 + rs.length = first + (rs.length + 1) by omega]

/-- Strong invariant for the backward loop. In particular, identical
rows require separate pairs with their own contiguous event numbers. -/
theorem walk_iff (first n : Nat) (rs : List Work) (es : List Event) (os : List Obs) :
    walk first n rs es os = true ↔
    rs.length = n ∧ (∃ pre, es = rs.map eventOf ++ pre) ∧
      ∃ pre, os = (pairs first rs.reverse).reverse ++ pre := by
  induction rs generalizing n es os with
  | nil => cases n <;> simp [walk,pairs]
  | cons r rs ih =>
    cases n with
    | zero => simp [walk]
    | succ n =>
      have eq : (pairs first (r :: rs).reverse).reverse =
          .digest (first+rs.length) r.output :: .event (first+rs.length) ::
            (pairs first rs.reverse).reverse := by
        rw [List.reverse_cons,pairs_append,List.length_reverse,List.reverse_append]
        rfl
      simp only [eq,List.length_cons,Nat.succ.injEq,List.map_cons,List.cons_append]
      cases es with
      | nil => simp [walk]
      | cons e es =>
        cases os with
        | nil => simp [walk]
        | cons d os =>
          cases os with
          | nil => simp [walk]
          | cons o os =>
            rw [walk,Bool.and_eq_true,compareAt_iff,ih]
            simp only [List.cons.injEq,exists_and_left]
            constructor
            · rintro ⟨⟨rfl,rfl,rfl⟩,len,h,w⟩
              subst n
              exact ⟨rfl,⟨rfl,h⟩,rfl,rfl,w⟩
            · rintro ⟨rfl,⟨rfl,h⟩,rfl,rfl,w⟩
              exact ⟨⟨rfl,rfl,rfl⟩,rfl,h,w⟩

/-- Forward, chronological specification. No restriction on observations
strictly before the terminal pairs, as in check_verifier_work. -/
def Aligned (t : Trace) (rs : List Work) : Prop :=
  rs ≠ [] ∧ ∃ (ms : List Marker) (es : List Event) (os : List Obs),
    t.markers = ms ++ [.finish es.length,.verified t.events.length] ∧
    t.events = es ++ rs.map eventOf ∧ t.observations = os ++ pairs es.length rs

private theorem markers (t : Trace) (first stop : Nat) (tail : List Marker) :
    t.markers.reverse = .verified stop :: .finish first :: tail ↔
      t.markers = tail.reverse ++ [.finish first,.verified stop] := by
  rw [← List.reverse_inj (xs := t.markers) (ys := tail.reverse ++ [Marker.finish first,Marker.verified stop])]
  simp only [List.reverse_append,List.reverse_reverse]
  rfl

theorem compareRows_iff (t : Trace) (rs : List Work) :
    compareRows t rs = true ↔ Aligned t rs := by
  constructor
  · intro ok
    unfold compareRows at ok
    split at ok
    · rename_i stop first tail mark
      simp only [Bool.and_eq_true,decide_eq_true_eq,walk_iff,List.length_reverse,
        List.reverse_reverse] at ok
      obtain ⟨⟨lt,rfl⟩,len,⟨pre,head⟩,post,rest⟩ := ok
      have a := congrArg List.reverse head
      have b := congrArg List.reverse rest
      simp only [List.reverse_append,List.reverse_reverse,List.map_reverse] at a b
      have bound := congrArg List.length a
      simp only [List.length_append,List.length_map,List.length_reverse] at bound
      have place : pre.reverse.length = first := by rw [List.length_reverse]; omega
      refine ⟨List.ne_nil_of_length_pos (by omega),tail.reverse,pre.reverse,post.reverse,?_,a,?_⟩
      · rw [place]; exact (markers ..).mp mark
      · rw [place]; exact b
    contradiction
  · rintro ⟨nonempty,ms,es,os,mark,events,obs⟩
    have len := congrArg List.length events
    rw [List.length_append,List.length_map] at len
    have lt : es.length < t.events.length := by
      have := List.length_pos_of_ne_nil nonempty
      omega
    have rev : t.markers.reverse = .verified t.events.length :: .finish es.length :: ms.reverse :=
      (markers ..).mpr (by rw [List.reverse_reverse]; exact mark)
    rw [compareRows,rev]
    simp only [Bool.and_eq_true,decide_eq_true_eq,walk_iff,List.length_reverse,List.reverse_reverse]
    refine ⟨⟨lt,trivial⟩,by omega,⟨es.reverse,?_⟩,os.reverse,?_⟩
    · rw [events,List.reverse_append,List.map_reverse]
    · rw [obs,List.reverse_append]

theorem check_iff (t : Trace) (rs : List Read) :
    checkVerifierWork t rs = true ↔ Aligned t (checks rs) :=
  compareRows_iff _ _

variable {t : Trace} {rs : List Work} {reads : List Read} {bs : List Byte}
  {es : List Entry} {mem : Entry}

def firstEvent (t : Trace) (count : Nat) := t.events.length - count
def firstObs (t : Trace) (count : Nat) := t.observations.length - 2 * count

theorem boundaries (ok : Aligned t rs) :
    let i := firstEvent t rs.length
    let k := firstObs t rs.length
    0 < rs.length ∧
    (∃ ms, t.markers = ms ++ [.finish i,.verified t.events.length]) ∧
    i + rs.length = t.events.length ∧ k + 2 * rs.length = t.observations.length ∧
    t.events.drop i = rs.map eventOf ∧ t.observations.drop k = pairs i rs := by
  obtain ⟨nonempty,ms,pre,obs,mark,ev,tail⟩ := ok
  have first : firstEvent t rs.length = pre.length := by
    rw [firstEvent,ev,List.length_append,List.length_map,Nat.add_sub_cancel]
  have pos : firstObs t rs.length = obs.length := by
    rw [firstObs,tail,List.length_append,pairs_length,Nat.add_sub_cancel]
  dsimp only
  rw [first,pos]
  refine ⟨List.length_pos_of_ne_nil nonempty,⟨ms,mark⟩,?_,?_,?_,?_⟩
  · rw [ev,List.length_append,List.length_map]
  · rw [tail,List.length_append,pairs_length]
  · rw [ev,List.drop_left]
  · rw [tail,List.drop_left]

private theorem pair_at (first i : Nat) (xs : List Work) (hi : i < xs.length) :
    (pairs first xs)[2*i]? = some (.event (first+i)) ∧
    (pairs first xs)[2*i+1]? = some (.digest (first+i) xs[i].output) := by
  induction xs generalizing first i with
  | nil => contradiction
  | cons r xs ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      have h := ih (first+1) i (Nat.lt_of_succ_lt_succ hi)
      rw [show first + 1 + i = first + (i+1) by omega] at h
      rw [Nat.mul_succ]
      exact h

/-- Every chronological occurrence has its own absolute event, followed
in the observation stream by its uniquely positioned digest. -/
theorem occurrence (ok : Aligned t rs) (i : Nat) (hi : i < rs.length) :
    let j := firstEvent t rs.length + i
    let k := firstObs t rs.length + 2*i
    t.events[j]? = some (eventOf rs[i]) ∧
    t.observations[k]? = some (.event j) ∧
    t.observations[k+1]? = some (.digest j rs[i].output) ∧
    verification t (k+1) = some rs[i].words ∧ rs[i].words.length = 19 := by
  intro j k
  obtain ⟨_,_,_,_,a,b⟩ := boundaries ok
  have ev : t.events[j]? = some (eventOf rs[i]) := by
    dsimp only [j]
    rw [← List.getElem?_drop,a,List.getElem?_map,List.getElem?_eq_getElem hi]
    rfl
  have h := pair_at (firstEvent t rs.length) i rs hi
  rw [← b,List.getElem?_drop,List.getElem?_drop,← Nat.add_assoc] at h
  refine ⟨ev,h.1,h.2,?_,(FinalizeRead.size _).1⟩
  change t.observations[k]? = _ ∧ t.observations[k+1]? = some (.digest j rs[i].output) at h
  rw [verification,h.2]
  simp only [ev,eventOf,assembled]
  rfl

/-- Obtain the original rows from the CPU trace alone using the expected
number of terminal checks. Failure to decode any row fails the projection.
Run only under the alignment check, which validates the index range. -/
def recover (t : Trace) (count : Nat) : Option (List Work) :=
  let atPos := fun i =>
    (verification t (firstObs t count + 2*i + 1)).bind FinalizeRead.unpack
  ((List.range count).map atPos).mapM id

theorem recovered (ok : Aligned t rs) : recover t rs.length = some rs := by
  let atPos := fun i =>
    (verification t (firstObs t rs.length + 2*i + 1)).bind FinalizeRead.unpack
  have all : (List.range rs.length).map atPos = rs.map some := by
    apply List.ext_getElem
    · simp
    intro i _ hi
    rw [List.length_map] at hi
    rw [List.getElem_map,List.getElem_map,List.getElem_range]
    dsimp only [atPos]
    rw [(occurrence ok i hi).2.2.2.1,Option.bind_some]
    exact (FinalizeRead.unpack_iff _ _).mpr rfl
  change ((List.range rs.length).map atPos).mapM id = _
  rw [all]
  clear ok all atPos
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [ih]

/- Link the Rust Read enum to the existing unmodified LE32 reader wire.
The decoding of positions uses fixed tag lengths, never a scan for zero
inside a digest. Indices and counts use ff09_reader::encode's checked
narrowing to u32. The encoder rejects Rust indices that do not fit. -/
def Read.words : Read → Words
  | .verify r => 0 :: r.words
  | .raw i n b => 1 :: i :: n :: List.ofFn b
  | .next i b => 2 :: i :: List.ofFn b

def encode (reads : List Read) := bytesOf (reads.flatMap Read.words)

private theorem row_inj {x y : Work} (h : x.words = y.words) : x = y :=
  Option.some.inj (((FinalizeRead.unpack_iff _ x).mpr rfl).symm.trans
    ((FinalizeRead.unpack_iff _ y).mpr h))

private theorem frame_inj (x y : Read) (a b : Words)
    (eq : x.words ++ a = y.words ++ b) : x = y ∧ a = b := by
  cases x <;> cases y <;>
    simp only [Read.words,List.cons_append,List.cons.injEq] at eq
  all_goals try exact False.elim (by have h := eq.1; contradiction)
  · obtain ⟨w,z⟩ := List.append_inj eq.2
      ((FinalizeRead.size _).1.trans (FinalizeRead.size _).1.symm)
    rw [row_inj w]
    exact ⟨rfl,z⟩
  · obtain ⟨_,rfl,rfl,h⟩ := eq
    obtain ⟨w,z⟩ := List.append_inj h (List.length_ofFn.trans List.length_ofFn.symm)
    rw [List.ofFn_inj.mp w]
    exact ⟨rfl,z⟩
  · obtain ⟨_,rfl,h⟩ := eq
    obtain ⟨w,z⟩ := List.append_inj h (List.length_ofFn.trans List.length_ofFn.symm)
    rw [List.ofFn_inj.mp w]
    exact ⟨rfl,z⟩

theorem encode_injective : Function.Injective encode := by
  intro xs ys same
  have eq : xs.flatMap Read.words = ys.flatMap Read.words := by
    have h := congrArg wordsOf same
    rw [encode,encode,words_bytes,words_bytes] at h
    exact Option.some.inj h
  clear same
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases y <;> contradiction
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> contradiction
    | cons y ys =>
      rw [List.flatMap_cons,List.flatMap_cons] at eq
      obtain ⟨rfl,h⟩ := frame_inj _ _ _ _ eq
      rw [ih h]

def blockAt (ws : Words) (i : Nat) : Block := fun j => ws[8*i+j.val]?.getD 0

theorem blockAt_eq (ws : Words) (i : Nat) (fit : 8*i+8 ≤ ws.length) :
    List.ofFn (blockAt ws i) = (ws.drop (8*i)).take 8 := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_take,List.length_drop,min_eq_left (by omega)]
  intro j hj hj'
  rw [List.getElem_ofFn,List.getElem_take,List.getElem_drop]
  rw [List.length_ofFn] at hj
  simp only [blockAt,List.getElem?_eq_getElem (by omega : 8*i+j < ws.length),Option.getD_some]

theorem blockAt_draw (s : Seed) (n i : Nat) (hi : i < n) :
    blockAt (Gkr.draw Blake.hashes s n).1 i = (Statement.advance s i).get := by
  funext j
  rw [blockAt,Statement.draw_at s n i j hi]
  rfl

def rawReads (n : Nat) (ws : Words) : List Read :=
  (List.range n).map fun k => .raw (BitVec.ofNat 32 k) (BitVec.ofNat 32 n) (blockAt ws k)

def nextReads (ws : Words) : List Read :=
  (List.range 43).map fun k => .next (BitVec.ofNat 32 (k%8)) (blockAt ws (k/8))

theorem raw_reads (n : Nat) (ws : Words) (fit : 8*n ≤ ws.length) :
    (rawReads n ws).flatMap Read.words = VerifierReads.raw n ws := by
  rw [rawReads,List.flatMap_map,VerifierReads.raw]
  apply List.flatMap_congr
  intro k hk
  have bound := List.mem_range.mp hk
  simp only [Read.words,blockAt_eq ws k (by omega)]
  rfl

theorem next_reads (ws : Words) (fit : 48 ≤ ws.length) :
    (nextReads ws).flatMap Read.words = VerifierReads.nextWords ws := by
  rw [nextReads,List.flatMap_map,VerifierReads.nextWords]
  apply List.flatMap_congr
  intro k hk
  have bound := List.mem_range.mp hk
  simp only [Read.words,blockAt_eq ws (k/8) (by omega)]
  rfl

def extraReads (x : Extra) : List Read :=
  rawReads x.count (Gkr.draw Blake.hashes (VerifierReads.seedOf x.start) x.count).1

def entryReads (e : Entry) : List Read :=
  .verify e.row :: (rawReads e.first e.padded ++ e.rest.flatMap extraReads)

def terminal (es : List Entry) (mem : Entry) : List Read :=
  es.flatMap entryReads ++ .verify mem.row :: nextReads mem.padded

def rows (es : List Entry) (mem : Entry) := (es ++ [mem]).map Entry.row

private theorem entry_wire (e : Entry) :
    (entryReads e).flatMap Read.words = e.words false := by
  have length : e.padded.length = 8*e.first := Whir.drawn _ _ _
  have rest : (e.rest.flatMap extraReads).flatMap Read.words =
      e.rest.flatMap Extra.words := by
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro x _
    exact raw_reads _ _ (le_of_eq (Whir.drawn ..).symm)
  rw [entryReads,List.flatMap_cons,List.flatMap_append,raw_reads _ _ (le_of_eq length.symm),rest]
  simp only [Read.words,VerifierReads.Entry.words,VerifierReads.Entry.body,
    List.cons_append,List.append_assoc,Bool.false_eq_true,ite_false]

theorem terminal_wire (es : List Entry) (mem : Entry) (six : mem.first = 6)
    (last : mem.rest = []) : encode (terminal es mem) = VerifierReads.wire es mem := by
  have length : mem.padded.length = 48 := by
    have h : mem.padded.length = 8*mem.first := Whir.drawn _ _ _
    rw [h,six]
  rw [encode,terminal,List.flatMap_append,List.flatMap_assoc,List.flatMap_cons,
    next_reads _ (le_of_eq length.symm),VerifierReads.wire]
  have left : es.flatMap (fun e => (entryReads e).flatMap Read.words) =
      es.flatMap (fun e => e.words false) := List.flatMap_congr (fun e _ => entry_wire e)
  rw [left]
  simp only [Read.words,VerifierReads.Entry.words,VerifierReads.Entry.body,last,
    List.flatMap_nil,List.append_nil,List.cons_append,ite_true]

private theorem blind (xs : List Read) (h : ∀ x ∈ xs, x.work = none) :
    checks xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := h x (List.mem_cons_self ..)
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simpa only [checks,List.filterMap_cons,head] using tail

private theorem only_entry (e : Entry) : checks (entryReads e) = [e.row] := by
  have go : checks (rawReads e.first e.padded ++ e.rest.flatMap extraReads) = [] := by
    apply blind
    intro x hx
    rcases List.mem_append.mp hx with a | b
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
      rfl
    · obtain ⟨_,_,b⟩ := List.mem_flatMap.mp b
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
      rfl
  exact congrArg (e.row :: ·) go

theorem terminal_checks (es : List Entry) (mem : Entry) :
    checks (terminal es mem) = rows es mem := by
  have tail : checks (nextReads mem.padded) = [] := by
    apply blind
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    rfl
  have left : checks (es.flatMap entryReads) = es.map Entry.row := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons,checks,List.filterMap_append]
      rw [checks] at ih
      rw [ih,show (entryReads e).filterMap Read.work = _ from only_entry e]
      rfl
  rw [terminal,checks,List.filterMap_append,← checks, left]
  rw [checks] at tail
  simp only [List.filterMap_cons,Read.work,tail,rows,List.map_append,List.map_cons,List.map_nil]

/-- Connecting the full byte audit to the Rust filter does not assume
that the reader entries are the ones used by the Rust comparison. -/
theorem actual_reads (ok : VerifierReads.audit es mem (encode reads) = true) :
    reads = terminal es mem ∧ checks reads = rows es mem := by
  obtain ⟨_,_,six,last,eq,_⟩ := VerifierReads.accounted ok
  have same := encode_injective (eq.trans (terminal_wire es mem six last).symm)
  exact ⟨same,same.symm ▸ terminal_checks es mem⟩

/-- Joint checker on the same bytes. The CPU observation stream is an
independent input. No reconstruction from reader rows is used to supply it. -/
def audit (t : Trace) (es : List Entry) (mem : Entry) (bs : List Byte) : Bool :=
  VerifierReads.audit es mem bs && compareRows t (rows es mem)

theorem audit_iff : audit t es mem bs = true ↔
    VerifierReads.audit es mem bs = true ∧ Aligned t (rows es mem) := by
  rw [audit,Bool.and_eq_true,compareRows_iff]

theorem rust_iff (t : Trace) (es : List Entry) (mem : Entry) (reads : List Read) :
    audit t es mem (encode reads) = true ↔
    VerifierReads.audit es mem (encode reads) = true ∧ checkVerifierWork t reads = true := by
  rw [audit_iff,check_iff]
  exact and_congr_right fun ok => by rw [(actual_reads ok).2]

theorem wire_iff (t : Trace) (es : List Entry) (mem : Entry) (bs : List Byte) :
    audit t es mem bs = true ↔ VerifierReads.audit es mem bs = true ∧
      ∃ reads, encode reads = bs ∧ checkVerifierWork t reads = true := by
  constructor
  · intro ok
    obtain ⟨valid,aligned⟩ := audit_iff.mp ok
    obtain ⟨_,_,six,last,eq,_⟩ := VerifierReads.accounted valid
    refine ⟨valid,terminal es mem,(terminal_wire _ _ six last).trans eq.symm,?_⟩
    rw [check_iff,terminal_checks]
    exact aligned
  · rintro ⟨valid,reads,rfl,ok⟩
    exact (rust_iff ..).mpr ⟨valid,ok⟩

theorem terminal_exact (ok : audit t es mem bs = true) :
    let i := firstEvent t 68
    let k := firstObs t 68
    es.length = 67 ∧ (rows es mem).length = 68 ∧
    (∃ ms, t.markers = ms ++ [.finish i,.verified t.events.length]) ∧
    i + 68 = t.events.length ∧ k + 136 = t.observations.length ∧
    t.events.drop i = (rows es mem).map eventOf ∧
    t.observations.drop k = pairs i (rows es mem) ∧
    recover t 68 = some (rows es mem) := by
  obtain ⟨valid,aligned⟩ := audit_iff.mp ok
  have size := (VerifierReads.accounted valid).1
  have len : (rows es mem).length = 68 := by simp [rows,size]
  have b := boundaries aligned
  have r := recovered aligned
  rw [len] at b r
  exact ⟨size,len,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1,b.2.2.2.2.2,r⟩

/- Ordered projection. A selector on zero-based verification positions
can retain repeated keys without a lookup by seed or nonce. The full
terminal alignment is checked *before* projecting a single launch. -/
def select {α : Type} (takeAt : Nat → Bool) (xs : List α) :=
  xs.zipIdx.filter (fun x => takeAt x.2)

theorem select_map {α β : Type} (takeAt : Nat → Bool) (xs : List α) (f : α → β) :
    select takeAt (xs.map f) = (select takeAt xs).map (Prod.map f id) := by
  unfold select
  rw [List.zipIdx_map,List.filter_map]
  rfl

theorem select_sublist {α : Type} (takeAt : Nat → Bool) (xs : List α) :
    ((select takeAt xs).map Prod.fst).Sublist xs := by
  have all (k : Nat) : (xs.zipIdx k).map Prod.fst = xs := by
    induction xs generalizing k with
    | nil => rfl
    | cons x xs ih => rw [List.zipIdx_cons,List.map_cons,ih]
  have sub := (List.filter_sublist (l := xs.zipIdx) (p := fun x => takeAt x.2)).map Prod.fst
  rw [all] at sub
  exact sub

/-- Extract only CPU bytes. In particular the verifier row is not used
as its own independent CPU witness. -/
def project (t : Trace) (count : Nat) (takeAt : Nat → Bool) : Option (List Byte) :=
  (recover t count).map fun xs =>
    (select takeAt xs).flatMap fun x => x.1.bytes

theorem project_eq (ok : Aligned t rs) (takeAt : Nat → Bool) :
    project t rs.length takeAt =
      some ((select takeAt rs).flatMap fun x => x.1.bytes) := by
  rw [project,recovered ok]; rfl

theorem project_terminal (ok : audit t es mem bs = true) (takeAt : Nat → Bool) :
    project t 68 takeAt =
      some ((select takeAt (es ++ [mem])).flatMap fun x => x.1.row.bytes) := by
  rw [project,(terminal_exact ok).2.2.2.2.2.2.2,rows,Option.map_some,select_map,
    List.flatMap_map]
  rfl

/-- From either a rejected or a successful trace, replay just the
verification probes at the chosen positions. There is no inferred draw.
The native replay still checks intended nonces and issued positions. -/
def probeCalls (takeAt : Nat → Bool) (intent : Nat → UInt64) (discard : Nat → Bool)
    (rs : List Work) : List RepeatReads.Call :=
  (select takeAt rs).map fun x => ⟨.verifier,intent x.2,discard x.2,none⟩

def probes (takeAt : Nat → Bool) (intent : Nat → UInt64) (discard : Nat → Bool)
    (rs : List Work) : List RepeatReads.Visit :=
  (select takeAt rs).map fun x => ⟨⟨.verifier,intent x.2,discard x.2,none⟩,x.1⟩

variable {l : Launch} {ns : List Nat} {takeAt : Nat → Bool} {intent : Nat → UInt64}
  {discard : Nat → Bool}

theorem probe_replay (ok : Aligned t rs) (takeAt : Nat → Bool) (intent : Nat → UInt64)
    (discard : Nat → Bool) (l : Launch) (ns : List Nat) :
    (project t rs.length takeAt).bind
      (RepeatReads.replay l ns (probeCalls takeAt intent discard rs)) =
      some (probes takeAt intent discard rs) ↔
    l.Valid ∧ ∀ x ∈ select takeAt rs,
      NativeWorkSchedule.issued ns (intent x.2).toNat = true ∧
      FinalizeRead.Rechecked l (intent x.2) x.1 := by
  rw [project_eq ok,Option.bind_some,RepeatReads.replay_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨_,_,all⟩ x hx
    have v := all _ (List.mem_map_of_mem (f := fun y : Work × Nat =>
      (⟨⟨.verifier,intent y.2,discard y.2,none⟩,y.1⟩ : RepeatReads.Visit)) hx)
    exact ⟨v.issued,v.row⟩
  · intro all
    refine ⟨by rw [probes,probeCalls,List.map_map]; rfl,?_,?_⟩
    · rw [RepeatReads.wire,probes,List.flatMap_map]
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      exact ⟨(all _ hx).1,(all _ hx).2,fun _ eq => nomatch eq⟩

theorem probe_only {J : Type} (c : WorkStops.CPU.Bridge.Worker.Config J)
    (takeAt : Nat → Bool) (intent : Nat → UInt64) (discard : Nat → Bool) (rs : List Work)
    (l : Launch) :
    let zs := RepeatReads.records c l (probes takeAt intent discard rs)
    zs.length = (select takeAt rs).length ∧
    ∀ z ∈ zs, z.read.reading.depth = .probe := by
  dsimp only [RepeatReads.records,probes]
  rw [List.flatMap_map]
  generalize select takeAt rs = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact ⟨congrArg Nat.succ ih.1,fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      exact ih.2 z hz⟩

/- Full projection for a caller-specified lookup or memory launch.
The selector is supplied by the stage binding, independently of digests.
The 65 WHIR checks stay in the global alignment. No claim is made that
they are lookup launches or that their seed preimages have been supplied. -/
theorem selected_iff {α : Type} {xs : List α} {x : α} {i : Nat} :
    (x,i) ∈ select takeAt xs ↔ xs[i]? = some x ∧ takeAt i = true := by
  rw [select,List.mem_filter]
  apply and_congr_left
  intro _
  constructor
  · intro h
    obtain ⟨_,lt,eq⟩ := List.mem_zipIdx h
    simp only [Nat.zero_add,Nat.sub_zero] at lt eq
    exact List.getElem?_eq_some_iff.mpr ⟨lt,eq.symm⟩
  · intro h
    exact List.mem_of_getElem? (i := i) (by rw [List.getElem?_zipIdx,h]; simp)

def positioned (takeAt : Nat → Bool) (es : List Entry) (mem : Entry) :=
  select takeAt (es ++ [mem])

/-- The work digest and pass need no second hashing here. They follow
from the reader audit. Compare the expected nonce, seed, width, kind of
draw, first block count and the issued prefix of the actual search. -/
def attaches (l : Launch) (ns : List Nat) (intent : Nat → UInt64) (x : Entry × Nat) : Bool :=
  let e := x.1
  let n := intent x.2
  decide (l.src.isMemory = decide (x.2 = 67)) &&
    decide (e.first = if l.src.isMemory then 6 else 2) &&
    decide (e.row.nonce = n) && decide (e.bits = l.bits) &&
    ReadCheck.block e.row.seed l.seed && NativeWorkSchedule.issued ns n.toNat

def link (l : Launch) (ns : List Nat) (takeAt : Nat → Bool) (intent : Nat → UInt64)
    (es : List Entry) (mem : Entry) : Bool :=
  let picked := positioned takeAt es mem
  ProbePacket.header l && !picked.isEmpty && picked.all (attaches l ns intent)

def drawOf (l : Launch) (e : Entry) : RepeatReads.Draw :=
  let ws := e.padded
  let n := if l.src.isMemory then 42 else 12
  let retained := (Gkr.draw Blake.hashes e.row.post e.first).2.get
  ⟨if l.src.isMemory then .iterator else .padded,
   if l.src.isMemory then ws.take 43 else ws,
   ((ws.drop 1).take n).map reduceRaw,retained⟩

def visit (l : Launch) (intent : Nat → UInt64) (discard : Nat → Bool)
    (x : Entry × Nat) : RepeatReads.Visit :=
  ⟨⟨.verifier,intent x.2,discard x.2,some (drawOf l x.1)⟩,x.1.row⟩

private theorem checked_root (l : Launch) (e : Entry) :
    e.root = (e.row.args l).root := by
  have eq : (VerifierReads.seedOf e.row.seed).get = e.row.seed := by
    funext j
    simp only [VerifierReads.seedOf,Seed.get,List.getElem?_toArray,List.getElem?_ofFn,
      dite_eq_left j.isLt,Option.getD_some]
  rw [VerifierReads.Entry.root,Statement.workSeed,eq]
  rfl

theorem attached {x : Entry × Nat} (valid : VerifierReads.audit es mem bs = true)
    (live : l.Valid) (inside : x ∈ positioned takeAt es mem)
    (ok : attaches l ns intent x = true) (discard : Nat → Bool) :
    RepeatReads.Valid l ns (visit l intent discard x) ∧
    l.src.isMemory = decide (x.2 = 67) ∧
    x.1.first = (if l.src.isMemory then 6 else 2) := by
  obtain ⟨e,i⟩ := x
  have memE := List.mem_of_getElem? (selected_iff.mp inside).1
  obtain ⟨_,paid,out,_⟩ := (VerifierReads.accounted valid).2.2.2.2.2 e memE
  simp only [attaches,ReadCheck.block,Bool.and_eq_true,decide_eq_true_eq,List.ofFn_inj] at ok
  obtain ⟨⟨⟨⟨⟨kind,blocks⟩,nonce⟩,bits⟩,seed⟩,issued⟩ := ok
  obtain ⟨_,lo,hi⟩ := Statement.limbs e.row.lo e.row.hi
  rw [checked_root l] at out
  have row : FinalizeRead.Rechecked l (intent i) e.row :=
    ⟨live,nonce,⟨seed.trans live.seed,lo.symm,hi.symm,bits.trans live.width⟩,out,rfl⟩
  refine ⟨⟨issued,row,?_⟩,kind,blocks⟩
  intro d hd
  change some (drawOf l e) = some d at hd
  cases Option.some.inj hd
  let a : FinalizeRead.Sample := ⟨e.padded,
    (e.padded.drop 1).take (if l.src.isMemory then 42 else 12),
    (Gkr.draw Blake.hashes e.row.post e.first).2.get⟩
  have got : e.row.sample? l = some a := by
    rw [FinalizeRead.Row.sample?,ite_eq_left paid]
    dsimp only [a,VerifierReads.Entry.padded]
    rw [blocks]
    cases l.src.isMemory <;> rfl
  refine ⟨a,got,?_,rfl,rfl⟩
  have used := (row.sampler got).2.2.2.1
  change (if l.src.isMemory then e.padded.take 43 else e.padded) =
    RepeatReads.Form.words (if l.src.isMemory then .iterator else .padded) e.row a
  cases h : l.src.isMemory with
  | false => rfl
  | true => rw [h] at used; exact used

def visits (l : Launch) (takeAt : Nat → Bool) (intent : Nat → UInt64)
    (discard : Nat → Bool) (es : List Entry) (mem : Entry) :=
  (positioned takeAt es mem).map (visit l intent discard)

/-- Audit all 68 checks, then replay the selected CPU rows in occurrence
order. The draw evidence comes from the raw blocks or retained iterator
blocks of the independently audited reader. -/
theorem replay (ok : audit t es mem bs = true)
    (job : link l ns takeAt intent es mem = true) (discard : Nat → Bool) :
    let vs := visits l takeAt intent discard es mem
    vs ≠ [] ∧
    (project t 68 takeAt).bind (RepeatReads.replay l ns (vs.map RepeatReads.Visit.call)) =
      some vs := by
  intro vs
  simp only [link,Bool.and_eq_true,ProbePacket.header_iff,Bool.not_eq_true',
    List.isEmpty_eq_false_iff,List.all_eq_true] at job
  obtain ⟨⟨live,nonempty⟩,all⟩ := job
  refine ⟨by simpa only [vs,visits,ne_eq,List.map_eq_nil_iff] using nonempty,?_⟩
  rw [project_terminal ok,Option.bind_some,RepeatReads.replay_iff]
  refine ⟨live,rfl,?_,?_⟩
  · dsimp only [vs,visits,RepeatReads.wire]
    rw [List.flatMap_map]
    rfl
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact (attached (audit_iff.mp ok).1 live hx (all _ hx) discard).1

open WorkStops.CPU.Bridge

/-- Supply the actual launch binding and packet check to obtain the
chronological recheck segment. The suffix introduces no starts. Each
selected verification and its draw remain two physical reads. -/
theorem chronological {J K : Type} [DecidableEq J] {c : Worker.Config J}
    {s : Scenario J K} {width : Nat} {ps : List ProbePacket.Packet}
    (bind : Worker.Binding c s width) (role : c.header.slot = l.src.slot)
    (root : c.seed = Statement.digest l.src.seed)
    (log : ProbePacket.Checked l ns ps) (ok : audit t es mem bs = true)
    (job : link l ns takeAt intent es mem = true) (discard : Nat → Bool) :
    let vs := visits l takeAt intent discard es mem
    let zs := RepeatReads.records c l vs
    let seg := RepeatReads.segment c s (vs.map RepeatReads.Visit.call)
    ReadCheck.audit seg (fun _ => []) zs = true ∧
    HashRead.Evidence seg (Chronology.seen zs) ∧
    complete seg (Chronology.seen zs) ∧ Chronology.seen zs = fixed seg ∧
    Chronology.events zs = [] ∧
    (Chronology.seen zs).length = 2 * (positioned takeAt es mem).length := by
  intro vs zs seg
  have accepted := (replay ok job discard).2
  rw [project_terminal ok,Option.bind_some] at accepted
  obtain ⟨audit,evidence,done,same⟩ := RepeatReads.chronology bind role root log accepted
  obtain ⟨_,length,empty⟩ := RepeatReads.physical c accepted
  refine ⟨audit,evidence,done,same,empty,length.trans ?_⟩
  unfold visits
  rw [List.length_map,List.length_map,two_mul]
  apply congrArg (fun n => (positioned takeAt es mem).length + n)
  generalize positioned takeAt es mem = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

/-- Native raw blocks are whole copies. In contrast, every iterator
observation retains the entire block at its current in-block offset. -/
theorem raw_at (e : Entry) (i : Nat) (hi : i < e.first) :
    (rawReads e.first e.padded)[i]? = some
      (.raw (BitVec.ofNat 32 i) (BitVec.ofNat 32 e.first)
        (Statement.advance e.row.post i).get) := by
  rw [rawReads,List.getElem?_map,List.getElem?_eq_getElem (by simpa using hi),
    List.getElem_range,VerifierReads.Entry.padded]
  simp only [Option.map_some,blockAt_draw _ _ _ hi]

theorem iterator_at (ok : audit t es mem bs = true) (i : Nat) (hi : i < 43) :
    let start := (es.flatMap entryReads).length + 1
    (terminal es mem)[start+i]? = some
      (.next (BitVec.ofNat 32 (i%8)) (Statement.advance mem.row.post (i/8)).get) := by
  intro start
  have six := (VerifierReads.accounted (audit_iff.mp ok).1).2.2.1
  have small : i/8 < mem.first := by omega
  unfold start
  rw [terminal,List.getElem?_append_right (by omega),
    show (es.flatMap entryReads).length + 1 + i - (es.flatMap entryReads).length = i+1 by omega,
    List.getElem?_cons_succ,nextReads,List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hi),List.getElem_range,VerifierReads.Entry.padded]
  simp only [Option.map_some,blockAt_draw _ _ _ small]

/-- One trace fixes every verification occurrence, even if a different
reader has other raw traffic. The projection cannot drop a duplicate. -/
theorem same_work {xs ys : List Read} (a : checkVerifierWork t xs = true)
    (b : checkVerifierWork t ys = true) : checks xs = checks ys := by
  have unique (w : List Work) (h : Aligned t w) :
      t.markers.reverse.head? = some (.verified t.events.length) ∧
      t.markers.reverse[1]? = some (.finish (firstEvent t w.length)) := by
    obtain ⟨ms,eq⟩ := (boundaries h).2.1
    rw [eq,List.reverse_append]
    exact ⟨rfl,rfl⟩
  have left := (check_iff _ _).mp a
  have right := (check_iff _ _).mp b
  have eq := Option.some.inj ((unique _ left).2.symm.trans (unique _ right).2)
  have index := Marker.finish.inj eq
  have len := Nat.add_left_cancel
    ((show firstEvent t (checks ys).length + (checks xs).length = t.events.length by
      rw [← index]; exact (boundaries left).2.2.1).trans (boundaries right).2.2.1.symm)
  have got := recovered left
  rw [len] at got
  exact Option.some.inj (got.symm.trans (recovered right))

/- Compact boundary for an exporter. This comparison never inspects a
worker packet or a prefix observation. Taking the exact final slices
preserves the decision in both directions, including malformed logs.
Absolute event ids inside Event and Digest must not be renumbered. -/
structure Window where
  total : Nat
  markers : List Marker
  events : List Event
  observations : List Obs

def window (t : Trace) (n : Nat) : Window :=
  ⟨t.events.length,t.markers.drop (t.markers.length-2),
    t.events.drop (firstEvent t n),t.observations.drop (firstObs t n)⟩

def Window.check (w : Window) (rs : List Work) : Bool :=
  match w.markers with
  | [.finish first,.verified stop] =>
    decide (first < stop) && decide (stop = w.total) &&
    decide (w.events.length = rs.length) && decide (w.observations.length = 2*rs.length) &&
    walk first (stop-first) rs.reverse w.events.reverse w.observations.reverse
  | _ => false

theorem window_exact (w : Window) (rs : List Work) :
    w.check rs = true ↔
    let i := w.total - rs.length
    0 < rs.length ∧ i + rs.length = w.total ∧
    w.markers = [.finish i,.verified w.total] ∧
    w.events = rs.map eventOf ∧ w.observations = pairs i rs := by
  dsimp only
  constructor
  · intro yes
    unfold Window.check at yes
    split at yes
    · rename_i first stop tags
      simp only [Bool.and_eq_true,decide_eq_true_eq,walk_iff,List.length_reverse,
        List.reverse_reverse] at yes
      obtain ⟨⟨⟨⟨lt,rfl⟩,len⟩,count⟩,size,⟨pre,events⟩,tail,obs⟩ := yes
      have i : w.total - rs.length = first := by omega
      have short := congrArg List.length events
      have small := congrArg List.length obs
      simp only [List.length_reverse,List.length_append,List.length_map,pairs_length] at short small
      have a : pre = [] := List.length_eq_zero_iff.mp (by omega)
      have b : tail = [] := List.length_eq_zero_iff.mp (by omega)
      rw [a,List.append_nil,List.map_reverse,List.reverse_inj] at events
      rw [b,List.append_nil,List.reverse_inj] at obs
      rw [i]
      exact ⟨by omega,by omega,tags,events,obs⟩
    contradiction
  · rintro ⟨positive,size,tags,events,obs⟩
    have lt : w.total - rs.length < w.total := by omega
    rw [Window.check,tags]
    simp only [Bool.and_eq_true,decide_eq_true_eq,walk_iff,List.length_reverse,List.reverse_reverse]
    refine ⟨⟨⟨⟨lt,trivial⟩,?_⟩,?_⟩,by omega,⟨[],?_⟩,[],?_⟩
    · rw [events,List.length_map]
    · rw [obs,pairs_length]
    · rw [events,List.map_reverse,List.append_nil]
    · rw [obs,List.append_nil]

theorem window_iff (t : Trace) (rs : List Work) :
    (window t rs.length).check rs = true ↔ compareRows t rs = true := by
  rw [window_exact,compareRows_iff]
  change (0 < rs.length ∧ firstEvent t rs.length + rs.length = t.events.length ∧
    t.markers.drop (t.markers.length-2) =
      [.finish (firstEvent t rs.length),.verified t.events.length] ∧
    t.events.drop (firstEvent t rs.length) = rs.map eventOf ∧
    t.observations.drop (firstObs t rs.length) = pairs (firstEvent t rs.length) rs) ↔ _
  constructor
  · rintro ⟨positive,size,mark,events,obs⟩
    have pos : (t.events.take (firstEvent t rs.length)).length = firstEvent t rs.length := by
      rw [List.length_take,min_eq_left (by omega)]
    refine ⟨List.ne_nil_of_length_pos positive,t.markers.take (t.markers.length-2),
      t.events.take (firstEvent t rs.length),t.observations.take (firstObs t rs.length),?_,?_,?_⟩
    · rw [pos,← mark,List.take_append_drop]
    · rw [← events,List.take_append_drop]
    · rw [pos,← obs,List.take_append_drop]
  · intro aligned
    obtain ⟨pos,⟨ms,mark⟩,size,_,events,obs⟩ := boundaries aligned
    refine ⟨pos,size,?_,events,obs⟩
    rw [mark,List.length_append,show [Marker.finish (firstEvent t rs.length),
      Marker.verified t.events.length].length = 2 from rfl,Nat.add_sub_cancel,List.drop_left]

/-- Compact terminal checker. It consumes two final markers, the total
event count, the final 68 events, the last 136 unfiltered observations
and the full independent reader wire. -/
def compact (w : Window) (es : List Entry) (mem : Entry) (bs : List Byte) :=
  VerifierReads.audit es mem bs && w.check (rows es mem)

theorem compact_iff (t : Trace) (es : List Entry) (mem : Entry) (bs : List Byte) :
    compact (window t 68) es mem bs = true ↔ audit t es mem bs = true := by
  rw [compact,audit,Bool.and_eq_true,Bool.and_eq_true]
  refine and_congr_right fun checked => ?_
  have n := (VerifierReads.accounted checked).1
  have len : (rows es mem).length = 68 := by simp [rows,n]
  rw [← len,window_iff]

#print axioms row_nonce
#print axioms assembled
#print axioms packed
#print axioms compareAt_iff
#print axioms pairs_length
#print axioms pairs_append
#print axioms walk_iff
#print axioms compareRows_iff
#print axioms check_iff
#print axioms boundaries
#print axioms occurrence
#print axioms recovered
#print axioms encode_injective
#print axioms blockAt_eq
#print axioms blockAt_draw
#print axioms raw_reads
#print axioms next_reads
#print axioms terminal_wire
#print axioms terminal_checks
#print axioms actual_reads
#print axioms audit_iff
#print axioms rust_iff
#print axioms wire_iff
#print axioms terminal_exact
#print axioms select_map
#print axioms select_sublist
#print axioms project_eq
#print axioms project_terminal
#print axioms probe_replay
#print axioms probe_only
#print axioms selected_iff
#print axioms attached
#print axioms replay
#print axioms chronological
#print axioms raw_at
#print axioms iterator_at
#print axioms same_work
#print axioms window_exact
#print axioms window_iff
#print axioms compact_iff

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.VerifierSuffix
