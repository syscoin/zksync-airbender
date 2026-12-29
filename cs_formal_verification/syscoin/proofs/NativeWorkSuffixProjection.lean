import NativeWorkCursorEvidence

/-!
FF09. Join the terminal CPU records in Sequence.Observed.Capture to
the independently checked reader and marker window. Neither stream is
filtered. The typed interface is checkCapture. For streaming callers
checkTails takes the two absolute record counts and the two unmodified
trailing byte slices from write_records. Only the terminal grammar is
needed here. Earlier records and worker scheduling belong to the full
codecs and execution checks.

The two counts are not present in the tail bytes. A streaming caller
must supply their provenance and the location of the slices. Marker
observations come from the separate suffix file. These checks do not
establish extraction fidelity or the identity of an execution.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.SuffixProjection
open Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence
open Observed (Capture Event Observation)
open VerifierSuffix (Work Window rows)
open VerifierReads (Entry)
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf wordsOf words_bytes bytes_words)
open RetainedEpilogue.Unified
open SuffixWire (narrow narrow_iff nonce nonce_iff toArray bytes_toArray toArray_bytes)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space
  SuffixWire.check CursorEvidence.validate TranscriptSteps.check

/-! Structural LE32 codec. The two IDs are independent at this layer.
A rejected verification has the same shape as a passing verification. -/

def putEvents : Nat → List Event → Option Words
  | 0, [] => some []
  | n+1, .verification seed id bits :: es => if seed.length = 8 then do
    let b ← narrow bits
    let tail ← putEvents n es
    return 0 :: (seed ++ BitVec.ofNat 32 id.toNat ::
      BitVec.ofNat 32 (id.toNat / 2^32) :: b :: tail)
    else none
  | _, _ => none

def getEvents : Nat → Words → Option (List Event)
  | 0, [] => some []
  | n+1, tag :: ws => if tag = 0 then do
    let lo :: hi :: bits :: rest := ws.drop 8 | none
    let es ← getEvents n rest
    return .verification (ws.take 8) (nonce lo hi) bits.toNat :: es
    else none
  | _, _ => none

theorem events_iff (n : Nat) (ws : Words) (es : List Event) :
    getEvents n ws = some es ↔ putEvents n es = some ws := by
  induction n generalizing ws es with
  | zero => cases ws <;> cases es <;> simp [getEvents,putEvents]
  | succ n ih =>
    constructor
    · intro h
      cases ws with
      | nil => contradiction
      | cons tag ws =>
        rw [getEvents] at h
        split at h <;> try contradiction
        next ht =>
          subst tag
          split at h <;> try contradiction
          next lo hi bits rest eq =>
            obtain ⟨tail,ok,h⟩ := Option.bind_eq_some_iff.mp h
            cases Option.some.inj h
            have len : 8 ≤ ws.length := by
              have a := congrArg List.length eq
              simp only [List.length_drop,List.length_cons] at a
              omega
            have limbs := (nonce_iff lo hi _).mp rfl
            rw [putEvents]
            simp only [List.length_take,Nat.min_eq_left len,ite_true,Option.bind_eq_bind,
              Option.bind_some,(narrow_iff _ bits).mpr rfl,(ih ..).mp ok,limbs.1,limbs.2]
            rw [← eq,List.take_append_drop]
            rfl
    · intro h
      cases es with
      | nil => contradiction
      | cons e es =>
        cases e with
        | search => contradiction
        | verification seed id bits =>
          rw [putEvents] at h
          split at h <;> try contradiction
          next len =>
            simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,narrow_iff] at h
            obtain ⟨b,rfl,tail,ok,h⟩ := h
            cases Option.some.inj h
            rw [getEvents]
            simp only [ite_true,Option.bind_eq_bind,Option.bind_some,
              List.take_left' len,List.drop_left' len,(ih ..).mpr ok,
              (nonce_iff _ _ id).mpr ⟨rfl,rfl⟩]
            rfl

def putObs : Nat → List Observation → Option Words
  | 0, [] => some []
  | n+1, .event i :: .digest j out :: os => if out.length = 8 then do
    let x ← narrow i
    let y ← narrow j
    let tail ← putObs n os
    return 5 :: x :: 6 :: y :: (out ++ tail)
    else none
  | _, _ => none

def getObs : Nat → Words → Option (List Observation)
  | 0, [] => some []
  | n+1, a :: x :: b :: y :: ws =>
    if a = 5 ∧ b = 6 ∧ 8 ≤ ws.length then do
      let os ← getObs n (ws.drop 8)
      return .event x.toNat :: .digest y.toNat (ws.take 8) :: os
    else none
  | _, _ => none

theorem obs_iff (n : Nat) (ws : Words) (os : List Observation) :
    getObs n ws = some os ↔ putObs n os = some ws := by
  induction n generalizing ws os with
  | zero => cases ws <;> cases os <;> simp [getObs,putObs]
  | succ n ih =>
    constructor
    · intro h
      match ws with
      | a :: x :: b :: y :: ws =>
        rw [getObs,Option.ite_none_right_eq_some,Option.bind_eq_bind,
          Option.bind_eq_some_iff] at h
        obtain ⟨⟨rfl,rfl,len⟩,tail,ok,h⟩ := h
        cases Option.some.inj h
        rw [putObs]
        simp only [List.length_take,Nat.min_eq_left len,ite_true,Option.bind_eq_bind,
          Option.bind_some,(narrow_iff _ x).mpr rfl,(narrow_iff _ y).mpr rfl,
          (ih ..).mp ok,List.take_append_drop]
        rfl
      | [] | [_] | [_,_] | [_,_,_] => contradiction
    · intro h
      cases os with
      | nil => contradiction
      | cons a os =>
        cases a <;> try contradiction
        cases os with
        | nil => contradiction
        | cons b os =>
          cases b <;> try contradiction
          rw [putObs,Option.ite_none_right_eq_some] at h
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,narrow_iff] at h
          obtain ⟨len,x,rfl,y,rfl,tail,ok,h⟩ := h
          cases Option.some.inj h
          rw [getObs,Option.ite_none_right_eq_some]
          refine ⟨⟨rfl,rfl,by simp [len]⟩,?_⟩
          simp only [List.take_left' len,List.drop_left' len,Option.bind_eq_bind,
            (ih ..).mpr ok,Option.bind_some]
          rfl

def encodeEvents (n : Nat) (es : List Event) :=
  (putEvents n es).map fun ws => toArray (bytesOf ws)

def encodeObs (n : Nat) (os : List Observation) :=
  (putObs n os).map fun ws => toArray (bytesOf ws)

def decodeEvents (n : Nat) (b : ByteArray) :=
  (wordsOf (ArchiveReader.bytes b)).bind (getEvents n)

def decodeObs (n : Nat) (b : ByteArray) :=
  (wordsOf (ArchiveReader.bytes b)).bind (getObs n)

private theorem le_iff {α : Type} (get : Words → Option α) (put : α → Option Words)
    (h : ∀ ws x, get ws = some x ↔ put x = some ws) (b : ByteArray) (x : α) :
    (wordsOf (ArchiveReader.bytes b)).bind get = some x ↔
      (put x).map (fun ws => toArray (bytesOf ws)) = some b := by
  rw [Option.bind_eq_some_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨ws,le,p⟩
    exact ⟨ws,(h ..).mp p,by rw [bytes_words le,toArray_bytes]⟩
  · rintro ⟨ws,p,rfl⟩
    exact ⟨ws,by rw [bytes_toArray,words_bytes],(h ..).mpr p⟩

theorem decodeEvents_iff (n : Nat) (b : ByteArray) (es : List Event) :
    decodeEvents n b = some es ↔ encodeEvents n es = some b :=
  le_iff _ _ (events_iff n) b es

theorem decodeObs_iff (n : Nat) (b : ByteArray) (os : List Observation) :
    decodeObs n b = some os ↔ encodeObs n os = some b :=
  le_iff _ _ (obs_iff n) b os

/-! Match the actual Observed constructors. No sorting, lookups by
value, or replacement of IDs by their expected values during decoding. -/

def event (r : Work) : Event :=
  .verification (List.ofFn r.seed) r.nonce r.bits.toNat

def pairs (j : Nat) : List Work → List Observation
  | [] => []
  | r :: rs => .event j :: .digest j (List.ofFn r.output) :: pairs (j+1) rs

theorem pairs_length (j : Nat) (rs : List Work) :
    (pairs j rs).length = 2 * rs.length := by
  induction rs generalizing j with
  | nil => rfl
  | cons r rs ih => simp only [pairs,List.length_cons,ih,Nat.mul_succ]

theorem pairs_at {i : Nat} {rs : List Work} {r : Work} (j : Nat) (atRow : rs[i]? = some r) :
    (pairs j rs)[2*i]? = some (.event (j+i)) ∧
    (pairs j rs)[2*i+1]? = some (.digest (j+i) (List.ofFn r.output)) := by
  induction i generalizing j rs with
  | zero =>
    cases rs with
    | nil => contradiction
    | cons a rs =>
      cases Option.some.inj atRow
      exact ⟨rfl,rfl⟩
  | succ i ih =>
    cases rs with
    | nil => contradiction
    | cons a rs =>
      rw [List.getElem?_cons_succ] at atRow
      rw [show j + (i+1) = j+1+i by omega,Nat.mul_succ]
      exact ih (j+1) atRow

structure Slice where
  eventCount : Nat
  obsCount : Nat
  events : List Event
  obs : List Observation

def cut (t : Capture) : Slice :=
  ⟨t.events.length,t.obs.length,t.events.drop (t.events.length-68),
    t.obs.drop (t.obs.length-136)⟩

def matchesRows (s : Slice) (total : Nat) (rs : List Work) : Bool :=
  decide (s.eventCount = total ∧ rs.length ≤ total ∧ 2 * rs.length ≤ s.obsCount ∧
    s.events = rs.map event ∧ s.obs = pairs (total-rs.length) rs)

abbrev Result := Window × List Entry × Entry

def check (s : Slice) (reader suffix : ByteArray) : Option Result :=
  (SuffixWire.check reader suffix).filter fun (w,es,m) =>
    matchesRows s w.total (rows es m)

def checkCapture (t : Capture) (reader suffix : ByteArray) :=
  check (cut t) reader suffix

/-- The inputs are record counts, not byte offsets. The two byte buffers
are just the last 68 events and last 136 observations, respectively. -/
def checkTails (ne no : Nat) (eb ob reader suffix : ByteArray) :
    Option (Slice × Result) := do
  let es ← decodeEvents 68 eb
  let os ← decodeObs 68 ob
  let s : Slice := ⟨ne,no,es,os⟩
  let x ← check s reader suffix
  return (s,x)

variable {s : Slice} {reader suffix eb ob : ByteArray} {es : List Entry} {m : Entry}
  {w : Window} {t : Capture} {ne no : Nat} {x : Result}

theorem checkTails_iff :
    checkTails ne no eb ob reader suffix = some (s,x) ↔
      ne = s.eventCount ∧ no = s.obsCount ∧
      encodeEvents 68 s.events = some eb ∧ encodeObs 68 s.obs = some ob ∧
      check s reader suffix = some x := by
  simp only [checkTails,Option.bind_eq_bind,Option.bind_eq_some_iff,decodeEvents_iff,
    decodeObs_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨a,p,b,q,y,c,rfl,rfl⟩
    exact ⟨rfl,rfl,p,q,c⟩
  · rintro ⟨rfl,rfl,p,q,c⟩
    exact ⟨_,p,_,q,_,c,rfl,rfl⟩

theorem capture_iff :
    checkTails t.events.length t.obs.length eb ob reader suffix = some (cut t,x) ↔
      encodeEvents 68 (t.events.drop (t.events.length-68)) = some eb ∧
      encodeObs 68 (t.obs.drop (t.obs.length-136)) = some ob ∧
      checkCapture t reader suffix = some x := by
  rw [checkTails_iff]
  exact ⟨fun h => h.2.2,fun h => ⟨rfl,rfl,h⟩⟩

/-- A streaming caller needs only structural provenance of the two tails.
The correctness of the IDs and hashes is a consequence of acceptance. -/
theorem of_tails (ok : checkTails t.events.length t.obs.length eb ob reader suffix =
      some (s,x))
    (events : encodeEvents 68 (t.events.drop (t.events.length-68)) = some eb)
    (obs : encodeObs 68 (t.obs.drop (t.obs.length-136)) = some ob) :
    s = cut t ∧ checkCapture t reader suffix = some x := by
  obtain ⟨a,b,p,q,c⟩ := checkTails_iff.mp ok
  have u := Option.some.inj (((decodeEvents_iff ..).mpr p).symm.trans
    ((decodeEvents_iff ..).mpr events))
  have v := Option.some.inj (((decodeObs_iff ..).mpr q).symm.trans
    ((decodeObs_iff ..).mpr obs))
  have same : s = cut t := by
    rw [cut,← u,← v,a,b]
  exact ⟨same,by rw [same] at c; exact c⟩

theorem checked :
    check s reader suffix = some (w,es,m) ↔
      SuffixWire.check reader suffix = some (w,es,m) ∧
      s.eventCount = w.total ∧ 68 ≤ s.eventCount ∧ 136 ≤ s.obsCount ∧
      s.events = (rows es m).map event ∧ s.obs = pairs (s.eventCount-68) (rows es m) := by
  rw [check,Option.filter_eq_some_iff]
  refine and_congr_right fun h => ?_
  have len := (SuffixWire.checked h).2.2.2.2.2.1
  change matchesRows s w.total (rows es m) = true ↔ _
  rw [matchesRows,decide_eq_true_eq,len]
  refine and_congr_right fun eq => ?_
  rw [eq]

/-! Occurrence and the pinned work function. The equation is in terms
of the literal seed, nonce and digest from the Observed constructors. -/

def Located (t : Capture) (i : Nat) (r : Work) : Prop :=
  let j := t.events.length-68+i
  let k := t.obs.length-136+2*i
  t.events[j]? = some (.verification (List.ofFn r.seed) r.nonce r.bits.toNat) ∧
  t.obs[k]? = some (.event j) ∧
  t.obs[k+1]? = some (.digest j (List.ofFn r.output))

def Fixed (seed : Words) (n : UInt64) (bits : Nat) (out : Words) : Prop :=
  seed.length = 8 ∧ bits ≤ 32 ∧ out.length = 8 ∧
  TranscriptSteps.digestOf (seed ++ [BitVec.ofNat 32 n.toNat,
    BitVec.ofNat 32 (n.toNat / 2^32)]) = out ∧
  ∃ first, out[0]? = some first ∧ HashRead.passes first bits = true

private def block (ws : Words) : HashRead.Block := (Seed.mk ws.toArray).get

private theorem block_ofFn (b : HashRead.Block) : block (List.ofFn b) = b := by
  funext j
  simp only [block,Seed.get,List.getElem?_toArray,List.getElem?_ofFn,
    dite_eq_left j.isLt,Option.getD_some]

theorem fixed_row (ok : check s reader suffix = some (w,es,m))
    {r : Work} (inside : r ∈ rows es m) :
    Fixed (List.ofFn r.seed) r.nonce r.bits.toNat (List.ofFn r.output) := by
  have file := (SuffixWire.checked (checked.mp ok).1).2.2.1
  have all := (VerifierReads.accounted (ArchiveReader.decoded file)).2.2.2.2.2
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp inside
  obtain ⟨bits,pass,out,_⟩ := all e mem
  refine ⟨List.length_ofFn,bits,List.length_ofFn,?_,e.row.output 0,?_,pass⟩
  · have eq : (VerifierReads.seedOf e.row.seed).get = e.row.seed := block_ofFn _
    rw [← (VerifierSuffix.row_nonce e.row).1,← (VerifierSuffix.row_nonce e.row).2,
      TranscriptSteps.digestOf,out,VerifierReads.Entry.root,Statement.workSeed,eq]
  · rw [List.getElem?_ofFn]
    rfl

theorem at_row (ok : check s reader suffix = some (w,es,m)) {i : Nat} {r : Work}
    (atRow : (rows es m)[i]? = some r) :
    let j := s.eventCount-68+i
    i < 68 ∧ s.events[i]? = some (event r) ∧
    s.obs[2*i]? = some (.event j) ∧ s.obs[2*i+1]? = some (.digest j (List.ofFn r.output)) ∧
    Fixed (List.ofFn r.seed) r.nonce r.bits.toNat (List.ofFn r.output) := by
  obtain ⟨wire,_,_,_,events,obs⟩ := checked.mp ok
  have len := (SuffixWire.checked wire).2.2.2.2.2.1
  have h := (List.getElem?_eq_some_iff.mp atRow).choose
  have p := pairs_at (s.eventCount-68) atRow
  rw [events,obs,List.getElem?_map,atRow]
  exact ⟨len ▸ h,rfl,p.1,p.2,fixed_row ok (List.mem_of_getElem? atRow)⟩

theorem located (ok : checkCapture t reader suffix = some (w,es,m))
    {i : Nat} {r : Work} (atRow : (rows es m)[i]? = some r) :
    Located t i r := by
  obtain ⟨_,a,b,c,_⟩ := at_row (s := cut t) ok atRow
  simp only [cut,List.getElem?_drop,← Nat.add_assoc] at a b c
  exact ⟨a,b,c⟩

/-- The reader entry, scheduled width, typed verification and both
physical observations at each ordinal. Includes the memory row at 67. -/
theorem every (ok : checkCapture t reader suffix = some (w,es,m))
    (i : Nat) (lt : i < 68) :
    ∃ e, (es ++ [m])[i]? = some e ∧ VerifierReads.schedule[i]? = some e.bits ∧
      Located t i e.row ∧
      Fixed (List.ofFn e.row.seed) e.row.nonce e.bits (List.ofFn e.row.output) := by
  have wire := ((checked (s := cut t)).mp ok).1
  have file := (SuffixWire.checked wire).2.2.1
  have sched := (VerifierReads.accounted (ArchiveReader.decoded file)).2.1
  have len := (SuffixWire.checked wire).2.2.2.2.2.1
  rw [rows,List.length_map] at len
  have bound : i < (es ++ [m]).length := len.symm ▸ lt
  let e := (es ++ [m])[i]
  have atEntry : (es ++ [m])[i]? = some e := List.getElem?_eq_getElem bound
  have atRow : (rows es m)[i]? = some e.row := by
    rw [rows,List.getElem?_map,atEntry]; rfl
  refine ⟨e,atEntry,?_,located ok atRow,
    fixed_row (s := cut t) ok (List.mem_of_getElem? atRow)⟩
  rw [← sched,List.getElem?_map,atEntry]; rfl

theorem actual_hash (ok : checkCapture t reader suffix = some (w,es,m))
    {i bits id : Nat} {seed out : Words} {n : UInt64} (lt : i < 68)
    (ev : t.events[t.events.length-68+i]? = some (.verification seed n bits))
    (dg : t.obs[t.obs.length-136+2*i+1]? = some (.digest id out)) :
    id = t.events.length-68+i ∧ t.obs[t.obs.length-136+2*i]? = some (.event id) ∧
    Fixed seed n bits out := by
  obtain ⟨e,_,_,⟨a,b,c⟩,h⟩ := every ok i lt
  cases Option.some.inj (ev.symm.trans a)
  cases Option.some.inj (dg.symm.trans c)
  exact ⟨rfl,b,h⟩

/-! Reconstruct the R7 trace view of a typed capture. The markers are
read from the checked suffix. They are absent from write_records. This
map retains one slot per original record, including non-work slots.
An unrepresentable verification cannot match a verification slot. -/

def viewEvent : Event → VerifierSuffix.Event
  | .verification seed n bits =>
    if seed.length = 8 ∧ bits < 2^32 then
      .verification (block seed) n (BitVec.ofNat 32 bits)
    else .search
  | .search .. => .search

def viewObs : Observation → VerifierSuffix.Obs
  | .event i => .event i
  | .digest i ws => if ws.length = 8 then .digest i (block ws) else .other
  | _ => .other

def trace (markers : List VerifierSuffix.Marker) (t : Capture) : VerifierSuffix.Trace :=
  ⟨markers,t.events.map viewEvent,t.obs.map viewObs⟩

private theorem view_events (rs : List Work) :
    (rs.map event).map viewEvent = rs.map VerifierSuffix.eventOf := by
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  change viewEvent (event r) = _
  rw [event,viewEvent,ite_eq_left ⟨List.length_ofFn,r.bits.isLt⟩,block_ofFn]
  simp [VerifierSuffix.eventOf]

private theorem view_pairs (j : Nat) (rs : List Work) :
    (pairs j rs).map viewObs = VerifierSuffix.pairs j rs := by
  induction rs generalizing j with
  | nil => rfl
  | cons r rs ih => simp only [pairs,VerifierSuffix.pairs,List.map_cons,viewObs,
      List.length_ofFn,ite_true,block_ofFn,ih]

/-- Derive the emitted-window premise used by SuffixWire.actual_window.
Every event and both observations are projected from t, even when
successive reader checks have identical contents. -/
theorem projected (ok : checkCapture t reader suffix = some (w,es,m)) :
    let u := trace w.markers t
    w.total = t.events.length ∧
    w.markers = [.finish (t.events.length-68),.verified t.events.length] ∧
    VerifierSuffix.window u 68 = w ∧
    SuffixWire.encode (VerifierSuffix.window u 68) = some suffix := by
  obtain ⟨wire,total,_,_,a,b⟩ := (checked (s := cut t)).mp ok
  simp only [cut] at total a b
  obtain ⟨d,enc,_,_,_,len,eq⟩ := SuffixWire.checked wire
  have marks := (SuffixWire.decoded d).2.2.2.2.1
  rw [← total] at marks
  have same : VerifierSuffix.window (trace w.markers t) 68 = w := by
    conv => rhs; rw [eq]
    simp only [VerifierSuffix.window,VerifierSuffix.firstEvent,VerifierSuffix.firstObs,
      trace,List.length_map,← List.map_drop,
      show 2 * 68 = 136 by rfl,a,b,view_events,view_pairs,SuffixWire.expected,len,
      ← total,marks]
    rfl
  exact ⟨total.symm,marks,same,same.symm ▸ enc⟩

theorem audited (ok : checkCapture t reader suffix = some (w,es,m)) :
    VerifierSuffix.audit (trace w.markers t) es m (ArchiveReader.bytes reader) = true ∧
    VerifierSuffix.recover (trace w.markers t) 68 = some (rows es m) :=
  (SuffixWire.actual_window ((checked (s := cut t)).mp ok).1 (projected ok).2.2.2).2

/-! CPU composition. The prefix retains every start and its physical
observation positions. No condition on the validity of worker actions
is needed for the split, and acceptance alone does not validate them. -/

def before (t : Capture) : Capture :=
  ⟨t.starts,t.events.take (t.events.length-68),t.obs.take (t.obs.length-136)⟩

def terminal (j : Nat) (rs : List Work) : Capture :=
  ⟨[],rs.map event,pairs j rs⟩

theorem split_capture (ok : checkCapture t reader suffix = some (w,es,m)) :
    t = (before t).add (terminal (before t).events.length (rows es m)) ∧
    (before t).events.length + 68 = w.total ∧
    (before t).obs.length + 136 = t.obs.length := by
  obtain ⟨_,total,le,lo,a,b⟩ := (checked (s := cut t)).mp ok
  simp only [cut] at total le lo a b
  have len : (before t).events.length = t.events.length-68 := by
    simp only [before,List.length_take,Nat.min_eq_left (Nat.sub_le ..)]
  refine ⟨?_,by omega,?_⟩
  · rw [len]
    simp only [before,terminal,Observed.Capture.add,List.append_nil,← a,← b,
      List.take_append_drop]
  · simp only [before,List.length_take,Nat.min_eq_left (Nat.sub_le ..)]
    omega

theorem append_iff (p : Capture) (wire : SuffixWire.check reader suffix = some (w,es,m)) :
    checkCapture (p.add (terminal p.events.length (rows es m))) reader suffix =
      some (w,es,m) ↔ p.events.length + 68 = w.total := by
  have len := (SuffixWire.checked wire).2.2.2.2.2.1
  unfold checkCapture
  rw [checked]
  simp only [cut,Observed.Capture.add,terminal,List.length_append,List.length_map,
    pairs_length,len,show 2 * 68 = 136 by rfl,Nat.add_sub_cancel,List.drop_left,
    wire,true_and,and_true]
  exact ⟨And.left,fun h => ⟨h,by omega,by omega⟩⟩

/-- This iff quantifies over the actual unfiltered prefix, using exactly
the concatenation of Observed.Capture. No well-formed worker prefix or
success on this historical run is assumed. -/
theorem joined_iff :
    checkCapture t reader suffix = some (w,es,m) ↔
    SuffixWire.check reader suffix = some (w,es,m) ∧
    ∃ p : Capture, p.events.length + 68 = w.total ∧
      t = p.add (terminal p.events.length (rows es m)) := by
  constructor
  · intro h
    obtain ⟨eq,len,_⟩ := split_capture h
    exact ⟨((checked (s := cut t)).mp h).1,before t,len,eq⟩
  · rintro ⟨wire,p,len,rfl⟩
    exact (append_iff p wire).mpr len

/-- Concatenate any independently validated CPU prefix and the exact
terminal block. This conclusion attributes CPU evidence only to the
prefix. In particular there is no inference of new search starts. -/
theorem cpu_prefix {J K : Type} [DecidableEq J] {sc : Scenario J K} {det : Bool}
    {hs : List (Observed.Hint J)} {fs : List (Observed.Frame J)}
    (ok : checkCapture t reader suffix = some (w,es,m))
    (src : Observed.sources sc hs)
    (valid : Observed.check det hs (before t) = some fs) :
    ∃ p : Capture, Observed.Evidence sc det hs p fs ∧
      p.starts = t.starts ∧ p.events.length + 68 = w.total ∧
      t = p.add (terminal p.events.length (rows es m)) ∧
      VerifierSuffix.audit (trace w.markers t) es m (ArchiveReader.bytes reader) = true := by
  obtain ⟨eq,len,_⟩ := split_capture ok
  exact ⟨before t,Observed.sound src valid,rfl,len,eq,(audited ok).1⟩

/-! Transcript connection. The work ordinal counts preceding Verify
actions only. The transcript read cursor also counts raw and iterator
draws. Neither one is an absolute CPU event or observation index. -/

open TranscriptSteps (Action)
variable {input final : Words} {steps starts : ByteArray} {pre post : List Action} {r : Work}

theorem step (ok : checkCapture t reader suffix = some (w,es,m))
    (replay : TranscriptSteps.check input reader steps = some (pre ++ .verify r :: post,final)) :
    let i := (pre.filterMap SuffixWire.work).length
    i < 68 ∧ (rows es m)[i]? = some r ∧ Located t i r ∧
    Fixed (List.ofFn r.seed) r.nonce r.bits.toNat (List.ofFn r.output) ∧
    ∃ u, TranscriptSteps.run input 0 [] pre = some u ∧
      List.ofFn r.seed = (TranscriptSteps.initial input (TranscriptSteps.reads pre)).getD u ∧
      TranscriptSteps.run input (TranscriptSteps.reads pre + 1) (List.ofFn r.output)
        post = some final := by
  intro i
  have wire := ((checked (s := cut t)).mp ok).1
  have eq := (SuffixWire.step_rows wire replay).symm
  simp only [List.filterMap_append,List.filterMap_cons,SuffixWire.work] at eq
  have atRow : (rows es m)[i]? = some r := by
    rw [eq,List.getElem?_append_right (le_refl i)]
    dsimp only [i]
    rw [Nat.sub_self]; rfl
  obtain ⟨u,a,b,_,_,c⟩ := TranscriptSteps.checked_work replay
  obtain ⟨lt,_,_,_,h⟩ := at_row (s := cut t) ok atRow
  exact ⟨lt,atRow,located ok atRow,h,u,a,b,c⟩

/-- All 68 occurrences are also actual Verify actions in the checked
transcript. Equal values are handled by splitting at their ordinal. -/
theorem action_at {as : List Action} (ok : checkCapture t reader suffix = some (w,es,m))
    (replay : TranscriptSteps.check input reader steps = some (as,final))
    (i : Nat) (lt : i < 68) :
    ∃ pre r post, as = pre ++ .verify r :: post ∧
      (pre.filterMap SuffixWire.work).length = i ∧
      (rows es m)[i]? = some r ∧ Located t i r ∧
      Fixed (List.ofFn r.seed) r.nonce r.bits.toNat (List.ofFn r.output) := by
  have wire := ((checked (s := cut t)).mp ok).1
  have len := (SuffixWire.step_window wire replay).1
  suffices find : ∀ (xs : List Action) (k : Nat), k < (xs.filterMap SuffixWire.work).length →
      ∃ a y b, xs = a ++ .verify y :: b ∧ (a.filterMap SuffixWire.work).length = k by
    obtain ⟨a,y,b,rfl,idx⟩ := find as i (by omega)
    obtain ⟨_,e,l,h,_⟩ := step ok replay
    rw [idx] at e l
    exact ⟨a,y,b,rfl,idx,e,l,h⟩
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro k bound
    cases hx : SuffixWire.work x with
    | none =>
      simp only [List.filterMap_cons,hx] at bound
      obtain ⟨a,y,b,rfl,idx⟩ := ih k bound
      exact ⟨x :: a,y,b,rfl,by simp only [List.filterMap_cons,hx,idx]⟩
    | some y =>
      have same : x = .verify y := by
        cases x <;> simp_all only [SuffixWire.work,Option.some.injEq,reduceCtorEq]
      subst x
      cases k with
      | zero => exact ⟨[],y,xs,rfl,rfl⟩
      | succ k =>
        simp only [List.filterMap_cons,hx,List.length_cons,Nat.succ_lt_succ_iff] at bound
        obtain ⟨a,z,b,rfl,idx⟩ := ih k bound
        exact ⟨.verify y :: a,z,b,rfl,by simp only [List.filterMap_cons,hx,List.length_cons,idx]⟩

/-! The start table and the full cursor certificate are optional for
the typed suffix check. Attach them without decoding the reader twice. -/
open CursorEvidence (Recording)
variable {release : Bool} {buf : V33.Guest.Buf} {files : ReleaseStream.Files} {z : Recording}

def attach (t : Capture) (z : Recording) : Bool :=
  matchesRows (cut t) z.window.total (rows z.entries z.memory) &&
    decide (t.starts = z.starts) && t.starts.all (StartWire.paired t.events)

theorem attach_iff
    (cert : CursorEvidence.validate release buf files reader steps starts suffix = some z) :
    attach t z = true ↔
    checkCapture t reader suffix = some (z.window,z.entries,z.memory) ∧
    StartWire.eventCheck (ArchiveReader.bytes starts) t.events = some t.starts := by
  obtain ⟨_,wire,inv,_⟩ := CursorEvidence.accepted cert
  have chk : checkCapture t reader suffix = some (z.window,z.entries,z.memory) ↔
      matchesRows (cut t) z.window.total (rows z.entries z.memory) = true := by
    rw [checkCapture,check,Option.filter_eq_some_iff,wire,eq_self,true_and]
  rw [attach,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,← chk,
    StartWire.eventCheck,Option.filter_eq_some_iff]
  constructor
  · rintro ⟨⟨ok,eq⟩,all⟩
    have n := (projected ok).1
    exact ⟨ok,by rw [← n,eq]; exact inv,all⟩
  · rintro ⟨ok,rowsOk,all⟩
    rw [← (projected ok).1] at rowsOk
    exact ⟨⟨ok,Option.some.inj (rowsOk.symm.trans inv)⟩,all⟩

/-- Both sides use exactly the same Capture. Prefix references exhaust
the positions before the first terminal event. All suffix events and
digest observations come from the certificate's Verify actions. -/
theorem cursor
    (cert : CursorEvidence.validate release buf files reader steps starts suffix = some z)
    (join : attach t z = true) :
    let acts := z.terminal.cert.actions
    let p := before t
    p.events.length = 2 * t.starts.length ∧
    (StartWire.refs t.starts ++ List.range' p.events.length 68).Perm
      (List.range t.events.length) ∧
    t = p.add (terminal p.events.length (acts.filterMap SuffixWire.work)) ∧
    ∀ i, i < 68 → ∃ pre r post, acts = pre ++ .verify r :: post ∧
      (pre.filterMap SuffixWire.work).length = i ∧
      (rows z.entries z.memory)[i]? = some r ∧ Located t i r ∧
      Fixed (List.ofFn r.seed) r.nonce r.bits.toNat (List.ofFn r.output) := by
  have ok := ((attach_iff cert).mp join).1
  have st := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp join).1).2
  obtain ⟨v,wire,_⟩ := CursorEvidence.accepted cert
  have replay := (TranscriptCertificate.accepted (TerminalChecks.accepted v).1).2
  obtain ⟨n,perm⟩ := CursorEvidence.complete cert
  obtain ⟨split,len,_⟩ := split_capture ok
  have a : (before t).events.length = 2 * t.starts.length := by rw [st]; omega
  refine ⟨a,?_,?_,action_at ok replay⟩
  · rw [a,st,← (projected ok).1]
    exact perm
  · rw [SuffixWire.step_rows wire replay]
    exact split

private theorem root_eq (ok : check s reader suffix = some (w,es,m))
    {i : Nat} (atRow : (rows es m)[i]? = some r) :
    (Blake.hashes.hash (List.ofFn r.seed ++ [r.lo,r.hi])).get = r.output := by
  have fixed := fixed_row ok (List.mem_of_getElem? atRow)
  have digest := fixed.2.2.2.1
  rw [← (VerifierSuffix.row_nonce r).1,← (VerifierSuffix.row_nonce r).2,
    TranscriptSteps.digestOf,List.ofFn_inj] at digest
  exact digest

def DrawInput (r : Work) : Prop :=
  let input := NativeSampler.DrawLayout.input
    (fun j => Statement.encode (r.seed j)) r.nonce.toFin
  input.map Statement.asWord = List.ofFn r.seed ++ [r.lo,r.hi] ∧
  Statement.hash input = fun j => Statement.encode (r.output j)

theorem draw_row (ok : check s reader suffix = some (w,es,m))
    {i : Nat} (atRow : (rows es m)[i]? = some r) : DrawInput r := by
  unfold DrawInput
  intro input
  have digest := root_eq ok atRow
  have eq : (VerifierReads.seedOf r.seed).get = r.seed := block_ofFn _
  have msg := Statement.input (VerifierReads.seedOf r.seed) r.lo r.hi
  unfold Statement.digest at msg
  rw [eq] at msg
  have words : input.map Statement.asWord = List.ofFn r.seed ++ [r.lo,r.hi] := msg
  refine ⟨words,?_⟩
  rw [Statement.hash,words]
  funext j
  rw [Statement.digest,digest]

/-- The total fixed hash from the native draw layout at every position,
including the WHIR entries. No preimage for a launch seed is needed. -/
theorem draw_input (ok : checkCapture t reader suffix = some (w,es,m))
    {i : Nat} (atRow : (rows es m)[i]? = some r) :
    let input := NativeSampler.DrawLayout.input
      (fun j => Statement.encode (r.seed j)) r.nonce.toFin
    Located t i r ∧ input.map Statement.asWord = List.ofFn r.seed ++ [r.lo,r.hi] ∧
    Statement.hash input = fun j => Statement.encode (r.output j) := by
  exact ⟨located ok atRow,draw_row (s := cut t) ok atRow⟩

/-- Streaming version, without any full Capture hypothesis. The total
event count is checked against the independent suffix. The absolute
observation base comes from the caller and is not in either wire. -/
theorem tails_every (ok : checkTails ne no eb ob reader suffix = some (s,w,es,m))
    (i : Nat) (lt : i < 68) :
    let j := ne-68+i
    ne = w.total ∧ 136 ≤ no ∧
    ∃ r, (rows es m)[i]? = some r ∧
      s.events[i]? = some (.verification (List.ofFn r.seed) r.nonce r.bits.toNat) ∧
      s.obs[2*i]? = some (.event j) ∧ s.obs[2*i+1]? = some (.digest j (List.ofFn r.output)) ∧
      Fixed (List.ofFn r.seed) r.nonce r.bits.toNat (List.ofFn r.output) ∧ DrawInput r := by
  obtain ⟨rfl,rfl,_,_,h⟩ := checkTails_iff.mp ok
  obtain ⟨wire,total,_,bound,_⟩ := checked.mp h
  have len := (SuffixWire.checked wire).2.2.2.2.2.1
  have row := List.getElem?_eq_getElem (show i < (rows es m).length from len.symm ▸ lt)
  obtain ⟨_,a,b,c,valid⟩ := at_row h row
  exact ⟨total,bound,_,row,a,b,c,valid,draw_row h row⟩

/-- A caller that supplies a matching lookup or memory source gets
HashRead's native verification read. Source preimages and their role
are not inferred for arbitrary work rows. -/
theorem native_verify (ok : checkCapture t reader suffix = some (w,es,m))
    {i : Nat} (atRow : (rows es m)[i]? = some r) (src : HashRead.Source)
    (key : r.seed = src.seed.get) (width : r.bits.toNat = src.width) :
    let a := r.args (VerifierReads.launch src r)
    Located t i r ∧ a.Valid ∧ HashRead.Reading.Checked a r.verify ∧
      NativeRead a.request src.isMemory .probe (.word (r.output 0).toNat) := by
  intro a
  have digest := root_eq (s := cut t) ok atRow
  have valid : a.Valid := ⟨key,(Statement.limbs r.lo r.hi).2.1.symm,
    (Statement.limbs r.lo r.hi).2.2.symm,width⟩
  have h : HashRead.Reading.Checked a r.verify := ⟨digest.symm,rfl⟩
  exact ⟨located ok atRow,valid,h,HashRead.native valid h⟩

/-! When an Observed.Flat prefix is available, its event/digest
ordinals and the suffix ordinals also form a single ordered list.
This projection is used only after checking unfiltered positions. -/

def label : Observation → Option (Nat ⊕ Nat)
  | .event i => some (.inl i)
  | .digest i _ => some (.inr i)
  | _ => none

def labels (j : Nat) : List Event → List (Nat ⊕ Nat)
  | [] => []
  | .verification .. :: xs => .inl j :: .inr j :: labels (j+1) xs
  | .search .. :: xs => .inl j :: labels (j+1) xs

private theorem work_labels (ops : List Observed.Op) :
    (ops.map Observation.work).filterMap label = [] := by
  induction ops with
  | nil => rfl
  | cons o os ih => simp only [List.map_cons,List.filterMap_cons,label,ih]

private theorem pair_labels (j : Nat) (rs : List Work) :
    (pairs j rs).filterMap label = labels j (rs.map event) := by
  induction rs generalizing j with
  | nil => rfl
  | cons r rs ih =>
    simp only [pairs,List.filterMap_cons,label,List.map_cons,event,labels,ih]

open Observed (Flat Job Hint Frame)

theorem flat_labels {J : Type} {det : Bool} {hs : List (Hint J)} {prev : List (Job J)}
    {b j : Nat} {p : Capture} {fs : List (Frame J)}
    (flat : Flat det hs prev b j p fs) (rs : List Work) :
    (p.obs ++ pairs (j+p.events.length) rs).filterMap label =
      labels j (p.events ++ rs.map event) := by
  induction flat with
  | stop => exact pair_labels _ _
  | @search _ _ _ e t _ os _ job _ _ _ _ ih =>
    have a : e + (t.events.length+1+1) = e+2+t.events.length := by omega
    simp only [Observed.Capture.add,Job.block,Job.report,List.cons_append,List.nil_append,
      List.length_cons,List.filterMap_append,List.filterMap_cons,label,
      work_labels,List.append_assoc,labels,a] at ih ⊢
    rw [ih]
  | @again _ _ _ e t _ _ _ _ _ _ _ ih =>
    have a : e + (t.events.length+1) = e+1+t.events.length := by omega
    simp only [Observed.Capture.add,Job.repeatBlock,List.cons_append,List.nil_append,
      List.length_cons,List.filterMap_append,List.filterMap_cons,label,
      labels,a] at ih ⊢
    rw [ih]

theorem whole_log {J : Type} {det : Bool} {hs : List (Hint J)} {fs : List (Frame J)}
    (ok : checkCapture t reader suffix = some (w,es,m))
    (flat : Flat det hs [] 0 0 (before t) fs) :
    t.obs.filterMap label = labels 0 t.events := by
  have h := flat_labels flat (rows es m)
  rw [Nat.zero_add] at h
  rw [(split_capture ok).1]
  exact h

#print axioms events_iff
#print axioms obs_iff
#print axioms decodeEvents_iff
#print axioms decodeObs_iff
#print axioms pairs_length
#print axioms pairs_at
#print axioms checkTails_iff
#print axioms capture_iff
#print axioms of_tails
#print axioms checked
#print axioms fixed_row
#print axioms at_row
#print axioms located
#print axioms every
#print axioms actual_hash
#print axioms projected
#print axioms audited
#print axioms split_capture
#print axioms append_iff
#print axioms joined_iff
#print axioms cpu_prefix
#print axioms step
#print axioms action_at
#print axioms attach_iff
#print axioms cursor
#print axioms draw_row
#print axioms draw_input
#print axioms tails_every
#print axioms native_verify
#print axioms flat_labels
#print axioms whole_log

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.SuffixProjection
