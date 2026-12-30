import GuestABI
import NativeReceipt
import NativeRoute
import NativeRouteIndex
import NativeRouteHistory
import NativeWorkSubmissionBinding
import NativeWorkSourceReadback
import NativeWorkSourceHistory
import NativeWorkSourceLiveIndex

/-!
FF09 v33. Storage observations for the e0c5eb3a rawdb readers.
Lean 4.35.0, PR #34 bf7d2f0e91e5486c64325828ecd23bf735b0e6df.
NativeWorkSourceLiveIndex is inbox85/LiveIndex-checked.lean, SHA-256
61849fa3256db18438228f6639ed627c1cd060f8c98269e04bc6efd5e7835586.

Source audit (Sysgeth e0c5eb3adcc0f66334bf8226d4622fb4053586be)
* core/rawdb/schema.go 35-42, 101-103, 122-124, 172-192, 374-383.
* core/rawdb/accessors_chain.go 38-84, 841-934, 946-977, 990-1019,
  1021-1066, 1068-1147, 1151-1228. Rebuild iterates keys for deletion.
  It does not observe their values. It can skip unrelated keys sharing w.
* core/rawdb/accessors_execution.go 16-64, 112-178. Execution uses
  ReadCanonicalHash. ReadCanonicalHashWithError has a different callback.
* core/blockchain.go 259-262, 380-400, 565-622, 1663-1709 and
  core/syscoin_blockchain.go 32-76. Generation checks apply to RPCs.
* docs/syscoin-data-hash-index-upgrade.md 1-25, 76-99.
* rlp/encode.go 111-136, 275-285, 430-487 and rlp/encbuffer.go 134-146,
  218-226. go.mod 71, go.sum 518-519 pin syscoinwire 13f91732a860.

Method arguments and responses below are semantic observations, not a
new serialization. Each separately invoked reader has its own sequence.
There is no claim that one invocation emits an export of all of them.
Key and value observations require copied bytes from the same generation.
The snapshot path needs independent value observations. A rebuild by
itself cannot supply them. No storage status is manufactured from a
successful verdict. The snapshot check is deliberately stricter than
Go on stray keys, incomplete observations and noncanonical encodings.

The old frozen field is used as a routing cut on the retained interval.
It is derived from per-height responses and checked against every frame.
It need not be a global count of ancient rows. A non-prefix ancient
layout can fail this refinement. Execution never consults that cut.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.SourceReads

open V33.Guest (Buf be number receiptId)
open NativeChain.Boundary (Hash typed)
open V33.NativeRoute (Index Block View)
open V33.NativeRoute.History (Policy Persisted)
open SourceLiveIndex (KV Capture Frame Canonical Cursor Reads Stable before ordered
  liveKey canonicalKey journalKey metaKey legal marker heightOf readRef rlpList)
open FixedExecution (Bound Engine)
open GuestPublication (Command)
open BudgetProjection (Evidence Result)
open ReleaseIndependent (Readback)
open WorkStops.CPU

attribute [local irreducible] V33.NativeRoute.Release.output
  V33.Guest.keccak V33.Pinned.digest ReleaseStream.check ReleaseStream.readWire
  GuestPublication.replay GuestPublication.publication ReleaseReadback.model

/-! ## Callback observations

Status distinguishes errors.Is(ErrKeyNotFound), errNotSupported, nil
and the remaining errors. Bytes on an ignored error are retained.
Ancient and HasAncient below are for ChainFreezerHashTable only.
The return of the callback and the return of ReadAncients are separate.
-/

inductive Status where
  | ok | missing | unsupported | failed
  deriving DecidableEq

inductive Call where
  | has (key : Buf) (yes : Bool) (err : Status)
  | get (key value : Buf) (err : Status)
  | readAncients
  | hasAncient (height : Nat) (yes : Bool) (err : Status)
  | ancient (height : Nat) (value : Buf) (err : Status)
  | callback (err : Status)
  | closed (err : Status)
  | iterator (pref offset : Buf)
  | next (yes : Bool)
  | key (bs : Buf)
  | value (bs : Buf)
  | error (err : Status)
  | release
  deriving DecidableEq

abbrev Calls := List Call

/-- These are the only calls in readDataHashIndexState on success. -/
def stateCalls (bs : Buf) : Calls :=
  [.has metaKey true .ok, .get metaKey bs .ok]

def stateBytes : Calls → Option Buf
  | [.has k true .ok, .get j bs .ok] =>
    if k = metaKey ∧ j = metaKey ∧ bs.length = 17 ∧ bs.head? = some 1 then some bs else none
  | _ => none

/-- Full-prefix key iteration. No iterator.Value call occurs here.
No claims are made about the separate writes in RebuildDataHashIndex. -/
def keyCalls (ps : List KV) : Calls :=
  .iterator [0x77] [] ::
    (ps.flatMap (fun p => [Call.next true, .key p.1]) ++
      [.next false, .error .ok, .release])

def valueCalls (ps : List KV) : Calls := ps.map fun p => .get p.1 p.2 .ok

def values : Calls → List KV
  | [] => []
  | .get k v .ok :: rest => (k, v) :: values rest
  | _ :: rest => values rest

theorem values_exact (ps : List KV) : values (valueCalls ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (p.1, p.2) :: values (valueCalls ps) = p :: ps
    rw [ih]

/-- Failed gets, reordering, missing values, duplicate visits, an error
after Next=false or anything after Release cannot be dropped. -/
def scan (keys gets : Calls) : Option (List KV) :=
  let ps := values gets
  if keys = keyCalls ps ∧ gets = valueCalls ps ∧ ordered ps = true then some ps else none

theorem scan_iff {keys gets : Calls} {ps : List KV} :
    scan keys gets = some ps ↔
    keys = keyCalls ps ∧ gets = valueCalls ps ∧ ordered ps = true := by
  constructor
  · intro ok
    unfold scan at ok
    dsimp only at ok
    split at ok
    · rename_i good
      cases Option.some.inj ok
      exact good
    · contradiction
  · rintro ⟨rfl, rfl, good⟩
    simp [scan, values_exact, good]

/-! ## Finite cursor induced by the actual ordered observations

No success, no-gap or exhaustion field of SourceLiveIndex.Stable is
an input. The statements here concern the finite projection only.
-/

def beyond : Option Buf → Buf → Bool
  | none, _ => true
  | some prev, k => before prev k

def suffixRows (prev : Option Buf) (ps : List KV) : List KV :=
  ps.filter (fun p => beyond prev p.1)

def lookup (k : Buf) : List KV → Option Buf
  | [] => none
  | p :: ps => if p.1 = k then some p.2 else lookup k ps

variable {ps : List KV} {p : KV} {prev : Option Buf} {k v : Buf}

theorem lookup_mem (hit : lookup k ps = some v) : (k, v) ∈ ps := by
  induction ps with
  | nil => simp [lookup] at hit
  | cons x xs ih =>
    rw [lookup] at hit
    split at hit
    · rename_i keyEq
      exact List.mem_cons.mpr (Or.inl (Prod.ext keyEq.symm (Option.some.inj hit).symm))
    · exact List.mem_cons_of_mem _ (ih hit)

theorem lookup_of_mem (ord : ordered ps = true) (mem : p ∈ ps) :
    lookup p.1 ps = some p.2 := by
  induction ps with
  | nil => simp at mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst p
      rw [lookup, ite_eq_left rfl]
    · have lt := SourceLiveIndex.follows ord tail
      have ne : y.1 ≠ p.1 := by
        intro eq
        rw [eq, SourceLiveIndex.irreflexive] at lt
        contradiction
      have rest : ordered ys = true := by
        cases ys with
        | nil => rfl
        | cons z zs =>
          rw [ordered, Bool.and_eq_true] at ord
          exact ord.2
      rw [lookup, ite_eq_right ne]
      exact ih rest tail

private theorem forward (h : SourceLiveIndex.later prev k) : beyond prev k = true := by
  cases prev with
  | none => rfl
  | some a => exact h

theorem suffix_mem (mem : p ∈ ps) (afterKey : beyond prev p.1 = true) :
    p ∈ suffixRows prev ps :=
  List.mem_filter.mpr ⟨mem, afterKey⟩

private theorem filter_keep (ok : ∀ p ∈ ps, beyond prev p.1 = true) :
    suffixRows prev ps = ps := by
  induction ps with
  | nil => rfl
  | cons y ys ih =>
    have first := ok y (List.mem_cons_self ..)
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    rw [suffixRows, List.filter_cons, ite_eq_left first]
    exact congrArg (fun xs => y :: xs) rest

private theorem nested (lt : beyond prev k = true) (xs : List KV) :
    suffixRows (some k) (suffixRows prev xs) = suffixRows (some k) xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases keep : beyond prev y.1 = true
    · simp only [suffixRows, List.filter_cons, keep, ↓reduceIte] at ih ⊢
      rw [ih]
    · have drop : ¬ beyond (some k) y.1 = true := by
        intro yes
        apply keep
        cases prev with
        | none => rfl
        | some j => exact SourceLiveIndex.transitive lt yes
      simp only [suffixRows, List.filter_cons, ite_eq_right keep, ite_eq_right drop] at ih ⊢
      exact ih

private theorem shift {tail : List KV} (first : suffixRows prev ps = p :: tail)
    (ord : ordered (p :: tail) = true) : suffixRows (some p.1) ps = tail := by
  have mem : p ∈ suffixRows prev ps := by rw [first]; exact List.mem_cons_self ..
  have lt : beyond prev p.1 = true := (List.mem_filter.mp mem).2
  rw [← nested lt ps, first]
  have no : ¬ beyond (some p.1) p.1 = true := by
    rw [beyond, SourceLiveIndex.irreflexive]
    decide
  rw [suffixRows, List.filter_cons, ite_eq_right no]
  exact filter_keep (prev := some p.1) (ps := tail)
    (fun _ h => SourceLiveIndex.follows ord h)

private theorem ord_tail (ord : ordered (p :: ps) = true) : ordered ps = true := by
  cases ps with
  | nil => rfl
  | cons y ys =>
    rw [ordered, Bool.and_eq_true] at ord
    exact ord.2

private theorem ord_cons (ord : ordered ps = true)
    (lt : ∀ x ∈ ps, before p.1 x.1 = true) : ordered (p :: ps) = true := by
  cases ps with
  | nil => rfl
  | cons y ys =>
    rw [ordered, Bool.and_eq_true]
    exact ⟨lt y (List.mem_cons_self ..), ord⟩

theorem suffix_ordered (ord : ordered ps = true) (prev : Option Buf) :
    ordered (suffixRows prev ps) = true := by
  induction ps with
  | nil => rfl
  | cons y ys ih =>
    have tail := ih (ord_tail ord)
    rw [suffixRows, List.filter_cons]
    split
    · apply ord_cons tail
      intro x mem
      exact SourceLiveIndex.follows ord (List.mem_filter.mp mem).1
    · exact tail

/-- All other user reads are explicit. Only the w namespace has
finite-map absence semantics. -/
def cursor (ps : List KV) (other : Buf → Option (Option Buf)) : Cursor where
  next := fun last => some (suffixRows last ps).head?
  get := fun key =>
    if key.head? = some 0x77 then some (lookup key ps) else other key

variable {other : Buf → Option (Option Buf)}

theorem stable (ord : ordered ps = true)
    (scope : ∀ y ∈ ps, y.1.head? = some 0x77) :
    Stable (cursor ps other) := by
  constructor
  · intro last y step
    have head : (suffixRows last ps).head? = some y := Option.some.inj step
    have mem : y ∈ suffixRows last ps := by
      cases eq : suffixRows last ps with
      | nil => simp [eq] at head
      | cons q qs =>
        rw [eq, List.head?_cons] at head
        exact List.mem_cons.mpr (Or.inl (Option.some.inj head).symm)
    have found : y ∈ ps := (List.mem_filter.mp mem).1
    change (if y.1.head? = some 0x77 then some (lookup y.1 ps) else other y.1) = _
    rw [ite_eq_left (scope y found), lookup_of_mem ord found]
  · intro last y step e lt ne no
    have first : (suffixRows last ps).head? = some y := Option.some.inj step
    change some (lookup (liveKey e) ps) = some none
    cases get : lookup (liveKey e) ps with
    | none => rfl
    | some val =>
      have mem := suffix_mem (lookup_mem get) (prev := last) (forward lt)
      have good := suffix_ordered ord last
      cases eq : suffixRows last ps with
      | nil => simp [eq] at first
      | cons q qs =>
        rw [eq, List.head?_cons] at first
        have same := Option.some.inj first
        subst q
        rw [eq] at mem good
        rcases List.mem_cons.mp mem with here | tail
        · exact (ne (congrArg Prod.fst here.symm)).elim
        · exact (no (SourceLiveIndex.follows good tail)).elim
  · intro last step e lt
    have empty : (suffixRows last ps).head? = none := Option.some.inj step
    change some (lookup (liveKey e) ps) = some none
    cases get : lookup (liveKey e) ps with
    | none => rfl
    | some val =>
      have mem := suffix_mem (lookup_mem get) (prev := last) (forward lt)
      cases eq : suffixRows last ps with
      | nil => simp [eq] at mem
      | cons q qs => simp [eq] at empty

private theorem walk_tail {xs : List KV} (ord : ordered xs = true)
    (rest : suffixRows prev ps = xs) :
    SourceLiveIndex.walk (cursor ps other) prev xs = true := by
  induction xs generalizing prev with
  | nil =>
    rw [SourceLiveIndex.walk, decide_eq_true_eq]
    change some (suffixRows prev ps).head? = some none
    exact congrArg (fun xs : List KV => some xs.head?) rest
  | cons y ys ih =>
    rw [SourceLiveIndex.walk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ih (prev := some y.1) (ord_tail ord) (shift rest ord)⟩
    change some (suffixRows prev ps).head? = some (some y)
    exact congrArg (fun xs : List KV => some xs.head?) rest

theorem walk (ord : ordered ps = true) :
    SourceLiveIndex.walk (cursor ps other) none ps = true :=
  walk_tail (ps := ps) (prev := none) (other := other) ord
    (filter_keep (ps := ps) (prev := none) (fun _ _ => rfl))

variable {c : Capture} {db : Index}

theorem space_keys (ok : SourceLiveIndex.valid c = true) :
    ∀ p ∈ c.space, p.1.head? = some 0x77 := by
  intro p mem
  rcases SourceLiveIndex.classify ok mem with ⟨e, n, _, eq, _⟩ | ⟨e, n, _, eq, _⟩
  · subst p; rfl
  · subst p; rfl

/-! ## Actual source of retained reads

The error-aware reader tests HasAncient at the requested height. Only
errNotSupported can be ignored at that test. The subsequent branch is
selected by the Boolean even on that status. Empty, zero or malformed
canonical values cannot furnish a validated retained frame. -/

def canonical (n : Nat) : Calls → Option Canonical
  | [.readAncients, .hasAncient i true status, .ancient j bs .ok,
      .callback .ok, .closed .ok] =>
    if i = n ∧ j = n ∧ (status = .ok ∨ status = .unsupported) then
      some (.ancient j bs) else none
  | [.readAncients, .hasAncient i false status, .get key bs .ok,
      .callback .ok, .closed .ok] =>
    if i = n ∧ key = canonicalKey n ∧ (status = .ok ∨ status = .unsupported) then
      some (.hot (key, bs)) else none
  | _ => none

def journal (n : Nat) : Calls → Option (Option KV)
  | [.get key bs .ok] =>
    if key = journalKey n then some (some (key, bs)) else none
  | [.get key _ .missing] =>
    if key = journalKey n ∧ n = 0 then some none else none
  | _ => none

def frame (n : Nat) (reads : Calls × Calls) : Option Frame := do
  let hash ← canonical n reads.1
  let entries ← journal n reads.2
  return ⟨hash, entries⟩

def frames : Nat → List (Calls × Calls) → Option (List Frame)
  | _, [] => some []
  | n, obs :: rest => do
    let f ← frame n obs
    let fs ← frames (n+1) rest
    return f :: fs

theorem frame_at {n i : Nat} {raw : List (Calls × Calls)} {fs : List Frame} {f : Frame}
    (done : frames n raw = some fs) (pos : fs[i]? = some f) :
    ∃ obs, raw[i]? = some obs ∧ frame (n+i) obs = some f := by
  induction raw generalizing n i fs with
  | nil =>
    rw [frames] at done
    cases Option.some.inj done
    simp at pos
  | cons x xs ih =>
    rw [frames] at done
    obtain ⟨y, one, more⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨ys, rest, result⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj result
    cases i with
    | zero =>
      have same : y = f := Option.some.inj pos
      exact ⟨x, rfl, one.trans (congrArg some same)⟩
    | succ j =>
      rw [List.getElem?_cons_succ] at pos
      obtain ⟨o, loc, valid⟩ := ih (n := n+1) (i := j) (fs := ys) rest pos
      rw [List.getElem?_cons_succ, show n + j.succ = n+1+j by omega]
      exact ⟨o, loc, valid⟩

/-- A cut is just a representation of the observed branch choices.
The LiveIndex validator enforces all choices, including the hot ones. -/
def routing : List Frame → Nat
  | [] => 0
  | f :: fs =>
    match f.canon with
    | .ancient n _ => max (n+1) (routing fs)
    | .hot _ => routing fs

/-- These are separate invocations. In particular a point observation
for a value is not part of the rebuild iterator's key callback. -/
structure Observations where
  state : Calls
  keys : Calls
  gets : Calls
  blocks : List (Calls × Calls)

def assemble (obs : Observations) : Option Capture := do
  let bs ← stateBytes obs.state
  let ps ← scan obs.keys obs.gets
  let fs ← frames (number (bs.drop 9)) obs.blocks
  return ⟨(metaKey, bs), routing fs, fs, ps⟩

variable {obs : Observations}

theorem origin (ok : assemble obs = some c) :
    stateBytes obs.state = some c.metadata.2 ∧
    obs.keys = keyCalls c.space ∧ obs.gets = valueCalls c.space ∧
    frames c.floor obs.blocks = some c.frames ∧ c.frozen = routing c.frames ∧
    ordered c.space = true := by
  unfold assemble at ok
  obtain ⟨bs, header, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ps, iter, more⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨fs, rows, done⟩ := Option.bind_eq_some_iff.mp more
  cases Option.some.inj done
  obtain ⟨keys, gets, strict⟩ := scan_iff.mp iter
  exact ⟨header, keys, gets, rows, rfl, strict⟩

def hotPoints (f : Frame) : List KV :=
  match f.canon with
  | .hot kv => kv :: f.journal.toList
  | .ancient _ _ => f.journal.toList

def pointRows (c : Capture) : List KV := c.metadata :: c.frames.flatMap hotPoints

def ancientAt (c : Capture) (n : Nat) : Option Buf := do
  let f ← c.cell n
  match f.canon with
  | .ancient _ bs => some bs
  | .hot _ => none

/-- A key outside w that was never requested stays unknown. Only the
observed missing genesis journal supplies explicit absence here. -/
def point (c : Capture) (key : Buf) : Option (Option Buf) :=
  match lookup key (pointRows c) with
  | some bs => some (some bs)
  | none =>
    if key = journalKey 0 ∧ (c.cell 0).map (fun f => f.journal.isNone) = some true then
      some none else none

def asReads (c : Capture) : Reads :=
  ⟨cursor c.space (point c), some c.frozen, ancientAt c⟩

/-- Explicitly rule out aliasing of point keys. Missing journals can
only be at zero and must have no other record under that user key. -/
def distinctPoints (c : Capture) : Bool :=
  decide ((pointRows c).map Prod.fst).Nodup &&
    c.frames.all fun f => decide (f.journal = none → lookup (journalKey 0) (pointRows c) = none)

private theorem found_unique (nd : (ps.map Prod.fst).Nodup) (mem : p ∈ ps) :
    lookup p.1 ps = some p.2 := by
  induction ps with
  | nil => simp at mem
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with eq | tail
    · subst p
      rw [lookup, ite_eq_left rfl]
    · have ne : y.1 ≠ p.1 := fun eq => nd.1 (List.mem_map.mpr ⟨p, tail, eq.symm⟩)
      rw [lookup, ite_eq_right ne]
      exact ih nd.2 tail

private theorem point_get (unique : distinctPoints c = true)
    (notW : k.head? ≠ some 0x77) (mem : (k, v) ∈ pointRows c) :
    (asReads c).cursor.get k = some (some v) := by
  unfold distinctPoints at unique
  have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp unique).1
  have present : lookup k (pointRows c) = some v := found_unique nd mem
  change (if k.head? = some 0x77 then some (lookup k c.space) else point c k) = _
  rw [ite_eq_right notW]
  simp [point, present]

private theorem cell_mem {n : Nat} {f : Frame} (lo : c.floor ≤ n)
    (atN : c.cell n = some f) : f ∈ c.frames := by
  rw [SourceLiveIndex.Capture.cell, ite_eq_left lo] at atN
  exact List.mem_of_getElem? atN

private theorem has_point {f : Frame} (hf : f ∈ c.frames) (hp : p ∈ hotPoints f) :
    p ∈ pointRows c :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f, hf, hp⟩)

private theorem frame_points {n : Nat} (good : SourceLiveIndex.valid c = true)
    (unique : distinctPoints c = true) (lo : c.floor ≤ n) (hi : n ≤ c.head) :
    SourceLiveIndex.points (asReads c) c n = true := by
  obtain ⟨f, get, block, _, _, canon, row, _⟩ := SourceLiveIndex.retained good lo hi
  have hf := cell_mem lo get
  unfold SourceLiveIndex.points
  apply decide_eq_true
  constructor
  · rw [block, SourceLiveIndex.hashRead]
    unfold SourceLiveIndex.canonicalAt at canon
    split at canon
    · rename_i frozen
      rw [ite_eq_left frozen]
      change (ancientAt c n).map some = _
      simp [ancientAt, get, canon]
    · rename_i hot
      rw [ite_eq_right hot]
      apply point_get unique
      · change (some (0x68 : BitVec 8)) ≠ some 0x77
        decide
      · apply has_point hf
        simp [hotPoints, canon]
  · rw [get, Option.bind_some]
    have notW : (journalKey n).head? ≠ some 0x77 := by
      change (some (0x79 : BitVec 8)) ≠ some 0x77
      decide
    rcases (SourceLiveIndex.row_spec row).2.2.2 with present | missing
    · rw [present, Option.map_some]
      apply point_get unique notW
      apply has_point hf
      cases h : f.canon <;> simp [hotPoints, h, present]
    · have absent := (of_decide_eq_true
        (List.all_eq_true.mp (Bool.and_eq_true_iff.mp unique).2 f hf)) missing.2
      obtain ⟨rfl, miss⟩ := missing
      change (if (journalKey 0).head? = some 0x77 then some (lookup (journalKey 0) c.space)
        else point c (journalKey 0)) = some (f.journal.map Prod.snd)
      rw [ite_eq_right notW]
      simp [point, absent, get, miss]

theorem projects (good : SourceLiveIndex.valid c = true) (unique : distinctPoints c = true) :
    Stable (asReads c).cursor ∧ SourceLiveIndex.observed (asReads c) c = true := by
  have ord := (SourceLiveIndex.parts good).2.2.1
  have bounds := SourceLiveIndex.boundaries good
  have tuple : (metaKey, c.metadata.2) ∈ pointRows c := by
    have eq : metaKey = c.metadata.1 := (congrArg Prod.fst bounds.1).symm
    rw [eq]
    exact List.mem_cons_self ..
  have state := point_get unique (k := metaKey) (by decide) tuple
  refine ⟨stable ord (space_keys good), ?_⟩
  unfold SourceLiveIndex.observed
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ⟨rfl, state⟩, walk ord⟩, List.all_eq_true.mpr ?_⟩
  intro i mem
  have lt := List.mem_range.mp mem
  have len := bounds.2.2.2.2.2
  exact frame_points good unique (Nat.le_add_right _ _) (by omega)

/-! ## Single membership query, accessors_execution.go 128-178

The non-error-aware canonical callback ignores both returned errors.
It takes the hot branch exactly on zero ancient length. Truncating to a
256-bit value models the low bytes of common.BytesToHash. These callbacks
are independent of the strict archival reader above.
-/

def bytesHash (bs : Buf) : Block := BitVec.ofNat 256 (number bs)

def executionHash (n : Nat) : Calls → Option (Block × Calls)
  | .readAncients :: .ancient i [] _ :: .get k bs _ ::
      .callback .ok :: .closed _ :: rest =>
    if i = n ∧ k = canonicalKey n then some (bytesHash bs, rest) else none
  | .readAncients :: .ancient i (x :: xs) _ :: .callback .ok :: .closed _ :: rest =>
    if i = n then some (bytesHash (x :: xs), rest) else none
  | _ => none

theorem fallback (n : Nat) (a b d : Status) (bs : Buf) (tail : Calls) :
    executionHash n (.readAncients :: .ancient n [] a :: .get (canonicalKey n) bs b ::
      .callback .ok :: .closed d :: tail) = some (bytesHash bs, tail) := by
  simp [executionHash]

theorem from_ancient (n : Nat) (a d : Status) (x : BitVec 8) (xs : Buf) (tail : Calls) :
    executionHash n (.readAncients :: .ancient n (x :: xs) a ::
      .callback .ok :: .closed d :: tail) = some (bytesHash (x :: xs), tail) := by
  simp [executionHash]

/-- Consume exactly the two metadata responses before dispatch. -/
def afterState (c : Capture) : Calls → Option Calls
  | .has k true .ok :: .get j bs .ok :: rest =>
    if k = metaKey ∧ j = metaKey ∧ bs = c.metadata.2 then some rest else none
  | _ => none

def pointResult (bs : Buf) : Status → Option (Option Buf)
  | .ok => some (some bs)
  | .missing => some none
  | _ => none

def liveResponse (e : Buf) : Calls → Option (Option Buf)
  | [.get key bs status] =>
    if key = liveKey e then pointResult bs status else none
  | _ => none

/-- Only an observed successful value or actual ErrKeyNotFound is
eligible. An invalid stored count never certifies a negative answer. -/
def tip (c : Capture) (e : Buf) (xs : Calls) : Option Bool :=
  let raw := liveResponse e xs
  if raw = (asReads c).cursor.get (liveKey e) then
    (readRef raw).map fun m => decide (0 < m)
  else none

variable {e : Buf} {xs : Calls} {ans : Bool}

theorem tip_result (parsed : SourceLiveIndex.decode c = some db)
    (unique : distinctPoints c = true) (kind : legal e = true)
    (ok : tip c e xs = some ans) :
    readRef (liveResponse e xs) = some (db.live e) ∧ ans = decide (0 < db.live e) := by
  obtain ⟨sound, viewed⟩ := projects (SourceLiveIndex.decode_iff.mp parsed).1 unique
  have done := (SourceLiveIndex.observed_parts viewed).2.2.1
  have exactRead := SourceLiveIndex.physical_read sound done parsed kind
  unfold tip at ok
  dsimp only at ok
  split at ok
  · rename_i eq
    rw [eq, exactRead, Option.map_some] at ok
    exact ⟨by rw [eq]; exact exactRead, (Option.some.inj ok).symm⟩
  · contradiction

theorem live_failure (c : Capture) (e bs : Buf) :
    tip c e [.get (liveKey e) bs .failed] = none := by
  unfold tip
  dsimp only
  split
  · simp [liveResponse, pointResult, readRef]
  · rfl

/-- The start argument to NewIterator is the BE64 suffix only. -/
def heightPrefix (e : Buf) : Buf :=
  liveKey (if e.length = 32 then 0 :: e else e)

/-- Check firstness against the ordered rows, retaining the first
qualifying occurrence. The query supplies no selected height. -/
def firstHeight (e : Buf) (lo : Nat) : List KV → Option Nat
  | [] => none
  | p :: rest =>
    let h := heightOf p
    if lo ≤ h ∧ h < 2^64 ∧ p.1 = heightPrefix e ++ be 8 h ∧ p.2 = [1] then
      some h else firstHeight e lo rest

theorem first_eq (e : Buf) (lo : Nat) (rows : List KV) :
    firstHeight e lo rows = (SourceLiveIndex.seek e lo rows).map Subtype.val := by
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    have same : p = marker e (heightOf p) ↔
        p.1 = heightPrefix e ++ be 8 (heightOf p) ∧ p.2 = [1] :=
      ⟨fun eq => ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩,
       fun pair => Prod.ext pair.1 pair.2⟩
    have step : firstHeight e lo (p :: ps) =
        if lo ≤ heightOf p ∧ heightOf p < 2^64 ∧
            p.1 = heightPrefix e ++ be 8 (heightOf p) ∧ p.2 = [1] then
          some (heightOf p) else firstHeight e lo ps := rfl
    rw [step, SourceLiveIndex.seek]
    by_cases test : lo ≤ heightOf p ∧ heightOf p < 2^64 ∧ p = marker e (heightOf p)
    · have yes := And.intro test.1 (And.intro test.2.1 (same.mp test.2.2))
      rw [ite_eq_left yes, dite_eq_left test, Option.map_some]
    · have no : ¬ (lo ≤ heightOf p ∧ heightOf p < 2^64 ∧
          p.1 = heightPrefix e ++ be 8 (heightOf p) ∧ p.2 = [1]) :=
        fun yes => test ⟨yes.1, yes.2.1, same.mpr yes.2.2⟩
      rw [ite_eq_right no, dite_eq_right test]
      exact ih

/-- On a valid positive iterator step Go calls Key twice and Value
twice. On exhaustion it calls Error and then releases. On a successful
step Release is deferred until after any journal Get. Failed, malformed
or incomplete traces give no certificate. They are never clean misses. -/
def probe (e : Buf) (lo : Nat) : Calls → Option (Option Nat × Calls)
  | [.iterator pref off, .next false, .error .ok, .release] =>
    if pref = heightPrefix e ∧ off = be 8 lo then some (none, []) else none
  | .iterator pref off :: .next true :: .key k :: .value v₁ :: .value v₂ :: .key k' :: rest =>
    let h := number (k'.drop pref.length)
    if pref = heightPrefix e ∧ off = be 8 lo ∧ k.length = pref.length + 8 ∧
        v₁ = [1] ∧ v₂ = v₁ ∧ k' = k ∧ k = pref ++ be 8 h ∧ lo ≤ h ∧ h < 2^64 then
      some (some h, rest)
    else none
  | _ => none

def rowReply (n : Nat) : Calls → Option SourceLiveIndex.JournalRow
  | [.get k bs .ok, .release] =>
    let es := SourceLiveIndex.parseRow bs
    if SourceLiveIndex.rowOK n (some (k, bs)) es then some es else none
  | _ => none

def finishProbe (c : Capture) (n : Nat) (e : Buf) : Option Nat → Calls → Option Bool
  | none, tail => if tail = [] then some false else none
  | some h, tail =>
    if n < h then
      if tail = [.release] then some false else none
    else do
      let row ← rowReply h tail
      if row = c.journal h ∧ e ∈ row then some true else none

def historical (c : Capture) (n : Nat) (e : Buf) (calls : Calls) : Option Bool := do
  let result ← probe e (V33.NativeRoute.start n) calls
  if result.1 = firstHeight e (V33.NativeRoute.start n) c.space then
    finishProbe c n e result.1 result.2
  else none

theorem terminal_error (c : Capture) (n : Nat) (e pref off : Buf) :
    historical c n e [.iterator pref off, .next false, .error .failed, .release] = none := by
  simp [historical, probe]

theorem clean_miss (c : Capture) (n : Nat) (e : Buf)
    (empty : firstHeight e (V33.NativeRoute.start n) c.space = none) :
    historical c n e [.iterator (heightPrefix e) (be 8 (V33.NativeRoute.start n)),
      .next false, .error .ok, .release] = some false := by
  simp [historical, probe, empty, finishProbe]

theorem historical_result {n : Nat} (ok : historical c n e xs = some ans) :
    (match c.index.seek e (V33.NativeRoute.start n) with
     | none => some false
     | some h =>
       if n < h.val then some false
       else if e ∈ c.index.journal h.val then some true else none) = some ans := by
  unfold historical at ok
  obtain ⟨⟨h, tail⟩, _, rest⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at rest
  split at rest
  · rename_i same
    rw [first_eq] at same
    change h = (c.index.seek e (V33.NativeRoute.start n)).map Subtype.val at same
    cases found : c.index.seek e (V33.NativeRoute.start n) with
    | none =>
      rw [found] at same
      have eq : h = none := same
      rw [eq, finishProbe] at rest
      split at rest
      · exact rest
      · contradiction
    | some y =>
      rw [found] at same
      have eq : h = some y.val := same
      rw [eq, finishProbe] at rest
      change (if n < y.val then some false
        else if e ∈ c.journal y.val then some true else none) = some ans
      split at rest
      · rename_i future
        rw [ite_eq_left future]
        split at rest
        · exact rest
        · contradiction
      · rename_i past
        obtain ⟨row, _, test⟩ := Option.bind_eq_some_iff.mp rest
        split at test
        · rename_i checked
          have mem : e ∈ c.journal y.val := checked.1 ▸ checked.2
          rw [ite_eq_right past, ite_eq_left mem]
          exact test
        · contradiction
  · contradiction

/-- A successful raw observation yields some true for returned hash
bytes, some false for (nil,nil). None covers execution errors, unknown
outcomes, unavailable history and inconsistent or incomplete evidence.
This reader does not claim all evidence failures are Go errors. -/
def query (c : Capture) (view : View) (e : Buf) (calls : Calls) : Option Bool := do
  let response ← executionHash view.height calls
  let rest ← afterState c response.2
  if view.block ≠ 0 ∧ response.1 = view.block ∧ response.1 = c.block view.height ∧
      view.height ≤ c.head ∧ c.floor ≤ V33.NativeRoute.start view.height ∧
      legal e = true then
    if view.height = c.head then tip c e rest
    else historical c view.height e rest
  else none

variable {view : View}

theorem query_result (parsed : SourceLiveIndex.decode c = some db)
    (unique : distinctPoints c = true) (ok : query c view e xs = some ans) :
    V33.NativeRoute.readAt db view e = some ans := by
  have eq := (SourceLiveIndex.decode_iff.mp parsed).2
  subst db
  unfold query at ok
  obtain ⟨resp, _, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tail, _, test⟩ := Option.bind_eq_some_iff.mp more
  split at test
  · rename_i yes
    obtain ⟨nz, id, block, hi, lo, kind⟩ := yes
    have available : V33.NativeRoute.Available c.index view :=
      ⟨nz, block.symm.trans id, hi, lo⟩
    have nn : ¬ ¬ V33.NativeRoute.Available c.index view := fun deny => deny available
    rw [V33.NativeRoute.readAt, ite_eq_right nn]
    split at test
    · rename_i head
      have top : view.height = c.index.head := head
      rw [ite_eq_left top]
      exact congrArg some (tip_result parsed unique kind test).2.symm
    · rename_i past
      have below : view.height ≠ c.index.head := past
      rw [ite_eq_right below]
      have result := historical_result test
      cases found : c.index.seek e (V33.NativeRoute.start view.height) <;>
        rw [found] at result <;> exact result
  · contradiction

/-! ## What remains at the storage boundary

A logical snapshot maps a user key to its bytes or absence. This is
distinct from the fallible Get API. For physical transfer we use just
the meaning of a successful Get and the order rule for each observed
Next. The rule uses the raw callback prefix, never a proposed set of
live keys, a membership result or the folded state. In particular a
clean terminal Next cannot precede a still eligible visible user key.
-/

def visits (pre : List KV) : Calls :=
  pre.flatMap fun p => [Call.next true, .key p.1]

structure Storage (obs : Observations) (store : Buf → Option Buf) : Prop where
  get : ∀ k bs, Call.get k bs .ok ∈ obs.gets → store k = some bs
  next : ∀ pre tail,
    obs.keys = .iterator [0x77] [] :: (visits pre ++ tail) →
    ∀ e bs, store (liveKey e) = some bs →
      (∀ p ∈ pre, before p.1 (liveKey e) = true) →
      ∃ key rest, tail = .next true :: .key key :: rest ∧
        (key = liveKey e ∨ before key (liveKey e) = true)

variable {store : Buf → Option Buf}

private theorem no_skip (law : Storage obs store) (actual : store (liveKey e) = some v)
    (pre rows : List KV)
    (order : ∀ p ∈ pre, before p.1 (liveKey e) = true)
    (trace : obs.keys = .iterator [0x77] [] :: (visits pre ++
      (visits rows ++ [.next false, .error .ok, .release]))) :
    ∃ p ∈ rows, p.1 = liveKey e := by
  induction rows generalizing pre with
  | nil =>
    obtain ⟨key, rest, step, _⟩ := law.next pre _ trace e v actual order
    simp [visits] at step
  | cons y ys ih =>
    obtain ⟨key, rest, step, least⟩ := law.next pre _ trace e v actual order
    change Call.next true :: Call.key y.1 ::
      (visits ys ++ [.next false, .error .ok, .release]) =
        Call.next true :: Call.key key :: rest at step
    have same : y.1 = key := Call.key.inj (List.cons.inj (List.cons.inj step).2).1
    rw [← same] at least
    rcases least with here | later
    · exact ⟨y, List.mem_cons_self .., here⟩
    · have all : ∀ p ∈ pre ++ [y], before p.1 (liveKey e) = true := by
        intro p mem
        rcases List.mem_append.mp mem with earlier | last
        · exact order p earlier
        · rw [List.mem_singleton.mp last]
          exact later
      have remaining : obs.keys = .iterator [0x77] [] :: (visits (pre ++ [y]) ++
          (visits ys ++ [.next false, .error .ok, .release])) := by
        have app : visits (pre ++ [y]) = visits pre ++ visits [y] := by
          simp only [visits, List.flatMap_append]
        rw [app, List.append_assoc]
        exact trace
      obtain ⟨p, mem, eq⟩ := ih (pre ++ [y]) all remaining
      exact ⟨p, List.mem_cons_of_mem _ mem, eq⟩

theorem physical_key (law : Storage obs store) (raw : assemble obs = some c)
    (e : Buf) : store (liveKey e) = lookup (liveKey e) c.space := by
  obtain ⟨_, keys, gets, _⟩ := origin raw
  have value (p : KV) (mem : p ∈ c.space) : store p.1 = some p.2 := by
    apply law.get
    rw [gets, valueCalls]
    exact List.mem_map.mpr ⟨p, mem, rfl⟩
  cases get : lookup (liveKey e) c.space with
  | some bs => exact value _ (lookup_mem get)
  | none =>
    cases real : store (liveKey e) with
    | none => rfl
    | some bs =>
      obtain ⟨p, mem, eq⟩ := no_skip law real [] c.space (by simp) keys
      have hit := lookup_of_mem (origin raw).2.2.2.2.2 mem
      rw [eq] at hit
      rw [get] at hit
      contradiction

/-- Physical transfer for every legal key, not just the queried one. -/
theorem physical_count (law : Storage obs store) (raw : assemble obs = some c)
    (parsed : SourceLiveIndex.decode c = some db) (unique : distinctPoints c = true)
    (kind : legal e = true) :
    readRef (some (store (liveKey e))) = some (db.live e) := by
  obtain ⟨sound, seen⟩ := projects (SourceLiveIndex.decode_iff.mp parsed).1 unique
  have walkOK := (SourceLiveIndex.observed_parts seen).2.2.1
  rw [physical_key law raw]
  exact SourceLiveIndex.physical_read sound walkOK parsed kind

/-! ## Head markers and callback completion

ReadSyscoinHeadHash is a distinct startup operation. Its three point
responses are checked in source order only when that evidence exists.
Header/body retrieval and the chain selection are still external.
-/

def ascii (s : String) : Buf := s.toList.map (fun c => BitVec.ofNat 8 c.toNat)

def headValue : Calls → Block
  | .get _ bs .ok :: _ => bytesHash bs
  | _ => 0

def headCalls (h : Block) : Calls :=
  [.get (ascii "LastBlock") (be 32 h.toNat) .ok,
   .get (ascii "LastHeader") (be 32 h.toNat) .ok,
   .get (ascii "LastFast") (be 32 h.toNat) .ok]

def heads (xs : Calls) : Option Block :=
  if headValue xs ≠ 0 ∧ xs = headCalls (headValue xs) then some (headValue xs) else none

theorem heads_spec {h : Block} (ok : heads xs = some h) :
    h ≠ 0 ∧ xs = headCalls h := by
  unfold heads at ok
  split at ok
  · rename_i yes
    cases Option.some.inj ok
    exact yes
  · contradiction

/-- For the enabled RPC path only. The generation is sampled before
selection, checked after execution, and its error supersedes even a
failed inner answer. An absent check yields no delivery. A wrapping
counter is not a proof of absence of intervening writes. -/
inductive Delivery where
  | unconfirmed
  | retry
  | completed (answer : Option Bool)
  deriving DecidableEq

def deliver (initial finalGen : BitVec 64) (ack : Option Status)
    (result : Option Bool) : Delivery :=
  if initial = finalGen then
    if ack = some .ok then .completed result else .unconfirmed
  else if ack = some .failed then .retry else .unconfirmed

theorem delivered {initial finalGen : BitVec 64} {ack : Option Status} {r z : Option Bool} :
    deliver initial finalGen ack r = .completed z ↔
      initial = finalGen ∧ ack = some .ok ∧ r = z := by
  unfold deliver
  split <;> split <;> simp_all

theorem changed {initial finalGen : BitVec 64} (different : initial ≠ finalGen)
    (r : Option Bool) : deliver initial finalGen (some .failed) r = .retry := by
  simp [deliver, different]

/-! ## Bind the observations to the unchanged chronological release -/

def collect (raw : Observations) : Option Capture := do
  let c ← assemble raw
  if SourceLiveIndex.valid c = true ∧ distinctPoints c = true then some c else none

theorem collect_iff :
    collect obs = some c ↔ assemble obs = some c ∧
      SourceLiveIndex.valid c = true ∧ distinctPoints c = true := by
  unfold collect
  constructor
  · intro ok
    obtain ⟨y, raw, test⟩ := Option.bind_eq_some_iff.mp ok
    split at test
    · rename_i yes
      cases Option.some.inj test
      exact ⟨raw, yes⟩
    · contradiction
  · rintro ⟨raw, valid⟩
    exact Option.bind_eq_some_iff.mpr ⟨c, raw, ite_eq_left valid⟩

/-- Neither a frozen count nor a ready-made Reads, Cursor, Capture or
Stable proof is passed to collect. All generated lookups are local to
the checked records. -/
theorem adapter (ok : collect obs = some c) :
    Stable (asReads c).cursor ∧ SourceLiveIndex.observed (asReads c) c = true ∧
    SourceLiveIndex.decode c = some c.index ∧
    obs.keys = keyCalls c.space ∧ obs.gets = valueCalls c.space := by
  obtain ⟨raw, good, unique⟩ := collect_iff.mp ok
  obtain ⟨law, read⟩ := projects good unique
  obtain ⟨_, keys, gets, _⟩ := origin raw
  exact ⟨law, read, SourceLiveIndex.decode_iff.mpr ⟨good, rfl⟩, keys, gets⟩

/-- Input frame identity at every observed retained height. The paired
canonical and journal callbacks are addressed at the actual offset. -/
theorem retained_calls (ok : collect obs = some c) {n : Nat}
    (lo : c.floor ≤ n) (hi : n ≤ c.head) :
    ∃ (f : Frame) (pair : Calls × Calls), obs.blocks[n - c.floor]? = some pair ∧
      canonical n pair.1 = some f.canon ∧ journal n pair.2 = some f.journal ∧
      c.cell n = some f ∧ c.block n = f.block ∧ c.journal n = f.entries := by
  obtain ⟨raw, good, _⟩ := collect_iff.mp ok
  obtain ⟨f, atN, block, row, _⟩ := SourceLiveIndex.retained good lo hi
  have pos : c.frames[n - c.floor]? = some f := by
    rw [SourceLiveIndex.Capture.cell, ite_eq_left lo] at atN
    exact atN
  obtain ⟨pair, loc, parsed⟩ := frame_at (origin raw).2.2.2.1 pos
  rw [Nat.add_sub_of_le lo] at parsed
  unfold frame at parsed
  obtain ⟨hash, h, more⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨es, j, result⟩ := Option.bind_eq_some_iff.mp more
  cases Option.some.inj result
  exact ⟨_, pair, loc, h, j, atN, block, row⟩

variable {U B K A D : Type} {bits : Nat} {env : Policy}
  {book : SourceHistory.Book} {a : SourceHistory.Record}
  {log : SourceReadback.Log} {qs : List (Command U)} {b : Bound U}
  {m : Engine B K A} {ev : Evidence D} {row : SubmissionBinding.Row U D}

def parentQuery (c : Capture) (b : Bound U) (m : Engine B K A)
    (ev : Evidence D) (calls : Calls) : Option Bool :=
  let x := SubmissionBinding.atHistory b m ev
  query c (V33.NativeRoute.prior x.ctx) (typed (receiptId x.batch)) calls

variable [DecidableEq U]

/-- Require a completed, consistent membership observation but do not
choose its Boolean. Its positivity follows from the registered source. -/
def check (bits : Nat) (env : Policy) (book : SourceHistory.Book)
    (a : SourceHistory.Record) (obs : Observations) (calls : Calls)
    (log : SourceReadback.Log) (qs : List (Command U)) (b : Bound U)
    (m : Engine B K A) (ev : Evidence D) :
    Option (Capture × Index × SubmissionBinding.Row U D) := do
  let c ← collect obs
  let result ← SourceLiveIndex.check bits env book a c log qs b m ev
  if (parentQuery c b m ev calls).isSome then some (c, result) else none

theorem check_iff :
    check bits env book a obs xs log qs b m ev = some (c, db, row) ↔
      collect obs = some c ∧
      SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row) ∧
      (parentQuery c b m ev xs).isSome = true := by
  unfold check
  constructor
  · intro ok
    obtain ⟨z, raw, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨result, pass, test⟩ := Option.bind_eq_some_iff.mp more
    split at test
    · rename_i seen
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj test)
      exact ⟨raw, pass, seen⟩
    · contradiction
  · rintro ⟨raw, pass, seen⟩
    refine Option.bind_eq_some_iff.mpr ⟨c, raw, ?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨(db, row), pass, ite_eq_left seen⟩

theorem witnessed (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    Stable (asReads c).cursor ∧
    SourceLiveIndex.witnessed bits env book a c (asReads c) log qs b m ev = some (db, row) ∧
    parentQuery c b m ev xs = some true := by
  obtain ⟨raw, pass, complete⟩ := check_iff.mp ok
  obtain ⟨sound, seen, _⟩ := adapter raw
  have parsed := (SourceLiveIndex.check_iff.mp pass).1
  obtain ⟨ans, tested⟩ := Option.isSome_iff_exists.mp complete
  let x := SubmissionBinding.atHistory b m ev
  have actual := query_result (view := V33.NativeRoute.prior x.ctx)
    (e := typed (receiptId x.batch)) (xs := xs) (ans := ans)
    parsed (collect_iff.mp raw).2.2 tested
  obtain ⟨_, _, _, _, _, _, yes, _⟩ := SourceLiveIndex.readback pass
  have eq : ans = true := Option.some.inj (actual.symm.trans yes)
  exact ⟨sound, SourceLiveIndex.witnessed_iff.mpr ⟨seen, pass⟩,
    tested.trans (congrArg some eq)⟩

/-- Transfer to the snapshot itself. The only physical-store rules
used are on actual point responses and iterator prefixes. Count agreement
covers untagged entries as well as proof receipts. -/
theorem release (law : Storage obs store)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let s := SourceHistory.after book a
    SourceHistory.check bits env book a log qs b m ev = some row ∧
    Persisted s db ∧ parentQuery c b m ev xs = some true ∧
    (∀ e, legal e = true → readRef (some (store (liveKey e))) = some (s.live e)) ∧
    ∀ q, readRef (some (store (liveKey (typed q)))) =
      some (V33.NativeRoute.History.total s.journal s.head (typed q)) := by
  intro s
  obtain ⟨sound, checked, answer⟩ := witnessed ok
  obtain ⟨raw, pass, _⟩ := check_iff.mp ok
  obtain ⟨assembled, _, unique⟩ := collect_iff.mp raw
  obtain ⟨original, stored, _⟩ := SourceLiveIndex.witnessed_snapshot sound checked
  obtain ⟨parsed, link, _⟩ := SourceLiveIndex.check_iff.mp pass
  have same := (SourceLiveIndex.readback pass).2.2.1
  have count (e : Buf) (kind : legal e = true) :
      readRef (some (store (liveKey e))) = some (s.live e) :=
    (physical_count law assembled parsed unique kind).trans (congrArg some (same e))
  refine ⟨original, stored, answer, count, ?_⟩
  intro q
  rw [count _ (SourceLiveIndex.legal_typed q),
    (V33.NativeRoute.History.sound (SourceLiveIndex.folded link)).counts]

/-- A physical count and the exact bytes at the selected live key.
No assumption about an independently submitted wire is needed here. -/
theorem selected_bytes (law : Storage obs store)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let x := SubmissionBinding.atHistory b m ev
    let tag := typed (receiptId x.batch)
    0 < db.live tag ∧ store (liveKey tag) = some (be 8 (db.live tag)) ∧
    parentQuery c b m ev xs = some true ∧
    V33.NativeRoute.readAt x.db (V33.NativeRoute.prior x.ctx) tag = some true := by
  intro x tag
  obtain ⟨raw, pass, _⟩ := check_iff.mp ok
  obtain ⟨_, _, _, pos, _, mem, _, cpu⟩ := SourceLiveIndex.readback pass
  have assembled := (collect_iff.mp raw).1
  refine ⟨pos, ?_, (witnessed ok).2.2, cpu⟩
  rw [physical_key law assembled]
  exact lookup_of_mem (origin assembled).2.2.2.2.2 mem

variable {r : Readback}

theorem failed (width : 32 ≤ bits)
    (bad : r.returned = false ∨ SubmissionBinding.resolve r = none)
    (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    parentQuery c b m ev xs = some true ∧
    Persisted (SourceHistory.after book a) db ∧
    SubmissionBinding.examine bits env.bad qs b m ev (SourceHistory.source book a) r = none ∧
    (∀ z, (SubmissionBinding.verdict bits env.bad qs b m ev r z).covered ≠ true) ∧
    ReleaseDebits.journalCost ev.journal =
      (row.observed.attempts.map ReleaseDebits.attemptCost).sum ∧
    ReleaseDebits.journalCost ev.journal ≤ ReleaseDebits.cpuLimit :=
  ⟨(witnessed ok).2.2, SourceLiveIndex.failed width bad (check_iff.mp ok).2.1⟩

/-- The raw observations remain optional per original case. A failed
observation or missing query cannot exempt a case from review. -/
abbrev InputReads := SourceHistory.Record × Observations × Calls

def eligible (evidence : Option InputReads) (b : Bound U)
    (m : Engine B K A) (ev : Evidence D) : Option (SourceHistory.Record × Capture) := do
  let item ← evidence
  let c ← collect item.2.1
  if (parentQuery c b m ev item.2.2).isSome then some (item.1, c) else none

theorem eligible_check :
    ((eligible (some (a, obs, xs)) b m ev).bind
      (fun pair => SourceLiveIndex.check bits env book pair.1 pair.2 log qs b m ev)) =
    (check bits env book a obs xs log qs b m ev).map Prod.snd := by
  cases h : collect obs with
  | none => simp [eligible, check, h]
  | some y =>
    cases found : parentQuery y b m ev xs <;>
      cases pass : SourceLiveIndex.check bits env book a y log qs b m ev <;>
        simp [eligible, check, h, found, pass]

theorem observation_failure (error : check bits env book a obs xs log qs b m ev = none)
    (z : Result) :
    SourceLiveIndex.review bits env book (eligible (some (a, obs, xs)) b m ev)
      log qs b m ev r z = (SubmissionBinding.verdict bits env.bad qs b m ev r z).review := by
  simp only [SourceLiveIndex.review, eligible_check, error, Option.map_none]

section Population

open Finset
variable {C T : Type} (labels : C → T) (jobs : T → Bound U)
  (build : C → FixedExecution.App U → Engine B K A) (evidence : C → Evidence D)
  (commands : List (Command U)) (logs : C → SourceReadback.Log)
  (books : C → SourceHistory.Book) (inputs : C → Option InputReads)
  (records : C → Readback) (result : C → Result) (cs : Finset C)

theorem audit_eq (width : 32 ≤ bits) :
    (cs.filter fun i => SourceLiveIndex.review bits env (books i)
      (eligible (inputs i) (jobs (labels i)) (build i (jobs (labels i)).app) (evidence i))
      (logs i) commands (jobs (labels i)) (build i (jobs (labels i)).app)
      (evidence i) (records i) (result i) = true) =
    AcceptedClasses.audit (FixedExecution.family labels jobs build) evidence cs
      (AcceptedClasses.collect commands) result :=
  SourceLiveIndex.audit_eq (env := env) labels jobs build evidence commands logs books
    (fun i => eligible (inputs i) (jobs (labels i)) (build i (jobs (labels i)).app)
      (evidence i)) records result cs width

end Population

/-! ## Recover the complete call sequence at the registered parent

The prior view here is necessarily the tip of the replayed snapshot.
A successful release cannot replace the live Get by a historical seek.
The two canonical prefixes retain even ignored error statuses.
-/

def PrefixRead (n : Nat) (block : Block) (calls tail : Calls) : Prop :=
  (∃ (bs : Buf) (a g d : Status), bytesHash bs = block ∧
    calls = .readAncients :: .ancient n [] a :: .get (canonicalKey n) bs g ::
      .callback .ok :: .closed d :: tail) ∨
  (∃ (x : BitVec 8) (ys : Buf) (a d : Status), bytesHash (x :: ys) = block ∧
    calls = .readAncients :: .ancient n (x :: ys) a ::
      .callback .ok :: .closed d :: tail)

theorem execution_order {n : Nat} {block : Block} {tail : Calls}
    (ok : executionHash n xs = some (block, tail)) : PrefixRead n block xs tail := by
  unfold executionHash at ok
  split at ok
  · split at ok
    · rename_i keys
      obtain ⟨rfl, rfl⟩ := keys
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)

      exact Or.inl ⟨_, _, _, _, rfl, rfl⟩
    · contradiction
  · split at ok
    · rename_i height
      cases height
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)

      exact Or.inr ⟨_, _, _, _, rfl, rfl⟩
    · contradiction
  · contradiction

private theorem state_tail {tail : Calls} (ok : afterState c xs = some tail) :
    xs = stateCalls c.metadata.2 ++ tail := by
  unfold afterState at ok
  split at ok
  · split at ok
    · rename_i keys
      obtain ⟨rfl, rfl, rfl⟩ := keys
      cases Option.some.inj ok

      rfl
    · contradiction
  · contradiction

theorem query_order (ok : query c view e xs = some ans) :
    ∃ tail, PrefixRead view.height view.block xs (stateCalls c.metadata.2 ++ tail) ∧
      (if view.height = c.head then tip c e tail else historical c view.height e tail)
        = some ans := by
  unfold query at ok
  obtain ⟨resp, canon, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tail, header, rest⟩ := Option.bind_eq_some_iff.mp more
  split at rest
  · rename_i yes
    have pair : resp = (view.block, stateCalls c.metadata.2 ++ tail) :=
      Prod.ext yes.2.1 (state_tail header)
    exact ⟨tail, execution_order (canon.trans (congrArg some pair)), rest⟩
  · contradiction

private theorem status_value {bs : Buf} {status : Status}
    (ok : pointResult bs status = some (some v)) : bs = v ∧ status = .ok := by
  cases status with
  | ok => exact ⟨Option.some.inj (Option.some.inj ok), rfl⟩
  | missing => simp [pointResult] at ok
  | unsupported => simp [pointResult] at ok
  | failed => simp [pointResult] at ok

private theorem live_value (ok : liveResponse e xs = some (some v)) :
    xs = [.get (liveKey e) v .ok] := by
  unfold liveResponse at ok
  split at ok
  · split at ok
    · obtain ⟨rfl, rfl⟩ := status_value ok
      subst_vars
      rfl
    · contradiction
  · contradiction

theorem tip_order (ord : ordered c.space = true) (mem : (liveKey e, v) ∈ c.space)
    (ok : tip c e xs = some ans) : xs = [.get (liveKey e) v .ok] := by
  unfold tip at ok
  dsimp only at ok
  split at ok
  · rename_i read
    apply live_value
    apply read.trans
    change some (lookup (liveKey e) c.space) = some (some v)
    exact congrArg some (lookup_of_mem ord mem)
  · contradiction

theorem parent_height (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    (V33.NativeRoute.prior (SubmissionBinding.atHistory b m ev).ctx).height = c.head := by
  let x := SubmissionBinding.atHistory b m ev
  have pass := (check_iff.mp ok).2.1
  obtain ⟨parsed, link, _⟩ := SourceLiveIndex.check_iff.mp pass
  have fixedGate := (SourceLiveIndex.joined_reads link).2.2
  have recorded := (SourceHistory.gate_recorded bits env book a x).trans fixedGate
  obtain ⟨hist, _, _, _, level, _⟩ := SourceHistory.gate_parts recorded
  obtain ⟨_, step, _⟩ := SourceHistory.transitions
    (SourceHistory.recorded_interprets env book) hist
  have high : a.current.block.height = (SourceHistory.after book a).head := step.next
  have head : c.head = (SourceHistory.after book a).head :=
    (congrArg Index.head (SourceLiveIndex.decode_iff.mp parsed).2).trans
      (SourceLiveIndex.readback pass).2.1.head
  change x.ctx.number - 1 = c.head
  rw [level, Nat.add_sub_cancel]
  exact high.trans head.symm

theorem parent_order (ok : check bits env book a obs xs log qs b m ev = some (c, db, row)) :
    let x := SubmissionBinding.atHistory b m ev
    let tag := typed (receiptId x.batch)
    let view := V33.NativeRoute.prior x.ctx
    view.height = c.head ∧ PrefixRead view.height view.block xs
      (stateCalls c.metadata.2 ++ [.get (liveKey tag) (be 8 (db.live tag)) .ok]) := by
  intro x tag view
  have head : view.height = c.head := parent_height ok
  have tested : query c view tag xs = some true := (witnessed ok).2.2
  obtain ⟨tail, order, answer⟩ := query_order tested
  rw [ite_eq_left head] at answer
  obtain ⟨raw, pass, _⟩ := check_iff.mp ok
  have ord := (origin (collect_iff.mp raw).1).2.2.2.2.2
  have mem : (liveKey tag, be 8 (db.live tag)) ∈ c.space :=
    (SourceLiveIndex.readback pass).2.2.2.2.2.1
  rw [tip_order ord mem answer] at order
  exact ⟨head, order⟩

/-! ## Historical misses and the actual marker namespace

Big-endian lexicographic order really is numeric order here. This is
needed for a negative answer from a first marker above the requested
block. A positive-only readAt result would not establish that fact.
-/

private def accumulate (bs : Buf) (a : Nat) :=
  bs.foldl (fun n d => 256 * n + d.toNat) a

private theorem accumulate_lt {left right : Buf} {a b : Nat}
    (len : left.length = right.length)
    (lt : a < b ∨ (a = b ∧ before left right = true)) :
    accumulate left a < accumulate right b := by
  induction left generalizing right a b with
  | nil =>
    cases right with
    | nil => simpa [accumulate, before] using lt
    | cons y ys => simp at len
  | cons x xs ih =>
    cases right with
    | nil => simp at len
    | cons y ys =>
      change accumulate xs (256 * a + x.toNat) < accumulate ys (256 * b + y.toNat)
      apply ih (Nat.succ.inj len)
      rcases lt with less | ⟨rfl, lex⟩
      · have fit : x.toNat < 256 := x.isLt
        left
        omega
      · rw [before] at lex
        split at lex
        · rename_i same
          subst y
          exact Or.inr ⟨rfl, lex⟩
        · have small : x.toNat < y.toNat := of_decide_eq_true lex
          left
          omega

private theorem strip_common (pre left right : Buf) :
    before (pre ++ left) (pre ++ right) = before left right := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, List.cons_append, before, ite_eq_left rfl]
    exact ih

theorem height_order {i j : Nat} (fi : i < 2^64) (fj : j < 2^64)
    (lt : before (marker e i).1 (marker e j).1 = true) : i < j := by
  change before (heightPrefix e ++ be 8 i) (heightPrefix e ++ be 8 j) = true at lt
  rw [strip_common] at lt
  have less : number (be 8 i) < number (be 8 j) :=
    accumulate_lt (left := be 8 i) (right := be 8 j) (a := 0) (b := 0)
      (by simp only [V33.Guest.be_size]) (Or.inr ⟨rfl, lt⟩)
  rw [V33.Guest.number_be 8 i fi, V33.Guest.number_be 8 j fj] at less
  exact less

theorem marker_height (kind : legal e = true) {h : Nat} (fit : h < 2^64) :
    heightOf (marker e h) = h := by
  have size := SourceLiveIndex.marker_length kind h
  have len : (heightPrefix e).length = 34 := by
    change (heightPrefix e ++ be 8 h).length = 42 at size
    rw [List.length_append, V33.Guest.be_size] at size
    omega
  change number ((heightPrefix e ++ be 8 h).drop 34) = h
  rw [List.drop_left' len, V33.Guest.number_be 8 h fit]

theorem seek_first {lo h : Nat} (kind : legal e = true) (lower : lo ≤ h)
    (fit : h < 2^64) (ord : ordered ps = true) (mem : marker e h ∈ ps) :
    ∃ j, (SourceLiveIndex.seek e lo ps).map Subtype.val = some j ∧ j ≤ h := by
  induction ps with
  | nil => simp at mem
  | cons x xs ih =>
    rw [SourceLiveIndex.seek]
    split
    · rename_i hit
      refine ⟨heightOf x, rfl, ?_⟩
      rcases List.mem_cons.mp mem with eq | later
      · rw [← eq, marker_height kind fit]
      · have lt := SourceLiveIndex.follows ord later
        rw [hit.2.2] at lt
        exact (height_order hit.2.1 fit lt).le
    · rename_i no
      rcases List.mem_cons.mp mem with eq | later
      · have same : heightOf x = h := by rw [← eq, marker_height kind fit]
        rw [same] at no
        exact (no ⟨lower, fit, eq.symm⟩).elim
      · exact ih (ord_tail ord) later

theorem physical_marker {h : Nat} (law : Storage obs store)
    (ok : collect obs = some c) (kind : legal e = true) (fit : h < 2^64) :
    store (marker e h).1 = some v ↔
      v = [1] ∧ 0 < h ∧ c.floor ≤ h ∧ h ≤ c.head ∧ e ∈ c.journal h := by
  obtain ⟨raw, good, _⟩ := collect_iff.mp ok
  have transfer : store (marker e h).1 = lookup (marker e h).1 c.space :=
    physical_key law raw ((if e.length = 32 then 0 :: e else e) ++ be 8 h)
  rw [transfer]
  constructor
  · intro seen
    have mem := lookup_mem seen
    have value : v = [1] := by
      rcases SourceLiveIndex.classify good mem with ⟨t, _, kt, eq, _⟩ | ⟨_, _, _, eq, _⟩
      · exact (SourceLiveIndex.separate kind kt h (congrArg Prod.fst eq)).elim
      · exact congrArg Prod.snd eq
    subst v
    exact ⟨rfl, (SourceLiveIndex.marker_iff good kind fit).mp mem⟩
  · rintro ⟨rfl, present⟩
    exact lookup_of_mem (SourceLiveIndex.parts good).2.2.1
      ((SourceLiveIndex.marker_iff good kind fit).mpr present)

/-- Applies to clean exhaustion, a future first marker, and hits. In
particular a false answer excludes *every* physical height marker in
the window for this entry. No analogous claim follows from an error. -/
theorem historical_window {n : Nat} (law : Storage obs store)
    (ok : collect obs = some c) (kind : legal e = true)
    (answer : historical c n e xs = some ans) :
    ans = true ↔ ∃ h, V33.NativeRoute.start n ≤ h ∧ h ≤ n ∧ h < 2^64 ∧
      store (marker e h).1 = some [1] := by
  have good := (collect_iff.mp ok).2.1
  have result := historical_result answer
  constructor
  · intro yes
    subst ans
    cases found : c.index.seek e (V33.NativeRoute.start n) with
    | none => simp [found] at result
    | some y =>
      obtain ⟨fit, mem⟩ := SourceLiveIndex.seek_record (ps := c.space) (e := e)
        (lo := V33.NativeRoute.start n) (h := y) found
      have le : y.val ≤ n := by
        by_cases later : n < y.val
        · simp [found, later] at result
        · exact Nat.le_of_not_gt later
      exact ⟨y.val, y.property, le, fit, (physical_marker law ok kind fit).mpr
        ⟨rfl, (SourceLiveIndex.marker_iff good kind fit).mp mem⟩⟩
  · rintro ⟨h, lower, upper, fit, stored⟩
    have mem := (SourceLiveIndex.marker_iff good kind fit).mpr
      ((physical_marker law ok kind fit).mp stored).2
    obtain ⟨j, pos, le⟩ := seek_first kind lower fit (SourceLiveIndex.parts good).2.2.1 mem
    change (c.index.seek e (V33.NativeRoute.start n)).map Subtype.val = some j at pos
    cases found : c.index.seek e (V33.NativeRoute.start n) with
    | none => simp [found] at pos
    | some y =>
      rw [found, Option.map_some] at pos
      have eq : y.val = j := Option.some.inj pos
      have within : ¬ n < y.val := by omega
      have live : e ∈ c.index.journal y.val :=
        (SourceLiveIndex.seek_authorized (adapter ok).2.2.1 kind found).2
      rw [found] at result
      change (if n < y.val then some false
        else if e ∈ c.index.journal y.val then some true else none) = some ans at result
      rw [ite_eq_right within, ite_eq_left live] at result
      exact (Option.some.inj result).symm

/-! ## Physical point reads and optional RPC delivery

The meaning of a nil Get error, a not-found error and an Ancient
response is needed only at calls in the supplied lists. No relation
between unobserved hot and freezer entries is needed. -/

def pointSource (obs : Observations) (calls : Calls) : Prop :=
  calls = obs.state ∨ ∃ pair ∈ obs.blocks, calls = pair.1 ∨ calls = pair.2

structure PointStorage (obs : Observations) (store : Buf → Option Buf)
    (freezer : Nat → Option Buf) : Prop where
  get : ∀ calls, pointSource obs calls →
    ∀ k bs, Call.get k bs .ok ∈ calls → store k = some bs
  missing : ∀ calls, pointSource obs calls →
    ∀ k bs, Call.get k bs .missing ∈ calls → store k = none
  ancient : ∀ calls, pointSource obs calls →
    ∀ n bs, Call.ancient n bs .ok ∈ calls → freezer n = some bs

variable {freezer : Nat → Option Buf}

theorem state_order {bs : Buf} (ok : stateBytes xs = some bs) :
    xs = stateCalls bs := by
  unfold stateBytes at ok
  split at ok
  · split at ok
    · rename_i test
      obtain ⟨rfl, rfl, _⟩ := test
      cases Option.some.inj ok

      rfl
    · contradiction
  · contradiction

theorem physical_state (law : PointStorage obs store freezer) (ok : collect obs = some c) :
    store metaKey = some (1 :: (be 8 c.head ++ be 8 c.floor)) := by
  obtain ⟨raw, good, _⟩ := collect_iff.mp ok
  have calls := state_order (origin raw).1
  have eq : c.metadata.2 = 1 :: (be 8 c.head ++ be 8 c.floor) :=
    congrArg Prod.snd (SourceLiveIndex.boundaries good).1
  rw [eq] at calls
  apply law.get obs.state (Or.inl rfl)
  rw [calls]
  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

private def canonicalRead (store : Buf → Option Buf) (freezer : Nat → Option Buf) :
    Canonical → Prop
  | .ancient i bs => freezer i = some bs
  | .hot kv => store kv.1 = some kv.2

private theorem canonical_value {n : Nat} {src : Canonical}
    (law : PointStorage obs store freezer) (seen : pointSource obs xs)
    (ok : canonical n xs = some src) :
    canonicalRead store freezer src := by
  unfold canonical at ok
  split at ok
  · split at ok
    · cases Option.some.inj ok

      exact law.ancient _ seen _ _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · contradiction
  · split at ok
    · cases Option.some.inj ok

      exact law.get _ seen _ _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · contradiction
  · contradiction

private theorem journal_value {n : Nat} {raw : Option KV}
    (law : PointStorage obs store freezer) (seen : pointSource obs xs)
    (ok : journal n xs = some raw) : store (journalKey n) = raw.map Prod.snd := by
  unfold journal at ok
  split at ok
  · split at ok
    · cases Option.some.inj ok
      subst_vars
      exact law.get _ seen _ _ (List.mem_cons_self ..)
    · contradiction
  · split at ok
    · rename_i test
      obtain ⟨rfl, _⟩ := test
      cases Option.some.inj ok
      subst_vars
      exact law.missing _ seen _ _ (List.mem_cons_self ..)
    · contradiction
  · contradiction

theorem physical_frame {n : Nat} (law : PointStorage obs store freezer)
    (ok : collect obs = some c) (lo : c.floor ≤ n) (hi : n ≤ c.head) :
    (if n < c.frozen then freezer n else store (canonicalKey n)) =
      some (be 32 (c.block n).toNat) ∧
    (store (journalKey n) = some (rlpList (c.journal n)) ∨
      (n = 0 ∧ c.journal n = [] ∧ store (journalKey n) = none)) := by
  obtain ⟨f, pair, loc, hash, journalOK, atN, block, row⟩ := retained_calls ok lo hi
  have mem := List.mem_of_getElem? loc
  have observedHash := canonical_value law (Or.inr ⟨pair, mem, Or.inl rfl⟩) hash
  have observedRow := journal_value law (Or.inr ⟨pair, mem, Or.inr rfl⟩) journalOK
  obtain ⟨y, get, _, _, _, shape, checked, _⟩ :=
    SourceLiveIndex.retained (collect_iff.mp ok).2.1 lo hi
  have eq : y = f := Option.some.inj (get.symm.trans atN)
  subst y
  rw [block, row]
  constructor
  · rw [shape, SourceLiveIndex.canonicalAt] at observedHash
    by_cases frozen : n < c.frozen
    · rw [ite_eq_left frozen] at observedHash ⊢
      exact observedHash
    · rw [ite_eq_right frozen] at observedHash ⊢
      exact observedHash
  · obtain ⟨_, _, genesis, present | missing⟩ := SourceLiveIndex.row_spec checked
    · exact Or.inl (observedRow.trans
        (congrArg (fun data : Option KV => data.map Prod.snd) present))
    · exact Or.inr ⟨missing.1, genesis missing.1, observedRow.trans
        (congrArg (fun data : Option KV => data.map Prod.snd) missing.2)⟩

/-- This additional conclusion is for the enabled RPC protocol, never
inferred from the parent execution. Its caller must supply the observed
generation samples and the result of the final callback. -/
theorem rpc_result {initial finalGen : BitVec 64} {ack : Option Status}
    (ok : collect obs = some c)
    (sent : deliver initial finalGen ack (query c view e xs) = .completed (some ans)) :
    initial = finalGen ∧ ack = some .ok ∧
      V33.NativeRoute.readAt c.index view e = some ans := by
  obtain ⟨same, done, read⟩ := delivered.mp sent
  exact ⟨same, done, query_result (adapter ok).2.2.1 (collect_iff.mp ok).2.2 read⟩

#print axioms Status
#print axioms Call
#print axioms Calls
#print axioms stateCalls
#print axioms stateBytes
#print axioms keyCalls
#print axioms valueCalls
#print axioms values
#print axioms values_exact
#print axioms scan
#print axioms scan_iff
#print axioms beyond
#print axioms suffixRows
#print axioms lookup
#print axioms lookup_mem
#print axioms lookup_of_mem
#print axioms forward
#print axioms suffix_mem
#print axioms filter_keep
#print axioms nested
#print axioms shift
#print axioms ord_tail
#print axioms ord_cons
#print axioms suffix_ordered
#print axioms cursor
#print axioms stable
#print axioms walk_tail
#print axioms walk
#print axioms space_keys
#print axioms canonical
#print axioms journal
#print axioms frame
#print axioms frames
#print axioms frame_at
#print axioms routing
#print axioms Observations
#print axioms assemble
#print axioms origin
#print axioms hotPoints
#print axioms pointRows
#print axioms ancientAt
#print axioms point
#print axioms asReads
#print axioms distinctPoints
#print axioms found_unique
#print axioms point_get
#print axioms cell_mem
#print axioms has_point
#print axioms frame_points
#print axioms projects
#print axioms bytesHash
#print axioms executionHash
#print axioms fallback
#print axioms from_ancient
#print axioms afterState
#print axioms pointResult
#print axioms liveResponse
#print axioms tip
#print axioms tip_result
#print axioms live_failure
#print axioms heightPrefix
#print axioms firstHeight
#print axioms first_eq
#print axioms probe
#print axioms rowReply
#print axioms finishProbe
#print axioms historical
#print axioms terminal_error
#print axioms clean_miss
#print axioms historical_result
#print axioms query
#print axioms query_result
#print axioms visits
#print axioms Storage
#print axioms no_skip
#print axioms physical_key
#print axioms physical_count
#print axioms ascii
#print axioms headValue
#print axioms headCalls
#print axioms heads
#print axioms heads_spec
#print axioms Delivery
#print axioms deliver
#print axioms delivered
#print axioms changed
#print axioms collect
#print axioms collect_iff
#print axioms adapter
#print axioms retained_calls
#print axioms parentQuery
#print axioms check
#print axioms check_iff
#print axioms witnessed
#print axioms release
#print axioms selected_bytes
#print axioms failed
#print axioms InputReads
#print axioms eligible
#print axioms eligible_check
#print axioms observation_failure
#print axioms audit_eq
#print axioms PrefixRead
#print axioms execution_order
#print axioms state_tail
#print axioms query_order
#print axioms status_value
#print axioms live_value
#print axioms tip_order
#print axioms parent_height
#print axioms parent_order
#print axioms accumulate
#print axioms accumulate_lt
#print axioms strip_common
#print axioms height_order
#print axioms marker_height
#print axioms seek_first
#print axioms physical_marker
#print axioms historical_window
#print axioms pointSource
#print axioms PointStorage
#print axioms state_order
#print axioms physical_state
#print axioms canonical_value
#print axioms journal_value
#print axioms physical_frame
#print axioms rpc_result

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.SourceReads
