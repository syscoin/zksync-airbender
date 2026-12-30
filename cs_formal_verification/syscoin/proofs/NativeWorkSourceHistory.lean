import NativeRouteHistory
import NativeRouteHistoryRetention
import NativeRouteHistoryReplay
import NativeRelease
import NativeWorkOuterSource
import NativeWorkSubmissionBinding
import NativeWorkSourceReadback

/-!
FF09 v33. Forward history of a selected chain, oldest first.

The trace starts at History.genesis g. Position i of the independent
selection is the block of Core height first+i and NEVM height i+1.
The raw attachment reader is keyed by Core block identity. An explicit
empty list is different from a missing read. No association is made by
journal membership, receipt equality or a successful sender.

This file checks projections of records. It does not parse a block,
establish consensus, authenticate a process or infer storage durability.
A pruned suffix alone is insufficient. Recovery, migration and disconnected
branches need their own evidence. The population fallback below also runs
on missing histories, failed commands and negative or inconsistent returns.

For a deployment one needs the actual genesis ID, activation/height
convention, independently selected ordered headers and complete ordered
Core reads with typed IDs. Interprets is the link to the caller's abstract
Policy predicates. The previous states and packet projections are derived.
One must still identify the real persisted records, coherent database,
unfiltered registration and attempt logs, preselected execution, CPU
capture, source export and independent sender observation. Reading one
fixture twice supplies no independent observation.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.SourceHistory

open NativeChain.Boundary (Hash typed)
open V33.Guest (Buf receiptId)
open V33.NativeRoute (Block Index)
open V33.NativeRoute.History (Carrier Policy State Trace Checked Extends Fits
  genesis edge)
open V33.NativeRoute.Release (policy)
open FixedExecution (Bound Engine selection)
open GuestPublication (Command)
open BudgetProjection (Evidence Result)
open ReleaseIndependent (Readback)
open SubmissionBinding (Source verdict answer)
open WorkStops.CPU

attribute [local irreducible] V33.NativeRoute.Release.output
  V33.Guest.keccak V33.Pinned.digest ReleaseStream.check ReleaseStream.readWire
  GuestPublication.replay GuestPublication.publication ReleaseReadback.model

/-! ## The independently selected chain and its ordered attachment reads -/

/-- These are field projections. In particular, ordinary IDs have 32
bytes and native keys carry the complete type byte. The two lists are
kept separate and in their original order. -/
structure Header where
  source : Block
  nevm : Block
  predecessor : Block
  ordinary : List Buf
  native : List Buf
  enabled : Bool
  deriving DecidableEq

abbrev Packets := List (Buf × Buf)

structure Book where
  genesisId : Block
  headers : List Header
  raw : Block → Option Packets

def blockAt (book : Book) : Nat → Option Block
  | 0 => some book.genesisId
  | i+1 => (book.headers[i]?).map Header.nevm

def fields (b : Carrier) (enabled : Bool) : Header :=
  ⟨b.source, b.nevm, b.predecessor, b.ordinary.map (fun h => List.ofFn h),
    b.keys.map typed, enabled⟩

/-- Used on a selected record only after exact re-encoding. No truncated
or padded ID passes the field comparison. -/
def unpack (bs : Buf) : Hash := fun i => bs[i.val]?.getD 0

def carrier (first i : Nat) (a : Header) : Carrier :=
  ⟨i+1, first+i, a.source, a.nevm, a.predecessor, a.ordinary.map unpack,
    a.native.map (fun tag => unpack tag.tail)⟩

theorem unpack_encode (q : Hash) : unpack (List.ofFn q) = q := by
  funext i
  have bound : i.val < (List.ofFn q).length := by rw [List.length_ofFn]; exact i.isLt
  simp only [unpack, List.getElem?_eq_getElem bound, List.getElem_ofFn, Option.getD_some]

theorem reconstruct {first i : Nat} {b : Carrier} (enabled : Bool)
    (level : b.height = i+1) (core : b.coreHeight = first+i) :
    carrier first i (fields b enabled) = b := by
  have ord (xs : List Hash) : (xs.map (fun h => List.ofFn h)).map unpack = xs := by
    induction xs with
    | nil => rfl
    | cons q qs ih => rw [List.map_cons, List.map_cons, unpack_encode, ih]
  have tags (xs : List Hash) : (xs.map typed).map (fun t => unpack t.tail) = xs := by
    induction xs with
    | nil => rfl
    | cons q qs ih =>
      rw [List.map_cons, List.map_cons, ih]
      exact congrArg (fun h => h :: qs) (unpack_encode q)
  change V33.NativeRoute.History.Carrier.mk (i+1) (first+i) b.source b.nevm b.predecessor
    ((b.ordinary.map (fun h => List.ofFn h)).map unpack)
    ((b.keys.map typed).map (fun t => unpack t.tail)) = b
  rw [ord, tags, ← level, ← core]

def occurrence (book : Book) (source : Block) (w tag : Buf) : Prop :=
  ∃ packets, ∃ j : Nat, book.raw source = some packets ∧ packets[j]? = some (w, tag)

/-- The external interface mentions only indexed fields, independent of
any proposed trace, command, state, persisted row or verifier outcome.
The book may be restricted to the selected prefix ending at the source.
Only an enabled header with native keys requires an activation fact.
The functions in Policy are arbitrary predicates. Its project field goes
from authentication and attachment to pairing, never the other way. -/
structure Interprets (book : Book) (env : Policy) : Prop where
  activation : ∀ (i : Nat) (a : Header), book.headers[i]? = some a →
    a.native ≠ [] → a.enabled = true → env.active (i+1)
  header : ∀ (i : Nat) (a : Header), book.headers[i]? = some a → env.authentic (carrier env.first i a)
  packet : ∀ (i : Nat) (a : Header), book.headers[i]? = some a →
    ∀ packets, book.raw a.source = some packets →
    ∀ (j : Nat) w tag, packets[j]? = some (w, tag) →
      env.attached (carrier env.first i a) w tag

/-- A complete interpretation for the record-only model. All three
predicates are defined by lookups. This supplies purely computational
consequences. Every claim about a caller's own policy uses Interprets. -/
def recordedPolicy (base : Policy) (book : Book) : Policy :=
  { base with
    active := fun n => ∃ i a, n = i+1 ∧ book.headers[i]? = some a ∧ a.enabled = true
    authentic := fun b => ∃ i a, book.headers[i]? = some a ∧ carrier base.first i a = b
    attached := fun b w tag => occurrence book b.source w tag
    paired := fun n id w tag => ∃ i a, book.headers[i]? = some a ∧ n = i+1 ∧
      id = a.nevm ∧ occurrence book a.source w tag
    project := by
      intro b w tag auth seen
      obtain ⟨i, a, atI, eq⟩ := auth
      subst b
      exact ⟨i, a, atI, rfl, rfl, seen⟩ }

theorem recorded_interprets (base : Policy) (book : Book) :
    Interprets book (recordedPolicy base book) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i a read _ on
    exact ⟨i, a, rfl, read, on⟩
  · intro i a read
    exact ⟨i, a, read, rfl⟩
  · intro i a _ packets get j w tag atJ
    exact ⟨packets, j, get, atJ⟩

/-! ## The persisted commit and its unfiltered inputs -/

/-- block.height is the persisted row height. parentIndex is the
predecessor height in the selected chain. Inputs are the Core reads
before key deduplication. The floor, canonical block and complete row
are observed after the append. -/
structure Commit where
  block : Carrier
  parentIndex : Nat
  enabled : Bool
  inputs : List V33.NativeRoute.History.Input
  floor : Nat
  canonical : Block
  row : V33.NativeRoute.History.Row

def packet (u : V33.NativeRoute.History.Input) : Buf × Buf := (u.wire, typed u.id)

def rawOK (book : Book) (c : Commit) : Bool :=
  decide (book.raw c.block.source = some (c.inputs.map packet))

variable {book : Book} {env : Policy} {s : State} {c : Commit} {bits : Nat}
  {j : Nat} {u : V33.NativeRoute.History.Input}

/-- A lookup equivalence at every ordinal, including an out-of-range
read. This also checks the number and order of repeated attachments. -/
theorem ordinal (ok : rawOK book c = true) (j : Nat) :
    (book.raw c.block.source).bind (fun ps => ps[j]?) = (c.inputs[j]?).map packet := by
  unfold rawOK at ok
  rw [of_decide_eq_true ok, Option.bind_some, List.getElem?_map]

theorem raw_iff (ok : rawOK book c = true) (j : Nat) (w tag : Buf) :
    (book.raw c.block.source).bind (fun ps => ps[j]?) = some (w, tag) ↔
      ∃ x, c.inputs[j]? = some x ∧ x.wire = w ∧ typed x.id = tag := by
  rw [ordinal ok, Option.map_eq_some_iff]
  simp only [packet, Prod.mk.injEq]

/-- Neither the chosen input nor a matching ID exempts a wire from the
release reader. The key list is unique, while the input list need not be. -/
def inputsOK (bits : Nat) (env : Policy) (c : Commit) : Bool :=
  decide (c.block.keys.map typed).Nodup &&
    (c.block.keys.all fun k => decide (typed k ∈ c.inputs.map fun x => typed x.id)) &&
    (c.inputs.all fun x => decide (typed x.id ∈ c.block.keys.map typed) &&
      V33.NativeRoute.Release.accepts bits env.bad x.wire (typed x.id))

theorem input_checks (ok : inputsOK bits env c = true) :
    c.block.keys.Nodup ∧
    (∀ q, q ∈ c.block.keys ↔ ∃ x ∈ c.inputs, x.id = q) ∧
    ∀ x ∈ c.inputs, V33.NativeRoute.Release.accepts bits env.bad x.wire (typed x.id) = true := by
  unfold inputsOK at ok
  obtain ⟨pair, all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨nd, cover⟩ := Bool.and_eq_true_iff.mp pair
  have rows := List.all_eq_true.mp all
  refine ⟨OuterSource.distinct _ (of_decide_eq_true nd), ?_, fun x hx =>
    (Bool.and_eq_true_iff.mp (rows x hx)).2⟩
  intro q
  constructor
  · intro hq
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp cover q hq))
    exact ⟨x, hx, OuterSource.tag_eq eq⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk, eq⟩ := List.mem_map.mp
      (of_decide_eq_true (Bool.and_eq_true_iff.mp (rows x hx)).1)
    exact (OuterSource.tag_eq eq) ▸ hk

/-! ## Predecessor, persisted row and machine width -/

def headerOK (first : Nat) (book : Book) (s : State) (c : Commit) : Bool :=
  let b := c.block
  let i := c.parentIndex
  decide (i = s.head ∧ b.height = i+1 ∧ b.coreHeight = first+i ∧
    book.headers[i]? = some (fields b c.enabled) ∧
    blockAt book i = some b.predecessor ∧ b.nevm ≠ 0 ∧
    (b.keys.map typed ≠ [] → c.enabled = true) ∧
    c.floor = (V33.NativeRoute.History.advance s b).floor ∧ c.canonical = b.nevm ∧ c.row = b.row)

structure HeaderRead (first : Nat) (book : Book) (s : State) (c : Commit) : Prop where
  index : c.parentIndex = s.head
  level : c.block.height = c.parentIndex+1
  core : c.block.coreHeight = first+c.parentIndex
  found : book.headers[c.parentIndex]? = some (fields c.block c.enabled)
  parent : blockAt book c.parentIndex = some c.block.predecessor
  nonzero : c.block.nevm ≠ 0
  enabled : c.block.keys.map typed ≠ [] → c.enabled = true
  floor : c.floor = (V33.NativeRoute.History.advance s c.block).floor
  canonical : c.canonical = c.block.nevm
  row : c.row = c.block.row

theorem header_read {first : Nat} (ok : headerOK first book s c = true) :
    HeaderRead first book s c := by
  unfold headerOK at ok
  dsimp only at ok
  obtain ⟨i, n, m, f, p, nz, on, floor, id, row⟩ := of_decide_eq_true ok
  exact ⟨i, n, m, f, p, nz, on, floor, id, row⟩

theorem header_cells {first : Nat} (r : HeaderRead first book s c) :
    let next := V33.NativeRoute.History.advance s c.block
    next.head = c.block.height ∧ next.floor = c.floor ∧
    next.canonical c.block.height = c.canonical ∧ next.journal c.block.height = c.row ∧
    blockAt book next.head = some (next.canonical next.head) := by
  intro next
  have height : c.block.height = s.head+1 := by rw [r.level, r.index]
  have canon : next.canonical (s.head+1) = c.block.nevm := by
    simp [next, V33.NativeRoute.History.advance]
  refine ⟨height.symm, r.floor.symm, ?_, ?_, ?_⟩
  · rw [height, canon, r.canonical]
  · rw [height, r.row]
    simp [next, V33.NativeRoute.History.advance, V33.NativeRoute.History.write]
  · change blockAt book (s.head+1) = some (next.canonical (s.head+1))
    rw [canon, ← r.index, blockAt]
    exact congrArg (Option.map Header.nevm) r.found

/-- Check every possible increment, ordinary or native, including
multiplicity. There is no assumed bound on the number of rows or keys. -/
def widths (s : State) (c : Commit) : Bool :=
  decide (s.head+1 < 2^64) &&
    c.row.all fun e => decide ((V33.NativeRoute.History.advance s c.block).live e < 2^64)

theorem widths_iff (old : Fits s) (row : c.row = c.block.row) :
    widths s c = true ↔ Fits (V33.NativeRoute.History.advance s c.block) := by
  rw [widths, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, row]
  constructor
  · rintro ⟨head, small⟩
    refine ⟨head, ?_⟩
    intro e
    by_cases mem : e ∈ c.block.row
    · exact of_decide_eq_true (small e mem)
    have zero : c.block.row.count e = 0 := by
      by_contra ne
      exact mem (List.count_pos_iff.mp (Nat.pos_of_ne_zero ne))
    change s.live e - edge s.journal (s.head+1) e + c.block.row.count e < 2^64
    rw [zero, Nat.add_zero]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (old.2 e)
  · intro fits
    exact ⟨fits.1, fun e _ => decide_eq_true (fits.2 e)⟩

def step (bits : Nat) (env : Policy) (book : Book) (s : State) (c : Commit) : Bool :=
  headerOK env.first book s c && widths s c && rawOK book c && inputsOK bits env c

theorem parts (ok : step bits env book s c = true) :
    HeaderRead env.first book s c ∧ widths s c = true ∧ rawOK book c = true ∧
    inputsOK bits env c = true := by
  simp only [step, Bool.and_eq_true] at ok
  exact ⟨header_read ok.1.1.1, ok.1.1.2, ok.1.2, ok.2⟩

/-- Both the typed input and its raw attachment at this exact ordinal
are required. The claim is transported from the reconstructed header. -/
theorem at_attachment (facts : Interprets book env) (read : HeaderRead env.first book s c)
    (raw : rawOK book c = true) (atJ : c.inputs[j]? = some u) :
    (book.raw c.block.source).bind (fun ps => ps[j]?) = some (u.wire, typed u.id) ∧
    env.attached c.block u.wire (typed u.id) := by
  have seen := (raw_iff raw j u.wire (typed u.id)).mpr ⟨u, atJ, rfl, rfl⟩
  obtain ⟨packets, listed, get⟩ := Option.bind_eq_some_iff.mp seen
  have hit := facts.packet _ _ read.found packets listed j _ _ get
  rw [reconstruct c.enabled read.level read.core] at hit
  exact ⟨seen, hit⟩

theorem checked (facts : Interprets book env) (ok : step bits env book s c = true) :
    Checked (policy bits env) c.block c.inputs := by
  obtain ⟨r, _, raw, inputs⟩ := parts ok
  obtain ⟨unique, keys, valid⟩ := input_checks inputs
  refine ⟨unique, keys, ?_⟩
  intro x hx
  obtain ⟨i, pos⟩ := List.mem_iff_getElem?.mp hx
  exact ⟨(at_attachment facts r raw pos).2, valid x hx⟩

/-- The selected predecessor lookup is linked to the previous fold,
including index zero. No header repeats a caller-supplied state hash as
evidence for its own parent. -/
theorem extension (facts : Interprets book env) (old : Fits s)
    (tip : blockAt book s.head = some (s.canonical s.head))
    (ok : step bits env book s c = true) :
    Extends (policy bits env) s c.block := by
  obtain ⟨r, fits, _⟩ := parts ok
  have id := facts.header _ _ r.found
  rw [reconstruct c.enabled r.level r.core] at id
  have parent := r.parent
  rw [r.index, tip] at parent
  refine ⟨(header_cells r).1.symm, ?_, ?_, (Option.some.inj parent).symm,
    r.nonzero, id, ?_, (widths_iff old r.row).mp fits⟩
  · change env.first ≤ c.block.coreHeight
    rw [r.core]
    exact Nat.le_add_right _ _
  · change c.block.height = c.block.coreHeight - env.first + 1
    rw [r.level, r.core, Nat.add_sub_cancel_left]
  · intro nonempty
    have keys : c.block.keys.map typed ≠ [] := by
      cases eq : c.block.keys with
      | nil => exact (nonempty eq).elim
      | cons q qs => simp
    change env.active c.block.height
    rw [r.level]
    exact facts.activation _ _ r.found keys (r.enabled keys)

/-! ## Forward execution from the actual genesis convention -/

def scan (bits : Nat) (env : Policy) (book : Book) : State → List Commit → Bool
  | _, [] => true
  | st, x :: rest => step bits env book st x && scan bits env book (V33.NativeRoute.History.advance st x.block) rest

def stateAfter (st : State) (xs : List Commit) : State :=
  (xs.map Commit.block).foldl V33.NativeRoute.History.advance st

def archive (xs : List Commit) : List Carrier := (xs.map Commit.block).reverse

variable {xs : List Commit} {older : List Carrier}

theorem head_after (st : State) (rows : List Commit) :
    (stateAfter st rows).head = st.head + rows.length := by
  induction rows generalizing st with
  | nil => rfl
  | cons x rows ih =>
    change (stateAfter (V33.NativeRoute.History.advance st x.block) rows).head = _
    rw [ih, List.length_cons]
    change st.head+1 + rows.length = _
    omega

private theorem scan_trace (facts : Interprets book env)
    (old : Trace (policy bits env) s older)
    (tip : blockAt book s.head = some (s.canonical s.head))
    (ok : scan bits env book s xs = true) :
    Trace (policy bits env) (stateAfter s xs) (archive xs ++ older) ∧
      blockAt book (stateAfter s xs).head =
        some ((stateAfter s xs).canonical (stateAfter s xs).head) := by
  induction xs generalizing s older with
  | nil => exact ⟨old, tip⟩
  | cons x xs ih =>
    rw [scan] at ok
    obtain ⟨one, tail⟩ := Bool.and_eq_true_iff.mp ok
    have link := extension facts (V33.NativeRoute.History.fits old) tip one
    have next := V33.NativeRoute.History.Trace.fresh old link (checked facts one)
    have atHead := (header_cells (parts one).1).2.2.2.2
    have result := ih (s := V33.NativeRoute.History.advance s x.block) (older := x.block :: older) next atHead tail
    have order : archive (x :: xs) ++ older = archive xs ++ (x.block :: older) := by
      simp only [archive, List.map_cons, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append]
    rw [order]
    exact result

theorem from_genesis (facts : Interprets book env)
    (ok : scan bits env book (genesis book.genesisId) xs = true) :
    let st := stateAfter (genesis book.genesisId) xs
    Trace (policy bits env) st (archive xs) ∧
    blockAt book st.head = some (st.canonical st.head) ∧ st.head = xs.length := by
  intro st
  have start : Trace (policy bits env) (genesis book.genesisId) [] :=
    V33.NativeRoute.History.Trace.initial _
  have tip : blockAt book (genesis book.genesisId).head =
      some ((genesis book.genesisId).canonical (genesis book.genesisId).head) := by
    simp [blockAt, genesis]
  obtain ⟨run, last⟩ := scan_trace facts start tip ok
  rw [List.append_nil] at run
  refine ⟨run, last, ?_⟩
  rw [show st = stateAfter (genesis book.genesisId) xs from rfl, head_after]
  exact Nat.zero_add _

/-- Every cut of the chronological log was checked at precisely the
state reached by its preceding rows. -/
theorem scan_append (bits : Nat) (env : Policy) (book : Book) (st : State)
    (pre post : List Commit) :
    scan bits env book st (pre ++ post) =
      (scan bits env book st pre && scan bits env book (stateAfter st pre) post) := by
  induction pre generalizing st with
  | nil => rfl
  | cons x xs ih =>
    change (step bits env book st x && scan bits env book (V33.NativeRoute.History.advance st x.block) (xs ++ post)) =
      ((step bits env book st x && scan bits env book (V33.NativeRoute.History.advance st x.block) xs) &&
        scan bits env book (stateAfter (V33.NativeRoute.History.advance st x.block) xs) post)
    rw [ih, Bool.and_assoc]

theorem earlier {pre post : List Commit}
    (ok : scan bits env book (genesis book.genesisId) (pre ++ (c :: post)) = true) :
    c.parentIndex = pre.length ∧ c.block.height = pre.length + 1 ∧
    c.block.coreHeight = env.first + pre.length ∧
    book.headers[pre.length]? = some (fields c.block c.enabled) ∧
    blockAt book pre.length = some c.block.predecessor ∧
    book.raw c.block.source = some (c.inputs.map packet) ∧
    (stateAfter (genesis book.genesisId) (pre ++ [c])).journal c.block.height = c.row := by
  rw [scan_append, Bool.and_eq_true] at ok
  have tail := ok.2
  rw [scan, Bool.and_eq_true] at tail
  obtain ⟨r, _, raw, _⟩ := parts tail.1
  have idx : c.parentIndex = pre.length := by
    rw [r.index, head_after]
    exact Nat.zero_add _
  unfold rawOK at raw
  refine ⟨idx, by rw [r.level, idx], by rw [r.core, idx], by rw [← idx]; exact r.found,
    by rw [← idx]; exact r.parent, of_decide_eq_true raw, ?_⟩
  rw [stateAfter, List.map_append, List.foldl_append]
  exact (header_cells r).2.2.2.1

/-! ## No state, archive, slot occupant or successful outcome supplied -/

structure Record where
  past : List Commit
  current : Commit
  ordinal : Nat
  cycles : BitVec 64
  wire : Buf

def previous (book : Book) (a : Record) : State :=
  stateAfter (genesis book.genesisId) a.past

def after (book : Book) (a : Record) : State := V33.NativeRoute.History.advance (previous book a) a.current.block

def source (book : Book) (a : Record) : Source :=
  ⟨previous book a, archive a.past, ⟨a.current.block, a.current.inputs, a.ordinal⟩,
    a.cycles, a.wire⟩

def historyOK (bits : Nat) (env : Policy) (book : Book) (a : Record) : Bool :=
  scan bits env book (genesis book.genesisId) a.past &&
    step bits env book (previous book a) a.current

variable {a : Record}

theorem transitions (facts : Interprets book env) (ok : historyOK bits env book a = true) :
    Trace (policy bits env) (previous book a) (archive a.past) ∧
    Extends (policy bits env) (previous book a) a.current.block ∧
    Checked (policy bits env) a.current.block a.current.inputs ∧
    Trace (policy bits env) (after book a) (a.current.block :: archive a.past) ∧
    a.current.parentIndex = a.past.length ∧
    a.current.block.coreHeight = env.first + a.past.length := by
  obtain ⟨scanOK, now⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨old, tip, head⟩ := from_genesis facts scanOK
  have link := extension facts (V33.NativeRoute.History.fits old) tip now
  have read := checked facts now
  have r := (parts now).1
  have idx := r.index.trans head
  exact ⟨old, link, read, V33.NativeRoute.History.Trace.fresh old link read, idx,
    r.core.trans (congrArg (env.first + ·) idx)⟩

/-- The three supplemental obligations are conclusions of the replay.
Neither environment consistency nor an authenticated sender is inferred
from a successful release check. -/
theorem authentic (facts : Interprets book env) (ok : historyOK bits env book a = true) :
    SubmissionBinding.Authentic bits env (source book a) := by
  obtain ⟨old, link, read, _⟩ := transitions facts ok
  exact ⟨old, link, fun x hx => (read.passed x hx).1⟩

theorem recorded_authentic (base : Policy)
    (ok : historyOK bits (recordedPolicy base book) book a = true) :
    SubmissionBinding.Authentic bits (recordedPolicy base book) (source book a) :=
  authentic (recorded_interprets base book) ok

/-- Expiry is applied to the actual old multiplicity and cannot
underflow. This equality includes repeated ordinary entries. -/
theorem balances (facts : Interprets book env) (ok : historyOK bits env book a = true)
    (e : Buf) :
    let before := previous book a
    let retired := edge before.journal (before.head+1) e
    retired ≤ before.live e ∧
    (after book a).live e + retired = before.live e + a.current.row.count e ∧
    (after book a).live e < 2^64 := by
  intro before retired
  obtain ⟨old, link, _⟩ := transitions facts ok
  have sound := V33.NativeRoute.History.sound old
  have lower := (V33.NativeRoute.History.add_count before.journal before.head
    a.current.row e sound.empty).1
  have equals : before.live e = V33.NativeRoute.History.total before.journal before.head e :=
    sound.counts e
  rw [← equals] at lower
  have le : retired ≤ before.live e := lower
  have row := (parts (Bool.and_eq_true_iff.mp ok).2).1.row
  refine ⟨le, ?_, link.fits.2 e⟩
  rw [row]
  change before.live e - retired + a.current.block.row.count e + retired = _
  omega

/-- The ordinal is read from the raw packet list in the selected Core
block. This check cannot succeed using a matching wire from another
index, even when the ID is repeated, unless the chosen pair itself agrees. -/
def chosen (book : Book) (a : Record) (id : Hash) : Bool :=
  decide ((book.raw a.current.block.source).bind (fun ps => ps[a.ordinal]?) =
    some (a.wire, typed id))

variable {id : Hash}

theorem chosen_iff (ok : historyOK bits env book a = true) (id : Hash) :
    chosen book a id = true ↔
      ∃ x, a.current.inputs[a.ordinal]? = some x ∧ x.wire = a.wire ∧ x.id = id := by
  have raw := (parts (Bool.and_eq_true_iff.mp ok).2).2.2.1
  rw [chosen, decide_eq_true_eq, raw_iff raw]
  constructor
  · rintro ⟨x, pos, w, tag⟩
    exact ⟨x, pos, w, OuterSource.tag_eq tag⟩
  · rintro ⟨x, pos, w, tag⟩
    exact ⟨x, pos, w, congrArg typed tag⟩

theorem published (facts : Interprets book env) (ok : historyOK bits env book a = true)
    (pick : chosen book a id = true) :
    let b := a.current.block
    typed id ∈ a.current.row ∧
    env.attached b a.wire (typed id) ∧
    env.paired b.height b.nevm a.wire (typed id) ∧
    V33.NativeRoute.Release.accepts bits env.bad a.wire (typed id) = true ∧
    OuterSource.picked (source book a).block a.wire (typed id) = true := by
  intro b
  obtain ⟨_, link, inputs, _⟩ := transitions facts ok
  obtain ⟨x, pos, wire, eq⟩ := (chosen_iff ok id).mp pick
  have mem : x ∈ a.current.inputs := List.mem_iff_getElem?.mpr ⟨_, pos⟩
  have key := (inputs.keys id).mpr ⟨x, mem, eq⟩
  obtain ⟨att, pass⟩ := inputs.passed x mem
  rw [wire, eq] at att pass
  have row := (parts (Bool.and_eq_true_iff.mp ok).2).1.row
  have attached : env.attached b a.wire (typed id) := att
  refine ⟨?_, attached, env.project b _ _ link.auth attached, pass, ?_⟩
  · rw [row]
    exact (V33.NativeRoute.History.typed_row _ _).mpr key
  · change OuterSource.picked ⟨a.current.block, a.current.inputs, a.ordinal⟩
      a.wire (typed id) = true
    simp only [OuterSource.picked, pos]
    exact decide_eq_true ⟨wire, congrArg typed eq⟩

theorem bad_ordinal (ok : historyOK bits env book a = true)
    (missing : a.current.inputs[a.ordinal]? = none) (id : Hash) :
    chosen book a id ≠ true := by
  intro yes
  obtain ⟨_, pos, _⟩ := (chosen_iff ok id).mp yes
  rw [missing] at pos
  contradiction

/-! ## Retained cells in an independently supplied index -/

/-- Compare every retained canonical ID and row. For all keys encountered
there compare the observed live count with the fold, even after expiry.
Never ask a pruned row to reappear in the final database. -/
def stored (s : State) (db : Index) : Bool :=
  decide (db.head = s.head ∧ db.floor = s.floor) &&
    (List.range (s.head+1)).all fun n =>
      if s.floor ≤ n then
        decide (db.canonical n = s.canonical n ∧ db.journal n = s.journal n) &&
          (s.journal n).all fun e => decide (db.live e = s.live e)
      else true

variable {db : Index}

theorem stored_cells (ok : stored s db = true) :
    db.head = s.head ∧ db.floor = s.floor ∧
    ∀ n, s.floor ≤ n → n ≤ s.head →
      db.canonical n = s.canonical n ∧ db.journal n = s.journal n ∧
      ∀ e ∈ s.journal n, db.live e = s.live e := by
  unfold stored at ok
  obtain ⟨pair, rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨head, floor⟩ := of_decide_eq_true pair
  refine ⟨head, floor, ?_⟩
  intro n lo hi
  have read := List.all_eq_true.mp rows n (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  rw [ite_eq_left lo, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at read
  exact ⟨read.1.1, read.1.2, fun e mem => of_decide_eq_true (read.2 e mem)⟩

/-- A positive folded count always has a comparison in the supplied
window. No assertion is needed about the support of db.live here. -/
theorem live_cell {p : Policy} (run : Trace p s older) (ok : stored s db = true)
    {e : Buf} (pos : 0 < s.live e) :
    db.live e = s.live e ∧
    db.live e = V33.NativeRoute.History.total db.journal db.head e := by
  have count := (V33.NativeRoute.History.sound run).counts e
  have floor := (V33.NativeRoute.History.retained_window run).1
  obtain ⟨head, _, rows⟩ := stored_cells ok
  rw [count] at pos
  obtain ⟨n, lo, hi, mem⟩ := V33.NativeRoute.History.tally_pos.mp pos
  have agree := (rows n (Nat.le_trans floor lo) (by omega)).2.2 e mem
  refine ⟨agree, ?_⟩
  rw [agree, count, head]
  unfold V33.NativeRoute.History.total
  apply V33.NativeRoute.History.tally_eq
  intro h lower upper
  exact (rows h (Nat.le_trans floor lower) (by omega)).2.1.symm

/-- Optional full Persisted result. Checking only keys in the journal
cannot exclude a spurious positive live entry elsewhere. A complete
enumeration of the positive typed keys closes exactly that gap. -/
theorem persisted {p : Policy} (run : Trace p s older) (ok : stored s db = true)
    (domain : List Buf)
    (complete : ∀ q, 0 < db.live (typed q) → typed q ∈ domain)
    (extra : (domain.all fun e => decide (db.live e = s.live e)) = true) :
    V33.NativeRoute.History.Persisted s db := by
  obtain ⟨head, floor, rows⟩ := stored_cells ok
  refine ⟨head, floor, ?_, ?_, ?_⟩
  · intro n lo hi
    rw [floor] at lo
    rw [head] at hi
    exact (rows n lo hi).1
  · intro n lo hi
    rw [floor] at lo
    rw [head] at hi
    exact (rows n lo hi).2.1
  · intro q
    by_cases seen : 0 < s.live (typed q)
    · exact (live_cell run ok seen).1
    by_cases positive : 0 < db.live (typed q)
    · exact of_decide_eq_true (List.all_eq_true.mp extra _ (complete q positive))
    omega

/-- A finite read interface for the optional support proof. Exact read
correspondence with a real exported table remains an extraction fact. -/
def lookup (e : Buf) : List (Buf × Nat) → Nat
  | [] => 0
  | (k, n) :: tail => if k = e then n else lookup e tail

theorem support {e : Buf} {entries : List (Buf × Nat)} (pos : 0 < lookup e entries) :
    e ∈ entries.map Prod.fst := by
  induction entries with
  | nil => simp [lookup] at pos
  | cons pair entries ih =>
    obtain ⟨k, n⟩ := pair
    rw [lookup] at pos
    split at pos
    · rename_i eq
      rw [List.map_cons]
      exact List.mem_cons.mpr (Or.inl eq.symm)
    · exact List.mem_cons_of_mem _ (ih pos)

theorem persisted_table {p : Policy} (run : Trace p s older) (ok : stored s db = true)
    (entries : List (Buf × Nat)) (read : ∀ e, db.live e = lookup e entries)
    (values : ((entries.map Prod.fst).all fun e => decide (db.live e = s.live e)) = true) :
    V33.NativeRoute.History.Persisted s db := by
  refine persisted run ok (entries.map Prod.fst) ?_ values
  intro q pos
  rw [read] at pos
  exact support pos

/-! ## Join to the unchanged command, CPU capture and independent reader -/

open Ledger.NativeReceiptBudget.Machine (Input)

variable {U B K A D : Type} {x : Input K}

/-- Only the recorded source wire is required at the block ordinal.
There is no condition on an independent submission in this check. -/
def gate (bits : Nat) (env : Policy) (book : Book) (a : Record) (x : Input K) : Bool :=
  historyOK bits env book a &&
    chosen book a (receiptId x.batch) &&
    stored (after book a) x.db &&
    decide (x.ctx.active = true ∧ x.ctx.number = a.current.block.height+1 ∧
      x.ctx.parent = a.current.block.nevm)

theorem gate_parts (ok : gate bits env book a x = true) :
    historyOK bits env book a = true ∧
    chosen book a (receiptId x.batch) = true ∧
    stored (after book a) x.db = true ∧
    x.ctx.active = true ∧ x.ctx.number = a.current.block.height+1 ∧
    x.ctx.parent = a.current.block.nevm := by
  simp only [gate, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1, ok.1.1.2, ok.1.2, ok.2⟩

/-- Recover the precise local check from persisted history and an
independent read of the source pair. No equality of index functions,
positive query, pre-existing Trace, or supplied live count proof. -/
theorem source_cells (facts : Interprets book env) (ok : gate bits env book a x = true) :
    let tag := typed (receiptId x.batch)
    SubmissionBinding.cells (source book a) x tag = true ∧
    0 < x.db.live tag ∧
    x.db.live tag = V33.NativeRoute.History.total x.db.journal x.db.head tag ∧
    V33.NativeRoute.readAt x.db (V33.NativeRoute.prior x.ctx) tag = some true := by
  intro tag
  obtain ⟨hist, pick, snap, active, number, parent⟩ := gate_parts ok
  obtain ⟨_, link, _, run, _⟩ := transitions facts hist
  have fieldsRead := (parts (Bool.and_eq_true_iff.mp hist).2).1
  have member : tag ∈ a.current.row := (published facts hist pick).1
  rw [fieldsRead.row] at member
  have live : 0 < (after book a).live tag := by
    change 0 < _ + a.current.block.row.count tag
    exact Nat.lt_of_lt_of_le (List.count_pos_iff.mpr member) (Nat.le_add_left _ _)
  obtain ⟨actual, total⟩ := live_cell run snap live
  have pos : 0 < x.db.live tag := by rw [actual]; exact live
  obtain ⟨head, floor, rows⟩ := stored_cells snap
  have high : a.current.block.height = (after book a).head := link.next
  have kept := (V33.NativeRoute.History.retained_window run).1
  have lower : (after book a).floor ≤ V33.NativeRoute.start a.current.block.height := by
    rw [high]
    exact kept
  have low : (after book a).floor ≤ a.current.block.height := by
    unfold V33.NativeRoute.start at lower
    split at lower <;> omega
  obtain ⟨canon, row, _⟩ := rows _ low high.le
  obtain ⟨_, _, id, saved, _⟩ := header_cells fieldsRead
  have canonical := (canon.trans id).trans fieldsRead.canonical
  have journal := (row.trans saved).trans fieldsRead.row
  refine ⟨?_, pos, total, ?_⟩
  · unfold SubmissionBinding.cells
    dsimp only
    exact decide_eq_true ⟨active, number, parent, head, floor, canonical, journal, actual⟩
  · have view : V33.NativeRoute.prior x.ctx =
        ⟨a.current.block.height, a.current.block.nevm⟩ := by
      rw [V33.NativeRoute.prior, number, parent, Nat.add_sub_cancel]
    have top : (V33.NativeRoute.prior x.ctx).height = x.db.head := by
      rw [view]
      exact high.trans head.symm
    have avail : V33.NativeRoute.Available x.db (V33.NativeRoute.prior x.ctx) := by
      rw [view]
      exact ⟨link.nonzero, canonical, (high.trans head.symm).le, Nat.le_trans floor.le lower⟩
    have good : ¬ ¬ V33.NativeRoute.Available x.db (V33.NativeRoute.prior x.ctx) :=
      fun no => no avail
    rw [V33.NativeRoute.readAt, ite_eq_right good, ite_eq_left top, decide_eq_true pos]

theorem all_inputs (ok : inputsOK bits env c = true) (ord : Nat) (wire tag : Buf) :
    OuterSource.blockOK bits env.bad ⟨c.block, c.inputs, ord⟩ wire tag = true := by
  unfold inputsOK at ok
  obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
  unfold OuterSource.blockOK
  refine Bool.and_eq_true_iff.mpr ⟨first, List.all_eq_true.mpr ?_⟩
  intro y hy
  obtain ⟨mem, pass⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rest y hy)
  refine Bool.and_eq_true_iff.mpr ⟨mem, ?_⟩
  rw [Bool.or_eq_true]
  exact Or.inr pass

theorem scan_recorded (bits : Nat) (env : Policy) (book : Book) (st : State)
    (rows : List Commit) :
    scan bits (recordedPolicy env book) book st rows = scan bits env book st rows := by
  induction rows generalizing st with
  | nil => rfl
  | cons c cs ih =>
    change (step bits (recordedPolicy env book) book st c &&
        scan bits (recordedPolicy env book) book (V33.NativeRoute.History.advance st c.block) cs) =
      (step bits env book st c && scan bits env book (V33.NativeRoute.History.advance st c.block) cs)
    exact congrArg (fun tail => step bits env book st c && tail) (ih (V33.NativeRoute.History.advance st c.block))

theorem gate_recorded (bits : Nat) (env : Policy) (book : Book) (a : Record) (x : Input K) :
    gate bits (recordedPolicy env book) book a x = gate bits env book a x := by
  exact congrArg (fun past =>
    (past && step bits env book (previous book a) a.current) &&
      chosen book a (receiptId x.batch) && stored (after book a) x.db &&
      decide (x.ctx.active = true ∧ x.ctx.number = a.current.block.height+1 ∧
        x.ctx.parent = a.current.block.nevm))
    (scan_recorded bits env book (genesis book.genesisId) a.past)

/-- The source inspection supplies the actual file tag. The raw
ordinal, block-wide tests and database comparisons follow from gate.
The gate only uses env.first and env.bad, so this purely computational
implication requires no claim about chain provenance. -/
theorem complete_entry (g : gate bits env book a x = true)
    {f : ReleaseStream.Files} {msg core : Buf} {d : ReleaseStream.Report}
    (seen : OuterSource.inspect a.wire f msg (V33.Guest.outputBytes x.batch) core = some d) :
    OuterSource.entry bits env.bad (source book a).block a.wire f msg
      (V33.Guest.outputBytes x.batch) core = some d ∧
    SubmissionBinding.cells (source book a) x f.carrier = true := by
  have recorded := (gate_recorded bits env book a x).trans g
  have facts := recorded_interprets env book
  obtain ⟨hist, pick, _⟩ := gate_parts recorded
  have picked := (published facts hist pick).2.2.2.2
  obtain ⟨rel, up, _⟩ := OuterSource.inspect_iff.mp seen
  have tag := (OuterSource.bind_bytes rel up).tag
  rw [← tag] at picked
  have all := all_inputs (parts (Bool.and_eq_true_iff.mp hist).2).2.2.2 a.ordinal a.wire f.carrier
  constructor
  · unfold OuterSource.entry
    refine Option.bind_eq_some_iff.mpr ⟨d, seen, ?_⟩
    exact ite_eq_left (Bool.and_eq_true_iff.mpr ⟨picked, all⟩)
  · rw [tag]
    exact (source_cells facts recorded).1

variable {qs : List (Command U)} {b : Bound U} {m : Engine B K A} {ev : Evidence D}
  {log : SourceReadback.Log} {r : Readback} {v : SubmissionBinding.Row U D}

variable [DecidableEq U]

/-- There is no previous state, archive of carriers, existing source
certificate, selected slot, sender wire, flag or result argument.
The independent submission is evaluated after this check. -/
def check (bits : Nat) (env : Policy) (book : Book) (a : Record)
    (log : SourceReadback.Log) (qs : List (Command U)) (b : Bound U)
    (m : Engine B K A) (ev : Evidence D) : Option (SubmissionBinding.Row U D) := do
  let o ← ev.capture
  let e ← SubmissionBinding.commandAt qs b
  let d ← OuterSource.inspect a.wire o.files o.call.adapterInput
    (V33.Guest.outputBytes (selection b).batch) o.call.core
  let (t, h) ← OuterSource.cpuSide (selection b) (OuterSource.program b m)
    ev.journal ev.provider o d
  if gate bits env book a (SubmissionBinding.atHistory b m ev) = true ∧
      SourceReadback.aligned log qs b.app.scope o.attempts = true ∧
      HistoryRead.batchOK b.guest o.call (selection b).batch = true ∧
      GuestPublication.publication e.cmd e.run b m ev.journal
        (SubmissionBinding.publication (source book a) o) = true ∧
      GuestCoverage.binds e.cert (selection b) = true ∧
      b.app.config.rest = e.cmd.config.rest then
    some ⟨e, o, d, t, h⟩
  else none


theorem check_iff :
    check bits env book a log qs b m ev = some v ↔
      gate bits env book a (SubmissionBinding.atHistory b m ev) = true ∧
      SourceReadback.certify bits env.bad log qs b m ev (source book a) = some v := by
  unfold check
  constructor
  · intro ok
    obtain ⟨o, cap, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨e, cmd, more⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨d, seen, next⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨t, h⟩, cpu, test⟩ := Option.bind_eq_some_iff.mp next
    dsimp only at test
    split at test
    · rename_i yes
      obtain ⟨g, aligned, batch, pub, guest, cfg⟩ := yes
      cases Option.some.inj test
      have same : (SubmissionBinding.atHistory b m ev).batch = (selection b).batch :=
        OuterSource.batch_at (selection b) (OuterSource.program b m) ev.journal
      rw [← same] at seen
      obtain ⟨entry, cells⟩ := complete_entry g seen
      rw [same] at entry
      exact ⟨g, SourceReadback.certify_iff.mpr
        ⟨cap, ⟨entry, cpu, aligned, batch, cells⟩, cmd, pub, guest, cfg⟩⟩
    · contradiction
  · rintro ⟨g, ok⟩
    have p := SourceReadback.certify_iff.mp ok
    have seen := (OuterSource.entry_parts p.source.entry).1
    refine Option.bind_eq_some_iff.mpr ⟨v.observed, p.capture, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨v.command, p.cmd, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨v.report, seen, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(v.ticket, v.history), p.source.cpu, ?_⟩
    exact ite_eq_left ⟨g, p.source.link, p.source.batch, p.pub, p.guest, p.rest⟩

theorem readback (facts : Interprets book env)
    (ok : check bits env book a log qs b m ev = some v) :
    SubmissionBinding.Authentic bits env (source book a) ∧
    SourceReadback.certify bits env.bad log qs b m ev (source book a) = some v := by
  obtain ⟨g, cert⟩ := check_iff.mp ok
  exact ⟨authentic facts (gate_parts g).1, cert⟩


/-- Independent of deployment assumptions. Here the only authenticity
conclusion is for the lookup interpretation of the records themselves. -/
theorem consistency (ok : check bits env book a log qs b m ev = some v) :
    SubmissionBinding.Authentic bits (recordedPolicy env book) (source book a) ∧
    SourceReadback.certify bits env.bad log qs b m ev (source book a) = some v := by
  obtain ⟨g, cert⟩ := check_iff.mp ok
  have h := (gate_recorded bits env book a (SubmissionBinding.atHistory b m ev)).trans g
  exact ⟨recorded_authentic env (gate_parts h).1, cert⟩

/-- Bind the actual selected CPU input to the raw bytes at the same
ordinal and to the same policy as all preceding blocks. -/
theorem origin (facts : Interprets book env) (width : 32 ≤ bits)
    (ok : check bits env book a log qs b m ev = some v) :
    let x := OuterDelivery.inputAt (selection b) (OuterSource.program b m) ev.journal
    let tag := v.observed.files.carrier
    OuterSource.Origin bits env (archive a.past) x (source book a).block x.wire tag ∧
    x.wire = a.wire ∧ tag = typed (receiptId x.batch) ∧
    (book.raw a.current.block.source).bind (fun ps => ps[a.ordinal]?) = some (x.wire, tag) ∧
    env.attached a.current.block x.wire tag ∧
    env.paired a.current.block.height a.current.block.nevm x.wire tag ∧
    x.db.live tag = V33.NativeRoute.History.total x.db.journal x.db.head tag := by
  intro x tag
  obtain ⟨auth, cert⟩ := readback facts ok
  obtain ⟨loc, front, _⟩ := SourceReadback.front width auth cert
  have wire : x.wire = a.wire := (SourceReadback.request (SourceReadback.certify_iff.mp cert)).2.1
  have eq : tag = typed (receiptId x.batch) := front.tag
  have g : gate bits env book a x = true := (check_iff.mp ok).1
  obtain ⟨hist, pick, _⟩ := gate_parts g
  obtain ⟨_, att, pair, _⟩ := published facts hist pick
  refine ⟨loc, wire, eq, ?_⟩
  rw [wire, eq]
  unfold chosen at pick
  exact ⟨of_decide_eq_true pick, att, pair, (source_cells facts g).2.2.1⟩

/-- Source work is charged regardless of the independent return. In
particular, no filtering of the attempts or replacement of the journal
is used to obtain the equality or bound. -/
theorem stopped (width : 32 ≤ bits) (ok : check bits env book a log qs b m ev = some v) :
    let i := selection b
    let prog := OuterSource.program b m
    BudgetProjection.verify i prog ev.journal ev.provider v.observed =
      some (v.ticket, v.history, v.report) ∧
    Chronology.seen ev.journal = fixed (FixedInputs.stopped i prog) ∧
    BudgetProjection.replayed i prog ev.journal ev.provider ev.capture = some v.report.pair ∧
    ReleaseDebits.journalCost ev.journal =
      (v.observed.attempts.map ReleaseDebits.attemptCost).sum ∧
    ReleaseDebits.journalCost ev.journal ≤ ReleaseDebits.cpuLimit := by
  obtain ⟨auth, cert⟩ := consistency ok
  exact SourceReadback.stopped width auth cert

/-- A separately reported z stays in the verdict even on a false flag.
The last equivalence instead uses the answer computed on the submitted
wire, which is not required to be the recorded source wire. -/
theorem outcomes (width : 32 ≤ bits) (ok : check bits env book a log qs b m ev = some v)
    (r : Readback) (z : Result) :
    let reported := verdict bits env.bad qs b m ev r z
    let submitted := verdict bits env.bad qs b m ev r (answer r.sent)
    (reported.review = true ↔ z ≠ none ∧ z ≠ some v.report.pair) ∧
    (reported.covered = true ↔ z = some v.report.pair ∧ SubmissionBinding.resolve r = some z) ∧
    submitted.onWire = true ∧
    (submitted.recorded = true ↔ SubmissionBinding.reference bits env.bad r = true) ∧
    (submitted.covered = true ↔ r.returned = true ∧ r.registers = v.observed.files.registers ∧
      SubmissionBinding.reference bits env.bad r = true) := by
  obtain ⟨auth, cert⟩ := consistency ok
  exact ⟨SourceReadback.review_iff (r := r) width auth cert z,
    SourceReadback.covered_iff (r := r) width auth cert z,
    SourceReadback.submitted_iff width auth cert r⟩

theorem unresolved (width : 32 ≤ bits)
    (fail : r.returned = false ∨ SubmissionBinding.resolve r = none)
    (ok : check bits env book a log qs b m ev = some v) :
    SubmissionBinding.examine bits env.bad qs b m ev (source book a) r = none ∧
    (∀ z, (verdict bits env.bad qs b m ev r z).covered ≠ true) ∧
    ReleaseDebits.journalCost ev.journal =
      (v.observed.attempts.map ReleaseDebits.attemptCost).sum := by
  obtain ⟨miss, no⟩ := SourceReadback.no_positive (bad := env.bad) (qs := qs)
    (b := b) (m := m) (ev := ev) (src := source book a) width fail
  exact ⟨miss, no, (stopped width ok).2.2.2.1⟩

/-- In particular a recorded false flag does not distinguish a missing
send from a supplied rejecting wire. The wire field still does. -/
theorem negative (width : 32 ≤ bits) (flag : r.returned = false)
    (ok : check bits env book a log qs b m ev = some v) :
    let report := verdict bits env.bad qs b m ev r none
    SubmissionBinding.recover r = some none ∧
    report.recorded = true ∧ report.review = false ∧ report.covered = false ∧
    (report.onWire = true ↔
      r.sent = none ∨ ∃ w, r.sent = some w ∧ SubmissionBinding.readNative w = none) ∧
    (∀ z, (verdict bits env.bad qs b m ev r z).covered ≠ true) ∧
    ReleaseDebits.journalCost ev.journal =
      (v.observed.attempts.map ReleaseDebits.attemptCost).sum := by
  obtain ⟨n, recd, rev, cov, wire, casesHere⟩ :=
    SourceReadback.negative (bad := env.bad) (qs := qs) (b := b) (m := m) (ev := ev) width flag
  exact ⟨n, recd, rev, cov, wire.trans casesHere, (unresolved width (Or.inl flag) ok).2⟩


open NativeChain (Digest)
open V33.Guest (key regs outputStatement)

/-- On a covered sender, retained payload equality characterizes the
exact pair at the recorded ordinal. Without that extra equality there
is still a selected trace on the independent bytes. Matching registers
alone need not identify the attached wire. -/
theorem selected (valid : Digest → Prop) (facts : Interprets book env) (width : 32 ≤ bits)
    (ok : check bits env book a log qs b m ev = some v)
    (returned : r.returned = true) (bytes : r.registers = v.observed.files.registers)
    (tested : SubmissionBinding.reference bits env.bad r = true) :
    let z := answer r.sent
    let x := OuterDelivery.inputAt (selection b) (OuterSource.program b m) ev.journal
    let raw := (book.raw a.current.block.source).bind (fun ps => ps[a.ordinal]?)
    let tag := v.observed.files.carrier
    (verdict bits env.bad qs b m ev r z).covered = true ∧
    (verdict bits env.bad qs b m ev r z).review ≠ true ∧
    z = some (regs key, regs (outputStatement (selection b).batch)) ∧
    r.registers = v.command.cmd.sample.registers ++ List.ofFn key ∧
    r.registers.length = 64 ∧
    v.observed.call.core = r.registers.drop 32 ++ r.registers.take 32 ∧
    (∃ w tr, r.sent = some w ∧
      V33.NativeRoute.Release.accepts bits env.bad w tag = true ∧
      OuterDelivery.Selected valid bits env.bad (OuterDelivery.atWire x w) tr ∧
      some (OuterDelivery.pair tr) = z ∧
      (NC4.Sparse.ManyPilot.decode (w.drop 4) = some v.report.tr.retained ↔
        raw = some (w, tag)) ∧
      (raw = some (w, tag) → w = a.wire ∧ tr = v.report.tr ∧
        env.attached a.current.block w tag ∧
        env.paired a.current.block.height a.current.block.nevm w tag)) := by
  intro z x raw tag
  obtain ⟨auth, cert⟩ := readback facts ok
  obtain ⟨cov, clear, expected, layout, size, core, w, tr, sent, acc, sel, pair, same⟩ :=
    SourceReadback.selected valid width auth cert returned bytes tested
  obtain ⟨_, wire, _, seen, att, paired, _⟩ := origin facts width ok
  have here : raw = some (x.wire, tag) := seen
  have wireEq (get : raw = some (w, tag)) : w = x.wire :=
    congrArg Prod.fst (Option.some.inj (get.symm.trans here))
  have exactRead : NC4.Sparse.ManyPilot.decode (w.drop 4) = some v.report.tr.retained ↔
      raw = some (w, tag) := by
    constructor
    · intro dec
      have eq : w = a.wire := (same.mp dec).1
      rw [eq, ← wire]
      exact here
    · intro get
      rw [wireEq get]
      have stream := (SourceReadback.front width auth cert).2.1.stream
      exact (NC4.Sparse.ManyPilot.retained (ReleaseStream.verified stream).source.1).1
  refine ⟨cov, clear, expected, layout, size, core, w, tr, sent, acc, sel, pair, exactRead, ?_⟩
  intro get
  obtain ⟨eq, trace⟩ := same.mp (exactRead.mpr get)
  refine ⟨eq, trace, ?_⟩
  rw [wireEq get]
  exact ⟨att, paired⟩

/-! ## What the records determine -/

private theorem packet_injective {u v : V33.NativeRoute.History.Input}
    (eq : packet u = packet v) : u = v := by
  have wires : u.wire = v.wire := congrArg Prod.fst eq
  have tags : typed u.id = typed v.id := congrArg Prod.snd eq
  have ids := OuterSource.tag_eq tags
  cases u with
  | mk i w =>
    cases v with
    | mk k t =>
      change i = k at ids
      change w = t at wires
      rw [ids, wires]

theorem packets_injective {us vs : List V33.NativeRoute.History.Input}
    (eq : us.map packet = vs.map packet) : us = vs := by
  induction us generalizing vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons v vs => simp at eq
  | cons u us ih =>
    cases vs with
    | nil => simp at eq
    | cons v vs =>
      rw [List.map_cons, List.map_cons] at eq
      obtain ⟨head, tail⟩ := List.cons.inj eq
      rw [packet_injective head, ih (vs := vs) tail]

theorem step_unique {d : Commit}
    (left : step bits env book s c = true) (right : step bits env book s d = true) :
    c = d := by
  obtain ⟨r, _, raw, _⟩ := parts left
  obtain ⟨t, _, other, _⟩ := parts right
  have idx := r.index.trans t.index.symm
  have found := r.found
  rw [idx] at found
  have f := Option.some.inj (found.symm.trans t.found)
  have enabled : c.enabled = d.enabled := congrArg Header.enabled f
  have restore := reconstruct c.enabled r.level r.core
  rw [idx, f, reconstruct d.enabled t.level t.core] at restore
  have block : c.block = d.block := restore.symm
  unfold rawOK at raw other
  have first := of_decide_eq_true raw
  rw [block] at first
  have inputs := packets_injective (Option.some.inj (first.symm.trans (of_decide_eq_true other)))
  have floor : c.floor = d.floor := by rw [r.floor, t.floor, block]
  have id : c.canonical = d.canonical := by rw [r.canonical, t.canonical, block]
  have row : c.row = d.row := by rw [r.row, t.row, block]
  change Commit.mk c.block c.parentIndex c.enabled c.inputs c.floor c.canonical c.row = d
  rw [block, idx, enabled, inputs, floor, id, row]

theorem scan_unique {ys : List Commit}
    (len : xs.length = ys.length)
    (left : scan bits env book s xs = true) (right : scan bits env book s ys = true) :
    xs = ys := by
  induction xs generalizing ys s with
  | nil =>
    cases ys with
    | nil => rfl
    | cons d ds => simp at len
  | cons c cs ih =>
    cases ys with
    | nil => simp at len
    | cons d ds =>
      rw [scan, Bool.and_eq_true] at left right
      have first := step_unique left.1 right.1
      subst d
      rw [List.length_cons, List.length_cons] at len
      have tail := ih (ys := ds) (s := V33.NativeRoute.History.advance s c.block) (Nat.succ.inj len) left.2 right.2
      rw [tail]

theorem depth (ok : gate bits env book a x = true) : x.ctx.number = a.past.length + 2 := by
  obtain ⟨hist, _, _, _, number, _⟩ := gate_parts ok
  have r := (parts (Bool.and_eq_true_iff.mp hist).2).1
  rw [r.level, r.index, previous, head_after] at number
  change x.ctx.number = 0 + a.past.length + 1 + 1 at number
  omega

/-- The preselected context fixes the length. Even the submitted list
of prior commits and the unfiltered input order are forced by the book.
A repeated identical packet need not determine a unique ordinal. -/
theorem gate_unique {other : Record} (left : gate bits env book a x = true)
    (right : gate bits env book other x = true) :
    a.past = other.past ∧ a.current = other.current := by
  have len : a.past.length = other.past.length := by
    have l := depth left
    have r := depth right
    omega
  obtain ⟨before, now⟩ := Bool.and_eq_true_iff.mp (gate_parts left).1
  obtain ⟨before', now'⟩ := Bool.and_eq_true_iff.mp (gate_parts right).1
  have past := scan_unique len before before'
  unfold previous at now now'
  rw [past] at now
  exact ⟨past, step_unique now now'⟩

theorem deterministic {other : Record} {v' : SubmissionBinding.Row U D}
    (left : check bits env book a log qs b m ev = some v)
    (right : check bits env book other log qs b m ev = some v') :
    a.past = other.past ∧ a.current = other.current ∧
    previous book a = previous book other ∧ a.wire = other.wire ∧
    (book.raw a.current.block.source).bind (fun ps => ps[a.ordinal]?) =
      (book.raw a.current.block.source).bind (fun ps => ps[other.ordinal]?) := by
  obtain ⟨g, cert⟩ := check_iff.mp left
  obtain ⟨g', cert'⟩ := check_iff.mp right
  obtain ⟨past, now⟩ := gate_unique g g'
  have first := (SourceReadback.request (SourceReadback.certify_iff.mp cert)).2.1
  have second := (SourceReadback.request (SourceReadback.certify_iff.mp cert')).2.1
  have wire : a.wire = other.wire := first.symm.trans second
  have pick := (gate_parts g).2.1
  have pick' := (gate_parts g').2.1
  unfold chosen at pick pick'
  refine ⟨past, now, by unfold previous; rw [past], wire, ?_⟩
  rw [of_decide_eq_true pick, now, of_decide_eq_true pick', wire]

/-! ## All exits and the original population -/

/-- Failure of the history, command or capture is an evidence failure.
Use the original independent verdict on the unchanged report in every
such case. A successful check also leaves the sender unrestricted. -/
def review (bits : Nat) (env : Policy) (book : Book) (history : Option Record)
    (log : SourceReadback.Log) (qs : List (Command U)) (b : Bound U)
    (m : Engine B K A) (ev : Evidence D) (r : Readback) (z : Result) : Bool :=
  match history.bind (fun a => check bits env book a log qs b m ev) with
  | none => (verdict bits env.bad qs b m ev r z).review
  | some v => z.isSome && decide (z.map ReleaseIndependent.native ≠ some v.observed.files.registers)

/-- The equality of review decisions is computational. It needs neither
a successful read nor an interpretation of records as deployed events. -/
theorem review_exact (width : 32 ≤ bits) (history : Option Record) (z : Result) :
    review bits env book history log qs b m ev r z = true ↔
    (verdict bits env.bad qs b m ev r z).review = true := by
  unfold review
  cases eq : history.bind (fun a => check bits env book a log qs b m ev) with
  | none => rfl
  | some row =>
    obtain ⟨a, _, ok⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨auth, cert⟩ := consistency ok
    have old := SourceReadback.review_exact (env := recordedPolicy env book) (src := source book a)
      (log := log) (qs := qs) (b := b) (m := m) (ev := ev) (r := r) width z (fun _ => auth)
    have pass : SourceReadback.certify bits (recordedPolicy env book).bad log qs b m ev
        (source book a) = some row := cert
    unfold SourceReadback.review at old
    rw [pass] at old
    exact old

theorem invalid_scope (miss : SubmissionBinding.index qs b.app.scope = none) (z : Result) :
    check bits env book a log qs b m ev = none ∧
    (verdict bits env.bad qs b m ev r z).original = false ∧
    (verdict bits env.bad qs b m ev r z).covered = false := by
  obtain ⟨no, off⟩ := SourceReadback.invalid_scope (bits := bits) (bad := env.bad)
    (log := log) (b := b) (m := m) (ev := ev) (src := source book a) (r := r) miss z
  refine ⟨?_, off⟩
  cases eq : check bits env book a log qs b m ev with
  | none => rfl
  | some row =>
    have cert := (check_iff.mp eq).2
    rw [no] at cert
    contradiction

section Population

open Finset
variable {C T : Type} (labels : C → T) (jobs : T → Bound U)
  (build : C → FixedExecution.App U → Engine B K A) (obs : C → Evidence D)
  (commands : List (Command U)) (logs : C → SourceReadback.Log)
  (books : C → Book) (histories : C → Option Record)
  (records : C → Readback) (result : C → Result) (cs : Finset C)

theorem audit_eq (width : 32 ≤ bits) :
    (cs.filter fun c => review bits env (books c) (histories c) (logs c) commands
      (jobs (labels c)) (build c (jobs (labels c)).app) (obs c) (records c) (result c) = true) =
    AcceptedClasses.audit (FixedExecution.family labels jobs build) obs cs
      (AcceptedClasses.collect commands) result := by
  rw [← ReleaseIndependent.audit_eq labels jobs build obs
    (fun c => SubmissionBinding.index commands (jobs (labels c)).app.scope)
    bits env.bad records result commands cs]
  ext c
  rw [mem_filter, mem_filter]
  exact and_congr_right fun _ => review_exact width (histories c) (result c)

end Population

#print axioms Header
#print axioms Packets
#print axioms Book
#print axioms blockAt
#print axioms fields
#print axioms unpack
#print axioms carrier
#print axioms unpack_encode
#print axioms reconstruct
#print axioms occurrence
#print axioms Interprets
#print axioms recordedPolicy
#print axioms recorded_interprets
#print axioms Commit
#print axioms packet
#print axioms rawOK
#print axioms ordinal
#print axioms raw_iff
#print axioms inputsOK
#print axioms input_checks
#print axioms headerOK
#print axioms HeaderRead
#print axioms header_read
#print axioms header_cells
#print axioms widths
#print axioms widths_iff
#print axioms step
#print axioms parts
#print axioms at_attachment
#print axioms checked
#print axioms extension
#print axioms scan
#print axioms stateAfter
#print axioms archive
#print axioms head_after
#print axioms scan_trace
#print axioms from_genesis
#print axioms scan_append
#print axioms earlier
#print axioms Record
#print axioms previous
#print axioms after
#print axioms source
#print axioms historyOK
#print axioms transitions
#print axioms authentic
#print axioms recorded_authentic
#print axioms balances
#print axioms chosen
#print axioms chosen_iff
#print axioms published
#print axioms bad_ordinal
#print axioms stored
#print axioms stored_cells
#print axioms live_cell
#print axioms persisted
#print axioms lookup
#print axioms support
#print axioms persisted_table
#print axioms gate
#print axioms gate_parts
#print axioms source_cells
#print axioms all_inputs
#print axioms scan_recorded
#print axioms gate_recorded
#print axioms complete_entry
#print axioms check
#print axioms check_iff
#print axioms readback
#print axioms consistency
#print axioms origin
#print axioms stopped
#print axioms outcomes
#print axioms unresolved
#print axioms negative
#print axioms selected
#print axioms packet_injective
#print axioms packets_injective
#print axioms step_unique
#print axioms scan_unique
#print axioms depth
#print axioms gate_unique
#print axioms deterministic
#print axioms review
#print axioms review_exact
#print axioms invalid_scope
#print axioms audit_eq

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.SourceHistory
