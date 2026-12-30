import NativeWorkReservation
import NativeWorkHistoryRead
import NativeWorkGuestPublication
import NativeWorkOuterSource
import NativeWorkReleaseIndependent
import NativeWorkReleaseDebits
import NativeWorkSubmissionBinding

/-!
Read the CPU release independently of the sender. Reconcile a chronological
marker log with the *whole* original command archive and the actual local
reservation decisions. Recover the request number twice from the same
launch bytes. Only then relate the release to the separate NC4 submission.

A log item is the observed (durable scope, claim decision) at the atomic
marker operation. The global comparison is for an archive with one command
per registration, including failed replays. Refusals stay in the marker log
and in the scope's attempts. A missing row or a command outside that
convention can fail the check. Never trim either source to make it pass.
The input list is not the memory owner book.

Completeness, chronology, non-reuse of durable markers, the scope labels,
the pre-work selection and the actual process/file/chain observations are
external. Neither wire supplies them. In particular the default invocation
of inspect_release_independent reads the fixture twice.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.SourceReadback

open NativeChain (Digest)
open NC4.Sidecar (Words)
open NC4.Sparse (bytesOf)
open V33.Guest (Buf regs key outputStatement outputBytes)
open WorkStops.CPU
open Integrated (quota)
open FixedExecution (Bound Engine selection driver)
open GuestPublication (Command)
open BudgetProjection (Evidence Result)
open ReleaseIndependent (Readback native prepare flagOK wireOK owner)
open SubmissionBinding (Source Authentic positions index commandAt publication
  atHistory cells dispatchOK answer recover resolve verdict)
open OuterDelivery (inputAt)

attribute [local irreducible] GuestPublication.replay GuestPublication.publication
  GuestPublication.selectSite GuestCycles.execute GuestSample.check
  V33.Pinned.digest V33.Guest.keccak V33.Guest.inputBytes V33.Guest.out
  ReleaseStream.check ReleaseStream.readWire V33.NativeRoute.Release.output
  ReleaseReadback.model

variable {U D B K A : Type} {bits : Nat} {bad : Adapter.Reader}
  {env : V33.NativeRoute.History.Policy} {qs : List (Command U)}
  {b : Bound U} {m : Engine B K A} {ev : Evidence D} {src : Source}
  {r : Readback} {v : SubmissionBinding.Row U D} {o : HistoryRead.Observation D}
  {t : Reservation.Output D} {d : ReleaseStream.Report} {h : ReleaseStream.History}

/-! ## Registration before guest replay -/

abbrev Log := List (Nat × Bool)

def registrations (log : Log) : List Nat := (log.filter Prod.snd).map Prod.fst

def decisions (log : Log) (k : Nat) : List Bool :=
  (log.filter fun x => decide (x.1 = k)).map Prod.snd

/-- No comparison with a chosen position, a successful replay or a count.
The second comparison includes a refusal on either side of a claim. -/
def aligned (log : Log) (qs : List (Command U)) (k : Nat)
    (xs : List (Reservation.Attempt D)) : Bool :=
  decide (registrations log = qs.map GuestPublication.Command.scope ∧
    decisions log k = xs.map Reservation.Attempt.claimed)

variable {log : Log} {k : Nat} {xs : List (Reservation.Attempt D)} {used : Bool}

private theorem map_count {X Y : Type} (f : X → Y) (p : Y → Bool) (ys : List X) :
    ((ys.map f).filter p).length = (ys.filter fun x => p (f x)).length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases e : p (f y) = true <;> simp [e, ih]

private theorem command_count (qs : List (Command U)) (k : Nat) :
    (positions qs k).length =
      ((qs.map GuestPublication.Command.scope).filter fun n => decide (n = k)).length := by
  let lookup := fun j : Nat => (qs[j]?).map GuestPublication.Command.scope
  have ord : (List.range qs.length).map lookup =
      (qs.map GuestPublication.Command.scope).map some := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have lt : i < qs.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, lookup, List.getElem?_eq_getElem lt,
        Option.map_some]
  let hit := fun n : Option Nat => decide (n = some k)
  change ((List.range qs.length).filter fun j => hit (lookup j)).length = _
  have test : (fun n : Nat => hit (some n)) = fun n : Nat => decide (n = k) := by
    funext n
    apply Bool.eq_iff_iff.mpr
    dsimp only [hit]
    rw [decide_eq_true_eq, decide_eq_true_eq, Option.some.injEq]
  rw [← map_count lookup hit, ord]
  exact (map_count some hit (qs.map GuestPublication.Command.scope)).trans
    (congrArg (fun p : Nat → Bool => ((qs.map GuestPublication.Command.scope).filter p).length)
      test)

private theorem log_count (log : Log) (k : Nat) :
    ((registrations log).filter fun n => decide (n = k)).length =
      ((decisions log k).filter id).length := by
  unfold registrations decisions
  rw [map_count, map_count, List.filter_filter, List.filter_filter]
  apply congrArg (fun p : Nat × Bool → Bool => (log.filter p).length)
  funext x
  exact Bool.and_comm _ _

/-- The conservation equation also holds before replay, including logs
with no claim, multiple claims or a previously spent marker. -/
theorem multiplicity (link : aligned log qs k xs = true) :
    (positions qs k).length = (Reservation.claims xs).length := by
  unfold aligned at link
  obtain ⟨allRows, localRows⟩ := of_decide_eq_true link
  rw [command_count, ← allRows, log_count, localRows]
  exact map_count Reservation.Attempt.claimed id xs

/-- A return in the observed history forces a fresh, unique original
slot. Selection of a replayable command is still a separate question. -/
theorem slot (link : aligned log qs k xs = true)
    (paid : Reservation.replay quota used xs = true) (returned : t ∈ Reservation.returned xs) :
    used = false ∧ ∃ j q, index qs k = some j ∧ qs[j]? = some q ∧ q.scope = k ∧
      ∀ i a, qs[i]? = some a → a.scope = k → i = j := by
  obtain ⟨fresh, one, _⟩ := Reservation.sole_output paid returned
  have len := (multiplicity link).trans one
  obtain ⟨j, pos⟩ : ∃ j, positions qs k = [j] := by
    cases e : positions qs k with
    | nil => simp [e] at len
    | cons j rest =>
      cases rest with
      | nil => exact ⟨j, rfl⟩
      | cons a as => simp [e] at len
  have idx := (SubmissionBinding.index_iff ..).mpr pos
  obtain ⟨⟨q, atQ, name⟩, unique⟩ := SubmissionBinding.unique_index idx
  exact ⟨fresh, j, q, idx, atQ, name, unique⟩

theorem spent (link : aligned log qs k xs = true)
    (paid : Reservation.replay quota true xs = true) : positions qs k = [] := by
  have bound := ((Reservation.replay_spec ..).mp paid).2
  rw [← List.length_eq_zero_iff, multiplicity link]
  exact Nat.le_antisymm bound (Nat.zero_le _)

/-- Two occurrences suffice, including equal commands and failed replays. -/
theorem duplicate {i j : Nat} {q a : Command U}
    (atQ : qs[i]? = some q) (atA : qs[j]? = some a)
    (left : q.scope = k) (right : a.scope = k) (two : i ≠ j) :
    index qs k = none := by
  cases eq : index qs k with
  | none => rfl
  | some n =>
    have one := (SubmissionBinding.unique_index eq).2
    exact (two ((one i q atQ left).trans (one j a atA right).symm)).elim

theorem absent (miss : ∀ q ∈ qs, q.scope ≠ k) : index qs k = none := by
  cases eq : index qs k with
  | none => rfl
  | some n =>
    obtain ⟨q, atQ, name⟩ := (SubmissionBinding.unique_index eq).1
    exact (miss q (List.mem_of_getElem? atQ) name).elim

/-! ## Read the low and high LE32 limbs of the u64 dispatch ID -/

def limbs (n : BitVec 64) : Words :=
  [BitVec.ofNat 32 n.toNat, BitVec.ofNat 32 (n.toNat / 2^32)]

/-- This is just a prefix reader. The complete 40/56-byte shape and
the inherited words are checked by the existing launch reader. -/
def frameId (bs : Buf) : Option (BitVec 64) :=
  match ReleaseStream.le32 (bs.take 8) with
  | some [lo, hi] => some (BitVec.ofNat 64 (lo.toNat + 2^32 * hi.toNat))
  | _ => none

theorem read_limbs (n : BitVec 64) (tail : Words) :
    frameId (bytesOf (limbs n ++ tail)) = some n := by
  have split : bytesOf (limbs n ++ tail) = bytesOf (limbs n) ++ bytesOf tail :=
    List.flatMap_append
  have size : (bytesOf (limbs n)).length = 8 := rfl
  have fit : n.toNat / 2^32 < 2^32 := by
    have bound : n.toNat < 2^64 := n.isLt
    omega
  rw [frameId, split, List.take_left' size, ReleaseStream.le32_eq, NC4.Sparse.words_bytes]
  change some (BitVec.ofNat 64 ((BitVec.ofNat 32 n.toNat).toNat +
    2^32 * (BitVec.ofNat 32 (n.toNat / 2^32)).toNat)) = some n
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.mod_add_div]
  simp [BitVec.ofNat_toNat]

theorem fixed_id (n : BitVec 64) (x : FixedExecution.Row B) :
    frameId (x.frame n) = some n := by
  let prior := match x.task with
    | .app => []
    | _ => List.ofFn x.product.inherited
  exact read_limbs n (List.ofFn x.endpoint ++ prior)

theorem launch_id {n : BitVec 64} {bs : Buf} {l : NativeChain.Layer} {c : Matches.Capture D}
    (chk : HistoryRead.launchOK n bs l c = true) : frameId bs = some n := by
  have eq : bs.take 40 = bytesOf (limbs n ++ List.ofFn l.program) :=
    (HistoryRead.launch chk).1
  have seen := read_limbs n (List.ofFn l.program)
  rw [← eq, frameId, List.take_take] at seen
  exact seen

private theorem first_id {n : BitVec 64} {bs : Buf} {fs : List Buf}
    {ls : List NativeChain.Layer} {cs : List (Matches.Capture D)}
    (chk : HistoryRead.framesOK n (bs :: fs) ls cs = true) : frameId bs = some n := by
  cases ls <;> cases cs <;> try contradiction
  exact launch_id (Bool.and_eq_true_iff.mp chk).1

/-! ## Source-only read, with neither a sender nor a chosen command -/

/-- Check the release at the preselected batch using its complete input
bytes, block ordinal and the original observation. This stage does not
inspect a guest replay, slot, independent readback or reported pair. -/
def released (bits : Nat) (bad : Adapter.Reader) (log : Log) (qs : List (Command U))
    (b : Bound U) (m : Engine B K A) (ev : Evidence D) (src : Source)
    (o : HistoryRead.Observation D) : Option (BudgetProjection.Witness D) := do
  let d ← OuterSource.entry bits bad src.block src.wire o.files o.call.adapterInput
    (outputBytes (selection b).batch) o.call.core
  let (t, h) ← OuterSource.cpuSide (selection b) (OuterSource.program b m)
    ev.journal ev.provider o d
  if aligned log qs b.app.scope o.attempts = true ∧
      HistoryRead.batchOK b.guest o.call (selection b).batch = true ∧
      cells src (atHistory b m ev) o.files.carrier = true then
    some (t, h, d)
  else none

structure Recorded (bits : Nat) (bad : Adapter.Reader) (log : Log) (qs : List (Command U))
    (b : Bound U) (m : Engine B K A) (ev : Evidence D) (src : Source)
    (o : HistoryRead.Observation D) (t : Reservation.Output D)
    (h : ReleaseStream.History) (d : ReleaseStream.Report) : Prop where
  entry : OuterSource.entry bits bad src.block src.wire o.files o.call.adapterInput
    (outputBytes (selection b).batch) o.call.core = some d
  cpu : OuterSource.cpuSide (selection b) (OuterSource.program b m)
    ev.journal ev.provider o d = some (t, h)
  link : aligned log qs b.app.scope o.attempts = true
  batch : HistoryRead.batchOK b.guest o.call (selection b).batch = true
  saved : cells src (atHistory b m ev) o.files.carrier = true

theorem released_iff :
    released bits bad log qs b m ev src o = some (t, h, d) ↔
      Recorded bits bad log qs b m ev src o t h d := by
  unfold released
  constructor
  · intro ok
    obtain ⟨a, entry, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨u, g⟩, cpu, test⟩ := Option.bind_eq_some_iff.mp next
    dsimp only at test
    split at test
    · rename_i yes
      obtain ⟨link, batch, saved⟩ := yes
      obtain ⟨rfl, rfl, rfl⟩ := (Prod.mk.inj (Option.some.inj test)).imp_right Prod.mk.inj
      exact ⟨entry, cpu, link, batch, saved⟩
    · contradiction
  · intro p
    refine Option.bind_eq_some_iff.mpr ⟨d, p.entry, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(t, h), p.cpu, ?_⟩
    exact ite_eq_left ⟨p.link, p.batch, p.saved⟩

theorem recorded_cpu (p : Recorded bits bad log qs b m ev src o t h d) :
    Reservation.replay quota o.used o.attempts = true ∧
    t ∈ Reservation.returned o.attempts ∧
    HistoryRead.framesOK o.call.requestId o.frames.reverse t.layers t.runs.reverse = true := by
  have cpu := p.cpu
  unfold OuterSource.cpuSide at cpu
  obtain ⟨u, first, more⟩ := Option.bind_eq_some_iff.mp cpu
  obtain ⟨g, _, test⟩ := Option.bind_eq_some_iff.mp more
  split at test
  · rename_i yes
    obtain ⟨_, _, _, paid, _, frames⟩ := yes
    obtain ⟨et, eh⟩ := Prod.mk.inj (Option.some.inj test)
    subst u
    subst g
    exact ⟨paid, List.mem_of_mem_head? (show t ∈ (Reservation.returned o.attempts).head?
      from first), frames⟩
  · contradiction

/-- The slot, its unique original occupant, and its actual read result,
even when this command fails to replay. The ticket comes from the CPU
side of this release. There is no slot or ownership input. -/
theorem registered_slot (ok : released bits bad log qs b m ev src o = some (t, h, d)) :
    o.used = false ∧ Reservation.returned o.attempts = [t] ∧
    ∃ j q, index qs b.app.scope = some j ∧ qs[j]? = some q ∧ q.scope = b.app.scope ∧
      (∀ i a, qs[i]? = some a → a.scope = b.app.scope → i = j) ∧
      commandAt qs b = ReleaseIndependent.read q := by
  have p := released_iff.mp ok
  obtain ⟨paid, hit, _⟩ := recorded_cpu p
  obtain ⟨fresh, j, q, idx, atQ, name, unique⟩ := slot p.link paid hit
  refine ⟨fresh, (Reservation.sole_output paid hit).2.2.1, j, q, idx, atQ, name, unique, ?_⟩
  rw [SubmissionBinding.commandAt, idx, Option.bind_some, atQ, Option.bind_some]

theorem invalid_release (missing : index qs b.app.scope = none) :
    released bits bad log qs b m ev src o = none := by
  cases eq : released bits bad log qs b m ev src o with
  | none => rfl
  | some w =>
    obtain ⟨t, h, d⟩ := w
    obtain ⟨_, _, _, _, found, _⟩ := registered_slot eq
    rw [missing] at found
    contradiction

/-! ## Bind the command without a supplied number or dispatch equality -/

/-- The remaining command comparisons use the existing bounded guest
certificate's image, text, original tape, cap and both batch encodings.
Only the remaining part of the configuration needs an extra comparison.
The supplied observation is taken from ev.capture without modification. -/
def certify [DecidableEq U] (bits : Nat) (bad : Adapter.Reader) (log : Log) (qs : List (Command U))
    (b : Bound U) (m : Engine B K A) (ev : Evidence D) (src : Source) :
    Option (SubmissionBinding.Row U D) := do
  let o ← ev.capture
  let (t, h, d) ← released bits bad log qs b m ev src o
  let e ← commandAt qs b
  if GuestPublication.publication e.cmd e.run b m ev.journal (publication src o) = true ∧
      GuestCoverage.binds e.cert (selection b) = true ∧
      b.app.config.rest = e.cmd.config.rest then
    some ⟨e, o, d, t, h⟩
  else none

structure Certificate (bits : Nat) (bad : Adapter.Reader) (log : Log) (qs : List (Command U))
    (b : Bound U) (m : Engine B K A) (ev : Evidence D) (src : Source) (v : SubmissionBinding.Row U D) :
    Prop where
  capture : ev.capture = some v.observed
  source : Recorded bits bad log qs b m ev src v.observed v.ticket v.history v.report
  cmd : commandAt qs b = some v.command
  pub : GuestPublication.publication v.command.cmd v.command.run b m ev.journal
    (publication src v.observed) = true
  guest : GuestCoverage.binds v.command.cert (selection b) = true
  rest : b.app.config.rest = v.command.cmd.config.rest

theorem certify_iff [DecidableEq U] :
    certify bits bad log qs b m ev src = some v ↔
      Certificate bits bad log qs b m ev src v := by
  unfold certify
  constructor
  · intro ok
    obtain ⟨o, cap, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨t, h, d⟩, rel, more⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨e, cmd, test⟩ := Option.bind_eq_some_iff.mp more
    split at test
    · rename_i yes
      obtain ⟨pub, guest, rest⟩ := yes
      cases Option.some.inj test
      exact ⟨cap, released_iff.mp rel, cmd, pub, guest, rest⟩
    · contradiction
  · intro p
    refine Option.bind_eq_some_iff.mpr ⟨v.observed, p.capture, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(v.ticket, v.history, v.report),
      released_iff.mpr p.source, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨v.command, p.cmd, ?_⟩
    exact ite_eq_left ⟨p.pub, p.guest, p.rest⟩

/-- The dispatch list is stored oldest first. Its reverse begins with
the final completed loop. The fixed driver and actual reservation must
give the very same LE64 prefix even before the command labels are used. -/
theorem request (p : Certificate bits bad log qs b m ev src v) :
    FixedInputs.status (selection b) (OuterSource.program b m)
      (Chronology.seen ev.journal) = .candidate ∧
    (inputAt (selection b) (OuterSource.program b m) ev.journal).wire = src.wire ∧
    v.observed.frames.reverse.head?.bind frameId = some b.app.id ∧
    v.observed.call.requestId = b.app.id := by
  obtain ⟨_, frames, _, phase, _, wire⟩ := GuestPublication.published p.pub
  have cand := (FixedExecution.handoff b (driver b.app m) (Chronology.seen ev.journal)).2.1
  rw [phase] at cand
  obtain ⟨x, tail, _, _, _, rows, _⟩ :=
    FixedExecution.candidate b m (Chronology.seen ev.journal) cand
  have eq : v.observed.frames =
      (FixedExecution.atView (driver b.app m) (Chronology.seen ev.journal)).state.frames.reverse.map
        (FixedExecution.Row.frame b.app.id) := of_decide_eq_true frames
  have back := congrArg List.reverse eq
  rw [List.map_reverse, List.reverse_reverse, rows, List.map_cons] at back
  have checked := (recorded_cpu p.source).2.2
  rw [back] at checked
  refine ⟨cand, wire, ?_, Option.some.inj ((first_id checked).symm.trans (fixed_id _ _))⟩
  rw [back, List.head?_cons, Option.bind_some, fixed_id]

variable [DecidableEq U]

theorem credentials (p : Certificate bits bad log qs b m ev src v) :
    dispatchOK b v.command.cmd v.observed.call = true ∧
    v.observed.call.proofId = v.command.cmd.id ∧
    v.observed.call.tapeLE = bytesOf b.app.nd ∧
    v.command.cmd.sample.registers = outputBytes (selection b).batch := by
  have req := (request p).2.2.2
  obtain ⟨_, _, num, _, tape, _, _, _, _, _, batch⟩ := HistoryRead.batch p.source.batch
  have number := (num.symm.trans req).trans b.number
  obtain ⟨bin, txt, raw, cap, result⟩ := (GuestCoverage.binds_iff ..).mp p.guest
  change v.command.run.guest.image = b.guest.image at bin
  change v.command.run.guest.text = b.guest.text at txt
  change v.command.cmd.sample.tape = b.guest.raw at raw
  change v.command.run.guest.budget = b.guest.budget at cap
  change v.command.run.result.b = (selection b).batch at result
  obtain ⟨_, image, text, limit, _⟩ := GuestPublication.source v.command.ok
  obtain ⟨_, pre, fields, host, reg, _⟩ := GuestPublication.sample v.command.ok
  have id := (GuestPublication.cycles v.command.ok
    (GuestPublication.published p.pub).1).1
  have prior : b.guest.raw = bytesOf b.app.nd := by
    rw [← b.tape, NC4.Sparse.bytes_words b.guest.decoded]
  have im := (b.binary.symm.trans bin.symm).trans image
  have tx := (b.text.symm.trans txt.symm).trans text
  have budget := (b.limit.symm.trans cap.symm).trans limit
  rw [result] at pre fields host
  refine ⟨?_, id, tape.trans prior, reg.trans host.symm⟩
  unfold SubmissionBinding.dispatchOK
  apply decide_eq_true
  refine ⟨number, tape.trans raw.symm, ?_, ?_, congrArg ByteArray.data im,
    congrArg ByteArray.data tx, p.rest, budget⟩
  · rw [← batch, pre]
  · rw [(V33.NativeRoute.Finalized.output_fields v.observed.call.old
      v.observed.call.pending).1, ← batch, fields]

/-- Original position, replayable command and settlement selection, all
before looking at a sender. No later positive result can choose between
two commands of the same scope. -/
theorem original (ok : certify bits bad log qs b m ev src = some v) :
    (∃ j, index qs b.app.scope = some j ∧ qs[j]? = some v.command.cmd ∧
      ∀ i q, qs[i]? = some q → q.scope = b.app.scope → i = j) ∧
    owner b (prepare qs) (index qs b.app.scope) = true ∧
    ∃ u, GuestPublication.selectSite v.command.cmd v.command.run
        (SubmissionBinding.site b v.observed.call) = some u ∧
      selection u = selection b ∧ ReleaseIndependent.rebind b v.command.cmd = some b := by
  have p := certify_iff.mp ok
  obtain ⟨_, _, j, q, idx, atQ, _, unique, rd⟩ :=
    registered_slot (released_iff.mpr p.source)
  have same := (ReleaseIndependent.read_iff q v.command).mp (rd.symm.trans p.cmd)
  obtain ⟨dispatch, label, _⟩ := credentials p
  exact ⟨⟨j, idx, atQ.trans (congrArg some same), unique⟩,
    (SubmissionBinding.assignment p.cmd dispatch p.source.batch label).2.2.2,
    SubmissionBinding.selection_recovered p.cmd dispatch p.source.batch label⟩

/-- An impossible index or a failed replay leaves the ordinary verdict
in force. Neither the cache nor matching return bytes can confer positive
original-slot coverage. -/
theorem no_command (miss : commandAt qs b = none) (z : Result) :
    certify bits bad log qs b m ev src = none ∧
    (verdict bits bad qs b m ev r z).original = false ∧
    (verdict bits bad qs b m ev r z).covered = false := by
  have no : certify bits bad log qs b m ev src = none := by
    cases eq : certify bits bad log qs b m ev src with
    | none => rfl
    | some row =>
      have cmd := (certify_iff.mp eq).cmd
      rw [miss] at cmd
      contradiction
  have off : (verdict bits bad qs b m ev r z).original = false := by
    change owner b (prepare qs) (index qs b.app.scope) = false
    rw [ReleaseIndependent.owner, ← SubmissionBinding.command_eq, miss]
  exact ⟨no, off, by simp [ReleaseIndependent.Verdict.covered, off]⟩

theorem invalid_scope (miss : index qs b.app.scope = none) (z : Result) :
    certify bits bad log qs b m ev src = none ∧
    (verdict bits bad qs b m ev r z).original = false ∧
    (verdict bits bad qs b m ev r z).covered = false := by
  refine no_command ?_ z
  simp [SubmissionBinding.commandAt, miss]

/-! ## Source verification does not require a positive external return -/

theorem front (width : 32 ≤ bits) (auth : Authentic bits env src)
    (ok : certify bits env.bad log qs b m ev src = some v) :
    let i := selection b
    let prog := OuterSource.program b m
    let x := inputAt i prog ev.journal
    OuterSource.Origin bits env src.older x src.block x.wire v.observed.files.carrier ∧
    OuterDelivery.Front i prog ev.journal ev.provider v.observed v.ticket v.history v.report ∧
    OuterDelivery.copied v.observed ∧ ¬ OuterDelivery.clash x v.report := by
  intro i prog x
  have p := certify_iff.mp ok
  obtain ⟨candidate, wire, _, req⟩ := request p
  have test := p.source.entry
  rw [← wire, ← OuterSource.batch_at (selection b) (OuterSource.program b m) ev.journal] at test
  obtain ⟨seen, pick, all⟩ := OuterSource.entry_parts test
  obtain ⟨rel, up, copy⟩ := OuterSource.inspect_iff.mp seen
  have e := OuterSource.bind_bytes rel up
  have loc := SubmissionBinding.fresh_origin (x := x) width auth e pick all p.source.saved
  have batch : HistoryRead.batchOK i.guest v.observed.call (inputAt i prog ev.journal).batch =
      true := by
    rw [OuterSource.batch_at]
    exact p.source.batch
  exact ⟨loc, OuterSource.make_front (i := i) (p := prog) (o := v.observed)
    req candidate batch e loc copy p.source.cpu, (OuterSource.copy_bytes e copy).2.1,
    OuterSource.no_clash e⟩

/-- The stop and total are for the untouched journal, including all
recorded attempts, even if the independent sender failed. -/
theorem stopped (width : 32 ≤ bits) (auth : Authentic bits env src)
    (ok : certify bits env.bad log qs b m ev src = some v) :
    let i := selection b
    let prog := OuterSource.program b m
    BudgetProjection.verify i prog ev.journal ev.provider v.observed =
      some (v.ticket, v.history, v.report) ∧
    Chronology.seen ev.journal = fixed (FixedInputs.stopped i prog) ∧
    BudgetProjection.replayed i prog ev.journal ev.provider ev.capture = some v.report.pair ∧
    ReleaseDebits.journalCost ev.journal =
      (v.observed.attempts.map ReleaseDebits.attemptCost).sum ∧
    ReleaseDebits.journalCost ev.journal ≤ ReleaseDebits.cpuLimit := by
  intro i prog
  obtain ⟨_, f, copied, clean⟩ := front width auth ok
  have casesHere := (OuterDelivery.return_cases (fun _ => False) width env.bad f).2
  obtain ⟨pass, stop, _, pair, _⟩ :=
    (casesHere.resolve_left (fun no => no copied)).resolve_left clean
  obtain ⟨cost, _, le⟩ := ReleaseDebits.verified_cost pass
  refine ⟨pass, stop, ?_, cost, le⟩
  rw [BudgetProjection.replayed, BudgetProjection.acceptedBytes, (certify_iff.mp ok).capture,
    Option.bind_some, pass, Option.map_some, Option.bind_some, pair]

/-! ## Equality with the supplemental reader on the actual independent read -/

theorem read_iff (width : 32 ≤ bits) (fallback : Adapter.Reader) {f : ReleaseStream.Files}
    (pass : ReleaseStream.check src.wire f = some d) :
    SubmissionBinding.readOK src f r = true ↔ resolve r = some (some d.pair) := by
  constructor
  · intro yes
    exact (SubmissionBinding.read_bound width fallback pass yes).2.2.1
  · intro seen
    obtain ⟨flag, wire⟩ := (SubmissionBinding.resolve_iff width fallback r _).mp seen
    have eq := (SubmissionBinding.wire_exact width fallback r.sent _).mp wire
    have read := (SubmissionBinding.recover_iff ..).mpr flag
    have matched := (SubmissionBinding.matches_iff r).mpr (read.trans (congrArg some eq))
    have reg := (ReleaseIndependent.native_iff d.pair _).mpr (ReleaseStream.layout pass).1
    rw [ReleaseIndependent.flagOK, decide_eq_true_eq, Option.map_some, reg] at flag
    rw [SubmissionBinding.readOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    exact ⟨flag.symm, Or.inr matched⟩

/-- With the extra registration comparison, the new source checker followed
by resolution of the independent read accepts exactly the same rows as
the supplemental positive reader. No wire equality is required. -/
theorem bridge (width : 32 ≤ bits) :
    (certify bits bad log qs b m ev src = some v ∧ resolve r = some (some v.report.pair)) ↔
    (aligned log qs b.app.scope v.observed.attempts = true ∧
      SubmissionBinding.examine bits bad qs b m ev src r = some v) := by
  constructor
  · rintro ⟨ok, seen⟩
    have p := certify_iff.mp ok
    obtain ⟨dispatch, _, _, reg⟩ := credentials p
    have entry := p.source.entry
    rw [← reg] at entry
    have pass := (Option.filter_eq_some_iff.mp
      (OuterSource.inspect_iff.mp (OuterSource.entry_parts entry).1).1).1
    have recorded := (read_iff (src := src) width bad pass).mpr seen
    refine ⟨p.source.link, ?_⟩
    unfold SubmissionBinding.examine
    refine Option.bind_eq_some_iff.mpr ⟨v.command, p.cmd, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨v.observed, p.capture, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨v.report, entry, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(v.ticket, v.history), p.source.cpu, ?_⟩
    exact ite_eq_left ⟨p.pub, p.source.batch, dispatch, p.source.saved, recorded⟩
  · rintro ⟨link, ok⟩
    have p := SubmissionBinding.examine_parts ok
    have entry := p.entry
    have reg := (SubmissionBinding.publication_fields p).2.2.2
    rw [OuterSource.batch_at] at reg
    rw [reg] at entry
    have assigned := (SubmissionBinding.assignment p.cmd p.dispatch p.batch
      (SubmissionBinding.label p)).2.2.1
    have rest := p.dispatch
    unfold SubmissionBinding.dispatchOK at rest
    obtain ⟨_, _, _, _, _, _, cfg, _⟩ := of_decide_eq_true rest
    exact ⟨certify_iff.mpr ⟨p.capture, ⟨entry, p.cpu, link, p.batch, p.persisted⟩,
      p.cmd, p.published, ReleaseIndependent.assigned_binds (b := b) assigned, cfg⟩,
      (SubmissionBinding.independent width ok).2.2.1⟩

/-! ## Independent verdict on every report, without a readback premise -/

/-- The review question is about a reported result versus CPU and guest
coverage. A bad flag, absent wire or different sender does not erase z. -/
theorem review_iff (width : 32 ≤ bits) (auth : Authentic bits env src)
    (ok : certify bits env.bad log qs b m ev src = some v) (z : Result) :
    (verdict bits env.bad qs b m ev r z).review = true ↔
      z ≠ none ∧ z ≠ some v.report.pair := by
  have hit := (ReleaseIndependent.owner_execution (original ok).2.1).1
  have same := (stopped width auth ok).2.2.1
  change (z.isSome && (decide (z.map native ≠
    ReleaseIndependent.checkedDump (selection b) (OuterSource.program b m) ev) ||
    decide (¬ AcceptedClasses.hit (ReleaseIndependent.cache (prepare qs)) (selection b) = true))) =
      true ↔ _
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    Option.isSome_iff_ne_none, ReleaseIndependent.dump_eq, same]
  exact and_congr_right fun _ =>
    ⟨fun h => (not_congr (ReleaseIndependent.native_exact _ _)).mp
      (h.resolve_right (fun no => no hit)),
      fun h => Or.inl ((not_congr (ReleaseIndependent.native_exact _ _)).mpr h)⟩

/-- Coverage is stricter. Both the independent NC4 machine and the
actual flag/dump must agree with this particular release and report. -/
theorem covered_iff (width : 32 ≤ bits) (auth : Authentic bits env src)
    (ok : certify bits env.bad log qs b m ev src = some v) (z : Result) :
    (verdict bits env.bad qs b m ev r z).covered = true ↔
      z = some v.report.pair ∧ resolve r = some z := by
  have own := (original ok).2.1
  have same := (stopped width auth ok).2.2.1
  unfold SubmissionBinding.verdict
  rw [ReleaseIndependent.Verdict.covered]
  simp only [Bool.and_eq_true]
  constructor
  · intro h
    have agree := h.2.1
    change (!decide (z.map native ≠ ReleaseIndependent.checkedDump (selection b)
      (OuterSource.program b m) ev)) = true at agree
    rw [ReleaseIndependent.dump_eq, same] at agree
    refine ⟨(ReleaseIndependent.native_exact _ _).mp ?_,
      (SubmissionBinding.resolve_iff width env.bad r z).mpr h.2.2.2⟩
    by_contra ne
    have neq : z.map native ≠ (some v.report.pair).map native := ne
    rw [decide_eq_true neq] at agree
    contradiction
  · rintro ⟨rfl, seen⟩
    refine ⟨rfl, ?_, own, (SubmissionBinding.resolve_iff width env.bad r _).mp seen⟩
    change (!decide ((some v.report.pair).map native ≠ ReleaseIndependent.checkedDump
      (selection b) (OuterSource.program b m) ev)) = true
    rw [ReleaseIndependent.dump_eq, same]
    simp

/-- The result field may be supplied independently even on this exit.
This implication does not assume any source row or an authenticated block. -/
theorem no_positive (width : 32 ≤ bits) (fail : r.returned = false ∨ resolve r = none) :
    SubmissionBinding.examine bits bad qs b m ev src r = none ∧
    ∀ z, (verdict bits bad qs b m ev r z).covered ≠ true := by
  have no (p : Digest × Digest) (seen : resolve r = some (some p)) : False := by
    rcases fail with flag | miss
    · have yes := ((SubmissionBinding.positive r p).mp seen).1
      rw [flag] at yes
      contradiction
    · rw [miss] at seen
      contradiction
  constructor
  · cases eq : SubmissionBinding.examine bits bad qs b m ev src r with
    | none => rfl
    | some row => exact (no _ (SubmissionBinding.independent width eq).2.2.1).elim
  · intro z cov
    rw [ReleaseIndependent.Verdict.covered] at cov
    simp only [Bool.and_eq_true] at cov
    have pos : z.isSome = true := cov.1
    obtain ⟨p, eq⟩ := Option.isSome_iff_exists.mp pos
    have seen := (SubmissionBinding.resolve_iff width bad r z).mpr cov.2.2.2
    rw [eq] at seen
    exact no p seen

/-- A false flag ignores stale bytes. A successful wire behind a false
flag fails resolution. Absence and a supplied rejecting wire remain
distinguishable in the conclusion. -/
theorem negative (width : 32 ≤ bits) (flag : r.returned = false) :
    let a := verdict bits bad qs b m ev r none
    recover r = some none ∧ a.recorded = true ∧ a.review = false ∧ a.covered = false ∧
    (a.onWire = true ↔ resolve r = some none) ∧
    (resolve r = some none ↔
      r.sent = none ∨ ∃ w, r.sent = some w ∧ SubmissionBinding.readNative w = none) := by
  intro a
  have seen : flagOK r none = true :=
    (ReleaseIndependent.flag_iff r none).mpr (Or.inl ⟨flag, rfl⟩)
  refine ⟨(SubmissionBinding.recover_iff ..).mpr seen, seen, rfl, rfl, ?_, ?_⟩
  · change wireOK bits bad r.sent none = true ↔ _
    rw [SubmissionBinding.resolve_iff width bad]
    exact ⟨fun h => ⟨seen, h⟩, fun h => h.2⟩
  · rw [SubmissionBinding.negative]
    exact ⟨fun h => h.2, fun h => ⟨flag, h⟩⟩

/-! ## Selection on the independently submitted bytes -/

/-- Feed the actual wire to the machine. There is no supplied result or
coverage flag. All three comparisons on the right hand side use the
recorded bytes, including the full independent return length. -/
theorem submitted_iff (width : 32 ≤ bits) (auth : Authentic bits env src)
    (ok : certify bits env.bad log qs b m ev src = some v) (r : Readback) :
    let a := verdict bits env.bad qs b m ev r (answer r.sent)
    a.onWire = true ∧
    (a.recorded = true ↔ SubmissionBinding.reference bits env.bad r = true) ∧
    (a.covered = true ↔ r.returned = true ∧ r.registers = v.observed.files.registers ∧
      SubmissionBinding.reference bits env.bad r = true) := by
  intro a
  have onWire := (SubmissionBinding.wire_exact width env.bad r.sent (answer r.sent)).mpr rfl
  have flag : a.recorded = true ↔ SubmissionBinding.reference bits env.bad r = true := by
    change flagOK r (answer r.sent) = true ↔ _
    rw [← SubmissionBinding.reference_eq width env.bad r, SubmissionBinding.matches_iff,
      SubmissionBinding.recover_iff]
  refine ⟨onWire, flag, ?_⟩
  change (verdict bits env.bad qs b m ev r (answer r.sent)).covered = true ↔ _
  rw [covered_iff width auth ok]
  constructor
  · rintro ⟨eq, seen⟩
    have yes := ((SubmissionBinding.resolve_iff width env.bad r _).mp seen).1
    rw [eq] at seen
    have checked := ((bridge width).mp ⟨ok, seen⟩).2
    obtain ⟨returned, reg, _⟩ := SubmissionBinding.independent width checked
    exact ⟨returned, reg, flag.mp yes⟩
  · rintro ⟨returned, reg, ref⟩
    have yes : flagOK r (answer r.sent) = true := flag.mpr ref
    have seen := (SubmissionBinding.resolve_iff width env.bad r _).mpr ⟨yes, onWire⟩
    have pass := (front width auth ok).2.1.stream
    have bytes := (ReleaseIndependent.native_iff v.report.pair _).mpr
      (ReleaseStream.layout pass).1
    refine ⟨(ReleaseIndependent.native_exact _ _).mp ?_, seen⟩
    rw [ReleaseIndependent.flagOK, decide_eq_true_eq, ite_eq_left returned, reg] at yes
    rw [Option.map_some, bytes]
    exact yes

/-- On two actual guarded reads, the retained payload alone suffices
to decide equality with the CPU stream. The four-byte framing prefix
has already been checked on each wire. -/
theorem retained_iff {x : Ledger.NativeReceiptBudget.Machine.Input K}
    {w : Buf} {tr : ReleaseStream.Trace} {f : ReleaseStream.Files} {valid : Digest → Prop}
    (sel : OuterDelivery.Selected valid bits bad (OuterDelivery.atWire x w) tr)
    (pass : ReleaseStream.check x.wire f = some d) :
    NC4.Sparse.ManyPilot.decode (w.drop 4) = some d.tr.retained ↔
      w = x.wire ∧ tr = d.tr := by
  constructor
  · intro read
    have same : tr.retained = d.tr.retained := Option.some.inj (sel.sparse.symm.trans read)
    have full := (NC4.Sidecar.full_unique sel.expanded
      (ReleaseStream.expansion pass).2.2.1 same).1
    exact (OuterDelivery.same_stream sel pass).mp full
  · rintro ⟨_, rfl⟩
    exact sel.sparse

/-- From the three byte checks, derive coverage and select the submitted
trace at the observed carrier. The verifier answer here is computed from
r.sent. Use covered_iff and review_iff for a separately reported result. -/
theorem selected (valid : Digest → Prop) (width : 32 ≤ bits)
    (auth : Authentic bits env src) (ok : certify bits env.bad log qs b m ev src = some v)
    (returned : r.returned = true) (bytes : r.registers = v.observed.files.registers)
    (tested : SubmissionBinding.reference bits env.bad r = true) :
    let z := answer r.sent
    let x := inputAt (selection b) (OuterSource.program b m) ev.journal
    (verdict bits env.bad qs b m ev r z).covered = true ∧
    (verdict bits env.bad qs b m ev r z).review ≠ true ∧
    z = some (regs key, regs (outputStatement (selection b).batch)) ∧
    r.registers = v.command.cmd.sample.registers ++ List.ofFn key ∧
    r.registers.length = 64 ∧
    v.observed.call.core = r.registers.drop 32 ++ r.registers.take 32 ∧
    (∃ w tr, r.sent = some w ∧
      V33.NativeRoute.Release.accepts bits env.bad w v.observed.files.carrier = true ∧
      OuterDelivery.Selected valid bits env.bad (OuterDelivery.atWire x w) tr ∧
      some (OuterDelivery.pair tr) = z ∧
      (NC4.Sparse.ManyPilot.decode (w.drop 4) = some v.report.tr.retained ↔
        w = src.wire ∧ tr = v.report.tr)) := by
  intro z x
  have cov := (submitted_iff width auth ok r).2.2.mpr ⟨returned, bytes, tested⟩
  obtain ⟨eq, resolved⟩ := (covered_iff (r := r) width auth ok z).mp cov
  have clear : (verdict bits env.bad qs b m ev r z).review ≠ true :=
    fun h => ((review_iff (r := r) width auth ok z).mp h).2 eq
  rw [eq] at resolved
  have checked := ((bridge width).mp ⟨ok, resolved⟩).2
  obtain ⟨_, _, _, _, _, expected⟩ := SubmissionBinding.independent width checked
  obtain ⟨_, _, _, _, _, _, layout, _⟩ := SubmissionBinding.recovered width auth checked
  obtain ⟨_, f, copy, _⟩ := front width auth ok
  obtain ⟨w, tr, sent, accepted, sel, pair, _⟩ :=
    SubmissionBinding.sent_selection valid width auth checked
  have size := (ReleaseStream.byte_sizes (ReleaseStream.verified f.stream).parsed).2.1
  have retained := retained_iff sel f.stream
  have wire : x.wire = src.wire := (request (certify_iff.mp ok)).2.1
  refine ⟨cov, clear, eq.trans (congrArg some expected), layout, ?_, ?_,
    w, tr, sent, accepted, sel, (congrArg some pair).trans eq.symm, ?_⟩
  · rw [bytes, size]
  · rw [bytes]
    exact copy
  · rw [← wire]
    exact retained

/-! ## No successful-source restriction on the original population -/

/-- Use the recorded CPU register file for the review comparison only
after a source check. Keep the full independent verdict on every other
exit, including missing evidence, an invalid log or an ambiguous scope.
The independently reported result z is always the input to review. -/
def review (bits : Nat) (bad : Adapter.Reader) (log : Log) (qs : List (Command U))
    (b : Bound U) (m : Engine B K A) (ev : Evidence D) (src : Source)
    (r : Readback) (z : Result) : Bool :=
  match certify bits bad log qs b m ev src with
  | none => (verdict bits bad qs b m ev r z).review
  | some v => z.isSome && decide (z.map native ≠ some v.observed.files.registers)

theorem review_exact (width : 32 ≤ bits) (z : Result)
    (physical : (certify bits env.bad log qs b m ev src).isSome = true →
      Authentic bits env src) :
    review bits env.bad log qs b m ev src r z = true ↔
      (verdict bits env.bad qs b m ev r z).review = true := by
  unfold review
  cases ok : certify bits env.bad log qs b m ev src with
  | none => rfl
  | some row =>
    have auth := physical (Option.isSome_iff_exists.mpr ⟨row, ok⟩)
    have f := (front width auth ok).2.1
    have reg := (ReleaseIndependent.native_iff row.report.pair _).mpr
      (ReleaseStream.layout f.stream).1
    rw [review_iff width auth ok z]
    change (z.isSome && decide (z.map native ≠ some row.observed.files.registers)) = true ↔ _
    rw [Bool.and_eq_true, Option.isSome_iff_ne_none, decide_eq_true_eq, ← reg]
    exact and_congr_right fun _ => not_congr (ReleaseIndependent.native_exact z
      (some row.report.pair))

section Population

open Finset
variable {C T : Type} (labels : C → T) (jobs : T → Bound U)
  (build : C → FixedExecution.App U → Engine B K A) (obs : C → Evidence D)
  (commands : List (Command U)) (history : C → Log) (sources : C → Source)
  (records : C → Readback) (result : C → Result) (cs : Finset C)

/-- Set equality on the input population, including every index at
which the sender, source or registration check failed. There is no
assumption that any one of these checks succeeds. -/
theorem audit_eq (width : 32 ≤ bits)
    (physical : ∀ c ∈ cs, (certify bits env.bad (history c) commands
        (jobs (labels c)) (build c (jobs (labels c)).app) (obs c) (sources c)).isSome = true →
      Authentic bits env (sources c)) :
    (cs.filter fun c => review bits env.bad (history c) commands
      (jobs (labels c)) (build c (jobs (labels c)).app) (obs c) (sources c) (records c) (result c) = true) =
    AcceptedClasses.audit (FixedExecution.family labels jobs build) obs cs
      (AcceptedClasses.collect commands) result := by
  rw [← ReleaseIndependent.audit_eq labels jobs build obs
    (fun c => index commands (jobs (labels c)).app.scope) bits env.bad records result commands cs]
  ext c
  rw [mem_filter, mem_filter]
  exact and_congr_right fun hc => review_exact width (result c) (physical c hc)

end Population

#print axioms Log
#print axioms registrations
#print axioms decisions
#print axioms aligned
#print axioms map_count
#print axioms command_count
#print axioms log_count
#print axioms multiplicity
#print axioms slot
#print axioms spent
#print axioms duplicate
#print axioms absent
#print axioms limbs
#print axioms frameId
#print axioms read_limbs
#print axioms fixed_id
#print axioms launch_id
#print axioms first_id
#print axioms released
#print axioms Recorded
#print axioms released_iff
#print axioms recorded_cpu
#print axioms registered_slot
#print axioms invalid_release
#print axioms certify
#print axioms Certificate
#print axioms certify_iff
#print axioms request
#print axioms credentials
#print axioms original
#print axioms no_command
#print axioms invalid_scope
#print axioms front
#print axioms stopped
#print axioms read_iff
#print axioms bridge
#print axioms review_iff
#print axioms covered_iff
#print axioms no_positive
#print axioms negative
#print axioms submitted_iff
#print axioms retained_iff
#print axioms selected
#print axioms review
#print axioms review_exact
#print axioms audit_eq

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.SourceReadback
