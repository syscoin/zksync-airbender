import NativeWorkMemoryLabels
import NativeWorkReleaseDebits
import NativeWorkChallengeReads
import NativeWorkEventWire

/-!
A full journal answer has no Probe ticket of its own. Count these
occurrences independently in the release ledger. Recover geometry by
the actual source message and the checked read, without manufacturing
a launch reference. Separately decode the registered terminal reader,
its cursor and the original observation stream, and compare the
terminal memory call against *all* journal positions.

The terminal stream does not carry a journal index. Equal requests
can repeat. A comparison establishes data agreement, not which worker
ran, which call was used, or completeness of a physical recording.

Remaining evidence
* Failed label recovery leaves the source journal outstanding. Recover
  the original starts, owner vector, seals, deliveries, packets and wire.
* Gaps require the missing owner or the other job's geometry. Verification
  needs its original call and assertion outcome, including rejection.
* At a cut, pending full reads need valid arguments, key and digest
  links, and the matching committed columns. After audit only the source
  match remains for this local geometry test. Use the original reservation
  check to relate the installed model to the old caller.
* A missing earlier issue requires earlier capture or independent caller
  provenance. Other reader inputs need their own transcripts. Even one
  compatible input needs execution provenance, and equal ones need an
  independent occurrence binding. A different stopped trace needs its
  own exposure evidence. No frequency or security price is inferred.
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24576

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryDecode

open Blocks.Concrete
open CPU.Bridge.Sequence
open NC4.Sidecar (Words)
open RetainedEpilogue.Unified
open MemoryAttachment (Item Record)
open MemoryLabels (memory probe observed owned slots mark)
open BudgetProjection (Journal Evidence)
open FixedInputs (Selection Program Family)

attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space
  NativeSampler.limit Fintype.card

variable {C T W S Z D A : Type}
  {rs : Journal} {r : Record} {k : Nat} {es : List Item}
  {d : MemoryLabels.Export} {o : MemoryLabels.Output}

/-! ## Journal occurrences

Use the original constructor before projecting to the newest-first
visible history. A malformed lookup at a memory source is still counted
even if the separate read audit fails. The discard bit is never a filter.
-/

def verification (x : Record) : Bool :=
  match x.read.reading with
  | .verify .. => memory x
  | _ => false

def full (x : Record) : Bool :=
  match x.read.reading with
  | .memory _ => memory x
  | _ => false

def crossed (x : Record) : Bool :=
  match x.read.reading with
  | .lookup _ => memory x
  | _ => false

def selectAt (p : Record → Bool) : Option Record → Bool
  | none => false
  | some x => p x

/-- Specification by absolute index. Use countP for a linear count. -/
def positions (p : Record → Bool) (log : Journal) :=
  (List.range log.length).filter fun i => selectAt p log[i]?

theorem position_iff {p : Record → Bool} :
    k ∈ positions p rs ↔ ∃ x, rs[k]? = some x ∧ p x = true := by
  rw [positions,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨_,h⟩
    cases pos : rs[k]? with
    | none => simp only [pos,selectAt,Bool.false_eq_true] at h
    | some x => rw [pos] at h; exact ⟨x,rfl,h⟩
  · rintro ⟨x,pos,h⟩
    exact ⟨(List.getElem?_eq_some_iff.mp pos).choose,by rw [pos]; exact h⟩

theorem length_positions (p : Record → Bool) (log : Journal) :
    (positions p log).length = log.countP p := by
  unfold positions
  induction log with
  | nil => rfl
  | cons x xs ih =>
    have tail :
        (((List.range xs.length).map Nat.succ).filter
          (fun i => selectAt p (x :: xs)[i]?)).length = xs.countP p := by
      rw [List.filter_map,List.length_map]
      exact ih
    rw [List.length_cons,List.range_succ_eq_map,List.filter_cons,
      List.getElem?_cons_zero,selectAt,List.countP_cons]
    by_cases h : p x = true <;>
      simp only [h,Bool.false_eq_true,↓reduceIte,List.length_cons,tail,Nat.add_zero]

theorem full_iff :
    full r = true ↔ memory r = true ∧ ∃ bs, r.read.reading = .memory bs := by
  cases h : r.read.reading <;> simp [full,h]

theorem verification_iff :
    verification r = true ↔
      memory r = true ∧ ∃ b pass, r.read.reading = .verify b pass := by
  cases h : r.read.reading <;> simp [verification,h]

theorem no_issue (ok : MemoryLabels.run d rs = some o) (pos : rs[k]? = some r)
    (kind : verification r = true ∨ full r = true) :
    probe r = none ∧ o.rows[k]? = some (none,r) ∧
      k ∈ MemoryAttachment.outside o.rows := by
  have h : memory r = true ∧ probe r = none := by
    rcases kind with v | f
    · obtain ⟨mem,_,_,eq⟩ := verification_iff.mp v
      exact ⟨mem,by rw [probe,eq]⟩
    · obtain ⟨mem,_,eq⟩ := full_iff.mp f
      exact ⟨mem,by rw [probe,eq]⟩
  obtain ⟨row,how⟩ := MemoryLabels.other_read ok pos h.2
  exact ⟨h.2,row,how.mpr h.1⟩

theorem partition (log : Journal) :
    observed log + log.countP verification + log.countP full + log.countP crossed =
      log.countP memory := by
  induction log with
  | nil => rfl
  | cons x xs ih =>
    rw [MemoryLabels.observed_cons,List.countP_cons,List.countP_cons,
      List.countP_cons,List.countP_cons]
    cases h : x.read.reading <;> cases m : x.read.args.src.isMemory <;>
      simp only [probe,verification,full,crossed,memory,h,m,Option.isSome_some,
        Option.isSome_none,Bool.false_eq_true,↓reduceIte] at ih ⊢ <;> omega

theorem sync_length {t : Observed.Capture} {n : Nat} {ss : List MemoryLabels.Slot}
    {xs : List MemoryAttachment.Labelled} (h : MemoryLabels.Sync t es n rs ss xs) :
    observed rs = ss.length := by
  induction h with
  | nil => rfl
  | skip no _ ih => rw [MemoryLabels.observed_cons,no]; exact ih
  | take hit _ _ ih =>
    rw [MemoryLabels.observed_cons,ite_eq_left hit,ih,List.length_cons]

def unowned (items : List Item) (ss : List MemoryLabels.Slot) :=
  ss.countP fun a => !owned items a.1

theorem mark_count (items : List Item) (ss : List MemoryLabels.Slot) :
    unowned items ss + (ss.filterMap (mark items)).length = ss.length := by
  unfold unowned
  induction ss with
  | nil => rfl
  | cons a ss ih =>
    cases h : owned items a.1 <;>
      simp only [List.countP_cons,List.filterMap_cons,mark,h,Bool.not_false,
        Bool.not_true,Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega

def gaps (out : MemoryLabels.Output) (log : Journal) :=
  unowned out.entries (slots (Chronology.events log) out.capture.obs)

/-- The first summand is computed from the decoded wire. All memory
widths consume slots, including jobs outside the two-component book. -/
theorem issues (ok : MemoryLabels.run d rs = some o) :
    gaps o rs + MemoryLabels.total o.capture o.entries = observed rs := by
  have h := MemoryLabels.decoded ok
  obtain ⟨_,_,_,sync⟩ := MemoryLabels.recovered h.labels
  have a := MemoryLabels.balance sync
  rw [← MemoryLabels.outside_count] at a
  have b := MemoryLabels.exact_count h.book h.labels
  have eq := Nat.add_left_cancel (a.trans b.symm)
  unfold gaps
  rw [sync_length sync,← eq]
  exact mark_count _ _

/-- Recover the actual two-component event from a booked occurrence. Never use a nonce as the start ID. -/
theorem two_component {pre post : Journal}
    (ok : MemoryLabels.run d (pre ++ r :: post) = some o)
    (yes : (probe r).isSome = true)
    (inside : pre.length ∉ MemoryAttachment.outside o.rows) :
    let jobs := Chronology.events (pre ++ r :: post)
    ∃ a : MemoryLabels.Slot, (slots jobs o.capture.obs)[observed pre]? = some a ∧
      (∃ n, jobs[a.1]? = some (.memory 2 n)) ∧
      (∃ j, d.owners[a.1]? = some (some j)) ∧
      ∃ tick, ObservationWire.At d.wire tick (.work (.probe a.1 a.2)) ∧
        (slots jobs (o.capture.obs.take tick)).length = observed pre := by
  intro jobs
  obtain ⟨a,slot,_,_,wire,own⟩ := MemoryLabels.journal_slot ok yes
  have h := MemoryLabels.decoded ok
  have booked := (MemoryLabels.owner_iff h.reg h.book a.1).mpr (own.mp inside)
  have legal := (MemoryLabels.recovered h.labels).2.1
  have mem : Observed.Observation.work (.probe a.1 a.2) ∈ o.capture.obs :=
    MemoryLabels.issue_mem (List.mem_of_getElem? slot)
  have two := MemoryLabels.role (List.all_eq_true.mp legal _ mem) booked
  exact ⟨a,slot,MemoryLabels.classified two,own.mp inside,wire⟩

theorem remainder (ok : MemoryLabels.run d rs = some o) :
    MemoryLabels.remainder o.capture o.entries rs =
      gaps o rs + rs.countP verification + rs.countP full + rs.countP crossed := by
  have h := MemoryLabels.decoded ok
  rw [MemoryLabels.remainder_eq h.book h.labels]
  have a := MemoryLabels.exact_count h.book h.labels
  have b := issues ok
  have c := partition rs
  omega

/-! ## Independent full-read inventory

The order in fullRows is newest first. Filtering its memory bit is
independent of the source tag in the forward journal. The read checker
rules out crossed tags in *both* directions. No set cardinality is used
to infer an occurrence count.
-/

def codes (log : Journal) : List ReleaseDebits.Code :=
  (ReleaseDebits.fullRows log).filter fun u => u.2.1

def cell (j : Blocks.Request) (b : Fin 6 → HashRead.Block) : ReleaseDebits.Code :=
  let v := HashRead.memoryValue b
  (ReleaseDebits.address j,true,v.1,NativeSampler.words v.2.2)

theorem cell_eq {b : Fin 6 → HashRead.Block} (h : r.read.reading = .memory b) :
    ReleaseDebits.readCode r.read.pair = some (cell r.read.key b) := by
  rw [HashRead.Entry.pair,h,HashRead.Reading.view,ReleaseDebits.readCode,cell]

theorem word_only (h : verification r = true) : ReleaseDebits.readCode r.read.pair = none := by
  obtain ⟨_,b,pass,eq⟩ := verification_iff.mp h
  rw [HashRead.Entry.pair,eq,HashRead.Reading.view,ReleaseDebits.readCode]

theorem seen_at (pos : rs[k]? = some r) : r.read.pair ∈ Chronology.seen rs := by
  rw [Chronology.seen,HashRead.history,List.mem_reverse]
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,List.mem_of_getElem? pos,rfl⟩,rfl⟩

theorem debited {b : Fin 6 → HashRead.Block} (pos : rs[k]? = some r)
    (h : r.read.reading = .memory b) :
    cell r.read.key b ∈ codes rs ∧ cell r.read.key b ∈ ReleaseDebits.names rs ∧
      ReleaseDebits.exposes rs r.read.key := by
  have mem : cell r.read.key b ∈ ReleaseDebits.fullRows rs :=
    List.mem_filterMap.mpr ⟨_,seen_at pos,cell_eq h⟩
  exact ⟨List.mem_filter.mpr ⟨mem,rfl⟩,List.mem_toFinset.mpr mem,
    r.read.reading.view,_,seen_at pos,cell_eq h⟩

theorem codes_cons (x : Record) (xs : Journal) :
    codes (x :: xs) = codes xs ++ codes [x] := by
  simp only [codes,ReleaseDebits.fullRows,Chronology.seen,HashRead.history,
    List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.filterMap_append,List.filter_append]

theorem one_code (valid : HashRead.Reading.Checked r.read.args r.read.reading) :
    (codes [r]).length = (if full r then 1 else 0) ∧ crossed r = false := by
  change (([r.read.pair].filterMap ReleaseDebits.readCode).filter
    fun u => u.2.1).length = (if full r then 1 else 0) ∧ crossed r = false
  unfold HashRead.Entry.pair full crossed
  cases h : r.read.reading with
  | probe | verify => exact ⟨rfl,rfl⟩
  | lookup bs =>
    rw [h,HashRead.Reading.Checked] at valid
    exact ⟨rfl,valid.1⟩
  | memory bs =>
    rw [h,HashRead.Reading.Checked] at valid
    refine ⟨?_,rfl⟩
    change 1 = (if memory r then 1 else 0)
    rw [memory,valid.1,ite_eq_left rfl]

theorem code_count {sc : Scenario Blocks.Request Z}
    (reads : ∀ x ∈ rs, HashRead.Matches sc x.read) :
    (codes rs).length = rs.countP full ∧ rs.countP crossed = 0 := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := one_code (reads x List.mem_cons_self).words
    obtain ⟨c,e⟩ := ih (fun y hy => reads y (List.mem_cons_of_mem _ hy))
    rw [codes_cons,List.length_append,a,c,List.countP_cons,List.countP_cons,b,e]
    exact ⟨rfl,rfl⟩

theorem counted {i : Selection W} {p : Program S Z A}
    (ok : MemoryLabels.run d rs = some o)
    (audit : GuestPublication.auditAt i p rs = true) :
    (positions full rs).length = (codes rs).length ∧
    MemoryLabels.remainder o.capture o.entries rs =
      gaps o rs + (positions verification rs).length + (codes rs).length ∧
    (MemoryAttachment.outside o.rows).length + MemoryLabels.total o.capture o.entries =
      rs.countP memory := by
  rw [GuestPublication.audit_exact] at audit
  obtain ⟨num,bad⟩ := code_count ((ReadCheck.audit_iff _ _ _).mp audit).2.1
  have h := MemoryLabels.decoded ok
  rw [length_positions,length_positions,remainder ok,num,bad,Nat.add_zero]
  exact ⟨rfl,rfl,MemoryLabels.exact_count h.book h.labels⟩

/-- A missing tag at a full read forces a different visible trace.
This is about the given key only. It makes no assertion about tags
selected at other keys on other stopped tables. -/
theorem unmatched (sc : Scenario Blocks.Request Z)
    (g : Composition.VectorTable Blocks.Request) (pos : rs[k]? = some r)
    (f : full r = true)
    (miss : ReleaseDebits.code (LocalPrices.tagAt sc g r.read.key) ∉ ReleaseDebits.names rs) :
    visible sc (CPU.Bridge.trace sc g) ≠ Chronology.seen rs := by
  obtain ⟨_,_,h⟩ := full_iff.mp f
  intro same
  exact miss (ReleaseDebits.represented sc g rs _ same (debited pos h).2.2)

/-! ## Discharge the geometry of unlabelled draws

Compare the complete source preimage, not just a seed, digest, winner,
or width. Even at an interrupted prefix this can be run per occurrence.
It does not choose a start among equal preimages. Every matching item
has the proved geometry at this key in the installed model.
-/

def checkedRead (x : Record) : Bool :=
  ReadCheck.request x.read.key x.read.args.request &&
    (ReadCheck.args x.read.args && ReadCheck.reading x.read.args x.read.reading)

def supported (items : List Item) (x : Record) : Bool :=
  items.any fun y => decide (x.read.args.src.message = y.use.launch.src.message)

def resolved (items : List Item) (x : Record) : Bool :=
  checkedRead x && supported items x

def linked (items : List Item) (x : Record) : Bool := full x && resolved items x

def pending (items : List Item) (x : Record) : Bool := full x && !resolved items x

theorem checked_iff :
    checkedRead r = true ↔ r.read.key = r.read.args.request ∧ r.read.args.Valid ∧
      HashRead.Reading.Checked r.read.args r.read.reading := by
  rw [checkedRead,Bool.and_eq_true,Bool.and_eq_true,ReadCheck.request_iff,
    ReadCheck.args_iff,ReadCheck.reading_iff]

theorem supported_iff :
    supported es r = true ↔ ∃ y ∈ es, r.read.args.src.message = y.use.launch.src.message := by
  simp only [supported,List.any_eq_true,decide_eq_true_eq]

theorem local_geometry (i : Selection W) (p : Program S Z Words)
    (ok : MemoryLabels.run d rs = some o) {y : Item} (hy : y ∈ o.entries)
    (mem : memory r = true) (good : checkedRead r = true)
    (src : r.read.args.src.message = y.use.launch.src.message) :
    MemoryAttachment.Tested (MemoryAttachment.model i p o.entries) y r := by
  have book := (MemoryLabels.decoded ok).book
  obtain ⟨req,valid,words⟩ := checked_iff.mp good
  have seed : r.read.args.src.seed = y.use.launch.src.seed :=
    congrArg Blake.hashes.hash src
  have slot : r.read.args.src.slot = .memory := by
    change r.read.args.src.isMemory = true at mem
    cases h : r.read.args.src with
    | memory => rfl
    | lookup => rw [h,HashRead.Source.isMemory] at mem; contradiction
  have att := MemoryAttachment.at_key i p book hy
    (Statement.packedNonce r.read.args.lo r.read.args.hi)
  refine MemoryAttachment.tested i p book hy r ⟨valid,words,req,?_⟩ src
  rw [req,(HashRead.encoding valid).1,seed,← MemoryAttachment.key_limbs y,att.action,slot]
  exact (NativeMemoryTrials.charge _).1

theorem resolved_iff (i : Selection W) (p : Program S Z Words)
    (ok : MemoryLabels.run d rs = some o) (mem : memory r = true) :
    resolved o.entries r = true ↔
      ∃ y ∈ o.entries, MemoryAttachment.Tested (MemoryAttachment.model i p o.entries) y r := by
  rw [resolved,Bool.and_eq_true,supported_iff]
  constructor
  · rintro ⟨good,y,hy,src⟩
    exact ⟨y,hy,local_geometry i p ok hy mem good src⟩
  · rintro ⟨y,hy,test⟩
    have msg := (MemoryAttachment.recovered (MemoryLabels.decoded ok).book hy).2.2.2.2.1
    exact ⟨checked_iff.mpr ⟨test.valid.request,test.valid.args,test.valid.words⟩,
      y,hy,test.source.trans msg.symm⟩

theorem linked_iff (i : Selection W) (p : Program S Z Words)
    (ok : MemoryLabels.run d rs = some o) :
    k ∈ positions (linked o.entries) rs ↔
      ∃ x, rs[k]? = some x ∧ full x = true ∧
        o.rows[k]? = some (none,x) ∧ k ∈ MemoryAttachment.outside o.rows ∧
        ∃ y ∈ o.entries, MemoryAttachment.Tested (MemoryAttachment.model i p o.entries) y x := by
  rw [position_iff]
  constructor
  · rintro ⟨x,pos,h⟩
    obtain ⟨f,yes⟩ := Bool.and_eq_true_iff.mp h
    have pair := (no_issue ok pos (Or.inr f)).2
    exact ⟨x,pos,f,pair.1,pair.2,(resolved_iff i p ok (full_iff.mp f).1).mp yes⟩
  · rintro ⟨x,pos,f,_,_,tested⟩
    exact ⟨x,pos,Bool.and_eq_true_iff.mpr
      ⟨f,(resolved_iff i p ok (full_iff.mp f).1).mpr tested⟩⟩

/-- After the original audit the only missing geometry evidence for a
full memory row is a checked entry with that literal source. Physical
identity with a launch is a separate obligation even on a match. -/
theorem pending_iff {i : Selection W} {p : Program S Z A}
    (audit : GuestPublication.auditAt i p rs = true) (pos : rs[k]? = some r) :
    pending es r = true ↔ full r = true ∧
      ∀ y ∈ es, r.read.args.src.message ≠ y.use.launch.src.message := by
  rw [GuestPublication.audit_exact] at audit
  have v := ((ReadCheck.audit_iff _ _ _).mp audit).2.1 r (List.mem_of_getElem? pos)
  have good : checkedRead r = true := checked_iff.mpr ⟨v.request,v.args,v.words⟩
  rw [pending,Bool.and_eq_true,resolved,good,Bool.true_and,Bool.not_eq_true',
    Bool.eq_false_iff,Ne,supported_iff]
  constructor
  · rintro ⟨f,no⟩
    exact ⟨f,fun y hy eq => no ⟨y,hy,eq⟩⟩
  · rintro ⟨f,miss⟩
    exact ⟨f,fun ⟨y,hy,eq⟩ => miss y hy eq⟩

theorem split_full (items : List Item) (log : Journal) :
    log.countP (pending items) + log.countP (linked items) = log.countP full := by
  induction log with
  | nil => rfl
  | cons x xs ih =>
    cases a : full x <;> cases b : resolved items x <;>
      simp only [List.countP_cons,pending,linked,a,b,Bool.not_true,Bool.not_false,
        Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte] at ih ⊢ <;> omega

def outstanding (out : MemoryLabels.Output) (log : Journal) : Nat :=
  gaps out log + log.countP verification + log.countP crossed +
    log.countP (pending out.entries)

theorem refine_count (ok : MemoryLabels.run d rs = some o) :
    outstanding o rs + rs.countP (linked o.entries) =
      MemoryLabels.remainder o.capture o.entries rs := by
  rw [remainder ok,outstanding]
  have h := split_full o.entries rs
  omega

/-- This diagnostic refines only the original outside term. A missing
or malformed export leaves the entire journal memory count outstanding.
A malformed read cannot earn a new geometry witness. -/
def refineSplit (log : Journal) (input : Option MemoryLabels.Export) : Nat × Nat :=
  match input.bind (fun x => MemoryLabels.run x log) with
  | none => (log.countP memory,0)
  | some out => (outstanding out log,log.countP (linked out.entries))

theorem refine_eq (log : Journal) (input : Option MemoryLabels.Export) :
    (refineSplit log input).1 + (refineSplit log input).2 =
      (MemoryLabels.splitCount log input).1 := by
  unfold refineSplit MemoryLabels.splitCount
  cases h : input.bind (fun x => MemoryLabels.run x log) with
  | none => rfl
  | some out =>
    obtain ⟨x,_,run⟩ := Option.bind_eq_some_iff.mp h
    exact refine_count run

theorem population (cs : Finset C) (obs : C → Evidence D)
    (input : C → Option MemoryLabels.Export) :
    (∑ c ∈ cs, (refineSplit (obs c).journal (input c)).1) +
    (∑ c ∈ cs, (refineSplit (obs c).journal (input c)).2) +
    (∑ c ∈ cs, (MemoryLabels.splitCount (obs c).journal (input c)).2) =
    ∑ c ∈ cs, (obs c).journal.countP memory := by
  rw [← MemoryLabels.population cs obs input]
  apply congrArg (fun n : Nat => n +
    ∑ c ∈ cs, (MemoryLabels.splitCount (obs c).journal (input c)).2)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => refine_eq _ _)

/-! ## Registered terminal memory call

Use release = true. The reader, transcript, starts and suffix are the
inputs of the existing cursor validator. The event file must decode
to the very events used by the label recovery. Its observation bytes
are d.wire. No guessed journal position or caller-supplied memory row.
-/

structure Files where
  reader : ByteArray
  steps : ByteArray
  starts : ByteArray
  suffix : ByteArray
  events : ByteArray

open CursorEvidence (Recording)

def decode (buf : V33.Guest.Buf) (files : ReleaseStream.Files) (f : Files)
    (x : MemoryLabels.Export) (log : Journal) :
    Option (MemoryLabels.Output × Recording) := do
  let out ← MemoryLabels.run x log
  let z ← CursorEvidence.validate true buf files f.reader f.steps f.starts f.suffix
  if EventWire.decodeFile f.events = some out.capture.events ∧
      SuffixProjection.attach out.capture z = true then some (out,z)
  else none

variable {buf : V33.Guest.Buf} {files : ReleaseStream.Files} {f : Files} {z : Recording}

theorem decoded (ok : decode buf files f d rs = some (o,z)) :
    MemoryLabels.run d rs = some o ∧
    CursorEvidence.validate true buf files f.reader f.steps f.starts f.suffix = some z ∧
    EventWire.decodeFile f.events = some o.capture.events ∧
    SuffixProjection.attach o.capture z = true := by
  unfold decode at ok
  obtain ⟨x,log,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,cert,a⟩ := Option.bind_eq_some_iff.mp h
  split at a
  · rename_i tests
    cases Option.some.inj a
    exact ⟨log,cert,tests⟩
  · contradiction

def stream (a : Recording) := a.terminal.cert.report.a.stream

/-- The literal memory branch of ArchiveReader.source, for projections
of its discriminator and complete preimage. -/
def source (w : Words) : HashRead.Source :=
  .memory (w.take 271) 1
    ([128] ++ (w.drop 271).take 2 ++ List.replicate 13 0 ++ (w.drop 401).take 128)
    ((w.drop 186274).take 128)

theorem source_eq (w : Words) : ArchiveReader.source w "memory" = some (source w) := rfl

def launch (a : Recording) := VerifierReads.launch (source (stream a)) a.memory.row

theorem reader_root {w : Words} {reader steps : ByteArray}
    {as : List TranscriptSteps.Action} {last : Words}
    {entries : List VerifierReads.Entry} {m : VerifierReads.Entry}
    (read : ArchiveReader.decode reader = some (entries,m))
    (stepsOK : TranscriptSteps.check w reader steps = some (as,last)) :
    ∃ lo hi sample, w[w.length-66]? = some lo ∧ w[w.length-66+1]? = some hi ∧
      ArchiveReader.checkEntry (source w) w (UInt64.ofNat (Statement.packedNonce lo hi)) m =
        some sample := by
  have len := (ArchiveReader.wire_exact read).1
  have atEnd : (entries ++ [m])[67]? = some m := by
    rw [List.getElem?_append_right len.le,len,Nat.sub_self]
    rfl
  simp only [TranscriptSteps.check,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some] at stepsOK
  obtain ⟨⟨ys,b⟩,file,_,_,_,_,_,_,⟨size,origins,_⟩,_⟩ := stepsOK
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (file.symm.trans read))
  have lo := List.getElem?_eq_getElem (show w.length-66 < w.length by omega)
  have hi := List.getElem?_eq_getElem (show w.length-66+1 < w.length by omega)
  have loc : ArchiveReader.location w "memory" = some (67,w.length-66) := rfl
  unfold TranscriptSteps.roots at origins
  have hit := List.all_eq_true.mp origins "memory" (by simp)
  simp only [Id.run,pure,loc,source_eq,atEnd,lo,hi] at hit
  obtain ⟨sample,got⟩ := Option.isSome_iff_exists.mp hit
  exact ⟨_,_,sample,lo,hi,got⟩

/-- Recover the exact verifier call from the registered stream, down to
the original two nonce words, the 42 reduced words and the LE32 reader
tail. This is a reader projection, with no claim that the journal
contains either possible view of the call. -/
theorem registered_reader (ok : decode buf files f d rs = some (o,z)) :
    ReleaseStream.release buf files = some z.terminal.cert.report ∧
    ArchiveReader.decode f.reader = some (z.entries,z.memory) ∧
    z.entries.length = 67 ∧ z.memory.first = 6 ∧ z.memory.rest = [] ∧
    z.memory.row.passed = true ∧
    ∃ lo hi a, (stream z)[(stream z).length-66]? = some lo ∧
      (stream z)[(stream z).length-66+1]? = some hi ∧
      FinalizeRead.Rechecked (launch z) (UInt64.ofNat (Statement.packedNonce lo hi))
        z.memory.row ∧
      VerifierReads.capture (source (stream z)) (UInt64.ofNat (Statement.packedNonce lo hi))
        z.memory.row (NC4.Sparse.bytesOf (z.memory.body true)) = some a ∧
      externalWords ((stream z).take 271) = a.reduced ∧
      ArchiveReader.bytes f.reader = NC4.Sparse.bytesOf
        (z.entries.flatMap (fun x => x.words false) ++
          (0 :: z.memory.row.words ++ VerifierReads.nextWords a.padded)) := by
  have cert := (decoded ok).2.1
  obtain ⟨t,suffix,_⟩ := CursorEvidence.accepted cert
  have step := (TranscriptCertificate.accepted (TerminalChecks.accepted t).1).2
  have read := (SuffixWire.checked suffix).2.2.1
  have audit := ArchiveReader.decoded read
  obtain ⟨len,_,six,empty,_,all⟩ := VerifierReads.accounted audit
  have pass := (all z.memory (by simp)).2.1
  obtain ⟨lo,hi,a,left,right,hit⟩ := reader_root read step
  obtain ⟨got,n,stored⟩ := ArchiveReader.checked hit
  refine ⟨CursorEvidence.identity cert,read,len,six,empty,pass,lo,hi,a,left,right,
    (VerifierReads.sample_iff.mp got).1,?_,stored rfl,?_⟩
  · exact VerifierReads.observed n got
  · exact ReaderReplay.suffix (l := launch z) audit rfl got

/-- One event and its two independently framed observation records.
All 43 iterator observations come from the same checked interleaving.
The first 67 checks need not be memory jobs. -/
theorem wire (ok : decode buf files f d rs = some (o,z)) :
    let j := o.capture.events.length - 68 + 67
    let t := o.capture.obs.length - 136 + 2 * 67
    let a := z.memory.row
    EventWire.checkPair (ArchiveReader.bytes f.starts) (ArchiveReader.bytes f.events) =
      some (o.capture.starts,o.capture.events) ∧
    d.events[j]? = some (.verification (List.ofFn a.seed) a.nonce a.bits.toNat) ∧
    ObservationWire.At d.wire t (.event j) ∧
    ObservationWire.At d.wire (t+1) (.digest j (List.ofFn a.output)) ∧
    ∀ (q : Nat) (hq : q < 43),
      (z.terminal.cert.actions.filterMap SuffixWire.retain)[ChallengeReads.atEntry z.entries + 1 + q]? =
      some (.iter (BitVec.ofNat 32 (q%8)) (List.ofFn (a.blocks 5 ⟨q/8,by omega⟩))) := by
  intro j t a
  obtain ⟨run,cert,events,join⟩ := decoded ok
  have log := MemoryLabels.decoded run
  change EventWire.decode (ArchiveReader.bytes f.events) = some o.capture.events at events
  have pair := ((SuffixProjection.attach_iff cert).mp join).2
  obtain ⟨⟨atE,atT,atD⟩,iters⟩ := (ChallengeReads.recorded cert join).2
  rw [← log.events]
  refine ⟨EventWire.checkPair_iff.mpr ⟨EventWire.decode_iff.mp events,pair⟩,
    atE,(ObservationWire.at_iff log.wire).mpr atT,(ObservationWire.at_iff log.wire).mpr atD,?_⟩
  intro q hq
  have read := (registered_reader ok).2.1
  have valid := (VerifierReads.accounted (ArchiveReader.decoded read)).2.2.2.2.2
  have root := (valid z.memory (by simp)).2.2.1
  rw [iters q hq,← ChallengeReads.concrete z.memory root,FinalizeRead.Row.blocks]

/-! ## Compare the two recordings

The selector inspects the source message and nonce. A read must pass
its own local checks. We derive all digest equalities, including the
unused lanes. Neither a digest match nor existence of a journal match
is a decoder premise. A terminal verifier can be absent from a journal.
-/

def terminalKey (a : Recording) : Blocks.Request :=
  (a.memory.row.args (launch a)).request

def sameInput (a : Recording) (x : Record) : Bool :=
  decide (x.read.args.src.message = (source (stream a)).message ∧
    x.read.args.nonce = a.memory.row.nonce)

def candidate (a : Recording) (x : Record) : Bool := checkedRead x && sameInput a x

def terminalFull (a : Recording) (x : Record) : Bool := full x && candidate a x

def otherFull (a : Recording) (x : Record) : Bool := full x && !candidate a x

def terminalVerify (a : Recording) (x : Record) : Bool := verification x && candidate a x

def otherVerify (a : Recording) (x : Record) : Bool := verification x && !candidate a x

theorem input_eq (ok : decode buf files f d rs = some (o,z)) (mem : memory r = true)
    (hit : candidate z r = true) :
    let a := z.memory.row.args (launch z)
    r.read.key = terminalKey z ∧ r.read.args.root = a.root ∧
      r.read.args.bits = z.memory.row.bits.toNat ∧
      r.read.args.src.message = (source (stream z)).message := by
  intro a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rc,_⟩ := registered_reader ok
  obtain ⟨checked,same⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨req,v,_⟩ := checked_iff.mp checked
  obtain ⟨src,n⟩ := of_decide_eq_true same
  have seed : r.read.args.src.seed = a.src.seed := congrArg Blake.hashes.hash src
  have args : a.Valid := rc.args
  have key : r.read.args.request = a.request := by
    unfold HashRead.Args.request
    have nonce : r.read.args.nonce = a.nonce := n
    rw [v.seed,args.seed,seed,nonce]
  have msg := (HashRead.encoding v).2.1
  rw [key,(HashRead.encoding args).2.1] at msg
  have width : r.read.args.src.width = a.src.width := by
    change r.read.args.src.isMemory = true at mem
    cases h : r.read.args.src with
    | memory => rfl
    | lookup => rw [h,HashRead.Source.isMemory] at mem; contradiction
  exact ⟨req.trans key,congrArg Blake.hashes.hash msg.symm,
    v.width.trans (width.trans args.width.symm),src⟩

theorem verify_at (ok : decode buf files f d rs = some (o,z))
    (pos : rs[k]? = some r) (hit : terminalVerify z r = true) :
    o.rows[k]? = some (none,r) ∧ k ∈ MemoryAttachment.outside o.rows ∧
    r.read.key = terminalKey z ∧ r.read.reading = z.memory.row.verify ∧
    ReleaseDebits.readCode r.read.pair = none := by
  obtain ⟨v,matchInput⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨mem,b,pass,eq⟩ := verification_iff.mp v
  obtain ⟨key,root,bits,_⟩ := input_eq ok mem matchInput
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rc,_⟩ := registered_reader ok
  have words := (checked_iff.mp (Bool.and_eq_true_iff.mp matchInput).1).2.2
  rw [eq,HashRead.Reading.Checked] at words
  have digest : b = z.memory.row.output := by
    rw [words.1,root]
    exact rc.verify.1.symm
  have none := (no_issue (decoded ok).1 pos (Or.inl v)).2
  refine ⟨none.1,none.2,key,?_,word_only v⟩
  rw [eq,words.2,digest,bits,FinalizeRead.Row.verify,FinalizeRead.Row.passed]

theorem full_at (ok : decode buf files f d rs = some (o,z))
    (pos : rs[k]? = some r) (hit : terminalFull z r = true) :
    o.rows[k]? = some (none,r) ∧ k ∈ MemoryAttachment.outside o.rows ∧
    r.read.key = terminalKey z ∧ r.read.reading = .memory (z.memory.row.blocks 5) ∧
    cell (terminalKey z) (z.memory.row.blocks 5) ∈ codes rs ∧
    cell (terminalKey z) (z.memory.row.blocks 5) ∈ ReleaseDebits.names rs ∧
    ReleaseDebits.exposes rs (terminalKey z) := by
  obtain ⟨draw,matchInput⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨mem,b,eq⟩ := full_iff.mp draw
  obtain ⟨key,root,_⟩ := input_eq ok mem matchInput
  obtain ⟨_,_,_,_,_,pass,_,_,_,_,_,rc,_⟩ := registered_reader ok
  obtain ⟨_,valid,words⟩ := checked_iff.mp (Bool.and_eq_true_iff.mp matchInput).1
  rw [eq,HashRead.Reading.Checked] at words
  have truth := rc.projection.1
  rw [FinalizeRead.Row.project,ite_eq_left pass,
    ite_eq_left (show (launch z).src.isMemory = true from rfl),HashRead.Reading.Checked] at truth
  have blocks : b = z.memory.row.blocks 5 := by
    funext j
    rw [HashRead.chain_words valid words.2 j,HashRead.chain_words rc.args truth.2 j,
      ← (HashRead.encoding valid).2.2.2,← (HashRead.encoding rc.args).2.2.2,root]
  rw [blocks] at eq
  have none := (no_issue (decoded ok).1 pos (Or.inr draw)).2
  have debit := debited pos eq
  rw [key] at debit
  exact ⟨none.1,none.2,key,eq,debit⟩

theorem terminal_count (a : Recording) (log : Journal) :
    log.countP (otherFull a) + log.countP (terminalFull a) = log.countP full := by
  induction log with
  | nil => rfl
  | cons x xs ih =>
    cases h : full x <;> cases v : candidate a x <;>
      simp only [List.countP_cons,otherFull,terminalFull,h,v,Bool.not_true,Bool.not_false,
        Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte] at ih ⊢ <;> omega

/-- Decide from the independent book whether a terminal match also has
a factor projection. Shared preimages do not allow deleting any visit. -/
def inBook (items : List Item) (a : Recording) : Bool :=
  items.any fun y => decide ((source (stream a)).message = y.use.launch.src.message)

theorem terminal_geometry (i : Selection W) (p : Program S Z Words)
    (ok : decode buf files f d rs = some (o,z))
    (pos : rs[k]? = some r) (hit : terminalFull z r = true) :
    (pending o.entries r = true ↔ inBook o.entries z = false) ∧
    (inBook o.entries z = true ↔
      ∃ y ∈ o.entries, MemoryAttachment.Tested (MemoryAttachment.model i p o.entries) y r ∧
        MemoryAttachment.Attached (MemoryAttachment.model i p o.entries) y (terminalKey z)
          (Statement.packedNonce r.read.args.lo r.read.args.hi)) := by
  obtain ⟨draw,matchInput⟩ := Bool.and_eq_true_iff.mp hit
  have mem := (full_iff.mp draw).1
  have msg := (input_eq ok mem matchInput).2.2.2
  have key := (full_at ok pos hit).2.2.1
  have same : resolved o.entries r = inBook o.entries z := by
    rw [resolved,(Bool.and_eq_true_iff.mp matchInput).1,Bool.true_and,supported,msg,inBook]
  rw [pending,draw,Bool.true_and,same,Bool.not_eq_true']
  refine ⟨Iff.rfl,?_⟩
  rw [← same,resolved_iff i p (decoded ok).1 mem]
  constructor
  · rintro ⟨y,hy,test⟩
    refine ⟨y,hy,test,?_⟩
    rw [← key]
    exact test.attached
  · rintro ⟨y,hy,test,_⟩
    exact ⟨y,hy,test⟩

/-! ## The registered return and the independent invoice

Take the buffer from the original program and the files from the
actual capture. Failure of this stronger comparison has no effect
on the old success decision, the population, or the original invoice.
-/

def inspect (i : Selection W) (p : Program S Z A) (ev : Evidence D)
    (x : MemoryLabels.Export) (data : Files) := do
  let a ← ev.capture
  let _ ← GuestPublication.returnAt i p ev.journal ev.provider a
  decode (FixedInputs.finish i p (Chronology.seen ev.journal)).wire a.files data x ev.journal

variable {i : Selection W} {p : Program S Z A} {ev : Evidence D}

theorem inspected (ok : inspect i p ev d f = some (o,z)) :
    ∃ a v, ev.capture = some a ∧
      BudgetProjection.verify i p ev.journal ev.provider a = some v ∧
      decode (FixedInputs.finish i p (Chronology.seen ev.journal)).wire a.files f d ev.journal =
        some (o,z) ∧
      v.2.2 = z.terminal.cert.report ∧
      ReleaseIndependent.checkedDump i p ev = some a.files.registers := by
  unfold inspect at ok
  obtain ⟨a,present,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,returned,dec⟩ := Option.bind_eq_some_iff.mp rest
  have check : BudgetProjection.verify i p ev.journal ev.provider a = some v := by
    rw [BudgetProjection.verify_eq,← GuestPublication.return_exact]
    exact returned
  have reg := BudgetProjection.registered check
  have same := Option.some.inj (reg.symm.trans (registered_reader dec).1)
  refine ⟨a,v,present,check,dec,same,?_⟩
  rw [ReleaseIndependent.checkedDump,present,Option.bind_some,returned,Option.map_some]

theorem audited (ok : inspect i p ev d f = some (o,z)) :
    MemoryLabels.run d ev.journal = some o ∧
      GuestPublication.auditAt i p ev.journal = true ∧
      Chronology.seen ev.journal = fixed (FixedInputs.stopped i p) := by
  obtain ⟨_,⟨ticket,hist,report⟩,_,check,dec,_⟩ := inspected ok
  have h := (BudgetProjection.checked check).1
  refine ⟨(decoded dec).1,?_,FixedInputs.captured_stop i p
    (HistoryRead.capture (bits := 32) le_rfl (fun _ => 0) h)⟩
  rw [GuestPublication.audit_exact]
  exact (HistoryRead.checks h).1

/-- The original scan has already checked the recorded responses. At
each occurrence only constructor, source and nonce remain to compare. -/
theorem select_reader (ok : inspect i p ev d f = some (o,z)) (pos : ev.journal[k]? = some r) :
    terminalFull z r = (full r && sameInput z r) ∧
    otherFull z r = (full r && !sameInput z r) ∧
    terminalVerify z r = (verification r && sameInput z r) := by
  have audit := (audited ok).2.1
  rw [GuestPublication.audit_exact] at audit
  have v := ((ReadCheck.audit_iff _ _ _).mp audit).2.1 r (List.mem_of_getElem? pos)
  have good : checkedRead r = true := checked_iff.mpr ⟨v.request,v.args,v.words⟩
  unfold terminalFull otherFull terminalVerify candidate
  rw [good,Bool.true_and]
  exact ⟨rfl,rfl,rfl⟩

/-- Recover the word-only positions in the original journal. Each
compatible position has the registered digest and assertion bit. No
choice of a unique occurrence is required, even with repeated words. -/
theorem verification_positions (ok : inspect i p ev d f = some (o,z)) :
    k ∈ positions (terminalVerify z) ev.journal ↔
      ∃ x, ev.journal[k]? = some x ∧ memory x = true ∧
        x.read.args.src.message = (source (stream z)).message ∧
        x.read.args.nonce = z.memory.row.nonce ∧
        x.read.key = terminalKey z ∧ x.read.reading = z.memory.row.verify ∧
        ReleaseDebits.readCode x.read.pair = none ∧
        o.rows[k]? = some (none,x) ∧ k ∈ MemoryAttachment.outside o.rows := by
  rw [position_iff]
  constructor
  · rintro ⟨x,pos,hit⟩
    obtain ⟨_,_,_,_,dec,_⟩ := inspected ok
    obtain ⟨row,out,key,words,empty⟩ := verify_at dec pos hit
    obtain ⟨v,matchInput⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨msg,n⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp matchInput).2
    exact ⟨x,pos,(verification_iff.mp v).1,msg,n,key,words,empty,row,out⟩
  · rintro ⟨x,pos,mem,msg,n,_,words,_⟩
    refine ⟨x,pos,?_⟩
    rw [(select_reader ok pos).2.2,Bool.and_eq_true,sameInput,decide_eq_true_eq]
    exact ⟨verification_iff.mpr ⟨mem,z.memory.row.output,z.memory.row.passed,words⟩,msg,n⟩

/-- A failed assertion is counted even on a journal with a registered
return. It cannot be the passing terminal call. -/
theorem rejected (ok : inspect i p ev d f = some (o,z))
    (pos : ev.journal[k]? = some r) (mem : memory r = true)
    {b : HashRead.Block} (bad : r.read.reading = .verify b false) :
    k ∈ positions (otherVerify z) ev.journal ∧
      k ∈ MemoryAttachment.outside o.rows ∧ ReleaseDebits.readCode r.read.pair = none := by
  have v : verification r = true := verification_iff.mpr ⟨mem,b,false,bad⟩
  obtain ⟨_,_,_,_,dec,_⟩ := inspected ok
  have no : candidate z r = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have call := (verify_at dec pos (Bool.and_eq_true_iff.mpr ⟨v,hit⟩)).2.2.2.1
    have pass := (registered_reader dec).2.2.2.2.2.1
    rw [bad,FinalizeRead.Row.verify,pass] at call
    cases call
  refine ⟨position_iff.mpr ⟨r,pos,?_⟩,
    (no_issue (decoded dec).1 pos (Or.inl v)).2.2,word_only v⟩
  simp only [otherVerify,v,no,Bool.not_false,Bool.true_and]

theorem verification_count (ok : inspect i p ev d f = some (o,z)) :
    let log := ev.journal
    let other := (positions (otherVerify z) log).length
    let matching := (positions (terminalVerify z) log).length
    other + matching = (positions verification log).length ∧
    MemoryLabels.remainder o.capture o.entries log =
      gaps o log + (other + matching) + (codes log).length := by
  intro log other matching
  have splitCount (xs : Journal) :
      xs.countP (otherVerify z) + xs.countP (terminalVerify z) = xs.countP verification := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : verification x <;> cases v : candidate z x <;>
        simp only [List.countP_cons,otherVerify,terminalVerify,h,v,Bool.not_true,Bool.not_false,
          Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte] at ih ⊢ <;> omega
  have eq : other + matching = (positions verification log).length := by
    unfold other matching
    rw [length_positions,length_positions,length_positions,splitCount]
  obtain ⟨run,audit,_⟩ := audited ok
  refine ⟨eq,?_⟩
  rw [eq]
  exact (counted run audit).2.1

/-- Every occurrence of the reader input passes the local value check
on an audited log. The result enumerates exactly the compatible full
positions, without an existential selection of a preferred occurrence. -/
theorem candidates_iff (ok : inspect i p ev d f = some (o,z)) :
    k ∈ positions (terminalFull z) ev.journal ↔
    ∃ x, ev.journal[k]? = some x ∧ memory x = true ∧
      x.read.args.src.message = (source (stream z)).message ∧
      x.read.args.nonce = z.memory.row.nonce ∧
      x.read.key = terminalKey z ∧ x.read.reading = .memory (z.memory.row.blocks 5) ∧
      o.rows[k]? = some (none,x) ∧ k ∈ MemoryAttachment.outside o.rows := by
  rw [position_iff]
  constructor
  · rintro ⟨x,pos,hit⟩
    obtain ⟨_,_,_,_,dec,_⟩ := inspected ok
    obtain ⟨row,out,key,blocks,_⟩ := full_at dec pos hit
    obtain ⟨draw,matchInput⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨msg,n⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp matchInput).2
    exact ⟨x,pos,(full_iff.mp draw).1,msg,n,key,blocks,row,out⟩
  · rintro ⟨x,pos,mem,msg,n,_,blocks,_⟩
    refine ⟨x,pos,?_⟩
    rw [(select_reader ok pos).1,Bool.and_eq_true,sameInput,decide_eq_true_eq]
    exact ⟨full_iff.mpr ⟨mem,_,blocks⟩,msg,n⟩

/-- The registered reader splits the very list counted independently
by ReleaseDebits. A journal with no corresponding terminal input gives
zero terminal occurrences. Every other full occurrence stays explicit. -/
theorem registered (ok : inspect i p ev d f = some (o,z)) :
    let log := ev.journal
    let n := log.countP (terminalFull z)
    let left := log.countP (otherFull z)
    left + n = (codes log).length ∧
    log.countP (pending o.entries) + log.countP (linked o.entries) = (codes log).length ∧
    (MemoryAttachment.outside o.rows).length =
      gaps o log + log.countP verification + left + n ∧
    gaps o log + log.countP verification + left + n + MemoryLabels.total o.capture o.entries =
      log.countP memory ∧
    ReleaseDebits.journalCost log = CPU.allowance CPU.workers
      z.terminal.cert.report.components z.terminal.cert.report.components
      (z.terminal.cert.report.rounds + 3) := by
  intro log n left
  obtain ⟨run,audit,_⟩ := audited ok
  have h := MemoryLabels.decoded run
  obtain ⟨count,eq,all⟩ := counted run audit
  rw [length_positions] at count
  rw [length_positions,MemoryLabels.remainder_eq h.book h.labels] at eq
  have matchCount : left + n = (codes log).length := (terminal_count z log).trans count
  have cost : ReleaseDebits.journalCost log = CPU.allowance CPU.workers
      z.terminal.cert.report.components z.terminal.cert.report.components
      (z.terminal.cert.report.rounds + 3) := by
    obtain ⟨_,_,_,check,_,same,_⟩ := inspected ok
    have value := (ReleaseDebits.verified_cost check).2.1
    rw [same] at value
    exact value
  have hole : (MemoryAttachment.outside o.rows).length =
      gaps o log + log.countP verification + left + n := by
    rw [Nat.add_assoc _ left n,matchCount]
    exact eq
  exact ⟨matchCount,(split_full o.entries log).trans count,hole,
    by rw [← hole]; exact all,cost⟩

/-- The registered bill uses paid names, even if many compatible
positions yield the same name. No coverage of the transfer channel
is inferred from the release. -/
theorem invoice (family : Family C T W S Z A) (obs : C → Evidence D) (c : C)
    (bits : Nat) (fallback : Adapter.Reader) (width : 32 ≤ bits)
    (ok : inspect (family.selected c) (family.program c) (obs c) d f = some (o,z)) :
    let b := ReleaseDebits.perCoin family obs bits fallback c
    let u := cell (terminalKey z) (z.memory.row.blocks 5)
    BudgetProjection.replay family obs c = some z.terminal.cert.report.pair ∧
    b.extra = ReleaseDebits.names (obs c).journal ∧
    b.boundary = ReleaseDebits.names (obs c).journal ∧ b.transfer = ∅ ∧
    ∀ j ∈ positions (terminalFull z) (obs c).journal, u ∈ b.extra ∧ u ∈ b.boundary := by
  intro b u
  obtain ⟨a,v,present,check,dec,same,_⟩ := inspected ok
  have live : BudgetProjection.replay family obs c = some z.terminal.cert.report.pair := by
    rw [BudgetProjection.replay,BudgetProjection.replayed,BudgetProjection.acceptedBytes,
      present,Option.bind_some,check,Option.map_some,Option.bind_some,← same]
    exact (BudgetProjection.operational check).1.2.2.2.2.2.2.2
  have enabled : BudgetProjection.replay family obs c ≠ none := by
    intro h
    rw [live] at h
    contradiction
  obtain ⟨active,pass⟩ := ReleaseDebits.replay_flags family obs c bits fallback width enabled
  have extra : b.extra = ReleaseDebits.names (obs c).journal := rfl
  have boundary : b.boundary = ReleaseDebits.names (obs c).journal := by
    simp [b,ReleaseDebits.perCoin,ReleaseDebits.bill,active]
  have off : b.transfer = ∅ := by
    simp [b,ReleaseDebits.perCoin,ReleaseDebits.bill,active,pass]
  refine ⟨live,extra,boundary,off,?_⟩
  intro j hj
  obtain ⟨x,pos,hit⟩ := position_iff.mp hj
  have name := (full_at dec pos hit).2.2.2.2.2.1
  rw [extra,boundary]
  exact ⟨name,name⟩

/-- Missing physical inputs, failed returns and malformed files never
certify a terminal draw. This split is on the independent memory-coded
rows, even if the unaudited journal has inconsistent source tags.
The population theorem above separately retains all source positions. -/
def readerSplit (i : Selection W) (p : Program S Z A) (ev : Evidence D)
    (input : Option (MemoryLabels.Export × Files)) : Nat × Nat :=
  match input.bind (fun x => inspect i p ev x.1 x.2) with
  | none => ((codes ev.journal).length,0)
  | some (_,a) => (ev.journal.countP (otherFull a),ev.journal.countP (terminalFull a))

theorem reader_split (i : Selection W) (p : Program S Z A) (ev : Evidence D)
    (input : Option (MemoryLabels.Export × Files)) :
    (readerSplit i p ev input).1 + (readerSplit i p ev input).2 =
      (codes ev.journal).length := by
  unfold readerSplit
  cases h : input.bind (fun x => inspect i p ev x.1 x.2) with
  | none => rfl
  | some pair =>
    obtain ⟨out,a⟩ := pair
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp h
    exact (registered ok).1

theorem reader_population (family : Family C T W S Z A) (cs : Finset C)
    (obs : C → Evidence D) (input : C → Option (MemoryLabels.Export × Files)) :
    ReleaseDebits.total cs obs (fun c x =>
      (readerSplit (family.selected c) (family.program c) x (input c)).1) +
    ReleaseDebits.total cs obs (fun c x =>
      (readerSplit (family.selected c) (family.program c) x (input c)).2) =
    ReleaseDebits.total cs obs (fun _ x => (codes x.journal).length) := by
  unfold ReleaseDebits.total
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => reader_split _ _ _ _)

/-- At a stopped attempt, the original reservation ledger remains
independent of reader and geometry matching, even on mismatched traces.
No release reader or successful validation is needed for this branch. -/
theorem interrupted (family : Family C T W S Z A) (c : C) (x : HistoryRead.Observation D)
    (present : ev.capture = some x) {quota : CPU.Quota} {attempt : CPU.Reservation.Attempt D}
    (replay : CPU.Reservation.replay quota x.used x.attempts = true)
    (mem : attempt ∈ x.attempts) (claim : attempt.claimed = true)
    (stop : attempt.output = none) (input : Option MemoryLabels.Export) :
    CPU.Reservation.returned x.attempts = [] ∧
    (x.attempts.map ReleaseDebits.attemptCost).sum ≤ ReleaseDebits.work family c ev ∧
    (refineSplit ev.journal input).1 + (refineSplit ev.journal input).2 +
      (MemoryLabels.splitCount ev.journal input).2 = ev.journal.countP memory := by
  rw [refine_eq,MemoryLabels.split_eq]
  exact ⟨(CPU.Reservation.interrupted replay mem claim stop).2,
    ReleaseDebits.attempts_le family c ev x present,rfl⟩

/-! ## An earlier issue is a separate question

A full read has no Probe label of its own. We can also determine whether
*any* earlier memory probe in this capture has its request and literal
source. This test uses the strict prefix, including unowned issues.
An earlier equal input is no proof of causal origin. When no match exists,
provenance must come from the verifier or an earlier capture.
-/

def earlier (pre : Journal) (x : Record) : Bool :=
  pre.any fun v => (probe v).isSome &&
    (ReadCheck.request v.read.key x.read.key &&
      decide (v.read.args.src.message = x.read.args.src.message))

theorem earlier_iff {pre post : Journal}
    (ok : MemoryLabels.run d (pre ++ r :: post) = some o) :
    let jobs := Chronology.events (pre ++ r :: post)
    earlier pre r = true ↔
      ∃ (left : Journal) (v : Record) (right : Journal) (a : MemoryLabels.Slot) (tick : Nat),
        pre = left ++ v :: right ∧
        v.read.key = r.read.key ∧ v.read.args.src.message = r.read.args.src.message ∧
        (slots jobs o.capture.obs)[observed left]? = some a ∧
        o.rows[left.length]? = some (MemoryLabels.label o.entries a,v) ∧
        MemoryLabels.agrees o.capture o.entries (MemoryLabels.cursor 0 left v) a v = true ∧
        ObservationWire.At d.wire tick (.work (.probe a.1 a.2)) ∧
        (slots jobs (o.capture.obs.take tick)).length = observed left ∧
        (left.length ∉ MemoryAttachment.outside o.rows ↔
          ∃ owner, d.owners[a.1]? = some (some owner)) := by
  intro jobs
  simp only [earlier,List.any_eq_true,Bool.and_eq_true,ReadCheck.request_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨v,hv,p,key,msg⟩
    obtain ⟨left,right,cut⟩ := List.mem_iff_append.mp hv
    have eq : pre ++ r :: post = left ++ v :: (right ++ r :: post) := by
      rw [cut,List.append_assoc,List.cons_append]
    rw [eq] at ok
    obtain ⟨a,slot,row,test,⟨tick,wireAt,num⟩,tag⟩ := MemoryLabels.journal_slot ok p
    refine ⟨left,v,right,a,tick,cut,key,msg,?_,row,test,wireAt,?_,tag⟩
    · unfold jobs
      rw [eq]
      exact slot
    · unfold jobs
      rw [eq]
      exact num
  · rintro ⟨left,v,right,_,_,cut,key,msg,_,_,test,_⟩
    have hit := (MemoryLabels.agrees_iff.mp test).1.2.2.2.2.2
    refine ⟨v,List.mem_iff_append.mpr ⟨left,right,cut⟩,?_,key,msg⟩
    rw [hit,Option.isSome_some]

def priorAt (log : Journal) (j : Nat) : Bool :=
  match log[j]? with
  | none => false
  | some x => earlier (log.take j) x

def missingIssue (log : Journal) :=
  (positions full log).filter fun j => !priorAt log j

def withIssue (log : Journal) := (positions full log).filter (priorAt log)

theorem missing_issue_iff (pre post : Journal) (x : Record) :
    pre.length ∈ missingIssue (pre ++ x :: post) ↔
      full x = true ∧ earlier pre x = false := by
  have pos : (pre ++ x :: post)[pre.length]? = some x := by
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  rw [missingIssue,List.mem_filter,position_iff]
  have atK : priorAt (pre ++ x :: post) pre.length = earlier pre x := by
    rw [priorAt,pos,List.take_left]
  rw [atK,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨y,atY,draw⟩,no⟩
    have same : x = y := Option.some.inj (pos.symm.trans atY)
    subst y
    exact ⟨draw,no⟩
  · rintro ⟨draw,no⟩
    exact ⟨⟨x,pos,draw⟩,no⟩

theorem ticket_count {sel : Selection W} {prog : Program S Z A}
    (audit : GuestPublication.auditAt sel prog rs = true) :
    (missingIssue rs).length + (withIssue rs).length = (codes rs).length := by
  rw [GuestPublication.audit_exact] at audit
  have n := (code_count ((ReadCheck.audit_iff _ _ _).mp audit).2.1).1
  have divide (js : List Nat) :
      (js.filter fun j => !priorAt rs j).length + (js.filter (priorAt rs)).length =
        js.length := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      cases h : priorAt rs j <;>
        simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,
          Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega
  rw [missingIssue,withIssue,divide,length_positions,n]

/-! ## Conservation and multiplicity -/

theorem same_invoice (sel : Selection W) (prog : Program S Z Words)
    (evidence : Evidence D) (ok : MemoryLabels.run d evidence.journal = some o)
    (fit : CommitmentBook.reserved prog.book (o.entries.map CommitmentBook.Entry.job) = true)
    (bits : Nat) (fallback : Adapter.Reader) :
    let q := MemoryAttachment.install prog o.entries
    ReleaseIndependent.checkedDump sel q evidence =
      ReleaseIndependent.checkedDump sel prog evidence ∧
    ReleaseDebits.bill sel q evidence.journal bits fallback =
      ReleaseDebits.bill sel prog evidence.journal bits fallback ∧
    ∀ g, CPU.Bridge.trace (FixedInputs.stopped sel q) g =
      CPU.Bridge.trace (FixedInputs.stopped sel prog) g := by
  intro q
  obtain ⟨finish,_,_,trace⟩ := MemoryAttachment.caller sel prog fit
  refine ⟨(MemoryLabels.same_dump sel prog evidence ok fit).2,?_,trace⟩
  have eq : FixedInputs.finish sel q = FixedInputs.finish sel prog := finish
  have same : ReleaseDebits.wire sel q evidence.journal bits fallback =
      ReleaseDebits.wire sel prog evidence.journal bits fallback := by
    unfold ReleaseDebits.wire
    rw [eq]
  unfold ReleaseDebits.bill
  rw [same]

/-- A repeated capture doubles full and verification occurrences, while
the invoice still pays distinct names. This is a list identity, with
no assertion that a concatenated log would pass the caller scan. -/
theorem duplicate (log : Journal) :
    (positions full (log ++ log)).length = 2 * (positions full log).length ∧
    (positions verification (log ++ log)).length = 2 * (positions verification log).length ∧
    (codes (log ++ log)).length = 2 * (codes log).length ∧
    ReleaseDebits.names (log ++ log) = ReleaseDebits.names log := by
  refine ⟨?_,?_,?_,(ReleaseDebits.twice log).2.2⟩
  · rw [length_positions,length_positions,List.countP_append,two_mul]
  · rw [length_positions,length_positions,List.countP_append,two_mul]
  · have rows : ReleaseDebits.fullRows (log ++ log) =
        ReleaseDebits.fullRows log ++ ReleaseDebits.fullRows log := by
      simp only [ReleaseDebits.fullRows,Chronology.seen,HashRead.history,List.map_append,
        List.reverse_append,List.filterMap_append]
    unfold codes
    rw [rows,List.filter_append,List.length_append,two_mul]

/-- At every compatible position the original caller actually requests
the full answer on its strict prefix. The memory code is the stopped
tag at this key for each padding of the fixed replay. -/
theorem requested (ok : inspect i p ev d f = some (o,z))
    (hit : k ∈ positions (terminalFull z) ev.journal)
    (e : Nat) (padding : Blocks.Request → Blocks.Raw) :
    let s := FixedInputs.stopped i p
    let g := FixedInputs.fixedVector i p e padding
    (FixedInputs.game i p).next (Chronology.seen (ev.journal.take k)) =
      some (terminalKey z,.full) ∧
    visible s (CPU.Bridge.trace s g) = Chronology.seen ev.journal ∧
    ReleaseDebits.code (LocalPrices.tagAt s g (terminalKey z)) =
      cell (terminalKey z) (z.memory.row.blocks 5) := by
  intro s g
  obtain ⟨x,pos,_,_,_,key,blocks,_⟩ := (candidates_iff ok).mp hit
  obtain ⟨_,audit,stop⟩ := audited ok
  rw [GuestPublication.audit_exact] at audit
  have scan := ((ReadCheck.audit_iff _ _ _).mp audit).1
  have same : visible s (CPU.Bridge.trace s g) = Chronology.seen ev.journal :=
    (Blocks.WorkView.blake s.next s.req s.fuel s.test (e := e) padding).trans stop.symm
  refine ⟨?_,same,?_⟩
  · obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp pos
    have cut := List.take_append_drop k ev.journal
    rw [List.drop_eq_getElem_cons lt,eq] at cut
    have order := Chronology.ordered _ _ scan
    have step := order ((ev.journal.take k).map Chronology.Record.read) x.read
      ((ev.journal.drop (k+1)).map Chronology.Record.read) (by
        simpa only [List.map_append,List.map_cons] using
          congrArg (fun xs : Journal => xs.map Chronology.Record.read) cut.symm)
    rw [key,blocks,HashRead.Reading.depth] at step
    exact step
  · have seen : x.read.pair ∈ visible s (CPU.Bridge.trace s g) := by
      rw [same]
      exact seen_at pos
    rw [← key]
    exact ReleaseDebits.visible_name s g _ x.read.reading.view _ seen (cell_eq blocks)

/-- Two independent partitions of exactly the same full-read term.
A terminal call may lack a prior Probe in the capture. Neither side
makes such a call disappear or changes its release debit. -/
theorem registered_tickets (ok : inspect i p ev d f = some (o,z)) :
    let log := ev.journal
    let absent := (missingIssue log).length
    let present := (withIssue log).length
    absent + present = (codes log).length ∧
    absent + present = log.countP (otherFull z) + log.countP (terminalFull z) ∧
    MemoryLabels.remainder o.capture o.entries log =
      gaps o log + (positions verification log).length + absent + present := by
  intro log absent present
  obtain ⟨run,audit,_⟩ := audited ok
  have eq : absent + present = (codes log).length := ticket_count audit
  refine ⟨eq,eq.trans (registered ok).1.symm,?_⟩
  rw [Nat.add_assoc _ absent present,eq]
  exact (counted run audit).2.1

#print axioms verification
#print axioms full
#print axioms crossed
#print axioms selectAt
#print axioms positions
#print axioms position_iff
#print axioms length_positions
#print axioms full_iff
#print axioms verification_iff
#print axioms no_issue
#print axioms partition
#print axioms sync_length
#print axioms unowned
#print axioms mark_count
#print axioms gaps
#print axioms issues
#print axioms two_component
#print axioms remainder
#print axioms codes
#print axioms cell
#print axioms cell_eq
#print axioms word_only
#print axioms seen_at
#print axioms debited
#print axioms codes_cons
#print axioms one_code
#print axioms code_count
#print axioms counted
#print axioms unmatched
#print axioms checkedRead
#print axioms supported
#print axioms resolved
#print axioms linked
#print axioms pending
#print axioms checked_iff
#print axioms supported_iff
#print axioms local_geometry
#print axioms resolved_iff
#print axioms linked_iff
#print axioms pending_iff
#print axioms split_full
#print axioms outstanding
#print axioms refine_count
#print axioms refineSplit
#print axioms refine_eq
#print axioms population
#print axioms Files
#print axioms decode
#print axioms decoded
#print axioms stream
#print axioms source
#print axioms source_eq
#print axioms launch
#print axioms reader_root
#print axioms registered_reader
#print axioms wire
#print axioms terminalKey
#print axioms sameInput
#print axioms candidate
#print axioms terminalFull
#print axioms otherFull
#print axioms terminalVerify
#print axioms otherVerify
#print axioms input_eq
#print axioms verify_at
#print axioms full_at
#print axioms terminal_count
#print axioms inBook
#print axioms terminal_geometry
#print axioms inspect
#print axioms inspected
#print axioms audited
#print axioms select_reader
#print axioms verification_positions
#print axioms rejected
#print axioms verification_count
#print axioms candidates_iff
#print axioms registered
#print axioms invoice
#print axioms readerSplit
#print axioms reader_split
#print axioms reader_population
#print axioms interrupted
#print axioms earlier
#print axioms earlier_iff
#print axioms priorAt
#print axioms missingIssue
#print axioms withIssue
#print axioms missing_issue_iff
#print axioms ticket_count
#print axioms same_invoice
#print axioms duplicate
#print axioms requested
#print axioms registered_tickets

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryDecode
