import NativeWorkAcceptedClasses
import NativeWorkOuterDelivery

/-!
FF09 at 17aecfec02138b27e7580dd58fc12b363930c124.

Keep the original authority, positional command archive, candidate evidence,
independent send/readback and reported pair separate. A guest class may
be shared. A particular source slot must replay on its own. Neither test
establishes the chronology or authenticity of the supplied observations.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseIndependent
open Finset
open NativeChain (Digest)
open NC4.Sparse (bytesOf)
open V33.Guest (Buf Batch regs key outputStatement)
open FixedExecution (App Bound selection)
open GuestPublication (Command Run)
open BudgetProjection (Result Evidence serialize)
open ReleaseCertificate (observation)
open ReleaseReadback (model)
open Ledger.NativeReceiptBudget (wrong)

attribute [local irreducible] GuestPublication.replay GuestCycles.execute
  GuestSample.check V33.Guest.keccak V33.Guest.inputBytes V33.Guest.out
  V33.Group4.Guest.accepts V33.NativeRoute.Release.output ReleaseReadback.model
  NativeMemoryTrials.space NativeSampler.limit Fintype.card

variable {U B C T W S K α β : Type}

/-! ## Replay once, retaining the original command positions -/

structure Entry (U : Type) where
  cmd : Command U
  run : Run
  ok : GuestPublication.replay cmd = some run

def Entry.cert (e : Entry U) : GuestCoverage.Certified :=
  AcceptedClasses.certificate e.cmd e.run e.ok

def read (q : Command U) : Option (Entry U) :=
  match h : GuestPublication.replay q with
  | none => none
  | some r => some ⟨q,r,h⟩

theorem read_iff (q : Command U) (e : Entry U) :
    read q = some e ↔ q = e.cmd := by
  constructor
  · unfold read
    split
    · intro h
      contradiction
    · intro h
      exact congrArg Entry.cmd (Option.some.inj h)
  · rintro rfl
    cases e with
    | mk q r ok =>
      unfold read
      split
      · rename_i fail
        rw [fail] at ok
        contradiction
      · rename_i s hs
        have eq : s = r := Option.some.inj (hs.symm.trans ok)
        subst s
        rfl

abbrev Archive (U : Type) := List (Option (Entry U))

def prepare (qs : List (Command U)) : Archive U := qs.map read

def cache (xs : Archive U) : List GuestCoverage.Certified :=
  xs.filterMap fun v => v.map Entry.cert

theorem cache_eq (qs : List (Command U)) :
    cache (prepare qs) = AcceptedClasses.collect qs := by
  have one (q : Command U) : (read q).map Entry.cert = AcceptedClasses.readCommand q := by
    apply Option.ext
    intro x
    rw [Option.map_eq_some_iff, AcceptedClasses.readCommand_iff]
    constructor
    · rintro ⟨e,he,rfl⟩
      have same := (read_iff q e).mp he
      subst q
      exact ⟨e.run,e.ok,rfl⟩
    · rintro ⟨r,ok,rfl⟩
      let e : Entry U := ⟨q,r,ok⟩
      exact ⟨e,(read_iff q e).mpr rfl,rfl⟩
  unfold cache prepare AcceptedClasses.collect
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, List.filterMap_cons, one, ih]

def atSlot (xs : Archive U) (slot : Option Nat) : Option (Entry U) :=
  slot.bind fun n => xs[n]?.join

theorem slot_iff (qs : List (Command U)) (slot : Option Nat) (e : Entry U) :
    atSlot (prepare qs) slot = some e ↔ ∃ n, slot = some n ∧ qs[n]? = some e.cmd := by
  cases slot with
  | none => simp [atSlot]
  | some n =>
    cases pos : qs[n]? with
    | none => simp [atSlot, prepare, pos]
    | some q => simp [atSlot, prepare, pos, read_iff]

/-- The other configuration fields are kept abstract. Require their actual
equality as well as every individual resolved profile comparison. -/
def tags [DecidableEq U] (a : App U) (q : Command U) : Bool :=
  decide (a.scope = q.scope ∧ a.id = q.id ∧
    a.config.cpu = q.config.cpu ∧ a.config.unified = q.config.unified ∧
    a.config.ethproofs = q.config.ethproofs ∧ a.config.plain = q.config.plain ∧
    a.config.rest = q.config.rest)

theorem tags_iff [DecidableEq U] (a : App U) (q : Command U) :
    tags a q = true ↔ a.scope = q.scope ∧ a.id = q.id ∧ a.config = q.config := by
  rw [tags, decide_eq_true_eq]
  have cfg (x y : FixedExecution.Config U) :
      x.cpu = y.cpu ∧ x.unified = y.unified ∧ x.ethproofs = y.ethproofs ∧
      x.plain = y.plain ∧ x.rest = y.rest ↔ x = y := by
    cases x
    cases y
    simp only [FixedExecution.Config.mk.injEq]
  rw [cfg]

/-- Executable without a database. The App, limit and batch are supplied
independently of the command and the eventual reported pair. -/
def assigned [DecidableEq U] (a : App U) (limit : Nat) (batch : Batch)
    (e : Entry U) : Bool :=
  tags a e.cmd && GuestCoverage.sameInput e.cert a.loaded.bin a.loaded.text
    (bytesOf a.nd) limit batch

theorem assigned_iff [DecidableEq U] (a : App U) (limit : Nat) (batch : Batch)
    (e : Entry U) :
    assigned a limit batch e = true ↔
      a = ⟨e.cmd.scope,e.cmd.config,e.cmd.id,e.cmd.loaded,e.run.guest.tape⟩ ∧
      e.cmd.limit = limit ∧ e.run.result.b = batch := by
  have src := GuestPublication.source e.ok
  obtain ⟨_,bin,txt,budget,_,parsed,_⟩ := src
  obtain ⟨checked,pre,fields,_⟩ := GuestPublication.sample e.ok
  rw [assigned, Bool.and_eq_true, tags_iff, GuestCoverage.sameInput, decide_eq_true_eq]
  change (a.scope = e.cmd.scope ∧ a.id = e.cmd.id ∧ a.config = e.cmd.config) ∧
      e.run.guest.image.data = a.loaded.bin.data ∧
      e.run.guest.text.data = a.loaded.text.data ∧ e.cmd.sample.tape = bytesOf a.nd ∧
      e.run.guest.budget = limit ∧ V33.Guest.inputBytes batch = e.cmd.sample.preimage ∧
      V33.Guest.out batch = e.cmd.sample.fields ↔ _
  rw [bin,txt,budget]
  constructor
  · rintro ⟨⟨scope,id,cfg⟩,im,text,raw,cap,p,f⟩
    have nd := Option.some.inj (((FixedExecution.json_exact _ _).mpr raw).symm.trans parsed)
    have img : a.loaded = e.cmd.loaded := by
      have h (x y : FixedExecution.Image) (hx : x.bin = y.bin) (hy : x.text = y.text) :
          x = y := by
        cases x
        cases y
        simp only [FixedExecution.Image.mk.injEq]
        exact ⟨hx,hy⟩
      exact h _ _ (GuestCoverage.bytes_equal im).symm (GuestCoverage.bytes_equal text).symm
    refine ⟨?_,cap,GuestSample.unique checked batch p f⟩
    rw [← scope,← cfg,← id,← img,← nd]
  · rintro ⟨app,cap,eq⟩
    rw [app,← eq]
    exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,(FixedExecution.json_exact ..).mp parsed,cap,pre,fields⟩

private theorem guest_eq {x y : GuestInput.Data} (bin : x.image = y.image)
    (txt : x.text = y.text) (limit : x.budget = y.budget) (tape : x.tape = y.tape) :
    x = y := by
  have raw : x.raw = y.raw := by
    rw [← NC4.Sparse.bytes_words x.decoded, ← NC4.Sparse.bytes_words y.decoded, tape]
  cases x
  cases y
  dsimp only at bin txt limit tape raw
  subst_vars
  rfl

private theorem bound_eq {b d : Bound U} (app : b.app = d.app) (site : b.site = d.site) :
    b = d := by
  have g : b.guest = d.guest := by
    apply guest_eq
    · rw [b.binary,d.binary,app]
    · rw [b.text,d.text,app]
    · rw [b.limit,d.limit,site]
    · rw [b.tape,d.tape,app]
  cases b
  cases d
  dsimp only at app site g
  subst_vars
  rfl

/-- Bind the observed command again at the original site. No site, prior
state or input vector is synthesized from its output or public ticket. -/
def rebind (b : Bound U) (q : Command U) :=
  FixedExecution.bind b.site q.scope q.config q.id q.loaded (.json q.sample.tape)

theorem original_iff [DecidableEq U] (b : Bound U) (e : Entry U) :
    assigned b.app b.site.budget (selection b).batch e = true ↔
      rebind b e.cmd = some b ∧ e.cmd.limit = b.site.budget ∧
      e.run.result.b = (selection b).batch := by
  rw [assigned_iff]
  unfold rebind
  obtain ⟨cfg,bin,txt,_,_,parsed,_⟩ := GuestPublication.source e.ok
  constructor
  · rintro ⟨app,cap,batch⟩
    have num := b.number
    have adj := b.consecutive
    rw [app] at num adj
    have inv := e.run.guest.inventory
    rw [bin,txt] at inv
    have live := (FixedExecution.bind_iff b.site e.cmd.scope e.cmd.config e.cmd.id
      e.cmd.loaded (.json e.cmd.sample.tape)).mpr
        ⟨Option.isSome_iff_exists.mpr ⟨_,parsed⟩,cfg,num,adj,inv⟩
    obtain ⟨d,pass⟩ := Option.isSome_iff_exists.mp live
    obtain ⟨decoded,other,site,_⟩ := FixedExecution.admission d pass
    have tape := Option.some.inj (decoded.symm.trans parsed)
    have agree : d.app = b.app := by
      rw [d.tape,tape] at other
      exact other.trans app.symm
    exact ⟨pass.trans (congrArg some (bound_eq agree site)),cap,batch⟩
  · rintro ⟨pass,cap,batch⟩
    obtain ⟨decoded,app,_⟩ := FixedExecution.admission b pass
    have tape := Option.some.inj (decoded.symm.trans parsed)
    have eq := b.tape.trans tape
    rw [eq] at app
    exact ⟨app,cap,batch⟩

theorem assigned_binds [DecidableEq U] {b : Bound U} {e : Entry U}
    (yes : assigned b.app b.site.budget (selection b).batch e = true) :
    GuestCoverage.binds e.cert (selection b) = true := by
  have raw : b.guest.raw = bytesOf b.app.nd := by
    rw [← b.tape, NC4.Sparse.bytes_words b.guest.decoded]
  unfold GuestCoverage.binds
  change GuestCoverage.sameInput e.cert b.guest.image b.guest.text b.guest.raw
    b.guest.budget (selection b).batch = true
  rw [b.binary,b.text,raw,b.limit]
  exact (Bool.and_eq_true_iff.mp yes).2

/-! ## Two independently read layouts -/

/-- x10..17 followed by x18..25. No counters or extra words. -/
def native (p : Digest × Digest) : Buf := bytesOf (List.ofFn p.2 ++ List.ofFn p.1)

theorem native_iff (p : Digest × Digest) (bs : Buf) :
    native p = bs ↔ ReleaseReadback.project bs = some p := by
  rcases p with ⟨id,claim⟩
  constructor
  · rintro rfl
    exact ReleaseReadback.project_raw id claim
  · intro h
    exact NC4.Sparse.bytes_words (ReleaseReadback.project_iff.mp h).2

theorem native_exact (x y : Result) :
    x.map native = y.map native ↔ x = y := by
  have back (z : Result) : (z.map native).bind ReleaseReadback.project = z := by
    cases z with
    | none => rfl
    | some p => exact (native_iff p _).mp rfl
  constructor
  · intro h
    have eq := congrArg (fun bs : Option Buf => bs.bind ReleaseReadback.project) h
    exact (back x).symm.trans (eq.trans (back y))
  · rintro rfl
    rfl

/-- The CLI registers are the guest's lower bank. The other half
of an expected native result is the registered key, never guest x18..25. -/
def reference (e : Entry U) : Buf := e.cmd.sample.registers ++ List.ofFn key

theorem reference_eq (e : Entry U) :
    reference e = native (regs key,regs (outputStatement e.run.result.b)) := by
  obtain ⟨_,_,_,host,reg,_⟩ := GuestPublication.sample e.ok
  change e.cmd.sample.registers ++ List.ofFn key =
    bytesOf (List.ofFn (regs (outputStatement e.run.result.b)) ++ List.ofFn (regs key))
  have split (xs ys : NC4.Sidecar.Words) : bytesOf (xs ++ ys) = bytesOf xs ++ bytesOf ys :=
    List.flatMap_append
  rw [reg,← host,V33.Guest.outputBytes_eq,split,
    V33.Guest.regs_bytes,V33.Guest.regs_bytes]

/-- This check only needs a bounded command and an independently
reported pair. A mismatch need not imply any particular CPU fault. -/
def disagrees (e : Entry U) (z : Result) : Bool :=
  z.isSome && decide (z.map native ≠ some (reference e))

theorem disagrees_iff [DecidableEq U] {b : Bound U} {e : Entry U}
    (yes : assigned b.app b.site.budget (selection b).batch e = true)
    (z : Result) (valid : Digest → Prop) :
    disagrees e z = true ↔ wrong (model valid) (observation b.guest z) := by
  have bind := assigned_binds (b := b) yes
  have hit : AcceptedClasses.hit [e.cert] (selection b) = true :=
    (AcceptedClasses.hit_iff ..).mpr ⟨e.cert,List.mem_singleton_self _,bind⟩
  have expect : AcceptedClasses.expected [e.cert] (selection b) =
      some (regs key,regs (outputStatement e.run.result.b)) := by
    simp only [AcceptedClasses.expected,AcceptedClasses.resolve,ite_eq_left hit,
      ((assigned_iff ..).mp yes).2.2,Option.map_some]
  have bytes : some (reference e) =
      (AcceptedClasses.expected [e.cert] (selection b)).map native := by
    simp only [expect,reference_eq,Option.map_some]
  refine Iff.trans ?_ (AcceptedClasses.bad_iff [e.cert] (selection b) z valid)
  simp only [disagrees,AcceptedClasses.bad,Bool.and_eq_true,
    decide_eq_true_eq,bytes,ne_eq,native_exact,
    AcceptedClasses.serialized_iff]

/-- A positive publication flag requires the complete native register
dump. Stale storage after an explicitly negative observation is unused.
The caller must supply a known flag, including for a negative result.
The optional NC4 submission is independent of the CPU stop. -/
structure Readback where
  returned : Bool
  registers : Buf
  sent : Option Buf

def flagOK (r : Readback) (z : Result) : Bool :=
  decide (z.map native = if r.returned then some r.registers else none)

theorem flag_iff (r : Readback) (z : Result) :
    flagOK r z = true ↔
      (r.returned = false ∧ z = none) ∨
      (r.returned = true ∧ ∃ p, z = some p ∧ ReleaseReadback.project r.registers = some p) := by
  rw [flagOK,decide_eq_true_eq]
  cases r.returned with
  | false => cases z <;> simp
  | true =>
    cases z with
    | none => simp
    | some p => simp [native_iff]

/-- Evaluate the pinned machine on the separately submitted wire. A
missing wire and a rejected one both project to none. A positive report
requires the actual successful return bytes. -/
def wireOK (bits : Nat) (fallback : Adapter.Reader) (w : Option Buf) (z : Result) : Bool :=
  decide (serialize z = w.bind (V33.NativeRoute.Release.output bits fallback))

theorem wire_iff {bits : Nat} (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (sent : C → Option Buf) (c : C) (z : Result) :
    wireOK bits fallback (sent c) z = true ↔
      z = OuterDelivery.onWires bits fallback sent c := by
  rw [wireOK,decide_eq_true_eq,← AcceptedClasses.serialized_iff z
    (OuterDelivery.onWires bits fallback sent c),OuterDelivery.onWires]
  cases sent c with
  | none => rfl
  | some w => rw [Option.bind_some,Option.bind_some,OuterDelivery.project_exact width]

/-- Read the native register file only on a successful return check.
No use of the independent report, external wire, or guest command here. -/
def checkedDump (i : FixedInputs.Selection W) (p : FixedInputs.Program S K α)
    (ev : Evidence β) : Option Buf :=
  ev.capture.bind fun o =>
    (GuestPublication.returnAt i p ev.journal ev.provider o).map fun _ => o.files.registers

theorem dump_eq (i : FixedInputs.Selection W) (p : FixedInputs.Program S K α)
    (ev : Evidence β) :
    checkedDump i p ev =
      (BudgetProjection.replayed i p ev.journal ev.provider ev.capture).map native := by
  unfold checkedDump BudgetProjection.replayed BudgetProjection.acceptedBytes
  cases ev.capture with
  | none => rfl
  | some o =>
    simp only [Option.bind_some,GuestPublication.return_exact,
      ← BudgetProjection.verify_eq]
    cases v : BudgetProjection.verify i p ev.journal ev.provider o with
    | none => rfl
    | some witness =>
      obtain ⟨t,h,d⟩ := witness
      have front := (OuterDelivery.verify_iff.mp v).1
      have words := (ReleaseStream.layout front.stream).1
      obtain ⟨_,_,_,_,_,_,_,_,_,_,core,_⟩ :=
        HistoryRead.correspondence (bits := 32) le_rfl (fun _ => 0)
          (BudgetProjection.checked v).1
      change some o.files.registers = (HistoryRead.fromCore o.call.core).map native
      rw [core,Option.map_some]
      exact congrArg some ((native_iff d.pair _).mpr words).symm

/-! ## Per-occurrence decisions -/

def owner [DecidableEq U] (b : Bound U) (xs : Archive U) (slot : Option Nat) : Bool :=
  match atSlot xs slot with
  | none => false
  | some e => assigned b.app b.site.budget (selection b).batch e

theorem owner_iff [DecidableEq U] (b : Bound U) (qs : List (Command U)) (slot : Option Nat) :
    owner b (prepare qs) slot = true ↔
      ∃ (n : Nat) (q : Command U) (r : Run), slot = some n ∧ qs[n]? = some q ∧
        GuestPublication.replay q = some r ∧ rebind b q = some b ∧
        q.limit = b.site.budget ∧ r.result.b = (selection b).batch := by
  unfold owner
  constructor
  · intro yes
    cases h : atSlot (prepare qs) slot with
    | none => rw [h] at yes; contradiction
    | some e =>
      rw [h] at yes
      obtain ⟨n,pos,src⟩ := (slot_iff ..).mp h
      exact ⟨n,e.cmd,e.run,pos,src,e.ok,(original_iff b e).mp yes⟩
  · rintro ⟨n,q,r,pos,src,run,bound,limit,batch⟩
    let e : Entry U := ⟨q,r,run⟩
    rw [(slot_iff qs slot e).mpr ⟨n,pos,src⟩]
    exact (original_iff b e).mpr ⟨bound,limit,batch⟩

theorem owner_execution [DecidableEq U] {b : Bound U} {xs : Archive U} {slot : Option Nat}
    (yes : owner b xs slot = true) :
    AcceptedClasses.hit (cache xs) (selection b) = true ∧
    V33.Guest.Boot.InputExecution b.guest.image b.guest.text b.guest.budget
      b.guest.raw (selection b).batch ∧
    ∃ e, atSlot xs slot = some e ∧ b.guest = e.run.guest ∧
      b.app = ⟨e.cmd.scope,e.cmd.config,e.cmd.id,e.cmd.loaded,e.run.guest.tape⟩ ∧
      0 < e.run.cycles ∧ e.run.cycles ≤ b.site.budget ∧
      GuestInput.runs b.guest (regs (outputStatement (selection b).batch)) := by
  unfold owner at yes
  cases h : atSlot xs slot with
  | none => rw [h] at yes; contradiction
  | some e =>
    rw [h] at yes
    change assigned b.app b.site.budget (selection b).batch e = true at yes
    have bind := assigned_binds (b := b) yes
    have mem : some e ∈ xs := by
      unfold atSlot at h
      obtain ⟨n,_,eq⟩ := Option.bind_eq_some_iff.mp h
      cases pos : xs[n]? with
      | none => rw [pos] at eq; contradiction
      | some v =>
        rw [pos, Option.join_some] at eq
        subst v
        exact List.mem_of_getElem? pos
    have cached : e.cert ∈ cache xs := List.mem_filterMap.mpr ⟨some e,mem,rfl⟩
    obtain ⟨app,cap,_⟩ := (assigned_iff ..).mp yes
    obtain ⟨pos,le,_⟩ := GuestPublication.executed e.ok
    obtain ⟨_,im,txt,budget,_⟩ := GuestPublication.source e.ok
    have same : b.guest = e.run.guest := by
      apply guest_eq
      · rw [b.binary,app,im]
      · rw [b.text,app,txt]
      · rw [b.limit,budget,cap]
      · rw [b.tape,app]
    exact ⟨(AcceptedClasses.hit_iff ..).mpr ⟨e.cert,cached,bind⟩,
      (GuestCoverage.selected_execution e.cert (selection b) bind).2,
      e,rfl,same,app,pos,le.trans_eq cap,GuestCoverage.selected_runs e.cert (selection b) bind⟩

/-- Fast native-order comparison when the designated slot rebinds.
For every other slot the original cache and bounded fallback still
decide the reported guest event, even without CPU evidence. -/
def checkClaim [DecidableEq U] (b : Bound U) (xs : Archive U) (slot : Option Nat)
    (z : Result) : Bool :=
  match atSlot xs slot with
  | none => AcceptedClasses.bad (cache xs) (selection b) z
  | some e =>
    if assigned b.app b.site.budget (selection b).batch e then disagrees e z
    else AcceptedClasses.bad (cache xs) (selection b) z

theorem checkClaim_iff [DecidableEq U] (b : Bound U) (xs : Archive U) (slot : Option Nat)
    (z : Result) (valid : Digest → Prop) :
    checkClaim b xs slot z = true ↔ wrong (model valid) (observation b.guest z) := by
  have other := AcceptedClasses.bad_iff (cache xs) (selection b) z valid
  unfold checkClaim
  cases atSlot xs slot with
  | none => exact other
  | some e =>
    change (if assigned b.app b.site.budget (selection b).batch e then disagrees e z
      else AcceptedClasses.bad (cache xs) (selection b) z) = true ↔ _
    split
    · exact disagrees_iff (b := b) (e := e) (by assumption) z valid
    · exact other

/-- Keep distinct answers to availability, discrepancy, class coverage,
ownership and actual bounded guest correctness. The final two tests use
only the independent observations and the reported result. -/
structure Verdict where
  reported : Bool
  ready : Bool
  different : Bool
  missingClass : Bool
  original : Bool
  incorrect : Bool
  recorded : Bool
  onWire : Bool

/-- The exact debit in AcceptedClasses.production. -/
def Verdict.review (v : Verdict) : Bool :=
  v.reported && (v.different || v.missingClass)

/-- A stronger positive check. An unrelated command with an identical
guest class cannot supply the original-slot witness. -/
def Verdict.covered (v : Verdict) : Bool :=
  v.reported && (!v.different && (v.original && (v.recorded && v.onWire)))

def inspect [DecidableEq U] (b : Bound U) (p : FixedInputs.Program S K α)
    (ev : Evidence β) (xs : Archive U) (slot : Option Nat)
    (bits : Nat) (fallback : Adapter.Reader) (r : Readback) (z : Result) : Verdict :=
  let i := selection b
  let dump := checkedDump i p ev
  let rs := cache xs
  { reported := z.isSome
    ready := dump.isSome
    different := decide (z.map native ≠ dump)
    missingClass := decide (¬ AcceptedClasses.hit rs i = true)
    original := owner b xs slot
    incorrect := checkClaim b xs slot z
    recorded := flagOK r z
    onWire := wireOK bits fallback r.sent z }

/-- All external indices remain in the family. In particular a missing
capture cannot veto an independently supplied positive result. -/
def checkAt [DecidableEq U] (labels : C → T) (jobs : T → Bound U)
    (build : C → App U → FixedExecution.Engine B K α) (obs : C → Evidence β)
    (xs : Archive U) (slot : C → Option Nat) (bits : Nat) (fallback : Adapter.Reader)
    (raw : C → Readback) (result : C → Result) (c : C) : Verdict :=
  inspect (jobs (labels c)) ((FixedExecution.family labels jobs build).program c)
    (obs c) xs (slot c) bits fallback (raw c) (result c)

section Population

variable [DecidableEq U]
  (labels : C → T) (jobs : T → Bound U)
  (build : C → App U → FixedExecution.Engine B K α)
  (obs : C → Evidence β) (xs : Archive U) (slot : C → Option Nat)
  (bits : Nat) (fallback : Adapter.Reader) (raw : C → Readback)
  (result : C → Result)

local notation "fam" => FixedExecution.family labels jobs build
local notation "testAt" => checkAt labels jobs build obs xs slot bits fallback raw result

theorem ready_iff (c : C) :
    (testAt c).ready = true ↔ OuterDelivery.Ready fam obs c := by
  rw [OuterDelivery.ready_iff]
  change (checkedDump ((fam).selected c) ((fam).program c) (obs c)).isSome = true ↔ _
  rw [dump_eq]
  change ((BudgetProjection.replay fam obs c).map native).isSome = true ↔ _
  cases BudgetProjection.replay fam obs c <;> simp

theorem different_iff (c : C) :
    (testAt c).different = true ↔ result c ≠ BudgetProjection.replay fam obs c := by
  change decide ((result c).map native ≠
    checkedDump ((fam).selected c) ((fam).program c) (obs c)) = true ↔ _
  rw [decide_eq_true_eq,dump_eq]
  exact not_congr (native_exact (result c) (BudgetProjection.replay fam obs c))

theorem incorrect_iff (c : C) (valid : Digest → Prop) :
    (testAt c).incorrect = true ↔
      wrong (model valid) (observation (jobs (labels c)).guest (result c)) :=
  checkClaim_iff (jobs (labels c)) xs (slot c) (result c) valid

theorem review_iff (c : C) :
    (testAt c).review = true ↔
      result c ≠ none ∧ (result c ≠ BudgetProjection.replay fam obs c ∨
        ¬ AcceptedClasses.hit (cache xs) ((fam).selected c) = true) := by
  rw [Verdict.review,Bool.and_eq_true,Bool.or_eq_true,
    different_iff labels jobs build obs xs slot bits fallback raw result]
  change ((result c).isSome = true ∧ (result c ≠ BudgetProjection.replay fam obs c ∨
    decide (¬ AcceptedClasses.hit (cache xs) ((fam).selected c) = true) = true)) ↔ _
  rw [Option.isSome_iff_ne_none,decide_eq_true_eq]

/-- No equality between the received pair and any replay, reader or
preselected guest is required. Compare the actual report to both readers.
The Ready clause includes the copy and no-clash tests of OuterDelivery. -/
theorem covered_iff (width : 32 ≤ bits) (c : C) :
    (testAt c).covered = true ↔
      result c ≠ none ∧ OuterDelivery.Ready fam obs c ∧
      serialize (result c) =
        V33.NativeRoute.Release.output bits fallback (OuterDelivery.stopInput fam c).wire ∧
      owner (jobs (labels c)) xs (slot c) = true ∧
      flagOK (raw c) (result c) = true ∧
      result c = OuterDelivery.onWires bits fallback (fun j => (raw j).sent) c := by
  have agree : (!(testAt c).different) = true ↔
      result c = BudgetProjection.replay fam obs c := by
    have neg (v : Bool) : (!v) = true ↔ ¬ v = true := by cases v <;> decide
    rw [neg,different_iff labels jobs build obs xs slot bits fallback raw result]
    exact ⟨fun h => Classical.byContradiction h,fun h ne => ne h⟩
  simp only [Verdict.covered,Bool.and_eq_true,agree]
  change ((result c).isSome = true ∧ result c = BudgetProjection.replay fam obs c ∧
    owner (jobs (labels c)) xs (slot c) = true ∧
    flagOK (raw c) (result c) = true ∧ wireOK bits fallback (raw c).sent (result c) = true) ↔ _
  rw [Option.isSome_iff_ne_none,wire_iff width fallback (fun j => (raw j).sent) c]
  have bytes (ok : BudgetProjection.replay fam obs c ≠ none) :
      serialize (BudgetProjection.replay fam obs c) =
        V33.NativeRoute.Release.output bits fallback (OuterDelivery.stopInput fam c).wire := by
    rw [OuterDelivery.stop_projection fam obs width fallback c ok,
      OuterDelivery.project_exact width]
  constructor
  · rintro ⟨ret,eq,rest⟩
    have live : BudgetProjection.replay fam obs c ≠ none := eq ▸ ret
    exact ⟨ret,(OuterDelivery.ready_iff fam obs c).mpr live,
      (congrArg serialize eq).trans (bytes live),rest⟩
  · rintro ⟨ret,ready,out,rest⟩
    have live := (OuterDelivery.ready_iff fam obs c).mp ready
    exact ⟨ret,(AcceptedClasses.serialized_iff ..).mp (out.trans (bytes live).symm),rest⟩

/-- The assigned command determines the pair in the covered case.
The external register and Core
layouts, guest execution and equality with the CPU replay all follow. -/
theorem covered_result (width : 32 ≤ bits) (c : C)
    (ok : (testAt c).covered = true) :
    let b := jobs (labels c)
    let j := (selection b).batch
    let pair := (regs key,regs (outputStatement j))
    result c = some pair ∧ result c = BudgetProjection.replay fam obs c ∧
    (raw c).returned = true ∧ ReleaseReadback.project (raw c).registers = some pair ∧
    (raw c).sent.bind (V33.NativeRoute.Release.output bits fallback) =
      some (V33.Guest.queryBytes j) ∧
    V33.Guest.Boot.InputExecution b.guest.image b.guest.text b.guest.budget b.guest.raw j ∧
    ∃ e, atSlot xs (slot c) = some e ∧ e.run.guest = b.guest ∧
      (raw c).registers = e.cmd.sample.registers ++ List.ofFn key ∧
      GuestInput.runs b.guest pair.2 := by
  intro b j pair
  obtain ⟨ret,ready,out,source,flag,wire⟩ :=
    (covered_iff labels jobs build obs xs slot bits fallback raw result width c).mp ok
  have live := (OuterDelivery.ready_iff fam obs c).mp ready
  have eq : result c = BudgetProjection.replay fam obs c := by
    apply (AcceptedClasses.serialized_iff ..).mp
    rw [OuterDelivery.stop_projection fam obs width fallback c live,
      OuterDelivery.project_exact width]
    exact out
  obtain ⟨_,_,_,_,_,actual⟩ := AcceptedClasses.replay_authority fam obs c live
  have answer : result c = some pair := eq.trans actual
  obtain ⟨_,exec,e,slotEq,same,_,_,_,runs⟩ := owner_execution source
  have matched : assigned b.app b.site.budget j e = true := by
    unfold owner at source
    rw [slotEq] at source
    exact source
  have batch : e.run.result.b = j := ((assigned_iff ..).mp matched).2.2
  have flagRead := (flag_iff ..).mp flag
  rcases flagRead with no | ⟨yes,p,hp,reg⟩
  · exact (ret no.2).elim
  have peq := Option.some.inj (hp.symm.trans answer)
  subst p
  have recorded : (raw c).registers = reference e := by
    rw [reference_eq,batch]
    exact ((native_iff pair _).mpr reg).symm
  have sent := (wire_iff width fallback (fun x => (raw x).sent) c (result c)).mpr wire
  rw [wireOK,decide_eq_true_eq,answer] at sent
  have abi : serialize (some pair) = some (V33.Guest.queryBytes j) :=
    congrArg some (V33.Guest.abi_input key (outputStatement j))
  exact ⟨answer,eq,yes,reg,sent.symm.trans abi,exec,e,slotEq,same.symm,recorded,runs⟩

/-- No filtering by publication, success or unique command. This is the
exact finite set in the existing production premise. -/
theorem audit_eq (qs : List (Command U)) (cs : Finset C) :
    (cs.filter fun c =>
      (checkAt labels jobs build obs (prepare qs) slot bits fallback raw result c).review = true) =
    AcceptedClasses.audit fam obs cs (AcceptedClasses.collect qs) result := by
  rw [AcceptedClasses.audit_exact]
  ext c
  rw [mem_filter,review_iff,cache_eq,AcceptedClasses.outstanding_iff]

/-- The stricter, positional route can be used conservatively even
when source matching or external readback fails on some reported coins.
The containment direction matters because class sharing is allowed. -/
theorem review_subset (cs : Finset C) :
    (cs.filter fun c => (testAt c).review = true) ⊆
      (cs.filter fun c => (testAt c).reported = true ∧ (testAt c).covered ≠ true) := by
  intro c h
  obtain ⟨mem,fail⟩ := mem_filter.mp h
  rw [Verdict.review,Bool.and_eq_true,Bool.or_eq_true] at fail
  obtain ⟨sent,bad⟩ := fail
  refine mem_filter.mpr ⟨mem,sent,?_⟩
  intro positive
  unfold Verdict.covered at positive
  have parts := (Bool.and_eq_true_iff.mp positive).2
  have matchPair := (Bool.and_eq_true_iff.mp parts).1
  have origin := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parts).2).1
  change owner (jobs (labels c)) xs (slot c) = true at origin
  have hit := (owner_execution origin).1
  rcases bad with ne | no
  · rw [ne] at matchPair
    contradiction
  · change decide (¬ AcceptedClasses.hit (cache xs) (selection (jobs (labels c))) = true) =
      true at no
    exact (of_decide_eq_true no) hit

/-- Discharge the original charge premise with a single integer check.
The caller supplies the existing actual debit. The external population
and all three outside prices are unchanged. -/
def fits (population faults spent : Nat) : Bool :=
  decide (spent * population + faults * 2^209 ≤ MeasuredBudget.publicRoom * population)

theorem fits_iff (qs : List (Command U)) (cs : Finset C) (spent : Nat) :
    fits cs.card
      (cs.filter fun c =>
        (checkAt labels jobs build obs (prepare qs) slot bits fallback raw result c).review =
          true).card spent = true ↔
    ReceiptCoverage.countsFit cs.card
      (AcceptedClasses.audit fam obs cs (AcceptedClasses.collect qs) result).card spent := by
  rw [fits,decide_eq_true_eq,audit_eq,ReceiptCoverage.countsFit]

/-- A stricter count is also sufficient at the original prices. This
implication takes no position on the size of the debit or the population. -/
theorem sufficient (qs : List (Command U)) (cs : Finset C) (spent : Nat)
    (paid : fits cs.card
      (cs.filter fun c =>
        let v := checkAt labels jobs build obs (prepare qs) slot bits fallback raw result c
        v.reported = true ∧ v.covered ≠ true).card spent = true) :
    ReceiptCoverage.countsFit cs.card
      (AcceptedClasses.audit fam obs cs (AcceptedClasses.collect qs) result).card spent := by
  have sub := review_subset labels jobs build obs (prepare qs) slot bits fallback raw result cs
  rw [audit_eq] at sub
  rw [fits,decide_eq_true_eq] at paid
  exact ReceiptCoverage.countsFit_mono (Finset.card_le_card sub) (Nat.le_refl spent) paid

end Population

#print axioms Entry
#print axioms Entry.cert
#print axioms read
#print axioms read_iff
#print axioms Archive
#print axioms prepare
#print axioms cache
#print axioms cache_eq
#print axioms atSlot
#print axioms slot_iff
#print axioms tags
#print axioms tags_iff
#print axioms assigned
#print axioms assigned_iff
#print axioms guest_eq
#print axioms bound_eq
#print axioms rebind
#print axioms original_iff
#print axioms assigned_binds
#print axioms native
#print axioms native_iff
#print axioms native_exact
#print axioms reference
#print axioms reference_eq
#print axioms disagrees
#print axioms disagrees_iff
#print axioms Readback
#print axioms flagOK
#print axioms flag_iff
#print axioms wireOK
#print axioms wire_iff
#print axioms checkedDump
#print axioms dump_eq
#print axioms owner
#print axioms owner_iff
#print axioms owner_execution
#print axioms checkClaim
#print axioms checkClaim_iff
#print axioms Verdict
#print axioms Verdict.review
#print axioms Verdict.covered
#print axioms inspect
#print axioms checkAt
#print axioms ready_iff
#print axioms different_iff
#print axioms incorrect_iff
#print axioms review_iff
#print axioms covered_iff
#print axioms covered_result
#print axioms audit_eq
#print axioms review_subset
#print axioms fits
#print axioms fits_iff
#print axioms sufficient

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseIndependent
