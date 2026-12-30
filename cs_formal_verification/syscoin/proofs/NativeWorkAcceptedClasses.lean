import NativeWorkReceiptCoverage
import NativeWorkGuestPublication

/-!
FF09. Classify the guest side of actual reported outcomes.

Commands and candidate captures are independent inputs. Project a command
only after its executable guest replay. Share the resulting execution by
the complete guest data, never by the public ticket alone. Costs and
unresolved occurrences are indexed by the original external coins.

The fallback computes the bounded guest semantics of an arbitrary
returned digest when the authoritative selection is available but the
command archive is incomplete. It does not construct a missing publication.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.AcceptedClasses

open Finset
open WorkStops.CPU.Bridge
open GuestCoverage (Certified binds)
open GuestPublication (Command Run)
open FixedInputs (Selection Family)
open BudgetProjection (Result Evidence)
open ReleaseCertificate (observation)
open ReleaseReadback (model)
open NativeChain (Digest blank)
open V33.Guest (Buf inputBytes out regs outputStatement)
open Ledger.NativeReceiptBudget (wrong)

attribute [local irreducible] GuestCycles.execute GuestSample.check GuestPublication.replay
  V33.Guest.keccak V33.Guest.inputBytes V33.Guest.out V33.Group4.Guest.accepts
  NativeMemoryTrials.space NativeSampler.limit Fintype.card ReleaseReadback.model

variable {U W W' C T S K α β : Type}

/-! ## Exact execution classes -/

/-- The two complete batch encodings retain the state commitments and
all packed fields. No function equality or cryptographic equality test
is needed to decide class membership. -/
structure InputKey where
  image : Array UInt8
  text : Array UInt8
  tape : Buf
  limit : Nat
  preimage : Buf
  fields : Buf
  deriving DecidableEq

def selectedKey (i : Selection W) : InputKey :=
  ⟨i.guest.image.data, i.guest.text.data, i.guest.raw, i.guest.budget,
    inputBytes i.batch, out i.batch⟩

def checkedKey (r : Certified) : InputKey :=
  ⟨r.code.image.data, r.text.data, r.sample.tape, r.budget,
    r.sample.preimage, r.sample.fields⟩

theorem selectedKey_iff (i : Selection W) (j : Selection W') :
    selectedKey i = selectedKey j ↔
      i.guest.image = j.guest.image ∧ i.guest.text = j.guest.text ∧
      i.guest.raw = j.guest.raw ∧ i.guest.budget = j.guest.budget ∧
      i.batch = j.batch := by
  simp only [selectedKey, InputKey.mk.injEq]
  constructor
  · rintro ⟨bin, txt, raw, lim, pre, fields⟩
    rw [V33.Guest.inputBytes_eq, V33.Guest.inputBytes_eq] at pre
    obtain ⟨prior, nextState, _⟩ :=
      V33.Guest.public_eq V33.Guest.keccak i.batch j.batch pre
    exact ⟨GuestCoverage.bytes_equal bin, GuestCoverage.bytes_equal txt, raw, lim,
      V33.Guest.encoded_eq i.batch j.batch prior nextState fields⟩
  · rintro ⟨bin, txt, raw, lim, batch⟩
    exact ⟨congrArg ByteArray.data bin, congrArg ByteArray.data txt, raw, lim,
      congrArg inputBytes batch, congrArg out batch⟩

theorem checkedKey_iff (r : Certified) (i : Selection W) :
    checkedKey r = selectedKey i ↔ binds r i = true := by
  rw [GuestCoverage.binds, GuestCoverage.sameInput, decide_eq_true_eq]
  simp only [checkedKey, selectedKey, InputKey.mk.injEq]
  constructor
  · rintro ⟨a, b, c, d, e, f⟩
    exact ⟨a, b, c, d, e.symm, f.symm⟩
  · rintro ⟨a, b, c, d, e, f⟩
    exact ⟨a, b, c, d, e.symm, f.symm⟩

/-- Reuse the successful CLI replay, including its profile, image load,
sample check, stationary instruction and empty tape check. -/
def certificate (q : Command U) (r : Run) (ok : GuestPublication.replay q = some r) :
    Certified :=
  ⟨GuestRun.compile r.guest.image, r.guest.text, r.guest.budget, q.sample,
    r.cycles, r.result, (GuestPublication.source ok).2.2.2.2.2.2⟩

def readCommand (q : Command U) : Option Certified :=
  match h : GuestPublication.replay q with
  | none => none
  | some r => some (certificate q r h)

theorem readCommand_iff (q : Command U) (x : Certified) :
    readCommand q = some x ↔
      ∃ (r : Run) (ok : GuestPublication.replay q = some r), certificate q r ok = x := by
  unfold readCommand
  split
  · rename_i failure
    constructor
    · intro impossible
      contradiction
    · rintro ⟨r, ok, _⟩
      rw [failure] at ok
      contradiction
  · rename_i r ok
    constructor
    · exact fun eq => ⟨r, ok, Option.some.inj eq⟩
    · rintro ⟨s, hs, eq⟩
      have same := Option.some.inj (hs.symm.trans ok)
      subst s
      exact congrArg some eq

/-- Only the class keys are deduplicated for classification.
The source command list and the external population are left intact. -/
def collect (qs : List (Command U)) : List Certified := qs.filterMap readCommand

def classes (rs : List Certified) : Finset InputKey :=
  (rs.map checkedKey).toFinset

def hit (rs : List Certified) (i : Selection W) : Bool :=
  decide (selectedKey i ∈ classes rs)

theorem hit_iff (rs : List Certified) (i : Selection W) :
    hit rs i = true ↔ ∃ r ∈ rs, binds r i = true := by
  rw [hit, decide_eq_true_eq, classes, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨r, hr, eq⟩
    exact ⟨r, hr, (checkedKey_iff r i).mp eq⟩
  · rintro ⟨r, hr, ok⟩
    exact ⟨r, hr, (checkedKey_iff r i).mpr ok⟩

theorem origin (qs : List (Command U)) (i : Selection W) :
    hit (collect qs) i = true ↔
      ∃ q ∈ qs, ∃ r : Run, GuestPublication.replay q = some r ∧
        q.loaded.bin = i.guest.image ∧ q.loaded.text = i.guest.text ∧
        q.sample.tape = i.guest.raw ∧ q.limit = i.guest.budget ∧
        r.result.b = i.batch := by
  rw [hit_iff, collect]
  constructor
  · rintro ⟨x, hx, bind⟩
    obtain ⟨q, mem, read⟩ := List.mem_filterMap.mp hx
    obtain ⟨r, ok, rfl⟩ := (readCommand_iff q x).mp read
    obtain ⟨_, bin, txt, lim, _⟩ := GuestPublication.source ok
    obtain ⟨im, text, tape, cap, batch⟩ := (GuestCoverage.binds_iff _ i).mp bind
    exact ⟨q, mem, r, ok, bin.symm.trans im, txt.symm.trans text, tape,
      lim.symm.trans cap, batch⟩
  · rintro ⟨q, mem, r, ok, im, text, tape, cap, batch⟩
    obtain ⟨_, bin, txt, lim, _⟩ := GuestPublication.source ok
    refine ⟨certificate q r ok,
      List.mem_filterMap.mpr ⟨q, mem, (readCommand_iff q _).mpr ⟨r, ok, rfl⟩⟩, ?_⟩
    exact (GuestCoverage.binds_iff _ i).mpr
      ⟨bin.trans im, txt.trans text, tape, lim.trans cap, batch⟩

/-- The selected production authority fixes the guest. A source command
that generated this selection supplies its class automatically. -/
theorem selected_site {qs : List (Command U)} {q : Command U} {r : Run}
    {site : GuestPublication.Site} {b : FixedExecution.Bound U}
    (mem : q ∈ qs) (run : GuestPublication.replay q = some r)
    (sel : GuestPublication.selectSite q r site = some b) :
    hit (collect qs) (FixedExecution.selection b) = true := by
  obtain ⟨_, bin, text, lim, tape, _⟩ := GuestPublication.source run
  have link := GuestPublication.binding run sel
  apply (origin qs _).mpr
  refine ⟨q, mem, r, run, ?_⟩
  dsimp only [FixedExecution.selection]
  rw [link.guest, link.fields]
  exact ⟨bin.symm, text.symm, tape.symm, lim.symm, rfl⟩

/-- A fully validated publication needs no separate class alignment
hypothesis for its own authority. -/
theorem validated_site {B D : Type} {qs : List (Command U)} {q : Command U}
    {site : GuestPublication.Site} {m : FixedExecution.Engine B K α}
    {journal : BudgetProjection.Journal} {provider : V33.NativeRoute.Finalized.Provider}
    {pub : GuestPublication.Publication D} {r : Run} {b : FixedExecution.Bound U}
    {ticket : WorkStops.CPU.Reservation.Output D}
    {hist : ReleaseStream.History} {report : ReleaseStream.Report}
    (mem : q ∈ qs)
    (ok : GuestPublication.validate q site m journal provider pub =
      some (r, b, ticket, hist, report)) :
    hit (collect qs) (FixedExecution.selection b) = true := by
  rw [GuestPublication.validate_exact] at ok
  obtain ⟨run, sel, _⟩ := GuestPublication.checks ok
  exact selected_site mem run sel

/-- The real family constructor selects exactly the authority found by
the external label. The program built for the coin cannot change it. -/
theorem authority (labels : C → T) (jobs : T → FixedExecution.Bound U)
    (build : C → FixedExecution.App U → FixedExecution.Engine β K α)
    (qs : List (Command U)) (c : C) :
    hit (collect qs) ((FixedExecution.family labels jobs build).selected c) = true ↔
      ∃ q ∈ qs, ∃ r : Run, GuestPublication.replay q = some r ∧
        q.loaded.bin = (jobs (labels c)).app.loaded.bin ∧
        q.loaded.text = (jobs (labels c)).app.loaded.text ∧
        q.sample.tape = NC4.Sparse.bytesOf (jobs (labels c)).app.nd ∧
        q.limit = (jobs (labels c)).site.budget ∧
        r.result.b = V33.NativeRoute.Finalized.guestBatch
          (jobs (labels c)).site.old (jobs (labels c)).site.pending := by
  let b := jobs (labels c)
  have raw : b.guest.raw = NC4.Sparse.bytesOf b.app.nd := by
    rw [← b.tape, NC4.Sparse.bytes_words b.guest.decoded]
  change hit (collect qs) (FixedExecution.selection b) = true ↔ _
  rw [origin]
  dsimp only [FixedExecution.selection]
  rw [b.binary, b.text, raw, b.limit]

/-! ## Original indices and public labels -/

def matched (f : Family C T W S K α) (cs : Finset C) (rs : List Certified) :
    Finset C :=
  cs.filter fun c => hit rs (f.selected c) = true

def unmatched (f : Family C T W S K α) (cs : Finset C) (rs : List Certified) :
    Finset C :=
  cs.filter fun c => ¬ hit rs (f.selected c) = true

theorem unmatched_iff (f : Family C T W S K α) (cs : Finset C)
    (qs : List (Command U)) (c : C) :
    c ∈ unmatched f cs (collect qs) ↔
      c ∈ cs ∧ ∀ q ∈ qs, ∀ r : Run, GuestPublication.replay q = some r →
        ¬ (q.loaded.bin = (f.selected c).guest.image ∧
          q.loaded.text = (f.selected c).guest.text ∧
          q.sample.tape = (f.selected c).guest.raw ∧
          q.limit = (f.selected c).guest.budget ∧
          r.result.b = (f.selected c).batch) := by
  rw [unmatched, mem_filter, origin]
  constructor
  · rintro ⟨hc, bad⟩
    exact ⟨hc, fun q hq r ok eq => bad ⟨q, hq, r, ok, eq⟩⟩
  · rintro ⟨hc, bad⟩
    refine ⟨hc, ?_⟩
    rintro ⟨q, hq, r, ok, eq⟩
    exact bad q hq r ok eq

theorem partition (f : Family C T W S K α) (cs : Finset C) (rs : List Certified) :
    (matched f cs rs).card + (unmatched f cs rs).card = cs.card :=
  Finset.card_filter_add_card_filter_not (s := cs)
    (fun c => hit rs (f.selected c) = true)

theorem matched_covered [DecidableEq T] (f : Family C T W S K α)
    (valid : Digest → Prop) (cs : Finset C) (rs : List Certified) :
    GuestCoverage.Covered f valid (matched f cs rs) rs.get := by
  apply GuestCoverage.covered_all
  intro t ht
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨r, hr, bind⟩ := (hit_iff rs (f.selected c)).mp (mem_filter.mp hc).2
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
  exact ⟨⟨j, hj⟩, bind⟩

noncomputable section
open scoped Classical

/-- The original guarded class obligation fails on precisely these input
indices. This set does not inspect a reported result. -/
def requiredMissing (f : Family C T W S K α) (valid : Digest → Prop)
    (cs : Finset C) (rs : List Certified) : Finset C :=
  (unmatched f cs rs).filter fun c =>
    LocalPrices.indexed (f.selected c) ∧
      valid (regs (outputStatement (f.selected c).batch))

theorem covered_iff [DecidableEq T] (f : Family C T W S K α)
    (valid : Digest → Prop) (cs : Finset C) (rs : List Certified) :
    GuestCoverage.Covered f valid cs rs.get ↔
      requiredMissing f valid cs rs = ∅ := by
  rw [requiredMissing, Finset.filter_eq_empty_iff]
  constructor
  · intro cover c hc guard
    obtain ⟨mem, miss⟩ := mem_filter.mp hc
    obtain ⟨j, yes⟩ := cover (f.tag c) (Finset.mem_image_of_mem f.tag mem) guard.1 guard.2
    exact miss ((hit_iff rs (f.selected c)).mpr ⟨rs.get j, List.get_mem _ j, yes⟩)
  · intro empty t ht indexed accepted
    obtain ⟨c, mem, rfl⟩ := Finset.mem_image.mp ht
    have pass : hit rs (f.selected c) = true := by
      by_contra bad
      exact @empty c (mem_filter.mpr ⟨mem, bad⟩) ⟨indexed, accepted⟩
    obtain ⟨r, hr, yes⟩ := (hit_iff rs (f.selected c)).mp pass
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨⟨j, hj⟩, yes⟩

end

/-! ## Exact bounded semantics for a supplied digest -/

/-- Preserve a terminal guest value through the remaining steps. The
digest here can be any claimed value, including a different batch's. -/
theorem extend_claim {s : RV.State} {d : Digest}
    (stop : V33.Guest.Exit.stopped s)
    (lo : V33.Guest.Exit.result s 10 = d)
    (hi : V33.Guest.Exit.result s 18 = blank) (n : Nat) :
    ∃ t, V33.Guest.Exit.run n s = some t ∧ V33.Guest.Exit.stopped t ∧
      V33.Guest.Exit.result t 10 = d ∧ V33.Guest.Exit.result t 18 = blank := by
  induction n generalizing s with
  | zero => exact ⟨s, rfl, stop, lo, hi⟩
  | succ n ih =>
    obtain ⟨u, step, pc, registers, rom, _⟩ := V33.Guest.Exit.stutter s stop
    have same (i : Nat) : V33.Guest.Exit.result u i = V33.Guest.Exit.result s i :=
      funext fun _ => registers _
    have terminal : V33.Guest.Exit.stopped u := by
      unfold V33.Guest.Exit.stopped
      rw [pc, rom]
      exact stop
    obtain ⟨t, ran, done⟩ := ih terminal ((same 10).trans lo) ((same 18).trans hi)
    rw [V33.Guest.Exit.run, step, Option.bind_some]
    exact ⟨t, ran, done⟩

/-- Read the architectural result only at a successful halt with the
required blank upper register bank. -/
def readClaim (s : RV.State) : Option Digest :=
  if V33.Guest.Exit.successPC s = true ∧
      List.ofFn (V33.Guest.Exit.result s 18) = List.ofFn blank then
    some (V33.Guest.Exit.result s 10)
  else none

theorem readClaim_iff (s : RV.State) (d : Digest) :
    readClaim s = some d ↔ V33.Guest.Exit.stopped s ∧
      V33.Guest.Exit.result s 10 = d ∧ V33.Guest.Exit.result s 18 = blank := by
  constructor
  · intro h
    unfold readClaim at h
    split at h
    · rename_i ok
      exact ⟨(V33.Guest.Exit.successPC_iff s).mp ok.1,
        Option.some.inj h, NativeChain.Boundary.ofFn_eq ok.2⟩
    · contradiction
  · rintro ⟨stop, lo, hi⟩
    have yes := (V33.Guest.Exit.successPC_iff s).mpr stop
    unfold readClaim
    split
    · exact congrArg some lo
    · rename_i no
      exact False.elim (no ⟨yes, by rw [hi]⟩)

/-- Full-budget execution uses only the preselected decoded guest. -/
def runClaim (g : GuestInput.Data) : Option Digest :=
  let c := GuestRun.compile g.image
  ((GuestRun.run c g.budget (GuestRun.start g.tape)).map
    (GuestRun.view c.image)).bind readClaim

theorem runClaim_iff (g : GuestInput.Data) (d : Digest) :
    runClaim g = some d ↔ GuestInput.runs g d := by
  have eq : runClaim g =
      (V33.Guest.Exit.run g.budget (V33.Guest.Exit.boot g.image g.tape)).bind readClaim := by
    exact congrArg (fun x : Option RV.State => x.bind readClaim)
      (GuestRun.from_boot (GuestRun.compile g.image) g.budget g.tape)
  rw [eq, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨s, run, ok⟩
    exact ⟨g.budget, s, le_rfl, run, (readClaim_iff s d).mp ok⟩
  · rintro ⟨n, s, le, run, stop, lo, hi⟩
    change n ≤ g.budget at le
    change V33.Guest.Exit.run n (V33.Guest.Exit.boot g.image g.tape) = some s at run
    obtain ⟨k, add⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨t, tail, done⟩ := extend_claim stop lo hi k
    refine ⟨t, ?_, (readClaim_iff t d).mpr done⟩
    rw [add]
    exact V33.Guest.Exit.run_join run tail

/-- A fast class hit and a fresh bounded execution have the same value.
An optional full replay never adds a command to the observed archive. -/
def resolve (rs : List Certified) (i : Selection W) : Option Digest :=
  if hit rs i then some (regs (outputStatement i.batch)) else runClaim i.guest

theorem resolve_eq (rs : List Certified) (i : Selection W) :
    resolve rs i = runClaim i.guest := by
  unfold resolve
  split
  · rename_i pass
    obtain ⟨r, _, ok⟩ := (hit_iff rs i).mp pass
    exact ((runClaim_iff i.guest _).mpr (GuestCoverage.selected_runs r i ok)).symm
  · rfl

/-- Byte equality of serialized Core pairs is exact, including absence. -/
theorem serialized_iff (x y : Result) :
    BudgetProjection.serialize x = BudgetProjection.serialize y ↔ x = y := by
  constructor
  · intro h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some p => simp [BudgetProjection.serialize] at h
    | some p =>
      cases y with
      | none => simp [BudgetProjection.serialize] at h
      | some q =>
        have parts := NativeChain.Boundary.payload_eq
          (show NativeChain.Boundary.payload p.1 p.2 = NativeChain.Boundary.payload q.1 q.2
           from Option.some.inj h)
        exact congrArg some (Prod.ext parts.1 parts.2)
  · exact fun e => congrArg BudgetProjection.serialize e

def expected (rs : List Certified) (i : Selection W) : Result :=
  (resolve rs i).map fun d => (regs V33.Guest.key, d)

/-- A reported pair is compared to the result of bounded execution.
With no reported pair there is no wrong return. -/
def bad (rs : List Certified) (i : Selection W) (z : Result) : Bool :=
  z.isSome && decide (BudgetProjection.serialize z ≠ BudgetProjection.serialize (expected rs i))

theorem bad_iff (rs : List Certified) (i : Selection W) (z : Result)
    (valid : Digest → Prop) :
    bad rs i z = true ↔ wrong (model valid) (observation i.guest z) := by
  have idEq : (model valid).id = regs V33.Guest.key := by
    unfold ReleaseReadback.model
    exact V33.Pinned.registered.symm
  rw [bad, Bool.and_eq_true, decide_eq_true_eq, ne_eq, serialized_iff]
  cases z with
  | none =>
    simp [wrong, observation]
  | some p =>
    obtain ⟨id, claim⟩ := p
    have eq : some (id, claim) = expected rs i ↔
        id = regs V33.Guest.key ∧ GuestInput.runs i.guest claim := by
      rw [expected, resolve_eq, ← runClaim_iff]
      constructor
      · intro h
        obtain ⟨x, hx, pair⟩ := Option.map_eq_some_iff.mp h.symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
        exact ⟨rfl, hx⟩
      · rintro ⟨rfl, hx⟩
        rw [hx, Option.map_some]
    rw [eq]
    change (true = true ∧ ¬ (id = regs V33.Guest.key ∧ GuestInput.runs i.guest claim)) ↔
      ∃ a b, some (id, claim) = some (a, b) ∧ (a ≠ (model valid).id ∨ ¬ GuestInput.runs i.guest b)
    rw [idEq, and_iff_right (Eq.refl true)]
    constructor
    · intro no
      refine ⟨id, claim, rfl, ?_⟩
      by_cases same : id = regs V33.Guest.key
      · exact Or.inr (fun ran => no ⟨same, ran⟩)
      · exact Or.inl same
    · rintro ⟨a, b, pair, no⟩ yes
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj pair)
      exact no.elim (fun ne => ne yes.1) (fun fail => fail yes.2)

/-- Only a reported outcome enters the finite wrong set. This function
uses the real external index for its filter, independently of the key. -/
def wrongIndices (f : Family C T W S K α) (cs : Finset C)
    (rs : List Certified) (result : C → Result) : Finset C :=
  cs.filter fun c => bad rs (f.selected c) (result c) = true

/-- A fast test for a correctly formed selected return with archive
support. No fallback machine execution is performed by this test. -/
def supported (rs : List Certified) (i : Selection W) (z : Result) : Bool :=
  hit rs i && decide (BudgetProjection.serialize z =
    BudgetProjection.serialize (some (regs V33.Guest.key, regs (outputStatement i.batch))))

theorem supported_iff (rs : List Certified) (i : Selection W) (z : Result) :
    supported rs i z = true ↔ hit rs i = true ∧
      z = some (regs V33.Guest.key, regs (outputStatement i.batch)) := by
  rw [supported, Bool.and_eq_true, decide_eq_true_eq, serialized_iff]

theorem supported_good {rs : List Certified} {i : Selection W} {z : Result}
    (pass : supported rs i z = true) : ¬ bad rs i z = true := by
  obtain ⟨mem, eq⟩ := (supported_iff rs i z).mp pass
  have exp : expected rs i = z := by
    rw [expected, resolve, ite_eq_left mem]
    exact eq.symm
  rw [bad, Bool.and_eq_true, decide_eq_true_eq, exp]
  exact fun h => h.2 rfl

/-- Keep the core bytes from an accepted per-occurrence observation.
This entry point uses the executable authority check. It never obtains
the independent delivery from the observation. -/
def checkedCore (i : Selection W) (p : FixedInputs.Program S K α)
    (ev : Evidence β) : Option Buf :=
  ev.capture.bind fun o =>
    (GuestPublication.returnAt i p ev.journal ev.provider o).map fun _ => o.call.core

theorem checkedCore_eq (i : Selection W) (p : FixedInputs.Program S K α)
    (ev : Evidence β) :
    checkedCore i p ev = BudgetProjection.serialize
      (BudgetProjection.replayed i p ev.journal ev.provider ev.capture) := by
  rw [BudgetProjection.encoded]
  simp only [checkedCore, BudgetProjection.acceptedBytes,
    GuestPublication.return_exact, BudgetProjection.verify_eq]

/-- The fast test uses only byte equality and the class cache. No second
guest execution is needed to produce the unresolved index list. -/
def review (i : Selection W) (p : FixedInputs.Program S K α)
    (ev : Evidence β) (rs : List Certified) (z : Result) : Bool :=
  z.isSome && decide (BudgetProjection.serialize z ≠ checkedCore i p ev ∨
    ¬ hit rs i = true)

def audit (f : Family C T W S K α) (obs : C → Evidence β)
    (cs : Finset C) (rs : List Certified) (result : C → Result) : Finset C :=
  cs.filter fun c =>
    review (f.selected c) (f.program c) (obs c) rs (result c) = true

/-- For a successful authority validation, an arbitrary independent
delivery needs review exactly when it reports different bytes.
In particular a missing delivery is not converted into a reported pair. -/
theorem validated_review {B D : Type} {qs : List (Command U)} {q : Command U}
    {site : GuestPublication.Site} {m : FixedExecution.Engine B K α}
    {journal : BudgetProjection.Journal} {provider : V33.NativeRoute.Finalized.Provider}
    {pub : GuestPublication.Publication D} {r : Run} {b : FixedExecution.Bound U}
    {ticket : WorkStops.CPU.Reservation.Output D}
    {hist : ReleaseStream.History} {report : ReleaseStream.Report}
    (mem : q ∈ qs)
    (ok : GuestPublication.validate q site m journal provider pub =
      some (r, b, ticket, hist, report)) (z : Result) :
    let i := FixedExecution.selection b
    let p := FixedExecution.compile (FixedExecution.driver b.app m)
    let ev : Evidence D := ⟨journal, provider, some (GuestPublication.observe q site b pub)⟩
    BudgetProjection.serialize (some report.pair) = some pub.core ∧
      (review i p ev (collect qs) z = true ↔ z ≠ none ∧ z ≠ some report.pair) := by
  intro i p ev
  have yes := validated_site mem ok
  rw [GuestPublication.validate_exact] at ok
  obtain ⟨_, _, _, returns⟩ := GuestPublication.checks ok
  have v : BudgetProjection.verify i p journal provider
      (GuestPublication.observe q site b pub) = some (ticket, hist, report) :=
    (BudgetProjection.verify_eq i p journal provider
      (GuestPublication.observe q site b pub)).trans returns
  have bytes : BudgetProjection.serialize (some report.pair) = some pub.core :=
    (BudgetProjection.operational v).2
  change FixedInputs.checkReturn i p journal provider
    (GuestPublication.observe q site b pub) = some (ticket, hist, report) at returns
  have core : checkedCore i p ev = some pub.core := by
    change ((GuestPublication.returnAt i p journal provider
      (GuestPublication.observe q site b pub)).map fun _ => pub.core) = _
    rw [GuestPublication.return_exact, returns, Option.map_some]
  refine ⟨bytes, ?_⟩
  change hit (collect qs) i = true at yes
  rw [review, Bool.and_eq_true, decide_eq_true_eq, core, ← bytes,
    ne_eq, serialized_iff, Option.isSome_iff_ne_none]
  exact and_congr_right fun _ =>
    ⟨fun h => h.resolve_right (fun miss => miss yes), fun h => Or.inl h⟩

open scoped Classical
noncomputable section

variable (f : Family C T W S K α) (obs : C → Evidence β)
  (cs : Finset C) (rs : List Certified) (result : C → Result)

/-- The original unconditioned event, with equality of finite sets. -/
theorem wrongIndices_exact (valid : Digest → Prop) :
    wrongIndices f cs rs result =
      cs.filter fun c => wrong (model valid)
        (observation (f.input (f.tag c)) (result c)) := by
  ext c
  rw [wrongIndices, mem_filter, mem_filter]
  exact and_congr_right fun _ => bad_iff rs (f.selected c) (result c) valid

/-- Even a completely different certificate cache changes only the
amount of fallback execution, never the resulting wrong set. -/
theorem cache_independent (other : List Certified) :
    wrongIndices f cs rs result = wrongIndices f cs other result := by
  rw [wrongIndices_exact f cs rs result (fun _ => True),
    wrongIndices_exact f cs other result (fun _ => True)]

/-! ## The actual return checker and the accepted classes -/

/-- Recover the selected batch from the same checked candidate, including
the captured tape, request ID and the original Core register order. -/
theorem replay_authority (c : C) (live : BudgetProjection.replay f obs c ≠ none) :
    ∃ o : HistoryRead.Observation β, (obs c).capture = some o ∧
      o.call.requestId = (f.selected c).batchId ∧
      o.call.tapeLE = (f.selected c).guest.raw ∧
      (f.selected c).batch = V33.NativeRoute.Finalized.guestBatch
        o.call.old o.call.pending ∧
      BudgetProjection.replay f obs c =
        some (regs V33.Guest.key, regs (outputStatement (f.selected c).batch)) := by
  obtain ⟨_, _, o, v, captured, pass, ret⟩ :=
    BudgetProjection.replay_stop f obs c live
  obtain ⟨ticket, hist, report⟩ := v
  have checked := (BudgetProjection.checked pass).1
  rw [BudgetProjection.verify_eq] at pass
  obtain ⟨_, id, _, _, _, tape, batch, _⟩ :=
    FixedInputs.checked (f.selected c) (f.program c) (bits := 32)
      le_rfl (fun _ => 0) pass
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, pair, _⟩ :=
    HistoryRead.correspondence (bits := 32) le_rfl (fun _ => 0) checked
  rw [← batch] at pair
  exact ⟨o, captured, id, tape, batch, ret.trans (congrArg some pair)⟩

/-- Every reported index with a missing or different replay, exactly. -/
def deliveryFault : Finset C :=
  cs.filter fun c => result c ≠ none ∧ result c ≠ BudgetProjection.replay f obs c

/-- A report already in deliveryFault does not enter this second set.
This set contains the agreed reports missing a checked guest class. -/
def guestGap : Finset C :=
  cs.filter fun c => result c ≠ none ∧ result c = BudgetProjection.replay f obs c ∧
    ¬ hit rs (f.selected c) = true

/-- A report with matching replay and a checked execution certificate. -/
def admitted : Finset C :=
  cs.filter fun c => result c ≠ none ∧ result c = BudgetProjection.replay f obs c ∧
    hit rs (f.selected c) = true

/-- Missing and disagreeing returns are computed from the supplied
evidence and independently reported results. -/
def missingReplay : Finset C :=
  cs.filter fun c => result c ≠ none ∧ BudgetProjection.replay f obs c = none

def differentReplay : Finset C :=
  cs.filter fun c => result c ≠ none ∧ BudgetProjection.replay f obs c ≠ none ∧
    result c ≠ BudgetProjection.replay f obs c

theorem deliveryCover :
    ReceiptCoverage.DeliveryCover cs result (BudgetProjection.replay f obs)
      (missingReplay f obs cs result) (differentReplay f obs cs result) := by
  constructor
  · intro c mem ret outside absent
    exact outside (mem_filter.mpr ⟨mem, ret, absent⟩)
  · intro c mem ret live outside
    by_contra ne
    exact outside (mem_filter.mpr ⟨mem, ret, live, ne⟩)

theorem delivery_exact :
    ReceiptCoverage.exceptionUnion cs result
      (missingReplay f obs cs result) (differentReplay f obs cs result) =
      deliveryFault f obs cs result := by
  ext c
  rw [ReceiptCoverage.mem_exceptionUnion, deliveryFault, mem_filter]
  constructor
  · rintro ⟨hc, ret, h⟩
    refine ⟨hc, ret, ?_⟩
    rcases h with hm | hd
    · have absent := (mem_filter.mp hm).2.2
      exact fun eq => ret (eq.trans absent)
    · exact (mem_filter.mp hd).2.2.2
  · rintro ⟨hc, ret, ne⟩
    refine ⟨hc, ret, ?_⟩
    by_cases absent : BudgetProjection.replay f obs c = none
    · exact Or.inl (mem_filter.mpr ⟨hc, ret, absent⟩)
    · exact Or.inr (mem_filter.mpr ⟨hc, ret, absent, ne⟩)

theorem admitted_covered [DecidableEq T] (valid : Digest → Prop) :
    GuestCoverage.Covered f valid (admitted f obs cs rs result) rs.get := by
  intro t ht
  refine matched_covered f valid cs rs t ?_
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨mem, _, _, yes⟩ := mem_filter.mp hc
  exact Finset.mem_image_of_mem f.tag (mem_filter.mpr ⟨mem, yes⟩)

theorem admitted_supported {c : C} (hc : c ∈ admitted f obs cs rs result) :
    supported rs (f.selected c) (result c) = true := by
  obtain ⟨_, ret, same, guest⟩ := mem_filter.mp hc
  have live : BudgetProjection.replay f obs c ≠ none := fun e => ret (same.trans e)
  obtain ⟨_, _, _, _, _, pair⟩ := replay_authority f obs c live
  exact (supported_iff ..).mpr ⟨guest, same.trans pair⟩

/-- A concrete certificate for each admitted return recovers both
the selected statement and the exact decoded tape. -/
theorem admitted_execution {c : C} (hc : c ∈ admitted f obs cs rs result) :
    ∃ r ∈ rs, NC4.Sparse.wordsOf r.sample.tape = some (f.selected c).guest.tape ∧
      r.report.b = (f.selected c).batch ∧
      result c = some (regs V33.Guest.key, regs (outputStatement r.report.b)) ∧
      V33.Guest.Boot.InputExecution (f.selected c).guest.image (f.selected c).guest.text
        (f.selected c).guest.budget (f.selected c).guest.raw r.report.b := by
  obtain ⟨yes, pair⟩ := (supported_iff ..).mp
    (admitted_supported f obs cs rs result hc)
  obtain ⟨r, mem, ok⟩ := (hit_iff ..).mp yes
  obtain ⟨tape, executed⟩ := GuestCoverage.selected_execution r (f.selected c) ok
  have eq := ((GuestCoverage.binds_iff ..).mp ok).2.2.2.2
  refine ⟨r, mem, tape, eq, ?_, ?_⟩
  · rw [eq]
    exact pair
  · rw [eq]
    exact executed

/-- Retain all external indices. A report with two missing kinds of
evidence is debited only once. -/
def outstanding : Finset C :=
  deliveryFault f obs cs result ∪ guestGap f obs cs rs result

theorem outstanding_iff (c : C) :
    c ∈ outstanding f obs cs rs result ↔
      c ∈ cs ∧ result c ≠ none ∧
        (result c ≠ BudgetProjection.replay f obs c ∨ ¬ hit rs (f.selected c) = true) := by
  rw [outstanding, mem_union, deliveryFault, guestGap, mem_filter, mem_filter]
  constructor
  · rintro (⟨mem, ret, ne⟩ | ⟨mem, ret, _, miss⟩)
    · exact ⟨mem, ret, Or.inl ne⟩
    · exact ⟨mem, ret, Or.inr miss⟩
  · rintro ⟨mem, ret, h⟩
    by_cases same : result c = BudgetProjection.replay f obs c
    · exact Or.inr ⟨mem, ret, same, h.resolve_left (fun ne => ne same)⟩
    · exact Or.inl ⟨mem, ret, same⟩

/-- The executable test produces exactly the exceptional original coins,
including when the command list or the evidence is empty. -/
theorem audit_exact :
    audit f obs cs rs result = outstanding f obs cs rs result := by
  ext c
  rw [audit, mem_filter, review, Bool.and_eq_true, decide_eq_true_eq,
    checkedCore_eq, ne_eq, serialized_iff, Option.isSome_iff_ne_none]
  exact (outstanding_iff f obs cs rs result c).symm

theorem outstanding_card :
    (outstanding f obs cs rs result).card =
      BudgetProjection.errors f obs cs result + (guestGap f obs cs rs result).card := by
  have disjoint : Disjoint (deliveryFault f obs cs result) (guestGap f obs cs rs result) := by
    refine Finset.disjoint_left.mpr ?_
    intro c he hg
    exact (mem_filter.mp he).2.2 (mem_filter.mp hg).2.2.1
  rw [outstanding, Finset.card_union_of_disjoint disjoint, BudgetProjection.errors_eq,
    deliveryFault]

theorem wrong_subset :
    wrongIndices f cs rs result ⊆ outstanding f obs cs rs result := by
  intro c hc
  obtain ⟨mem, err⟩ := mem_filter.mp hc
  have ret : result c ≠ none :=
    Option.isSome_iff_ne_none.mp (Bool.and_eq_true_iff.mp err).1
  apply (outstanding_iff f obs cs rs result c).mpr
  refine ⟨mem, ret, ?_⟩
  by_cases same : result c = BudgetProjection.replay f obs c
  · right
    intro yes
    have ha : c ∈ admitted f obs cs rs result := mem_filter.mpr ⟨mem, ret, same, yes⟩
    exact supported_good (admitted_supported f obs cs rs result ha) err
  · exact Or.inl same

/-- Exact fallback. Only unresolved original indices need the direct
digest comparison. With no archived class this uses the bounded machine
on the selected tape. Missing evidence is never treated as a failure to
execute, and the external result is never rewritten. -/
theorem residual_exact (valid : Digest → Prop) :
    (cs.filter fun c => wrong (model valid)
      (observation (f.input (f.tag c)) (result c))) =
      (outstanding f obs cs rs result).filter fun c =>
        bad rs (f.selected c) (result c) = true := by
  rw [← wrongIndices_exact f cs rs result valid]
  ext c
  constructor
  · intro hc
    exact mem_filter.mpr ⟨wrong_subset f obs cs rs result hc, (mem_filter.mp hc).2⟩
  · intro hc
    obtain ⟨mem, err⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨((outstanding_iff f obs cs rs result c).mp mem).1, err⟩

/-! ## Two applications on the whole external population -/

/-- An unmatched class may still have a positive execution. Retain only
indices where the selected claim actually fails the bounded RV test and
the two original public guards both hold. No result filter is used. -/
def blocked (valid : Digest → Prop) : Finset C :=
  (requiredMissing f valid cs rs).filter fun c =>
    runClaim (f.selected c).guest ≠ some (regs (outputStatement (f.selected c).batch))

theorem blocked_iff (valid : Digest → Prop) :
    blocked f cs rs valid = ∅ ↔
      ∀ c ∈ cs, LocalPrices.guestLink (f.selected c) valid := by
  rw [blocked, Finset.filter_eq_empty_iff]
  constructor
  · intro empty c hc indexed good
    by_cases yes : hit rs (f.selected c) = true
    · obtain ⟨r, _, ok⟩ := (hit_iff rs (f.selected c)).mp yes
      exact (GuestCoverage.selected_execution r (f.selected c) ok).2
    · have miss : c ∈ requiredMissing f valid cs rs :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hc, yes⟩, indexed, good⟩
      have eq : runClaim (f.selected c).guest =
          some (regs (outputStatement (f.selected c).batch)) :=
        Classical.byContradiction (@empty c miss)
      exact (GuestInput.input_iff _ _).mp ((runClaim_iff _ _).mp eq)
  · intro links c hc no
    obtain ⟨mem, indexed, good⟩ := mem_filter.mp hc
    have run := links c (mem_filter.mp mem).1 indexed good
    exact no ((runClaim_iff _ _).mpr ((GuestInput.input_iff _ _).mpr run))

/-- Original receipt route. The only guest-side test is emptiness of
the residual bounded-execution failures, which permits missing command
classes. The mismatch count comes from the original return checker. -/
theorem receipt_140 [DecidableEq T] (valid : Digest → Prop)
    (a : C → LocalPrices.Assignment) {bits : Nat} (fallback : Adapter.Reader)
    (join : ∀ c, Sequence.Joined (FixedInputs.policy (f.program c))
      (f.program c).count [])
    (width : 32 ≤ bits) (live : cs.Nonempty) (e : Nat)
    (clear : blocked f cs rs valid = ∅)
    (room : ∀ c ∈ cs,
      (LocalPrices.residualTags (f.selected c) (f.program c)
        valid (join c) (a c)).card ≤
        (MeasuredBudget.remaining (a c).n - LocalPrices.debit (a c).sheet) * 32768)
    (paid : ReceiptCoverage.countsFit cs.card (deliveryFault f obs cs result).card
      (ReceiptCoverage.actualDebit f valid cs a bits fallback)) :
    0 < cs.card ∧
      (cs.filter fun c => wrong (model valid)
        (observation (f.input (f.tag c)) (result c))).card * 2^140 ≤ cs.card := by
  refine LocalPrices.receipt_140
    (family := f) (obs := obs) (join := join) (valid := valid)
    (cs := cs) (a := a) (bits := bits) width fallback live result e
    ((blocked_iff f cs rs valid).mp clear) room ?_
  rw [ReceiptCoverage.units_eq, BudgetProjection.errors_eq]
  exact (ReceiptCoverage.charged_iff _ _ _ (Finset.card_pos.mpr live)).mpr paid

/-- The existing public room is strictly below the total 140-bit target.
Charging unresolved original occurrences in full is sufficient even if
nothing at all is known about their outputs. -/
theorem count_bound {N E spent : Nat} (paid : ReceiptCoverage.countsFit N E spent) :
    E * 2^140 ≤ N := by
  have room : MeasuredBudget.publicRoom ≤ 2^69 := by
    rw [MeasuredBudget.publicRoom]
    decide
  unfold ReceiptCoverage.countsFit at paid
  have lim : E * 2^209 ≤ MeasuredBudget.publicRoom * N :=
    (Nat.le_add_left _ _).trans paid
  refine Nat.le_of_mul_le_mul_right ?_ (by decide : 0 < (2 : Nat)^69)
  rw [Nat.mul_assoc, ← Nat.pow_add, show 140 + 69 = 209 by rfl, Nat.mul_comm N (2^69)]
  exact lim.trans (Nat.mul_le_mul_right N room)

/-- Deterministic alternative for incomplete evidence. Charge every
unresolved reported coin in full within the same public allowance,
including every replay disagreement. All other reports have an actual
guest execution by admitted_execution. No certificate is required for
an unsuccessful coin. No full-coverage or oracle premise is used. -/
theorem receipt_140_partial (valid : Digest → Prop)
    (a : C → LocalPrices.Assignment) (bits : Nat) (fallback : Adapter.Reader)
    (live : cs.Nonempty)
    (paid : ReceiptCoverage.countsFit cs.card
      (BudgetProjection.errors f obs cs result + (guestGap f obs cs rs result).card)
      (ReceiptCoverage.actualDebit f valid cs a bits fallback)) :
    0 < cs.card ∧
      (cs.filter fun c => wrong (model valid)
        (observation (f.input (f.tag c)) (result c))).card * 2^140 ≤ cs.card := by
  rw [← outstanding_card f obs cs rs result] at paid
  rw [← wrongIndices_exact f cs rs result valid]
  exact ⟨Finset.card_pos.mpr live,
    (Nat.mul_le_mul_right (2^140) (Finset.card_le_card
      (wrong_subset f obs cs rs result))).trans (count_bound paid)⟩

/-- Specialization to one preselected production authority per label.
Compile the real engine family and derive the book from the observed CLI
commands. The external result and the evidence map stay independent. -/
theorem production {B : Type}
    (labels : C → T) (jobs : T → FixedExecution.Bound U)
    (build : C → FixedExecution.App U → FixedExecution.Engine B K α)
    (commands : List (Command U)) (valid : Digest → Prop)
    (a : C → LocalPrices.Assignment) (bits : Nat) (fallback : Adapter.Reader)
    (live : cs.Nonempty)
    (paid :
      let family := FixedExecution.family labels jobs build
      ReceiptCoverage.countsFit cs.card
        (audit family obs cs (collect commands) result).card
        (ReceiptCoverage.actualDebit family valid cs a bits fallback)) :
    0 < cs.card ∧
      (cs.filter fun c => wrong (model valid)
        (observation (jobs (labels c)).guest (result c))).card * 2^140 ≤ cs.card := by
  refine receipt_140_partial (FixedExecution.family labels jobs build)
    obs cs (collect commands) result valid a bits fallback live ?_
  rw [← outstanding_card, ← audit_exact]
  exact paid

end

#print axioms InputKey
#print axioms selectedKey
#print axioms checkedKey
#print axioms selectedKey_iff
#print axioms checkedKey_iff
#print axioms certificate
#print axioms readCommand
#print axioms readCommand_iff
#print axioms collect
#print axioms classes
#print axioms hit
#print axioms hit_iff
#print axioms origin
#print axioms selected_site
#print axioms validated_site
#print axioms authority
#print axioms matched
#print axioms unmatched
#print axioms unmatched_iff
#print axioms partition
#print axioms matched_covered
#print axioms requiredMissing
#print axioms covered_iff
#print axioms extend_claim
#print axioms readClaim
#print axioms readClaim_iff
#print axioms runClaim
#print axioms runClaim_iff
#print axioms resolve
#print axioms resolve_eq
#print axioms serialized_iff
#print axioms expected
#print axioms bad
#print axioms bad_iff
#print axioms wrongIndices
#print axioms supported
#print axioms supported_iff
#print axioms supported_good
#print axioms checkedCore
#print axioms checkedCore_eq
#print axioms review
#print axioms audit
#print axioms validated_review
#print axioms wrongIndices_exact
#print axioms cache_independent
#print axioms replay_authority
#print axioms deliveryFault
#print axioms guestGap
#print axioms admitted
#print axioms missingReplay
#print axioms differentReplay
#print axioms deliveryCover
#print axioms delivery_exact
#print axioms admitted_covered
#print axioms admitted_supported
#print axioms admitted_execution
#print axioms outstanding
#print axioms outstanding_iff
#print axioms audit_exact
#print axioms outstanding_card
#print axioms wrong_subset
#print axioms residual_exact
#print axioms blocked
#print axioms blocked_iff
#print axioms receipt_140
#print axioms count_bound
#print axioms receipt_140_partial
#print axioms production

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.AcceptedClasses
