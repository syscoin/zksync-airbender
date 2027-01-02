import NativeWorkReleaseCoverageCount
import NativeWorkSourceReadback
import NativeWorkMemoryDecode
import NativeWorkReleaseIndependent
import NativeWorkReleaseDebits
import NativeWorkReceiptCoverage
import NativeWorkTraceCover
import NativeWorkFixedExecution

/-!
FF09 v33. The outer index is the original coin. A panel is an independent
set of proposed representatives of *ideal tables for one coin*. It never
changes the number of coins. Replay every row through the registered
driver, including its quota, stopping rule, repeated reads and padding.
Check distinctness and completeness by exact normalized fiber masses.
No table weight is assigned to the fixed hash or to the archive.

The two executable tests serve different purposes. Any incomplete panel can
disprove affordability. The sufficient certificate checks completeness
before using a panel as an upper cover. There is no residual input count.
The boundary upper check deliberately keeps unresolved projections.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option exponentiation.threshold 2048
set_option maxHeartbeats 4200000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCensus

open Finset QueryOracle FreshTrials WorkView WorkStops.CPU WorkStops.CPU.Bridge
open NativeMemoryTrials (space Draw)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open NativeChain (Digest)
open FixedInputs (Selection Program)
open FixedExecution (App Bound Engine driver selection)
open BudgetProjection (Evidence Result Journal)
open GuestPublication (Command)
open LocalPrices (Assignment)
open ReleaseDebits (Code code registered)
open ReleaseIndependent (Readback native prepare)
open ReleaseCoverageCount (Pick Event)
open V33.Guest (key regs outputStatement Buf)
open scoped Classical

attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Fintype.card
  V33.Guest.keccak V33.NativeRoute.Release.output ReleaseReadback.model
  RetainedEpilogue.Unified.Statement.hash GuestPublication.replay
  GuestPublication.publication ReleaseStream.check

variable {U B C T K A D W S J I : Type}

/-! ## Replaying the table, with no enumeration of its unused coordinates -/

abbrev TableRow := VectorTable Request
abbrev History := Log Request

structure Panel where
  n : Nat
  row : Fin n → TableRow

def Panel.indices (p : Panel) : Finset (Fin p.n) := univ

/-- Only the two book constructors are needed to recover the read mode. -/
def memoryMode (m : Engine B K A) (j : Request) : Bool :=
  match m.book j.1 with
  | .lookup .. => false
  | .memory .. => true

section Driver
variable (b : Bound U) (m : Engine B K A)
local notation "prog" => OuterSource.program b m
local notation "sc" => FixedInputs.stopped (selection b) prog
local notation "nextRead" => FixedExecution.askNext (driver b.app m)

def runLog (g : TableRow) : History :=
  Procedure.terminal (WorkView.lift (memoryMode m) nextRead)
    (fun j => (g j).val) (m.count * 2^64) []

def view (h : History) : Seen Request :=
  WorkView.project (memoryMode m) nextRead h

theorem mode_eq : memoryMode m = mode sc := by
  funext j
  change memoryMode m j =
    modeOf ((m.book j.1).test ((m.book j.1).rows (m.rows j) j.2) j.2)
  unfold memoryMode
  cases m.book j.1 <;> rfl

theorem next_eq : nextRead = (sc).next :=
  funext (FixedExecution.ask_eq b (driver b.app m))

theorem runLog_eq (g : TableRow) : runLog b m g = trace sc g := by
  rw [runLog,mode_eq b m,next_eq b m]
  rfl

theorem view_eq (h : History) : view b m h = visible sc h := by
  rw [view,mode_eq b m,next_eq b m]
  rfl

end Driver

/-- Use the entire raw reply for distinctness, including the inactive
stream. Only the forward congruence of this encoding is needed. -/
structure ReadStamp where
  address : List NativeSampler.DrawLayout.Word
  lookup : Nat × NativeSampler.LookupWork.Pair
  trial : Nat
  trials : List (List Nat)
  finalDraw : List Nat
  deriving DecidableEq

def stamp (h : History) : List ReadStamp :=
  h.map fun r =>
    let x := r.2
    ⟨ReleaseDebits.address r.1,x.1,x.2.1,
      List.ofFn (fun i => NativeSampler.words (x.2.2.1 i)),NativeSampler.words x.2.2.2⟩

def addresses (h : History) :=
  (h.map fun r => ReleaseDebits.address r.1).toFinset

private theorem addresses_image (h : History) :
    addresses h = (h.map Prod.fst).toFinset.image ReleaseDebits.address := by
  ext u
  simp only [addresses,List.mem_toFinset,List.mem_map,Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.1,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨j,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩

theorem address_seen (h : History) (j : Request) :
    ReleaseDebits.address j ∈ addresses h ↔ j ∈ h.map Prod.fst := by
  rw [addresses_image,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,eq⟩
    exact ReleaseDebits.address_inj eq ▸ List.mem_toFinset.mp hi
  · intro hj
    exact ⟨j,List.mem_toFinset.mpr hj,rfl⟩

/-- Keep the equality decision in Bridge.used inside its generic scope. -/
private theorem used_iff {q : Scenario J K} {g : VectorTable J} {j : J} :
    j ∈ WorkStops.CPU.Bridge.used q g ↔ j ∈ (trace q g).map Prod.fst := by
  simp only [WorkStops.CPU.Bridge.used,List.mem_toFinset]

theorem address_count (s : Scenario Request K) (g : TableRow) :
    (addresses (trace s g)).card = (WorkStops.CPU.Bridge.used s g).card := by
  have eq : ((trace s g).map Prod.fst).toFinset = WorkStops.CPU.Bridge.used s g := by
    ext j
    rw [List.mem_toFinset,used_iff]
  rw [addresses_image,Finset.card_image_of_injective _ ReleaseDebits.address_inj,eq]

/-! ## Exact mass without a power indexed by the whole request space -/

/-- One 13-word lookup draw and one 43-word memory draw in the original
product, including both work words. A repeated key adds no new factor. -/
def radix : Nat := 2^1792

theorem answer_size : Fintype.card (Answer space) = radix := by
  have drawSize : Fintype.card Draw = (2^192)^6 * 2^192 := by
    change Fintype.card ((Fin 6 → NativeSampler.Memory.Lane) × NativeSampler.Memory.Lane) = _
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,NativeSampler.Memory.lane_size]
  rw [Fintype.card_coe,FreshTrials.draws,Finset.card_product,
    NativeSampler.LookupWork.domain_count,Finset.card_product,Finset.card_range,
    NativeMemoryTrials.size,drawSize,NativeSampler.limit,radix]
  decide +kernel

private theorem tables_size (J : Type) [Fintype J] :
    (tables J space).card = radix ^ Fintype.card J := by
  rw [tables,Finset.card_univ,Fintype.card_fun,answer_size]

private theorem normalized (n d k : Nat) (hn : k ≤ n) (hd : k ≤ d) :
    radix ^ (n - k) * radix ^ d = radix ^ n * radix ^ (d - k) := by
  rw [← Nat.pow_add,← Nat.pow_add,show n - k + d = n + (d - k) by omega]

/-- Distinct replayed leaves, scaled to the largest number of distinct
keys on a supplied leaf. This is an equality of integer counts. -/
private theorem full_scaled [Fintype J] (s : Scenario J K)
    (ix : Finset I) (g : I → VectorTable J) (d : Nat)
    (inj : Set.InjOn (fun i => trace s (g i)) ↑ix)
    (small : ∀ i ∈ ix, (WorkStops.CPU.Bridge.used s (g i)).card ≤ d)
    (massEq : (∑ i ∈ ix, radix ^ (d - (WorkStops.CPU.Bridge.used s (g i)).card)) = radix ^ d) :
    ∀ f : VectorTable J, ∃ i ∈ ix, trace s f = trace s (g i) := by
  have unique : Set.InjOn g ↑ix := by
    intro i hi j hj h
    exact inj hi hj (congrArg (trace s) h)
  let reps := ix.image g
  have distinct : Set.InjOn (trace s) ↑reps := by
    intro x hx y hy h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (show x ∈ ix.image g from hx)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (show y ∈ ix.image g from hy)
    exact congrArg g (inj hi hj h)
  have total : (∑ f ∈ reps, weight s f) = (tables J space).card := by
    unfold reps
    rw [Finset.sum_image unique,tables_size]
    have pos : 0 < radix := by unfold radix; exact Nat.pow_pos (by decide)
    apply Nat.eq_of_mul_eq_mul_right (show 0 < radix ^ d from Nat.pow_pos pos)
    rw [Finset.sum_mul]
    calc
      _ = ∑ i ∈ ix, radix ^ Fintype.card J * radix ^ (d - (WorkStops.CPU.Bridge.used s (g i)).card) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [weight,answer_size]
        exact normalized _ _ _ (Finset.card_le_univ _) (small i hi)
      _ = _ := by rw [← Finset.mul_sum,massEq]
  intro f
  obtain ⟨r,hr,eq⟩ := (WorkStops.CPU.Bridge.full_iff s reps distinct).mp total f
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (show r ∈ ix.image g from hr)
  exact ⟨i,hi,eq⟩

def Panel.complete (p : Panel) (run : TableRow → History) : Bool :=
  let size := fun i => (addresses (run (p.row i))).card
  let depth := p.indices.sup size
  decide ((p.indices.image fun i => stamp (run (p.row i))).card = p.indices.card) &&
    decide ((∑ i ∈ p.indices, radix ^ (depth - size i)) = radix ^ depth)

def Exhausts (p : Panel) (s : Scenario Request K) : Prop :=
  ∀ g : TableRow, ∃ i ∈ p.indices, trace s g = trace s (p.row i)

theorem exhaustion (p : Panel) (b : Bound U) (m : Engine B K A)
    (ok : p.complete (runLog b m) = true) :
    Exhausts p (FixedInputs.stopped (selection b) (OuterSource.program b m)) := by
  let s := FixedInputs.stopped (selection b) (OuterSource.program b m)
  let size := fun i => (addresses (runLog b m (p.row i))).card
  let d := p.indices.sup size
  have sizes (i : Fin p.n) : size i = (WorkStops.CPU.Bridge.used s (p.row i)).card := by
    unfold size
    rw [runLog_eq,address_count]
  obtain ⟨distinct,total⟩ := Bool.and_eq_true_iff.mp ok
  have card : (p.indices.image fun i => stamp (runLog b m (p.row i))).card =
      p.indices.card := of_decide_eq_true distinct
  have uniq := Finset.card_image_iff.mp card
  apply full_scaled s p.indices p.row d
  · intro i hi j hj eq
    apply uniq hi hj
    change stamp (runLog b m (p.row i)) = stamp (runLog b m (p.row j))
    rw [runLog_eq,runLog_eq]
    exact congrArg stamp eq
  · intro i hi
    rw [← sizes]
    exact Finset.le_sup (f := size) hi
  · have ht : (∑ i ∈ p.indices, radix ^ (d - size i)) = radix ^ d :=
      of_decide_eq_true total
    simpa only [sizes] using ht

def single (g : TableRow) : Panel := ⟨1,fun _ => g⟩

/-- A quota stop or any other absence of a first request gives a
one-row exact panel without a condition on the final status. -/
theorem no_request (b : Bound U) (m : Engine B K A) (g : TableRow)
    (halt : FixedExecution.askNext (driver b.app m) [] = none) :
    runLog b m g = [] ∧ (single g).complete (runLog b m) = true := by
  have stop : runLog b m g = [] := by
    unfold runLog
    cases m.count * 2^64 with
    | zero => rfl
    | succ n =>
      rw [Procedure.terminal]
      simp only [WorkView.lift,WorkView.project,halt,Option.map_none]
  have idx : (single g).indices = {show Fin 1 from 0} := by
    change (Finset.univ : Finset (Fin 1)) = {0}
    ext i
    exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _),
      fun _ => Finset.mem_univ _⟩
  have empty (i : Fin (single g).n) : runLog b m ((single g).row i) = [] := stop
  refine ⟨stop,?_⟩
  simp [Panel.complete,idx,empty,addresses]
  exact ⟨rfl,rfl⟩

/-- Completeness is a strong certificate. Once every supplied path
reads at least one key, the full raw product needs at least this many
distinct stops. A deployment trace sample cannot fill this role. -/
theorem panel_minimum (p : Panel) (run : TableRow → History)
    (ok : p.complete run = true)
    (read : ∀ i ∈ p.indices, 0 < (addresses (run (p.row i))).card) :
    2^1792 ≤ p.n := by
  let depth := fun i => (addresses (run (p.row i))).card
  let d := p.indices.sup depth
  have total : (∑ i ∈ p.indices, radix ^ (d - depth i)) = radix ^ d :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have pos : 0 < radix := by unfold radix; exact Nat.pow_pos (by decide)
  have size : p.indices.card = p.n := by rw [Panel.indices,Finset.card_univ,Fintype.card_fin]
  have bound : radix * radix ^ d ≤ p.indices.card * radix ^ d := by
    calc
      _ = ∑ i ∈ p.indices, radix * radix ^ (d - depth i) := by
        rw [← Finset.mul_sum,total]
      _ ≤ ∑ _i ∈ p.indices, radix ^ d := by
        refine Finset.sum_le_sum fun i hi => ?_
        have upper : depth i ≤ d := Finset.le_sup (f := depth) hi
        have lower : 0 < depth i := read i hi
        rw [← Nat.pow_succ']
        exact Nat.pow_le_pow_right pos (show d - depth i + 1 ≤ d by omega)
      _ = _ := by rw [Finset.sum_const,smul_eq_mul]
  rw [size] at bound
  exact Nat.le_of_mul_le_mul_right bound (Nat.pow_pos pos)

/-- Project a representative at the actual selected key. Its two
branches are the raw tag encoding in ReleaseCoverageCount. -/
def cellName (m : Engine B K A) (g : TableRow) (j : Request) : Code :=
  let x := (g j).val
  if memoryMode m j then
    (ReleaseDebits.address j,true,x.2.1,NativeSampler.words x.2.2.2)
  else (ReleaseDebits.address j,false,x.1.1,x.1.2.1)

theorem cell_eq (b : Bound U) (m : Engine B K A) (g : TableRow) (j : Request) :
    cellName m g j = code (LocalPrices.tagAt
      (FixedInputs.stopped (selection b) (OuterSource.program b m)) g j) := by
  rw [← ReleaseCoverageCount.raw_eq,cellName,mode_eq b m]
  rfl

/-! ## The selected names of a channel -/

abbrev Flag := History → Bool

def Panel.active (p : Panel) (run : TableRow → History) (test : Flag) :=
  p.indices.filter fun i => test (run (p.row i)) = true

def Panel.names (p : Panel) (b : Bound U) (m : Engine B K A) (pick : Pick) (test : Flag) :=
  (p.active (runLog b m) test).image fun i =>
    cellName m (p.row i) (pick (runLog b m (p.row i)))

def readHere (pick : Pick) (h : History) : Bool :=
  decide (ReleaseDebits.address (pick h) ∈ addresses h)

def Panel.reads (p : Panel) (run : TableRow → History) (pick : Pick) (test : Flag) : Bool :=
  decide (((p.active run test).filter fun i => readHere pick (run (p.row i)) = false).card = 0)

theorem reads_iff (p : Panel) (run : TableRow → History) (pick : Pick) (test : Flag) :
    p.reads run pick test = true ↔
      ∀ i ∈ p.indices, test (run (p.row i)) = true →
        pick (run (p.row i)) ∈ (run (p.row i)).map Prod.fst := by
  rw [Panel.reads,decide_eq_true_eq,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  have testEq (h : History) : readHere pick h = true ↔ pick h ∈ h.map Prod.fst := by
    rw [readHere,decide_eq_true_eq,address_seen]
  constructor
  · intro ok i hi yes
    apply (testEq _).mp
    by_contra no
    exact ok (Finset.mem_filter.mpr ⟨hi,yes⟩) (Bool.eq_false_iff.mpr no)
  · intro ok i hi no
    obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hi
    exact Bool.false_ne_true (no.symm.trans ((testEq _).mpr (ok i mem yes)))

section Channels

variable (p : Panel) (b : Bound U) (m : Engine B K A)
  (pick : Pick) (test : Flag) (event : Event)
local notation "prog" => OuterSource.program b m
local notation "sc" => FixedInputs.stopped (selection b) prog
local notation "rowsAt" => runLog b m
local notation "realTags" => LocalPrices.tags sc pick event

theorem sampled (u : Code) :
    u ∈ p.names b m pick test ↔
      ∃ i ∈ p.indices, test (trace sc (p.row i)) = true ∧
        code (LocalPrices.tagAt sc (p.row i) (pick (trace sc (p.row i)))) = u := by
  simp only [Panel.names,Panel.active,Finset.mem_image,Finset.mem_filter,
    runLog_eq,cell_eq b m,and_assoc]

/-- No completeness or independence is needed in this direction. -/
theorem sampled_subset (sound : ∀ h, test h = true → event h) :
    p.names b m pick test ⊆ (realTags).image code := by
  intro u hu
  obtain ⟨i,_,yes,eq⟩ := (sampled p b m pick test u).mp hu
  exact (ReleaseCoverageCount.mem_codes sc pick event u).mpr ⟨p.row i,sound _ yes,eq⟩

/-- A representative pays for a whole fiber only when the chosen key
appeared on that log. A probe is a read here, since the *raw* log
contains a full answer even when the visible caller saw just one word. -/
theorem covered_subset (complete : Exhausts p sc)
    (reads : p.reads rowsAt pick test = true) (covers : ∀ h, event h → test h = true) :
    (realTags).image code ⊆ p.names b m pick test := by
  intro u hu
  obtain ⟨g,yes,eq⟩ := (ReleaseCoverageCount.mem_codes sc pick event u).mp hu
  obtain ⟨i,hi,he⟩ := complete g
  rw [he] at yes eq
  have active := covers _ yes
  have read := (reads_iff p rowsAt pick test).mp reads i hi
  rw [runLog_eq] at read
  let j := pick (trace sc (p.row i))
  have mem : j ∈ WorkStops.CPU.Bridge.used sc (p.row i) := used_iff.mpr (read active)
  have hit : g j = p.row i j :=
    (WorkStops.CPU.Bridge.trace_iff sc (p.row i) g).mp he j mem
  apply (sampled p b m pick test u).mpr
  refine ⟨i,hi,active,?_⟩
  change code (ReleaseCoverageCount.atKey sc j (p.row i j)) = u
  rw [← hit]
  exact eq

/-- A single actual unread selection forces a full column, even for
an incomplete panel. This branch is a lower bound only. -/
theorem unread (sound : ∀ h, test h = true → event h)
    (no : p.reads rowsAt pick test ≠ true) : 2^224 ≤ (realTags).card := by
  by_contra small
  apply no
  apply (reads_iff p rowsAt pick test).mpr
  intro i hi
  rw [runLog_eq]
  intro yes
  by_contra miss
  let g := p.row i
  have stop : trace sc g ∈ ReleaseCoverageCount.stops sc event :=
    (ReleaseCoverageCount.mem_stops sc event _).mpr ⟨⟨g,rfl⟩,sound _ yes⟩
  have free : pick (trace sc g) ∈ ReleaseCoverageCount.free sc pick event := by
    unfold ReleaseCoverageCount.free
    exact Finset.mem_image.mpr ⟨trace sc g,Finset.mem_filter.mpr ⟨stop,miss⟩,rfl⟩
  have le := Finset.card_le_card (ReleaseCoverageCount.free_forces sc pick event _ free)
  rw [ReleaseCoverageCount.column_size sc _ (g (pick (trace sc g))),
    Finset.card_image_of_injective _ ReleaseDebits.code_inj] at le
  exact small le

/-- A saturated value is sufficient on the lower side. The certificate
below requires all upper-side selections to have actually been read. -/
def charge : Nat :=
  if p.reads rowsAt pick test then (p.names b m pick test).card else 2^224

theorem charge_low (sound : ∀ h, test h = true → event h) :
    charge p b m pick test ≤ (realTags).card := by
  unfold charge
  split
  · have le := Finset.card_le_card (sampled_subset p b m pick test event sound)
    rw [Finset.card_image_of_injective _ ReleaseDebits.code_inj] at le
    exact le
  · exact unread p b m pick test event sound (by assumption)

theorem charge_high (complete : Exhausts p sc)
    (reads : p.reads rowsAt pick test = true) (covers : ∀ h, event h → test h = true) :
    (realTags).card ≤ charge p b m pick test := by
  have le := Finset.card_le_card (covered_subset p b m pick test event complete reads covers)
  rw [Finset.card_image_of_injective _ ReleaseDebits.code_inj] at le
  rw [charge,ite_eq_left reads]
  exact le

/-- Equality to the checked stopped-log count, not an empirical rate. -/
theorem exact_count (complete : Exhausts p sc)
    (reads : p.reads rowsAt pick test = true) (agrees : ∀ h, test h = true ↔ event h)
    (g : TableRow) :
    charge p b m pick test = ReleaseCoverageCount.count sc pick event := by
  rw [ReleaseCoverageCount.count_eq sc pick event g]
  exact le_antisymm (charge_low p b m pick test event fun h => (agrees h).mp)
    (charge_high p b m pick test event complete reads fun h => (agrees h).mpr)

end Channels

/-! ## Three channels of the unchanged program -/

open Ledger.NativeReceiptBudget.Machine (Input)

/-- The normalized reader must reach its sparse decode. The guarded
reader alone cannot be used to exclude a normalized boundary case. -/
def possibleFrame (w : Buf) : Bool :=
  if w.length < 9 ∨ NC4.Wire.limit < w.length then false
  else if w.take 4 ≠ NC4.Wire.header then false
  else (NC4.Sparse.unpack (w.drop 4)).isSome

private theorem necessaryFrame {w : Buf} {R : Type} {t : NC4.Sidecar.Setup.Cache}
    {plan : NC4.Sidecar.Plan R} {r : NC4.Sidecar.Receipt R}
    (pass : NC4.Wire.verify t plan w = some r) : possibleFrame w = true := by
  rw [NC4.Wire.verify] at pass
  unfold possibleFrame
  by_cases len : w.length < 9 ∨ NC4.Wire.limit < w.length
  · rw [ite_eq_left len] at pass
    contradiction
  rw [ite_eq_right len] at pass ⊢
  by_cases head : w.take 4 ≠ NC4.Wire.header
  · rw [ite_eq_left head] at pass
    contradiction
  rw [ite_eq_right head] at pass ⊢
  obtain ⟨xs,hx,_⟩ := Option.bind_eq_some_iff.mp pass
  exact Option.isSome_iff_exists.mpr ⟨xs,hx⟩

def projectedBytes (x : Input K) : Buf :=
  let r := x.projected.receipt x.root
  native (r.digest,r.statement)

def expected (i : Selection W) := (regs key,regs (outputStatement i.batch))

section Gates

variable (b : Bound U) (m : Engine B K A) (bits : Nat) (fallback : Adapter.Reader)
local notation "sel" => selection b
local notation "prog" => OuterSource.program b m
local notation "sc" => FixedInputs.stopped sel prog

def outputAt (h : History) := FixedInputs.finish sel prog (view b m h)

def goodWire (h : History) : Bool :=
  decide (V33.NativeRoute.Release.output bits fallback (outputAt b m h).wire =
    some (V33.Guest.queryBytes (sel).batch))

def transfer (h : History) := registered sel && !goodWire b m bits fallback h

def boundaryHigh (h : History) :=
  (!m.extra h && registered sel) && possibleFrame (outputAt b m h).wire

/-- Even on a passing wire, wrong projected registers preclude the
receipt equality in anchored. No comparison of two hash preimages. -/
def boundaryLow (h : History) :=
  (!m.extra h && registered sel) && (goodWire b m bits fallback h &&
    decide (projectedBytes (outputAt b m h) ≠ native (expected sel)))

theorem output_eq (h : History) :
    outputAt b m h = LocalPrices.chosenOutput sel prog h := by
  rw [outputAt,view_eq]
  rfl

theorem good_iff (h : History) :
    goodWire b m bits fallback h = true ↔ LocalPrices.wireOK sel prog bits fallback h := by
  rw [goodWire,decide_eq_true_eq,output_eq,LocalPrices.wireOK]

private theorem not_true (v : Bool) : (!v) = true ↔ ¬ v = true := by cases v <;> decide

theorem transfer_iff (h : History) :
    transfer b m bits fallback h = true ↔ LocalPrices.transportCheck sel prog bits fallback h := by
  rw [transfer,Bool.and_eq_true,not_true,good_iff,ReleaseDebits.registered_iff,
    LocalPrices.transportCheck]

theorem boundary_high (valid : Digest → Prop) (width : 32 ≤ bits) (h : History)
    (bad : LocalPrices.boundaryCheck sel prog valid bits fallback h) :
    boundaryHigh b m h = true := by
  obtain ⟨_,run⟩ := (Ledger.NativeReceiptBudget.Machine.bounded_accept fallback
    (ReturnBridge.profile (ReleaseReadback.deployment valid width))
    (LocalPrices.chosenOutput sel prog h)).mp bad.2.2.1
  have off : m.extra h = false := bad.1
  rw [boundaryHigh,Bool.and_eq_true,Bool.and_eq_true,off,output_eq]
  exact ⟨⟨rfl,(ReleaseDebits.registered_iff sel).mpr bad.2.1⟩,necessaryFrame run.1⟩

theorem boundary_low (valid : Digest → Prop) (width : 32 ≤ bits) (h : History)
    (yes : boundaryLow b m bits fallback h = true) :
    LocalPrices.boundaryCheck sel prog valid bits fallback h := by
  rw [boundaryLow,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    not_true,good_iff,decide_eq_true_eq,output_eq] at yes
  obtain ⟨⟨off,reg⟩,pass,diff⟩ := yes
  let x := LocalPrices.chosenOutput sel prog h
  have wire : V33.NativeRoute.Release.output bits fallback x.wire =
      some (V33.Guest.queryBytes x.batch) := by
    rw [show x.batch = (sel).batch from (LocalPrices.fixed_public sel prog valid h).2.1]
    exact pass
  have good := ReleaseReadback.checked_output valid (x := x) (fallback := fallback) width wire
  refine ⟨Bool.eq_false_iff.mpr off,(ReleaseDebits.registered_iff sel).mp reg,
    ReturnBridge.carrier_of_pass (ReleaseReadback.deployment valid width) good.1,?_⟩
  intro anchor
  let t := Ledger.NativeReceiptBudget.Machine.trial (ReleaseReadback.model valid) x
  have link : x.projected.receipt x.root = t.record.answer := anchor.2.1
  have hi : (x.projected.receipt x.root).digest = regs key :=
    (congrArg NativeChain.Receipt.digest link).trans good.2.2.1
  have lo : (x.projected.receipt x.root).statement = regs (outputStatement (sel).batch) :=
    (congrArg NativeChain.Receipt.statement link).trans
      (good.2.2.2.1.trans (LocalPrices.fixed_public sel prog valid h).2.2)
  apply diff
  change native ((x.projected.receipt x.root).digest,(x.projected.receipt x.root).statement) =
    native (expected sel)
  rw [hi,lo]
  rfl

end Gates

/-! ## Independent original-coin data -/

/-- Coin identity is external. Commands and refusals retain their
positions. A missing memory export selects the ordinary CPU reader. -/
structure Inputs (C T U B K A D : Type) where
  labels : C → T
  jobs : T → Bound U
  build : C → App U → Engine B K A
  obs : C → Evidence D
  commands : List (Command U)
  decisions : C → SourceReadback.Log
  sources : C → SubmissionBinding.Source
  memory : C → Option (WorkStops.Emission.MemoryLabels.Export × WorkStops.Emission.MemoryDecode.Files)
  raw : C → Readback
  result : C → Result
  bits : Nat
  fallback : Adapter.Reader

namespace Inputs

variable (d : Inputs C T U B K A D)

def boundAt (c : C) := d.jobs (d.labels c)
def engineAt (c : C) := d.build c (d.boundAt c).app
def family := FixedExecution.family d.labels d.jobs d.build
def slot (c : C) := SubmissionBinding.index d.commands (d.boundAt c).app.scope

end Inputs

/-- These are the supplied assignments and panels, indexed by the
same coins even when the sender, registration or file reader fails. -/
structure Study (C : Type) where
  choices : C → Assignment
  panels : C → Panel

section Pricing

variable (d : Inputs C T U B K A D) (w : Study C)
local notation "familyD" => d.family
local notation "atB" => d.boundAt
local notation "atM" => d.engineAt

def chargesAt (middle : C → Flag) (c : C) : ReleaseDebits.Counts :=
  let b := atB c
  let m := atM c
  let a := w.choices c
  let p := w.panels c
  ⟨charge p b m a.extraPick m.extra,
   charge p b m a.boundaryPick (middle c),
   charge p b m a.transferPick (transfer b m d.bits d.fallback)⟩

def lower (c : C) :=
  chargesAt d w (fun j => boundaryLow (atB j) (atM j) d.bits d.fallback) c

def upper (c : C) :=
  chargesAt d w (fun j => boundaryHigh (atB j) (atM j)) c

def closedAt (c : C) : Bool :=
  let p := w.panels c
  let b := atB c
  let m := atM c
  let a := w.choices c
  let f := runLog b m
  p.complete f && (p.reads f a.extraPick m.extra &&
    (p.reads f a.boundaryPick (boundaryHigh b m) &&
      p.reads f a.transferPick (transfer b m d.bits d.fallback)))

def closed (cs : Finset C) : Bool :=
  decide ((cs.filter fun c => closedAt d w c = false).card = 0)

theorem closed_at {cs : Finset C} (ok : closed d w cs = true) (c : C) (hc : c ∈ cs) :
    closedAt d w c = true := by
  rw [closed,decide_eq_true_eq,Finset.card_eq_zero,Finset.filter_eq_empty_iff] at ok
  by_contra no
  exact ok hc (Bool.eq_false_iff.mpr no)

variable (valid : Digest → Prop)

noncomputable def actual (c : C) : ReleaseDebits.Counts :=
  let i := (familyD).selected c
  let prog := (familyD).program c
  let a := w.choices c
  ⟨(LocalPrices.extraTags i prog a).card,
   (LocalPrices.boundaryTags i prog valid a d.bits d.fallback).card,
   (LocalPrices.transferTags i prog a d.bits d.fallback).card⟩

def Below (x y : ReleaseDebits.Counts) :=
  x.extra ≤ y.extra ∧ x.boundary ≤ y.boundary ∧ x.transfer ≤ y.transfer

theorem lower_le (width : 32 ≤ d.bits) (c : C) :
    Below (lower d w c) (actual d w valid c) := by
  let b := atB c
  let m := atM c
  let a := w.choices c
  let p := w.panels c
  let i := selection b
  let prog := OuterSource.program b m
  exact ⟨charge_low p b m a.extraPick m.extra (fun h => prog.extra h = true) (fun _ => id),
    charge_low p b m a.boundaryPick (boundaryLow b m d.bits d.fallback)
      (LocalPrices.boundaryCheck i prog valid d.bits d.fallback)
      (boundary_low b m d.bits d.fallback valid width),
    charge_low p b m a.transferPick (transfer b m d.bits d.fallback)
      (LocalPrices.transportCheck i prog d.bits d.fallback)
      (fun h => (transfer_iff b m d.bits d.fallback h).mp)⟩

theorem le_upper (width : 32 ≤ d.bits) (c : C) (ok : closedAt d w c = true) :
    Below (actual d w valid c) (upper d w c) := by
  let b := atB c
  let m := atM c
  let a := w.choices c
  let p := w.panels c
  let i := selection b
  let prog := OuterSource.program b m
  simp only [closedAt,Bool.and_eq_true] at ok
  have full := exhaustion p b m ok.1
  exact ⟨charge_high p b m a.extraPick m.extra (fun h => prog.extra h = true)
      full ok.2.1 (fun _ => id),
    charge_high p b m a.boundaryPick (boundaryHigh b m)
      (LocalPrices.boundaryCheck i prog valid d.bits d.fallback)
      full ok.2.2.1 (boundary_high b m d.bits d.fallback valid width),
    charge_high p b m a.transferPick (transfer b m d.bits d.fallback)
      (LocalPrices.transportCheck i prog d.bits d.fallback)
      full ok.2.2.2 (fun h => (transfer_iff b m d.bits d.fallback h).mpr)⟩

theorem exact_two (c : C) (ok : closedAt d w c = true) :
    let i := (familyD).selected c
    let prog := (familyD).program c
    let s := FixedInputs.stopped i prog
    let a := w.choices c
    (upper d w c).extra = ReleaseCoverageCount.count s a.extraPick
        (fun h => prog.extra h = true) ∧
    (upper d w c).transfer = ReleaseCoverageCount.count s a.transferPick
        (LocalPrices.transportCheck i prog d.bits d.fallback) := by
  intro i prog s a
  let b := atB c
  let m := atM c
  let p := w.panels c
  simp only [closedAt,Bool.and_eq_true] at ok
  have full := exhaustion p b m ok.1
  exact ⟨exact_count p b m a.extraPick m.extra (fun h => prog.extra h = true)
      full ok.2.1 (fun _ => Iff.rfl) a.initial,
    exact_count p b m a.transferPick (transfer b m d.bits d.fallback)
      (LocalPrices.transportCheck i prog d.bits d.fallback)
      full ok.2.2.2 (transfer_iff b m d.bits d.fallback) a.initial⟩

def cost (cs : Finset C) (q : C → ReleaseDebits.Counts) : Nat :=
  ReceiptCoverage.outside (cs.sup fun c => (q c).extra)
    (cs.sup fun c => (q c).boundary) (cs.sup fun c => (q c).transfer)

theorem cost_mono (cs : Finset C) (x y : C → ReleaseDebits.Counts)
    (le : ∀ c ∈ cs, Below (x c) (y c)) : cost cs x ≤ cost cs y := by
  unfold cost ReceiptCoverage.outside
  refine Nat.add_le_add (Nat.add_le_add (ReceiptCoverage.tagUnits_mono ?_)
    (ReceiptCoverage.tagUnits_mono ?_)) (ReceiptCoverage.tagUnits_mono ?_)
  · exact Finset.sup_le fun c hc => (le c hc).1.trans
      (Finset.le_sup (f := fun i => (y i).extra) hc)
  · exact Finset.sup_le fun c hc => (le c hc).2.1.trans
      (Finset.le_sup (f := fun i => (y i).boundary) hc)
  · exact Finset.sup_le fun c hc => (le c hc).2.2.trans
      (Finset.le_sup (f := fun i => (y i).transfer) hc)

theorem cost_eq (cs : Finset C) :
    cost cs (actual d w valid) =
      ReleaseCoverageCount.debit d.family valid cs w.choices d.bits d.fallback := by
  rw [ReleaseCoverageCount.debit_eq]
  rfl

theorem cost_floor (cs : Finset C) (width : 32 ≤ d.bits) :
    cost cs (lower d w) ≤
      ReleaseCoverageCount.debit d.family valid cs w.choices d.bits d.fallback := by
  rw [← cost_eq d w valid cs]
  exact cost_mono cs _ _ fun c _ => lower_le d w valid width c

theorem cost_ceiling (cs : Finset C) (width : 32 ≤ d.bits) (ok : closed d w cs = true) :
    ReleaseCoverageCount.debit d.family valid cs w.choices d.bits d.fallback ≤
      cost cs (upper d w) := by
  rw [← cost_eq d w valid cs]
  exact cost_mono cs _ _ fun c hc => le_upper d w valid width c (closed_at d w ok c hc)

end Pricing

/-! ## Report preflight and exact residual review -/

/-- A stale negative flag or a failed readback never erases a separately
reported positive. Use the raw file only when it describes z. -/
def reportedBytes (r : Readback) (z : Result) : Option Buf :=
  if ReleaseIndependent.flagOK r z then
    (if r.returned then some r.registers else none)
  else z.map native

theorem bytes_eq (r : Readback) (z : Result) : reportedBytes r z = z.map native := by
  unfold reportedBytes
  split
  · rename_i ok
    rw [ReleaseIndependent.flagOK,decide_eq_true_eq] at ok
    exact ok.symm
  · rfl

/-- A successful source check identifies a guest class even without a
chain provenance assumption. A failed check cannot rule out class sharing
through another command. Keep the full archive for that branch. -/
def classFound [DecidableEq U] (b : Bound U) (m : Engine B K A)
    (ev : Evidence D) (qs : List (Command U)) (log : SourceReadback.Log)
    (src : SubmissionBinding.Source) (bits : Nat) (fallback : Adapter.Reader) : Bool :=
  (SourceReadback.certify bits fallback log qs b m ev src).isSome ||
    AcceptedClasses.hit (ReleaseIndependent.cache (prepare qs)) (selection b)

theorem class_iff [DecidableEq U] (b : Bound U) (m : Engine B K A)
    (ev : Evidence D) (qs : List (Command U)) (log : SourceReadback.Log)
    (src : SubmissionBinding.Source) (bits : Nat) (fallback : Adapter.Reader) :
    classFound b m ev qs log src bits fallback = true ↔
      AcceptedClasses.hit (ReleaseIndependent.cache (prepare qs)) (selection b) = true := by
  rw [classFound,Bool.or_eq_true]
  constructor
  · rintro (yes | yes)
    · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp yes
      exact (ReleaseIndependent.owner_execution (SourceReadback.original hv).2.1).1
    · exact yes
  · exact Or.inr

abbrev MemoryFiles := WorkStops.Emission.MemoryLabels.Export × WorkStops.Emission.MemoryDecode.Files

/-- A successful memory reader has already checked the same CPU
capture. On every other outcome run the original CPU comparison.
A failed optional check neither deletes the coin nor proves failure. -/
def cpuFound (i : Selection W) (p : Program S K A) (ev : Evidence D)
    (input : Option MemoryFiles) : Bool :=
  (input.bind fun data => WorkStops.Emission.MemoryDecode.inspect i p ev data.1 data.2).isSome ||
    (ReleaseIndependent.checkedDump i p ev).isSome

theorem cpu_iff (i : Selection W) (p : Program S K A) (ev : Evidence D)
    (input : Option MemoryFiles) :
    cpuFound i p ev input = true ↔
      BudgetProjection.replayed i p ev.journal ev.provider ev.capture ≠ none := by
  have same : cpuFound i p ev input = true ↔
      (ReleaseIndependent.checkedDump i p ev).isSome = true := by
    rw [cpuFound,Bool.or_eq_true]
    constructor
    · rintro (yes | yes)
      · obtain ⟨⟨out,z⟩,hit⟩ := Option.isSome_iff_exists.mp yes
        obtain ⟨data,_,ok⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨o,_,_,_,_,_,read⟩ := WorkStops.Emission.MemoryDecode.inspected ok
        exact Option.isSome_iff_exists.mpr ⟨o.files.registers,read⟩
      · exact yes
    · exact Or.inr
  rw [same,ReleaseIndependent.dump_eq]
  cases BudgetProjection.replayed i p ev.journal ev.provider ev.capture <;> simp

section Reports

variable (d : Inputs C T U B K A D)
local notation "familyD" => d.family

/-- Check necessary fields before running any bounded guest or CPU
return verifier. Use the actual fixed-program exit at the supplied
chronological journal. The journal need not be valid. -/
def plausible (c : C) : Bool :=
  let i := (familyD).selected c
  let p := (familyD).program c
  let ev := d.obs c
  ev.capture.isSome && (decide (reportedBytes (d.raw c) (d.result c) =
    some (native (expected i))) && (registered i &&
      (decide (FixedInputs.status i p (Chronology.seen ev.journal) = .candidate) &&
       possibleFrame (FixedInputs.finish i p (Chronology.seen ev.journal)).wire)))

def forced (c : C) := (d.result c).isSome && !plausible d c

def cpuAt (c : C) :=
  cpuFound ((familyD).selected c) ((familyD).program c) (d.obs c) (d.memory c)

theorem cpu_at (c : C) :
    cpuAt d c = true ↔ BudgetProjection.replay d.family d.obs c ≠ none :=
  cpu_iff ((familyD).selected c) ((familyD).program c) (d.obs c) (d.memory c)

theorem plausible_iff (c : C) :
    plausible d c = true ↔
      (d.obs c).capture ≠ none ∧
      d.result c = some (expected ((familyD).selected c)) ∧
      registered ((familyD).selected c) = true ∧
      FixedInputs.status ((familyD).selected c) ((familyD).program c)
        (Chronology.seen (d.obs c).journal) = .candidate ∧
      possibleFrame (FixedInputs.finish ((familyD).selected c) ((familyD).program c)
        (Chronology.seen (d.obs c).journal)).wire = true := by
  simp only [plausible,Bool.and_eq_true,decide_eq_true_eq,bytes_eq,
    Option.isSome_iff_ne_none]
  have cmp := ReleaseIndependent.native_exact (d.result c)
    (some (expected ((familyD).selected c)))
  rw [Option.map_some] at cmp
  rw [cmp]

/-- Among actual reports, once the inexpensive fields agree, CPU
presence suffices. Replay authority fixes the exact ordered pair. -/
theorem survives_iff (width : 32 ≤ d.bits) (c : C) (ret : d.result c ≠ none) :
    (plausible d c = true ∧ cpuAt d c = true) ↔
      d.result c = BudgetProjection.replay d.family d.obs c := by
  rw [plausible_iff,cpu_at]
  constructor
  · rintro ⟨⟨_,pair,_,_⟩,live⟩
    obtain ⟨_,_,_,_,_,actualPair⟩ := AcceptedClasses.replay_authority d.family d.obs c live
    exact pair.trans actualPair.symm
  · intro eq
    have live : BudgetProjection.replay d.family d.obs c ≠ none :=
      fun h => ret (eq.trans h)
    obtain ⟨o,present,_,_,_,actualPair⟩ :=
      AcceptedClasses.replay_authority d.family d.obs c live
    have stop := BudgetProjection.replay_stop d.family d.obs c live
    obtain ⟨reg,wire⟩ := ReleaseDebits.replay_flags d.family d.obs c d.bits d.fallback width live
    rw [ReleaseDebits.wire,decide_eq_true_eq,V33.NativeRoute.Release.all_outputs width,
      V33.NativeRoute.Release.evidence,RetainedEpilogue.Entry.check_iff] at wire
    obtain ⟨_,_,_,run,_,_⟩ := wire
    refine ⟨⟨Option.isSome_iff_ne_none.mp (Option.isSome_iff_exists.mpr ⟨o,present⟩),
      eq.trans actualPair,reg,?_,necessaryFrame run⟩,live⟩
    rw [stop.2.1]
    exact stop.1

/-- The actual dependency-control engine exports four bytes even on
a candidate. Every independent positive is forced into review. -/
theorem control_forced (inputs : Inputs C T U NC4.Sidecar.Word Unit Unit D)
    (c : C) (engine : inputs.engineAt c = FixedExecution.Control.engine)
    (ret : inputs.result c ≠ none) : forced inputs c = true := by
  rw [forced,Bool.and_eq_true,Option.isSome_iff_ne_none,not_true]
  refine ⟨ret,?_⟩
  intro ok
  have frame := ((plausible_iff inputs c).mp ok).2.2.2.2
  let b := inputs.boundAt c
  let v := Chronology.seen (inputs.obs c).journal
  change possibleFrame (FixedInputs.finish (selection b)
    (OuterSource.program b (inputs.engineAt c)) v).wire = true at frame
  rw [engine] at frame
  have short := ReleaseCoverageCount.tiny_wire (selection b)
    (OuterSource.program b FixedExecution.Control.engine)
    (ReleaseCoverageCount.Pinned.control_tiny b.app) v
  let w := (FixedInputs.finish (selection b) (OuterSource.program b FixedExecution.Control.engine) v).wire
  have length : w.length < 9 ∨ NC4.Wire.limit < w.length := Or.inl short
  change possibleFrame w = true at frame
  rw [possibleFrame,ite_eq_left length] at frame
  exact Bool.false_ne_true frame

def floorFaults (cs : Finset C) := cs.filter fun c => forced d c = true

variable [DecidableEq U]

def guestAt (c : C) :=
  classFound (d.boundAt c) (d.engineAt c) (d.obs c) d.commands (d.decisions c)
    (d.sources c) d.bits d.fallback

def review (c : C) :=
  (d.result c).isSome && !(plausible d c && (guestAt d c && cpuAt d c))

def independent (c : C) :=
  ReleaseIndependent.checkAt d.labels d.jobs d.build d.obs (prepare d.commands)
    d.slot d.bits d.fallback d.raw d.result c

theorem guest_at (c : C) :
    guestAt d c = true ↔ AcceptedClasses.hit (ReleaseIndependent.cache (prepare d.commands))
      ((familyD).selected c) = true :=
  class_iff (d.boundAt c) (d.engineAt c) (d.obs c) d.commands (d.decisions c)
    (d.sources c) d.bits d.fallback

theorem review_exact (width : 32 ≤ d.bits) (c : C) :
    review d c = true ↔ (independent d c).review = true := by
  have base : (independent d c).review = true ↔ d.result c ≠ none ∧
      (d.result c ≠ BudgetProjection.replay d.family d.obs c ∨
        ¬ AcceptedClasses.hit (ReleaseIndependent.cache (prepare d.commands))
          ((familyD).selected c) = true) :=
    ReleaseIndependent.review_iff d.labels d.jobs d.build d.obs (prepare d.commands)
      d.slot d.bits d.fallback d.raw d.result c
  rw [base,review,Bool.and_eq_true,Option.isSome_iff_ne_none,not_true,
    Bool.and_eq_true,Bool.and_eq_true,guest_at]
  refine and_congr_right fun positive => ?_
  have same := survives_iff d width c positive
  constructor
  · intro bad
    by_cases eq : d.result c = BudgetProjection.replay d.family d.obs c
    · obtain ⟨pre,cpu⟩ := same.mpr eq
      exact Or.inr fun guest => bad ⟨pre,guest,cpu⟩
    · exact Or.inl eq
  · rintro (ne | miss) ⟨pre,guest,cpu⟩
    · exact ne (same.mp ⟨pre,cpu⟩)
    · exact miss guest

def faults (cs : Finset C) := cs.filter fun c => review d c = true

def pendingFaults (cs : Finset C) :=
  cs.filter fun c => review d c = true ∧ forced d c = false

theorem fault_eq (cs : Finset C) (width : 32 ≤ d.bits) :
    faults d cs = cs.filter fun c => (independent d c).review = true := by
  ext c
  rw [faults,Finset.mem_filter,Finset.mem_filter,review_exact d width]

theorem fault_lower (cs : Finset C) : floorFaults d cs ⊆ faults d cs := by
  intro c hc
  obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hc
  rw [forced,Bool.and_eq_true,not_true] at yes
  apply Finset.mem_filter.mpr
  rw [review,Bool.and_eq_true,not_true,Bool.and_eq_true]
  exact ⟨mem,yes.1,fun pos => yes.2 pos.1⟩

/-- Exact disjoint partition. Repeated external reports at distinct
indices remain distinct, even on the same guest or byte string. -/
theorem partition (cs : Finset C) :
    (faults d cs).card = (floorFaults d cs).card + (pendingFaults d cs).card := by
  have eq : faults d cs = floorFaults d cs ∪ pendingFaults d cs := by
    ext c
    rw [Finset.mem_union]
    constructor
    · intro h
      obtain ⟨hc,fail⟩ := Finset.mem_filter.mp h
      cases f : forced d c with
      | true => exact Or.inl (Finset.mem_filter.mpr ⟨hc,f⟩)
      | false => exact Or.inr (Finset.mem_filter.mpr ⟨hc,fail,f⟩)
    · rintro (h | h)
      · exact fault_lower d cs h
      · obtain ⟨hc,fail,_⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨hc,fail⟩
  have dis : Disjoint (floorFaults d cs) (pendingFaults d cs) := by
    apply Finset.disjoint_left.mpr
    intro c hc hp
    have yes : forced d c = true := (Finset.mem_filter.mp hc).2
    have no : forced d c = false := (Finset.mem_filter.mp hp).2.2
    exact Bool.false_ne_true (no.symm.trans yes)
  rw [eq,Finset.card_union_of_disjoint dis]

/-- With independent source authenticity the register-file shortcut
gives the very same review set. The main test needs no such shortcut. -/
theorem source_eq (cs : Finset C) (env : V33.NativeRoute.History.Policy)
    (width : 32 ≤ d.bits)
    (physical : ∀ c ∈ cs, (SourceReadback.certify d.bits env.bad (d.decisions c)
      d.commands (d.boundAt c) (d.engineAt c) (d.obs c) (d.sources c)).isSome = true →
        SubmissionBinding.Authentic d.bits env (d.sources c)) :
    faults d cs = cs.filter fun c =>
      SourceReadback.review d.bits env.bad (d.decisions c) d.commands (d.boundAt c)
        (d.engineAt c) (d.obs c) (d.sources c) (d.raw c) (d.result c) = true := by
  rw [fault_eq d cs width]
  have lhs := ReleaseIndependent.audit_eq d.labels d.jobs d.build d.obs d.slot
    d.bits d.fallback d.raw d.result d.commands cs
  have rhs := SourceReadback.audit_eq (env := env) d.labels d.jobs d.build d.obs
    d.commands d.decisions d.sources d.raw d.result cs width physical
  exact lhs.trans rhs.symm

end Reports

/-! ## The numerical decision and its connection to receipt -/

/-- Spendable whole units after rounding the exception count once.
The guard distinguishes an exhausted budget from a zero population
or an unaffordable report. -/
def available (n e : Nat) : Option Nat :=
  let price := ReleaseCertificate.cost e n
  if 0 < n ∧ price ≤ MeasuredBudget.publicRoom then
    some (MeasuredBudget.publicRoom - price)
  else none

def within (n e units : Nat) : Bool :=
  match available n e with
  | none => false
  | some room => decide (units ≤ room)

theorem within_iff (n e units : Nat) :
    within n e units = true ↔ 0 < n ∧ ReceiptCoverage.countsFit n e units := by
  by_cases live : 0 < n
  · rw [and_iff_right live,← ReceiptCoverage.charged_iff n e units live]
    by_cases ok : ReleaseCertificate.cost e n ≤ MeasuredBudget.publicRoom
    · have eq : available n e = some (MeasuredBudget.publicRoom -
          ReleaseCertificate.cost e n) := ite_eq_left (And.intro live ok)
      rw [within,eq]
      change decide (units ≤ MeasuredBudget.publicRoom - ReleaseCertificate.cost e n) =
        true ↔ _
      rw [decide_eq_true_eq]
      omega
    · have eq : available n e = none :=
        ite_eq_right (fun h : 0 < n ∧ ReleaseCertificate.cost e n ≤ MeasuredBudget.publicRoom =>
          ok h.2)
      rw [within,eq]
      change false = true ↔ _
      exact ⟨fun h => (Bool.false_ne_true h).elim,fun h =>
        (ok ((Nat.le_add_left _ _).trans h)).elim⟩
  · simp [within,available,live]

theorem boundaries :
    available (2^144) 1 = none ∧
    available (2^145) 1 = some 11637383071994478591 ∧
    available (2^145) 2 = none ∧
    within (2^145) 1 11637383071994478591 = true ∧
    within (2^145) 1 11637383071994478592 = false := by
  decide +kernel

section Ledger

variable (d : Inputs C T U B K A D) (w : Study C) (cs : Finset C)

/-- This early exclusion uses no CPU return replay, guest class lookup
or complete panel. Only forced report failures and witnessed tags enter. -/
def earlyReject : Bool :=
  decide (32 ≤ d.bits ∧ 0 < cs.card) &&
    !within cs.card (floorFaults d cs).card (cost cs (lower d w))

variable [DecidableEq U]

/-- The optional stronger exclusion uses all independent reviews but
still needs no complete panel. -/
def reject : Bool :=
  decide (32 ≤ d.bits ∧ 0 < cs.card) &&
    !within cs.card (faults d cs).card (cost cs (lower d w))

/-- No external fault count, debit, spare CPU estimate, or assumed
residual. Refuse an incomplete upper census or empty population. -/
def certify : Bool :=
  decide (32 ≤ d.bits) && (closed d w cs &&
    within cs.card (faults d cs).card (cost cs (upper d w)))

variable (valid : Digest → Prop)

/-- This proposition is the existing target, never an input to certify. -/
def Target : Prop :=
  ReleaseIndependent.fits cs.card
    (cs.filter fun c => (independent d c).review = true).card
    (ReleaseCoverageCount.debit d.family valid cs w.choices d.bits d.fallback) = true

theorem target_eq (width : 32 ≤ d.bits) :
    Target d w cs valid ↔ ReceiptCoverage.countsFit cs.card (faults d cs).card
      (ReleaseCoverageCount.debit d.family valid cs w.choices d.bits d.fallback) := by
  rw [Target,← fault_eq d cs width,ReleaseIndependent.fits,decide_eq_true_eq,
    ReceiptCoverage.countsFit]

theorem certify_sound (ok : certify d w cs = true) :
    cs.Nonempty ∧ Target d w cs valid := by
  rw [certify,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true,within_iff] at ok
  obtain ⟨width,all,live,paid⟩ := ok
  exact ⟨Finset.card_pos.mp live,(target_eq d w cs valid width).mpr
    (ReceiptCoverage.countsFit_mono le_rfl (cost_ceiling d w valid cs width all) paid)⟩

theorem receipt (ok : certify d w cs = true) :
    0 < cs.card ∧
      (cs.filter fun c => Ledger.NativeReceiptBudget.wrong (ReleaseReadback.model valid)
        (ReleaseCertificate.observation (d.boundAt c).guest (d.result c))).card * 2^140 ≤
        cs.card := by
  obtain ⟨live,paid⟩ := certify_sound d w cs valid ok
  exact ReleaseCoverageCount.receipt d.labels d.jobs d.build d.obs d.slot d.bits
    d.fallback d.raw d.result d.commands cs valid w.choices live paid

theorem early_excludes (no : earlyReject d w cs = true) : ¬ Target d w cs valid := by
  rw [earlyReject,Bool.and_eq_true,decide_eq_true_eq,not_true,within_iff] at no
  intro ok
  exact no.2 ⟨no.1.2,ReceiptCoverage.countsFit_mono
    (Finset.card_le_card (fault_lower d cs)) (cost_floor d w valid cs no.1.1)
    ((target_eq d w cs valid no.1.1).mp ok)⟩

theorem reject_excludes (no : reject d w cs = true) : ¬ Target d w cs valid := by
  rw [reject,Bool.and_eq_true,decide_eq_true_eq,not_true,within_iff] at no
  intro ok
  exact no.2 ⟨no.1.2,ReceiptCoverage.countsFit_mono le_rfl
    (cost_floor d w valid cs no.1.1) ((target_eq d w cs valid no.1.1).mp ok)⟩

/-- No population up to the smaller boundary can carry even one
review. This is applied before any full table certificate is required. -/
theorem small_population (width : 32 ≤ d.bits) (n : cs.card ≤ 2^144)
    (paid : Target d w cs valid) : faults d cs = ∅ := by
  apply Finset.card_eq_zero.mp
  by_contra nonzero
  have pos : 1 ≤ (faults d cs).card := Nat.pos_of_ne_zero nonzero
  have le : ReceiptCoverage.countsFit cs.card 1 0 :=
    ReceiptCoverage.countsFit_mono pos (Nat.zero_le _) ((target_eq d w cs valid width).mp paid)
  apply ReceiptCoverage.one_in_144 0
  rw [ReceiptCoverage.countsFit,Nat.zero_mul] at le ⊢
  exact le.trans (Nat.mul_le_mul_left _ n)

/-- One forced exception already suffices at the smaller boundary. -/
theorem forced_144 (width : 32 ≤ d.bits) (n : cs.card = 2^144)
    (bad : (floorFaults d cs).Nonempty) : ¬ Target d w cs valid := by
  intro ok
  have paid := (target_eq d w cs valid width).mp ok
  have pos := (Finset.card_pos.mpr bad).trans_le (Finset.card_le_card (fault_lower d cs))
  rw [n] at paid
  exact ReceiptCoverage.positive_in_144 pos paid

theorem one_145 (width : 32 ≤ d.bits) (n : cs.card = 2^145)
    (one : (faults d cs).card = 1) :
    Target d w cs valid ↔
      ReleaseCoverageCount.debit d.family valid cs w.choices d.bits d.fallback ≤
        11637383071994478591 := by
  rw [target_eq d w cs valid width,n,one,ReceiptCoverage.one_in_145]

/-- If preflight forced one exception, the entire remaining review
must be empty at this population. No second exception can be hidden
in a failed command, missing capture or duplicate label. -/
theorem forced_145 (width : 32 ≤ d.bits) (n : cs.card = 2^145)
    (one : (floorFaults d cs).card = 1) :
    Target d w cs valid ↔ (pendingFaults d cs).card = 0 ∧
      ReleaseCoverageCount.debit d.family valid cs w.choices d.bits d.fallback ≤
        11637383071994478591 := by
  have num := partition d cs
  rw [one] at num
  constructor
  · intro paid
    have ok := (target_eq d w cs valid width).mp paid
    rw [n] at ok
    have zero : (pendingFaults d cs).card = 0 := by
      by_contra pos
      have two : 2 ≤ (faults d cs).card := by omega
      have impossible : ReceiptCoverage.countsFit (2^145) 2 0 :=
        ReceiptCoverage.countsFit_mono two (Nat.zero_le _) ok
      have yes := (within_iff (2^145) 2 0).mpr ⟨by decide,impossible⟩
      rw [within,boundaries.2.2.1] at yes
      exact Bool.false_ne_true yes
    exact ⟨zero,(one_145 d w cs valid width n (by omega)).mp paid⟩
  · rintro ⟨zero,small⟩
    exact (one_145 d w cs valid width n (by omega)).mpr small

end Ledger

/-! ## A journal-only obstruction, independent of panel completeness -/

/-- Include the passing-wire case with a different projected root.
The external report and the extra bit are not inputs to this test. -/
def needsName (b : Bound U) (m : Engine B K A) (rs : Journal) (bits : Nat)
    (fallback : Adapter.Reader) : Bool :=
  let i := selection b
  let p := OuterSource.program b m
  let x := FixedInputs.finish i p (Chronology.seen rs)
  ReleaseDebits.confirm i p rs && (registered i &&
    (!ReleaseDebits.wire i p rs bits fallback ||
      decide (projectedBytes x ≠ native (expected i))))

noncomputable def unionTags (b : Bound U) (m : Engine B K A)
    (valid : Digest → Prop) (a : Assignment) (bits : Nat) (fallback : Adapter.Reader) :=
  let i := selection b
  let p := OuterSource.program b m
  (LocalPrices.extraTags i p a ∪ LocalPrices.boundaryTags i p valid a bits fallback) ∪
    LocalPrices.transferTags i p a bits fallback

/-- A confirmed stop covers every raw lift of the visible history.
A changing extra bit can move a boundary charge between channels.
The same argument includes a noncandidate or a failed return. -/
theorem journal_alternative (b : Bound U) (m : Engine B K A) (rs : Journal)
    (bits : Nat) (fallback : Adapter.Reader) (valid : Digest → Prop) (a : Assignment)
    (width : 32 ≤ bits) (bad : needsName b m rs bits fallback = true) :
    let z := unionTags b m valid a bits fallback
    (∃ u ∈ z, code u ∈ ReleaseDebits.fullRows rs) ∨ 2^192 ≤ z.card := by
  intro z
  let i := selection b
  let prog := OuterSource.program b m
  let s := FixedInputs.stopped i prog
  let pad : Request → Raw := fun j => (fun _ => j.1,j.1,j.1)
  let g := FixedInputs.fixedVector i prog 0 pad
  simp only [needsName,Bool.and_eq_true,Bool.or_eq_true,not_true,decide_eq_true_eq] at bad
  obtain ⟨confirm,reg,reason⟩ := bad
  have seen : visible s (trace s g) = Chronology.seen rs :=
    (ReleaseDebits.confirmed_jobs i prog rs confirm 0 pad).1
  have hit (f : TableRow) (same : visible s (trace s f) = visible s (trace s g)) :
      ∃ j, LocalPrices.tagAt s f j ∈ z := by
    let h := trace s f
    have visibleEq : visible s h = Chronology.seen rs := same.trans seen
    by_cases good : ReleaseDebits.wire i prog rs bits fallback = true
    · have diff := reason.resolve_left (fun no => no good)
      cases flag : m.extra h with
      | true =>
        have yes : prog.extra (trace s f) = true := flag
        exact ⟨_,Finset.mem_union_left _ (Finset.mem_union_left _
          (ReleaseCoverageCount.chosen s a.extraPick (fun t => prog.extra t = true) f yes))⟩
      | false =>
        have test : boundaryLow b m bits fallback h = true := by
          have sameOut : outputAt b m h = FixedInputs.finish i prog (Chronology.seen rs) := by
            rw [outputAt,view_eq]
            exact congrArg (FixedInputs.finish i prog) visibleEq
          rw [boundaryLow,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
            flag,good_iff,decide_eq_true_eq,sameOut]
          exact ⟨⟨rfl,reg⟩,(ReleaseDebits.wire_iff i prog rs bits fallback h visibleEq).mp good,diff⟩
        have yes := boundary_low b m bits fallback valid width h test
        exact ⟨_,Finset.mem_union_left _ (Finset.mem_union_right _
          (ReleaseCoverageCount.chosen s a.boundaryPick
            (LocalPrices.boundaryCheck i prog valid bits fallback) f yes))⟩
    · have yes : LocalPrices.transportCheck i prog bits fallback h :=
        ⟨(ReleaseDebits.registered_iff i).mp reg,
          fun pass => good ((ReleaseDebits.wire_iff i prog rs bits fallback h visibleEq).mpr pass)⟩
      exact ⟨_,Finset.mem_union_right _ (ReleaseCoverageCount.chosen s a.transferPick
        (LocalPrices.transportCheck i prog bits fallback) f yes)⟩
  have alt := ReleaseCoverageCount.full_or_large s g z hit
  rw [seen] at alt
  exact alt

section Journal

variable (d : Inputs C T U B K A D) (w : Study C) (cs : Finset C)

def vetoAt (c : C) : Bool :=
  let rs := (d.obs c).journal
  (ReleaseDebits.fullRows rs).isEmpty &&
    needsName (d.boundAt c) (d.engineAt c) rs d.bits d.fallback

def veto : Bool :=
  decide (32 ≤ d.bits ∧ 0 < (cs.filter fun c => vetoAt d c = true).card)

variable [DecidableEq U] (valid : Digest → Prop)

/-- At the actual allowance there must be a visible, full name in the
union. If the journal has a single distinct name this identifies it.
A verification word alone supplies no such name. -/
theorem name_required (width : 32 ≤ d.bits) (ok : Target d w cs valid)
    (c : C) (hc : c ∈ cs)
    (bad : needsName (d.boundAt c) (d.engineAt c) (d.obs c).journal d.bits d.fallback = true) :
    ∃ u ∈ unionTags (d.boundAt c) (d.engineAt c) valid (w.choices c) d.bits d.fallback,
      code u ∈ ReleaseDebits.fullRows (d.obs c).journal := by
  rcases journal_alternative (d.boundAt c) (d.engineAt c) (d.obs c).journal d.bits
    d.fallback valid (w.choices c) width bad with found | large
  · exact found
  · let i := d.family.selected c
    let prog := d.family.program c
    let x := LocalPrices.extraTags i prog (w.choices c)
    let y := LocalPrices.boundaryTags i prog valid (w.choices c) d.bits d.fallback
    let z := LocalPrices.transferTags i prog (w.choices c) d.bits d.fallback
    have cap : x.card + y.card + z.card ≤ MeasuredBudget.publicRoom * 32768 :=
      (ReleaseCoverageCount.affordable d.family valid cs w.choices d.bits d.fallback _
        ((target_eq d w cs valid width).mp ok) c hc).1
    have top : 2^192 ≤ (x ∪ y ∪ z).card := large
    have tooLarge := top.trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add (Finset.card_union_le x y) (le_refl z.card)).trans cap))
    exact (Nat.not_le_of_gt (show MeasuredBudget.publicRoom * 32768 < 2^192 by
      decide +kernel) tooLarge).elim

theorem veto_excludes (no : veto d cs = true) : ¬ Target d w cs valid := by
  rw [veto,decide_eq_true_eq] at no
  obtain ⟨c,hc⟩ := Finset.card_pos.mp no.2
  obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hc
  simp only [vetoAt,Bool.and_eq_true] at hit
  intro ok
  obtain ⟨_,_,seen⟩ := name_required d w cs valid no.1 ok c mem hit.2
  cases eq : ReleaseDebits.fullRows (d.obs c).journal with
  | nil => rw [eq] at seen; cases seen
  | cons u us =>
    have empty := hit.1
    rw [eq] at empty
    exact Bool.false_ne_true empty

end Journal

/-! ## Exact decision for the pinned dependency control

The binding is pointwise on the supplied population. It does not permit
changing the build on a difficult coin. No panel, tag count, review count
or selected subset is an input to the decision. -/

private theorem no_transfer (i : Selection W) (p : Program S K A) (a : Assignment)
    (bits : Nat) (fallback : Adapter.Reader) (off : registered i ≠ true) :
    LocalPrices.transferTags i p a bits fallback = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  let s := FixedInputs.stopped i p
  let E := LocalPrices.transportCheck i p bits fallback
  have hit : code x ∈ (LocalPrices.tags s a.transferPick E).image code :=
    Finset.mem_image.mpr ⟨x,hx,rfl⟩
  obtain ⟨_,yes,_⟩ := (ReleaseCoverageCount.mem_codes s a.transferPick E _).mp hit
  exact off ((ReleaseDebits.registered_iff i).mpr yes.1)

section ControlReport

variable (d : Inputs C T U NC4.Sidecar.Word Unit Unit D) (cs : Finset C)

def UsesControl : Prop :=
  ∀ c ∈ cs, d.engineAt c = FixedExecution.Control.engine

def positives := cs.filter fun c => (d.result c).isSome = true

def controlTest : Bool :=
  decide (32 ≤ d.bits ∧ (cs.filter fun c => registered (d.family.selected c) = true).card = 0) &&
    within cs.card (positives d cs).card 0

theorem tiny_at (binding : UsesControl d cs) (c : C) (hc : c ∈ cs) :
    ReleaseCoverageCount.Tiny (d.family.program c) := by
  change ReleaseCoverageCount.Tiny (OuterSource.program (d.boundAt c) (d.engineAt c))
  rw [binding c hc]
  exact ReleaseCoverageCount.Pinned.control_tiny (d.boundAt c).app

variable (w : Study C) (valid : Digest → Prop)

/-- Compute all three channels, even for a nonempty population with
failed, repeated or active attempts. No table enumeration is needed. -/
theorem control_zero (binding : UsesControl d cs) (width : 32 ≤ d.bits)
    (off : ∀ c ∈ cs, registered (d.family.selected c) ≠ true) :
    ReleaseCoverageCount.debit d.family valid cs w.choices d.bits d.fallback = 0 := by
  let zero : C → ReleaseDebits.Counts := fun _ => ⟨0,0,0⟩
  have below (c : C) (hc : c ∈ cs) : Below (actual d w valid c) (zero c) := by
    let i := d.family.selected c
    let p := d.family.program c
    let a := w.choices c
    obtain ⟨x,y⟩ := ReleaseCoverageCount.tiny_zero i p valid a d.fallback width
      (tiny_at d cs binding c hc)
    have z := no_transfer i p a d.bits d.fallback (off c hc)
    change (LocalPrices.extraTags i p a).card ≤ 0 ∧
      (LocalPrices.boundaryTags i p valid a d.bits d.fallback).card ≤ 0 ∧
      (LocalPrices.transferTags i p a d.bits d.fallback).card ≤ 0
    rw [x,y,z,Finset.card_empty]
    exact ⟨le_rfl,le_rfl,le_rfl⟩
  have price : cost cs zero = 0 := by
    have peak : (cs.sup fun _ => (0 : Nat)) = 0 :=
      le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Nat.zero_le _)
    change ReceiptCoverage.outside (cs.sup fun _ => (0 : Nat))
      (cs.sup fun _ => (0 : Nat)) (cs.sup fun _ => (0 : Nat)) = 0
    exact (congrArg (fun n => ReceiptCoverage.outside n n n) peak).trans
      (show ReceiptCoverage.outside 0 0 0 = 0 by decide +kernel)
  rw [← cost_eq d w valid cs]
  exact le_antisymm ((cost_mono cs _ zero below).trans price.le) (Nat.zero_le _)

variable [DecidableEq U]

theorem control_reviews (binding : UsesControl d cs) :
    faults d cs = positives d cs := by
  ext c
  rw [faults,positives,Finset.mem_filter,Finset.mem_filter]
  constructor
  · rintro ⟨hc,yes⟩
    rw [review,Bool.and_eq_true] at yes
    exact ⟨hc,yes.1⟩
  · rintro ⟨hc,yes⟩
    have forcedHere := control_forced d c (binding c hc) (Option.isSome_iff_ne_none.mp yes)
    exact Finset.mem_filter.mp (fault_lower d cs (Finset.mem_filter.mpr ⟨hc,forcedHere⟩))

/-- Even one indexed control coin consumes a full transfer column
under every assignment. The status of its external report is irrelevant. -/
theorem control_off (binding : UsesControl d cs) (width : 32 ≤ d.bits)
    (paid : Target d w cs valid) (c : C) (hc : c ∈ cs) :
    registered (d.family.selected c) ≠ true := by
  intro reg
  have big := (ReleaseCoverageCount.tiny_price (d.family.selected c)
    (d.family.program c) (w.choices c) d.fallback width (tiny_at d cs binding c hc) reg).1
  have cap := (ReleaseCoverageCount.affordable d.family valid cs w.choices d.bits
    d.fallback _ ((target_eq d w cs valid width).mp paid) c hc).1
  have impossible : 2^224 ≤ MeasuredBudget.publicRoom * 32768 :=
    big.trans ((Nat.le_add_left _ _).trans cap)
  exact Nat.not_le_of_gt (show MeasuredBudget.publicRoom * 32768 < 2^224 by
    decide +kernel) impossible

theorem control_exact (binding : UsesControl d cs) :
    controlTest d cs = true ↔ 32 ≤ d.bits ∧ 0 < cs.card ∧ Target d w cs valid := by
  rw [controlTest,Bool.and_eq_true,decide_eq_true_eq,Finset.card_eq_zero,
    Finset.filter_eq_empty_iff,within_iff]
  constructor
  · rintro ⟨⟨width,off⟩,live,paid⟩
    refine ⟨width,live,(target_eq d w cs valid width).mpr ?_⟩
    rw [control_reviews d cs binding,control_zero d cs w valid binding width (fun _ hc => off hc)]
    exact paid
  · rintro ⟨width,live,paid⟩
    have off := control_off d cs w valid binding width paid
    have fits := (target_eq d w cs valid width).mp paid
    rw [control_reviews d cs binding,control_zero d cs w valid binding width off] at fits
    refine ⟨⟨width,?_⟩,live,fits⟩
    intro c hc
    exact off c hc

/-- The executable guard depends only on the original indices, width,
indexed selections and independent returned flags. The release conclusion
uses the same assignments for the existing receipt theorem. -/
theorem control_receipt (a : C → Assignment) (binding : UsesControl d cs)
    (ok : controlTest d cs = true) :
    0 < cs.card ∧
      (cs.filter fun c => Ledger.NativeReceiptBudget.wrong (ReleaseReadback.model valid)
        (ReleaseCertificate.observation (d.boundAt c).guest (d.result c))).card * 2^140 ≤
        cs.card := by
  let study : Study C := ⟨a,fun c => single (a c).initial⟩
  obtain ⟨_,live,paid⟩ := (control_exact d cs study valid binding).mp ok
  exact ReleaseCoverageCount.receipt d.labels d.jobs d.build d.obs d.slot d.bits
    d.fallback d.raw d.result d.commands cs valid a (Finset.card_pos.mp live) paid

end ControlReport

#print axioms TableRow
#print axioms History
#print axioms Panel
#print axioms Panel.indices
#print axioms memoryMode
#print axioms runLog
#print axioms view
#print axioms mode_eq
#print axioms next_eq
#print axioms runLog_eq
#print axioms view_eq
#print axioms stamp
#print axioms addresses
#print axioms addresses_image
#print axioms address_seen
#print axioms used_iff
#print axioms address_count
#print axioms radix
#print axioms answer_size
#print axioms tables_size
#print axioms normalized
#print axioms full_scaled
#print axioms Panel.complete
#print axioms Exhausts
#print axioms exhaustion
#print axioms single
#print axioms no_request
#print axioms panel_minimum
#print axioms cellName
#print axioms cell_eq
#print axioms Flag
#print axioms Panel.active
#print axioms Panel.names
#print axioms readHere
#print axioms Panel.reads
#print axioms reads_iff
#print axioms sampled
#print axioms sampled_subset
#print axioms covered_subset
#print axioms unread
#print axioms charge
#print axioms charge_low
#print axioms charge_high
#print axioms exact_count
#print axioms possibleFrame
#print axioms necessaryFrame
#print axioms projectedBytes
#print axioms expected
#print axioms outputAt
#print axioms goodWire
#print axioms transfer
#print axioms boundaryHigh
#print axioms boundaryLow
#print axioms output_eq
#print axioms good_iff
#print axioms not_true
#print axioms transfer_iff
#print axioms boundary_high
#print axioms boundary_low
#print axioms Inputs
#print axioms Inputs.boundAt
#print axioms Inputs.engineAt
#print axioms Inputs.family
#print axioms Inputs.slot
#print axioms Study
#print axioms chargesAt
#print axioms lower
#print axioms upper
#print axioms closedAt
#print axioms closed
#print axioms closed_at
#print axioms actual
#print axioms Below
#print axioms lower_le
#print axioms le_upper
#print axioms exact_two
#print axioms cost
#print axioms cost_mono
#print axioms cost_eq
#print axioms cost_floor
#print axioms cost_ceiling
#print axioms reportedBytes
#print axioms bytes_eq
#print axioms classFound
#print axioms class_iff
#print axioms MemoryFiles
#print axioms cpuFound
#print axioms cpu_iff
#print axioms plausible
#print axioms forced
#print axioms cpuAt
#print axioms cpu_at
#print axioms plausible_iff
#print axioms survives_iff
#print axioms control_forced
#print axioms floorFaults
#print axioms guestAt
#print axioms review
#print axioms independent
#print axioms guest_at
#print axioms review_exact
#print axioms faults
#print axioms pendingFaults
#print axioms fault_eq
#print axioms fault_lower
#print axioms partition
#print axioms source_eq
#print axioms available
#print axioms within
#print axioms within_iff
#print axioms boundaries
#print axioms earlyReject
#print axioms reject
#print axioms certify
#print axioms Target
#print axioms target_eq
#print axioms certify_sound
#print axioms receipt
#print axioms early_excludes
#print axioms reject_excludes
#print axioms small_population
#print axioms forced_144
#print axioms one_145
#print axioms forced_145
#print axioms needsName
#print axioms unionTags
#print axioms journal_alternative
#print axioms vetoAt
#print axioms veto
#print axioms name_required
#print axioms veto_excludes
#print axioms no_transfer
#print axioms UsesControl
#print axioms positives
#print axioms controlTest
#print axioms tiny_at
#print axioms control_zero
#print axioms control_reviews
#print axioms control_off
#print axioms control_exact
#print axioms control_receipt

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCensus
