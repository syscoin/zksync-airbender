import NativeWorkReleaseDebits
import NativeWorkReleaseIndependent
import NativeWorkLocalPrices
import NativeWorkReceiptCoverage
import NativeWorkAppReplay
import NativeWorkOuterSource
import NativeWorkTraceCover

/-!
Count the original outside tag images using the distinct stopped logs.
The logged part uses the entire reply, even for a probe. For an unread
key the whole mode-specific column is compulsory. Visible replay has a
different information boundary, treated separately below.

All table arguments concern the original ideal product. The interpreter,
the captured inputs and the independent report remain distinct. Nothing
here authenticates an engine, selects a deployment, or assigns a rate to
a fixed hash. Units and the CPU reservation are those of ReleaseDebits.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount
open Finset QueryOracle FreshTrials WorkView WorkStops.CPU WorkStops.CPU.Bridge
open NativeMemoryTrials (space Draw)
open NativeSampler.Memory (Lane)
open WhirLocal.Packing (cell)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open NativeChain (Digest)
open FixedInputs (Selection Program Family)
open FixedExecution (App Bound Engine driver compile selection)
open GuestPublication (Command)
open BudgetProjection (Journal Evidence Result)
open LocalPrices (Tag Assignment tagAt lookupCell LookupLane)
open ReleaseDebits (Code code missing names registered bill)
open V33.Guest (queryBytes)
open scoped Classical

attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Fintype.card
  V33.Guest.keccak V33.NativeRoute.Release.output ReleaseReadback.model
  RetainedEpilogue.Unified.Statement.hash

variable {U B C T W S K α β : Type}

abbrev Pick := Log Request → Request
abbrev Event := Log Request → Prop

/-! ## Exact counts from stopped full logs -/

noncomputable section

variable (s : Scenario Request K) (pick : Pick) (E : Event)

/-- Projection of an answer with the mode of the actual physical key. -/
def atKey (j : Request) (x : Answer space) : Tag Request :=
  tagAt s (fun _ => x) j

theorem key_eq (j : Request) (x : Answer space) : (atKey s j x).1 = j := by
  unfold atKey tagAt
  split <;> rfl

theorem at_lookup (j : Request) (m : mode s j = false) (x : Answer space) :
    atKey s j x = (j,.inr (lookupCell x).2) := by
  unfold atKey tagAt
  exact ite_eq_right (fun yes => Bool.false_ne_true (m.symm.trans yes))

theorem at_memory (j : Request) (m : mode s j = true) (x : Answer space) :
    atKey s j x = (j,.inl (cell x).2) := by
  unfold atKey tagAt
  exact ite_eq_left m

def column (j : Request) : Finset Code :=
  (univ : Finset (Answer space)).image fun x => code (atKey s j x)

theorem mem_column (j : Request) (u : Code) :
    u ∈ column s j ↔ ∃ x : Answer space, code (atKey s j x) = u := by
  simp only [column,mem_image,mem_univ,true_and]

theorem lookup_size : Fintype.card LookupLane = 2^192 :=
  (Fintype.card_coe _).trans ((NativeSampler.size _).trans NativeSampler.ext6_scale)

/-- Projection onto a full factor, followed by an injection. The other
factor is inhabited by the first component of any supplied answer. -/
private theorem projected_size {D R V A : Type} [Fintype D] [Fintype V]
    [DecidableEq A] (a : D) (e : D ≃ R × V) (f : D → A) (put : V → A)
    (inj : Function.Injective put) (proj : ∀ x, f x = put (e x).2)
    (size : Fintype.card V = 2^224) :
    ((univ : Finset D).image f).card = 2^224 := by
  have same : (univ : Finset D).image f = (univ : Finset V).image put := by
    ext u
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(e x).2,(proj x).symm⟩
    · rintro ⟨v,rfl⟩
      refine ⟨e.symm ((e a).1,v),?_⟩
      rw [proj,Equiv.apply_symm_apply]
  rw [same,Finset.card_image_of_injective _ inj,Finset.card_univ,size]

private theorem inr_injective {J X Y A : Type}
    (f : J × (X ⊕ Y) → A) (inj : Function.Injective f) (j : J) :
    Function.Injective (fun y : Y => f (j,Sum.inr y)) := by
  intro x y h
  exact Sum.inr.inj (Prod.mk.inj (inj h)).2

private theorem inl_injective {J X Y A : Type}
    (f : J × (X ⊕ Y) → A) (inj : Function.Injective f) (j : J) :
    Function.Injective (fun x : X => f (j,Sum.inl x)) := by
  intro x y h
  exact Sum.inl.inj (Prod.mk.inj (inj h)).2

private theorem pair_size {X Y : Type} [Fintype X] [Fintype Y]
    (w : Fintype.card X = 2^32) (l : Fintype.card Y = 2^192) :
    Fintype.card (X × Y) = 2^224 := by
  rw [Fintype.card_prod,w,l]
  decide

/-- The mode is fixed per request. Never add the two modes together. -/
theorem column_size (j : Request) (filler : Answer space) :
    (column s j).card = 2^224 := by
  cases m : mode s j with
  | false =>
    have w : Fintype.card (Fin NativeSampler.limit) = 2^32 := by
      rw [Fintype.card_fin,NativeSampler.limit]
    exact projected_size filler lookupCell (fun x => code (atKey s j x))
      (fun v => code (j,Sum.inr v))
      (inr_injective code ReleaseDebits.code_inj j)
      (fun x => congrArg code (at_lookup s j m x)) (pair_size w lookup_size)
  | true =>
    exact projected_size filler cell (fun x => code (atKey s j x))
      (fun v => code (j,Sum.inl v))
      (inl_injective code ReleaseDebits.code_inj j)
      (fun x => congrArg code (at_memory s j m x))
      (pair_size (Fintype.card_fin _) NativeSampler.Memory.lane_size)

theorem apart {j k : Request} (ne : j ≠ k) : Disjoint (column s j) (column s k) := by
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨x,rfl⟩ := (mem_column s j u).mp hu
  obtain ⟨y,eq⟩ := (mem_column s k _).mp hv
  have keys := congrArg Prod.fst (ReleaseDebits.code_inj eq)
  rw [key_eq,key_eq] at keys
  exact ne keys.symm

/-- Deduplicate terminal logs only for image computation. There is no
uniform distribution on this set. Order and repeated keys stay in h. -/
def stops : Finset (Log Request) := ((tables Request space).image (trace s)).filter E

theorem mem_stops (h : Log Request) :
    h ∈ stops s E ↔ (∃ g : VectorTable Request, trace s g = h) ∧ E h := by
  simp only [stops,mem_filter,mem_image,tables,mem_univ,true_and]

def free : Finset Request :=
  ((stops s E).filter fun h => pick h ∉ h.map Prod.fst).image pick

private theorem free_iff (j : Request) :
    j ∈ free s pick E ↔ ∃ h ∈ stops s E, pick h ∉ h.map Prod.fst ∧ pick h = j := by
  simp only [free,Finset.mem_image,Finset.mem_filter,and_assoc]

def wide : Finset Code := (free s pick E).biUnion (column s)

/-- This uses the raw reply from the ideal log. It would be incorrect
to recover a six-limb value from an observed work word. -/
def rawCode (j : Request) (x : Reply Draw) : Code :=
  if mode s j then (ReleaseDebits.address j,true,x.2.1,NativeSampler.words x.2.2.2)
  else (ReleaseDebits.address j,false,x.1.1,x.1.2.1)

theorem raw_eq (g : VectorTable Request) (j : Request) :
    rawCode s j (g j).val = code (tagAt s g j) := by
  cases m : mode s j <;> simp only [rawCode,tagAt,m] <;> rfl

def logged : Finset Code :=
  (stops s E).biUnion fun h =>
    (h.toFinset.filter fun row => row.1 = pick h).image fun row => rawCode s row.1 row.2

theorem mem_logged (u : Code) :
    u ∈ logged s pick E ↔ ∃ h ∈ stops s E, ∃ x : Reply Draw,
      (pick h,x) ∈ h ∧ rawCode s (pick h) x = u := by
  unfold logged
  constructor
  · intro h
    obtain ⟨t,ht,m⟩ := mem_biUnion.mp h
    obtain ⟨⟨j,x⟩,hx,rfl⟩ := mem_image.mp m
    obtain ⟨row,eq⟩ := mem_filter.mp hx
    change j = pick t at eq
    subst j
    exact ⟨t,ht,x,List.mem_toFinset.mp row,rfl⟩
  · rintro ⟨t,ht,x,hx,rfl⟩
    exact mem_biUnion.mpr ⟨t,ht,mem_image.mpr
      ⟨(pick t,x),mem_filter.mpr ⟨List.mem_toFinset.mpr hx,rfl⟩,rfl⟩⟩

theorem mem_codes (u : Code) :
    u ∈ (LocalPrices.tags s pick E).image code ↔
      ∃ g : VectorTable Request, E (trace s g) ∧
        code (tagAt s g (pick (trace s g))) = u := by
  simpa [missing] using
    ReleaseDebits.missing_iff s pick E ∅ u

/-- Open the original image while J is abstract. This keeps the table
enumeration, tag equality and event decision used in LocalPrices.tags. -/
private theorem tag_mem_iff {J : Type} [Fintype J] (q : Scenario J K)
    (key : Log J → J) (event : Log J → Prop) (x : Tag J) :
    x ∈ LocalPrices.tags q key event ↔ ∃ g : VectorTable J,
      event (trace q g) ∧ tagAt q g (key (trace q g)) = x := by
  simp only [LocalPrices.tags,Finset.mem_image,Finset.mem_filter,tables,Finset.mem_univ,true_and]

private theorem used_iff {J : Type} (q : Scenario J K) (g : VectorTable J) (j : J) :
    j ∈ WorkStops.CPU.Bridge.used q g ↔ j ∈ (trace q g).map Prod.fst := by
  simp only [WorkStops.CPU.Bridge.used,List.mem_toFinset]

/-- A single eligible trace selecting a key not consulted by that trace
forces every value of its column, even for log-dependent selectors. -/
theorem free_forces (j : Request) (hj : j ∈ free s pick E) :
    column s j ⊆ (LocalPrices.tags s pick E).image code := by
  obtain ⟨h,ht,off,rfl⟩ := (free_iff s pick E j).mp hj
  obtain ⟨⟨g,rfl⟩,yes⟩ := (mem_stops s E h).mp ht
  intro u hu
  obtain ⟨x,rfl⟩ := (mem_column s _ _).mp hu
  let k := pick (trace s g)
  let f : VectorTable Request := fun i => if i = k then x else g i
  have eq : trace s f = trace s g := by
    apply (WorkStops.CPU.Bridge.trace_iff s g f).mpr
    intro i hi
    have ne : i ≠ k := by
      intro h
      subst i
      exact off ((used_iff s g k).mp hi)
    exact ite_eq_right ne
  apply (mem_codes s pick E _).mpr
  refine ⟨f,?_,?_⟩
  · exact Eq.mpr (congrArg E eq) yes
  · rw [eq]
    change code (atKey s k (f k)) = code (atKey s k x)
    rw [show f k = x from ite_eq_left (rfl : k = k)]

theorem log_image :
    (LocalPrices.tags s pick E).image code = wide s pick E ∪ logged s pick E := by
  ext u
  rw [mem_union]
  constructor
  · intro hu
    obtain ⟨g,yes,rfl⟩ := (mem_codes s pick E _).mp hu
    let h := trace s g
    have ht : h ∈ stops s E := (mem_stops s E h).mpr ⟨⟨g,rfl⟩,yes⟩
    by_cases key : pick h ∈ h.map Prod.fst
    · obtain ⟨⟨j,x⟩,row,eq⟩ := List.mem_map.mp key
      change j = pick h at eq
      subst j
      have recs : Procedure.records (fun k => (g k).val) h :=
        Procedure.recorded (ask s) (fun k => (g k).val) s.fuel [] (by simp [Procedure.records])
      have same : (g (pick h)).val = x := recs _ row
      subst x
      exact Or.inr ((mem_logged s pick E _).mpr ⟨h,ht,_,row,raw_eq s g _⟩)
    · have hf : pick h ∈ free s pick E :=
        (free_iff s pick E (pick h)).mpr ⟨h,ht,key,rfl⟩
      apply Or.inl
      unfold wide
      exact mem_biUnion.mpr ⟨pick h,hf,
        (mem_column s (pick h) _).mpr ⟨g (pick h),rfl⟩⟩
  · rintro (hw | hr)
    · unfold wide at hw
      obtain ⟨j,hj,hu⟩ := mem_biUnion.mp hw
      exact free_forces s pick E j hj hu
    · obtain ⟨h,hh,x,row,rfl⟩ := (mem_logged s pick E u).mp hr
      obtain ⟨⟨g,rfl⟩,yes⟩ := (mem_stops s E h).mp hh
      have recs : Procedure.records (fun k => (g k).val) (trace s g) :=
        Procedure.recorded (ask s) (fun k => (g k).val) s.fuel [] (by simp [Procedure.records])
      have same : (g (pick (trace s g))).val = x := recs _ row
      subst x
      exact (mem_codes s pick E _).mpr ⟨g,yes,(raw_eq s g _).symm⟩

theorem wide_size (g : VectorTable Request) :
    (wide s pick E).card = (free s pick E).card * 2^224 := by
  have dis : (↑(free s pick E) : Set Request).PairwiseDisjoint (column s) :=
    by
      intro j _ k _ ne
      exact apart s ne
  rw [wide,card_biUnion dis]
  have size (j : Request) := column_size s j (g j)
  simp only [size,sum_const,smul_eq_mul]

/-- Actual debit before rounding, with no overlap between complete
columns and their logged subcells. -/
def count : Nat := (free s pick E).card * 2^224 + (logged s pick E \ wide s pick E).card

theorem count_eq (g : VectorTable Request) :
    count s pick E = (LocalPrices.tags s pick E).card := by
  rw [count,← wide_size s pick E g,← card_image_of_injective (LocalPrices.tags s pick E) ReleaseDebits.code_inj,
    log_image]
  have h := card_union_add_card_inter (wide s pick E) (logged s pick E)
  have k := card_sdiff_add_card_inter (logged s pick E) (wide s pick E)
  rw [inter_comm] at k
  omega

/-- Only paid names that occur in the actual image reduce the shortfall. -/
def unpaid (paid : Finset Code) : Nat :=
  count s pick E - ((wide s pick E ∪ logged s pick E) ∩ paid).card

theorem unpaid_eq (g : VectorTable Request) (paid : Finset Code) :
    unpaid s pick E paid = (missing (LocalPrices.tags s pick E) paid).card := by
  rw [unpaid,count_eq s pick E g,← log_image,missing]
  have h := card_sdiff_add_card_inter ((LocalPrices.tags s pick E).image code) paid
  rw [card_image_of_injective _ ReleaseDebits.code_inj] at h
  omega

theorem cheap_iff (g : VectorTable Request) (paid : Finset Code) (n : Nat)
    (small : paid.card + n < 2^224) :
    (missing (LocalPrices.tags s pick E) paid).card ≤ n ↔
      free s pick E = ∅ ∧ (logged s pick E \ paid).card ≤ n := by
  have cut (empty : free s pick E = ∅) :
      missing (LocalPrices.tags s pick E) paid = logged s pick E \ paid := by
    simp [missing,log_image,wide,empty]
  constructor
  · intro h
    have empty : free s pick E = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      have lower := card_le_card (free_forces s pick E j hj)
      rw [column_size s j (g j),card_image_of_injective _ ReleaseDebits.code_inj] at lower
      have upper := ReleaseDebits.split_le (LocalPrices.tags s pick E) paid
      omega
    exact ⟨empty,by rwa [cut empty] at h⟩
  · rintro ⟨empty,h⟩
    rwa [cut empty]

end

/-! ## How much can be certified from a visible stop? -/

noncomputable section

variable (s : Scenario Request K)

/-- Product argument for an arbitrary choice function. If each key
had an allowed value outside z, choosing those values simultaneously
would leave the selector nowhere to go. -/
theorem one_key (P : Request → Answer space → Prop) (z : Finset (Tag Request))
    (hit : ∀ f : VectorTable Request, (∀ j, P j (f j)) → ∃ j, tagAt s f j ∈ z) :
    ∃ j, ∀ x, P j x → atKey s j x ∈ z := by
  by_contra no
  have avoid (j : Request) : ∃ x, P j x ∧ atKey s j x ∉ z := by
    by_contra missingValue
    apply no
    refine ⟨j,fun x ok => ?_⟩
    by_contra out
    exact missingValue ⟨x,ok,out⟩
  let f : VectorTable Request := fun j => Classical.choose (avoid j)
  have spec (j : Request) : P j (f j) ∧ atKey s j (f j) ∉ z :=
    Classical.choose_spec (avoid j)
  obtain ⟨j,hj⟩ := hit f fun j => (spec j).1
  exact (spec j).2 hj

theorem chosen (pick : Pick) (E : Event) (g : VectorTable Request) (yes : E (trace s g)) :
    tagAt s g (pick (trace s g)) ∈ LocalPrices.tags s pick E :=
  (tag_mem_iff s pick E _).mpr ⟨g,yes,rfl⟩

theorem everywhere (pick : Pick) (E : Event) (g : VectorTable Request)
    (yes : ∀ f : VectorTable Request, E (trace s f)) :
    (∃ j, column s j ⊆ (LocalPrices.tags s pick E).image code) ∧
    2^224 ≤ (LocalPrices.tags s pick E).card := by
  obtain ⟨j,full⟩ := one_key s (fun _ _ => True) (LocalPrices.tags s pick E)
    (fun f _ => ⟨_,chosen s pick E f (yes f)⟩)
  have sub : column s j ⊆ (LocalPrices.tags s pick E).image code := by
    intro u hu
    obtain ⟨x,rfl⟩ := (mem_column s j _).mp hu
    exact mem_image.mpr ⟨_,full x trivial,rfl⟩
  have le := card_le_card sub
  rw [column_size s j (g j),card_image_of_injective _ ReleaseDebits.code_inj] at le
  exact ⟨⟨j,sub⟩,le⟩

theorem constant_column (j : Request) (E : Event)
    (yes : ∀ f : VectorTable Request, E (trace s f)) :
    (LocalPrices.tags s (fun _ => j) E).image code = column s j := by
  ext u
  rw [mem_codes,mem_column]
  constructor
  · rintro ⟨g,_,rfl⟩
    exact ⟨g j,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨fun _ => x,yes _,rfl⟩

def answer (g : VectorTable Request) (j : Request) (d : Read) :=
  WorkView.reveal (mode s j) d (g j).val

theorem played (g : VectorTable Request) :
    visible s (trace s g) = play s.next (answer s g) s.fuel [] :=
  WorkView.simulate (mode s) s.next (fun j => (g j).val) (answer s g)
    (fun _ _ => rfl) _ []

theorem retained (next : Caller Request) (read : Request → Read → Visible)
    (q : Nat) (h : Seen Request) (x : Request × Visible) (hx : x ∈ h) :
    x ∈ play next read q h := by
  induction q generalizing h with
  | zero => exact hx
  | succ q ih =>
    rw [play]
    cases next h with
    | none => exact hx
    | some p =>
      obtain ⟨j,d⟩ := p
      exact ih _ (List.mem_cons_of_mem _ hx)

/-- Agreement is required only at the depths actually visited. -/
theorem same_play (next : Caller Request) (a b : Request → Read → Visible)
    (q : Nat) (h : Seen Request)
    (ok : ∀ j d, (j,a j d) ∈ play next a q h → b j d = a j d) :
    play next b q h = play next a q h := by
  induction q generalizing h with
  | zero => rfl
  | succ q ih =>
    rw [play] at ok
    rw [play,play]
    cases step : next h with
    | none => rfl
    | some p =>
      obtain ⟨j,d⟩ := p
      rw [step] at ok
      have eq := ok j d (retained next a q ((j,a j d) :: h) _ List.mem_cons_self)
      exact (congrArg (fun x => play next b q ((j,x) :: h)) eq).trans (ih _ ok)

/-- A probe fixes the word, leaving all six limbs free in either mode. -/
theorem probe_size (j : Request) (a : Answer space) (z : Finset (Tag Request))
    (all : ∀ x : Answer space,
      WorkView.reveal (mode s j) .probe x.val = WorkView.reveal (mode s j) .probe a.val →
      atKey s j x ∈ z) : 2^192 ≤ z.card := by
  cases m : mode s j with
  | false =>
    let put : LookupLane → Tag Request := fun l => (j,.inr ((lookupCell a).2.1,l))
    have inj : Function.Injective put := by
      intro l r h
      exact (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).2
    have sub : univ.image put ⊆ z := by
      intro u hu
      obtain ⟨l,_,rfl⟩ := mem_image.mp hu
      have yes := all (lookupCell.symm ((lookupCell a).1,(lookupCell a).2.1,l))
        (by rw [m]; rfl)
      simpa only [at_lookup s j m,Equiv.apply_symm_apply,put] using yes
    have size := card_le_card sub
    rwa [card_image_of_injective _ inj,card_univ,lookup_size] at size
  | true =>
    let put : Lane → Tag Request := fun l => (j,.inl ((cell a).2.1,l))
    have inj : Function.Injective put := by
      intro l r h
      exact (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj h).2)).2
    have sub : univ.image put ⊆ z := by
      intro u hu
      obtain ⟨l,_,rfl⟩ := mem_image.mp hu
      have yes := all (cell.symm ((cell a).1,(cell a).2.1,l)) (by rw [m]; rfl)
      simpa only [at_memory s j m,Equiv.apply_symm_apply,put] using yes
    have size := card_le_card sub
    rwa [card_image_of_injective _ inj,card_univ,NativeSampler.Memory.lane_size] at size

/-- The witness may be a different key from the selector on g. The
selector is allowed to depend on the undisclosed fields of the raw log. -/
def shown (v : Seen Request) (z : Finset (Tag Request)) : Prop :=
  ∃ u ∈ z, code u ∈ v.filterMap ReleaseDebits.readCode

theorem full_or_large (g : VectorTable Request) (z : Finset (Tag Request))
    (hit : ∀ f : VectorTable Request, visible s (trace s f) = visible s (trace s g) →
      ∃ j, tagAt s f j ∈ z) :
    shown (visible s (trace s g)) z ∨ 2^192 ≤ z.card := by
  let v := visible s (trace s g)
  let P := fun (j : Request) (x : Answer space) =>
    ∀ d, (j,answer s g j d) ∈ v → WorkView.reveal (mode s j) d x.val = answer s g j d
  have all (f : VectorTable Request) (ok : ∀ j, P j (f j)) : ∃ j, tagAt s f j ∈ z := by
    apply hit f
    rw [played,played]
    apply same_play
    intro j d mem
    apply ok j d
    rwa [show v = _ from played s g]
  obtain ⟨j,hj⟩ := one_key s P z all
  by_cases full : (j,answer s g j .full) ∈ v
  · left
    have here : tagAt s g j ∈ z := hj (g j) (fun _ _ => rfl)
    refine ⟨_,here,List.mem_filterMap.mpr ⟨(j,answer s g j .full),full,?_⟩⟩
    cases m : mode s j <;>
      simp only [answer,WorkView.reveal,ReleaseDebits.readCode,tagAt,m] <;> rfl
  · right
    apply probe_size s j (g j)
    intro x eq
    apply hj x
    intro d mem
    cases d with
    | probe => exact eq
    | full => exact (full mem).elim

section Channels
variable (i : Selection W) (p : Program S K α) (a : Assignment)
  (bits : Nat) (fallback : Adapter.Reader) (valid : Digest → Prop)

local notation "game" => FixedInputs.stopped i p
local notation "X" => LocalPrices.extraTags i p a
local notation "Y" => LocalPrices.boundaryTags i p valid a bits fallback
local notation "Z" => LocalPrices.transferTags i p a bits fallback

theorem same_output {h k : Log Request} (eq : visible game h = visible game k) :
    LocalPrices.chosenOutput i p h = LocalPrices.chosenOutput i p k :=
  congrArg (FixedInputs.finish i p) eq

theorem transfer_visible (g : VectorTable Request)
    (bad : LocalPrices.transportCheck i p bits fallback (trace game g)) :
    shown (visible game (trace game g)) Z ∨ 2^192 ≤ (Z).card := by
  apply full_or_large game g Z
  intro f eq
  refine ⟨_,chosen game a.transferPick (LocalPrices.transportCheck i p bits fallback) f
    ⟨bad.1,?_⟩⟩
  unfold LocalPrices.wireOK
  rw [same_output i p eq]
  exact bad.2

/-- The boundary's extra=false gate need not be visible. Across one
visible history a change in that bit routes the charge to extra. -/
theorem boundary_visible (g : VectorTable Request)
    (bad : LocalPrices.boundaryCheck i p valid bits fallback (trace game g)) :
    shown (visible game (trace game g)) (X ∪ Y) ∨ 2^192 ≤ (X).card + (Y).card := by
  have hit (f : VectorTable Request) (eq : visible game (trace game f) = visible game (trace game g)) :
      ∃ j, tagAt game f j ∈ X ∪ Y := by
    cases flag : p.extra (trace game f) with
    | true =>
      exact ⟨_,mem_union_left _ (chosen game a.extraPick (fun h => p.extra h = true) f flag)⟩
    | false =>
      refine ⟨_,mem_union_right _ (chosen game a.boundaryPick
        (LocalPrices.boundaryCheck i p valid bits fallback) f ⟨flag,bad.2.1,?_,?_⟩)⟩
      · rw [same_output i p eq]
        exact bad.2.2.1
      · have out := same_output i p eq
        have w : LocalPrices.wireOK i p bits fallback (trace game f) =
            LocalPrices.wireOK i p bits fallback (trace game g) := by
          unfold LocalPrices.wireOK
          rw [out]
        unfold LocalPrices.anchored
        rw [out,w]
        exact bad.2.2.2
  rcases full_or_large game g (X ∪ Y) hit with seen | large
  · exact Or.inl seen
  · exact Or.inr (large.trans (Finset.card_union_le _ _))

/-- No full occurrence at this stopped execution. Any selector, even
one changing with hidden fields, incurs at least 2^177 ledger units. -/
theorem probe_transfer (g : VectorTable Request)
    (bad : LocalPrices.transportCheck i p bits fallback (trace game g))
    (bare : (visible game (trace game g)).filterMap ReleaseDebits.readCode = []) :
    2^192 ≤ (Z).card ∧ 2^177 ≤ ReceiptCoverage.tagUnits (Z).card ∧
    ∀ paid : Finset Code, 2^192 - paid.card ≤ (missing Z paid).card := by
  have large : 2^192 ≤ (Z).card := by
    rcases transfer_visible i p a bits fallback g bad with shownHere | h
    · obtain ⟨u,_,mem⟩ := shownHere
      rw [bare] at mem
      cases mem
    · exact h
  have round := (ReceiptCoverage.tagUnits_iff (Z).card (ReceiptCoverage.tagUnits (Z).card)).mp le_rfl
  refine ⟨large,by omega,?_⟩
  intro paid
  have le := ReleaseDebits.split_le Z paid
  omega

end Channels
end

/-! ## Registered interpreter and the two external callbacks -/

section Motion

variable (b : Bound U) (m : Engine B K α) (bits : Nat) (fallback : Adapter.Reader)
local notation "sel" => selection b
local notation "drv" => driver b.app m
local notation "prog" => OuterSource.program b m
local notation "cpuGame" => FixedExecution.stopped b drv

def bodyAt (v : Seen Request) := (FixedExecution.atView drv v).state.phase.visible

def wireAt (x : Option B) := (m.exportProof (x.map (FixedExecution.finalize b.app))).wire

/-- Evaluate the registered reader on an export class. none is a real
class and goes through the same callback as it does in the driver. -/
def acceptsBody (x : Option B) : Bool :=
  decide (V33.NativeRoute.Release.output bits fallback (wireAt b m x) =
    some (queryBytes (sel).batch))

theorem finish_wire (v : Seen Request) :
    (FixedInputs.finish sel prog v).wire = wireAt b m (bodyAt b m v) :=
  congrArg Ledger.NativeReceiptBudget.Machine.Input.wire (FixedExecution.handoff b drv v).2.2

theorem wire_at (h : Log Request) :
    LocalPrices.wireOK sel prog bits fallback h ↔
      acceptsBody b m bits fallback (bodyAt b m (visible cpuGame h)) = true := by
  change V33.NativeRoute.Release.output bits fallback
    (FixedInputs.finish sel prog (visible cpuGame h)).wire = _ ↔ _
  rw [finish_wire,acceptsBody,decide_eq_true_eq]

/-- Replay the cut equations before consulting the export callback.
A gate denial with a pending request also satisfies this implication. -/
theorem pending (d : FixedExecution.Driver B K α) (n : Nat)
    (pre : FixedExecution.Past) (v : Seen Request) :
    (FixedExecution.inspect d n pre v).read ≠ none →
      (FixedExecution.inspect d n pre v).state.phase.active = true := by
  induction n generalizing pre v with
  | zero => exact fun h => (h rfl).elim
  | succ n ih =>
    rw [FixedExecution.inspect]
    cases k : FixedExecution.nextStage d pre with
    | none => exact fun h => (h rfl).elim
    | some a =>
      dsimp only
      cases cut : Sequence.cut a.part v with
      | right u w => exact ih _ w
      | left u =>
        dsimp only
        cases a.part.call u with
        | none => exact ih (a.close u :: pre) []
        | some q =>
          intro _
          change (FixedExecution.journal d pre).phase.active = true
          cases off : (FixedExecution.journal d pre).phase.active with
          | true => rfl
          | false =>
            exact (Option.some_ne_none _ (k.symm.trans (FixedExecution.inactive d pre off))).elim

theorem none_iff (v : Seen Request) :
    bodyAt b m v = none ↔ FixedInputs.status sel prog v ≠ .candidate := by
  have h : FixedInputs.status sel prog v = (FixedExecution.atView drv v).state.phase.exit :=
    (FixedExecution.handoff b drv v).2.1
  rw [h,ne_eq,FixedExecution.visible_iff]
  unfold bodyAt
  cases (FixedExecution.atView drv v).state.phase.visible <;> simp

theorem pause (v : Seen Request) (askMore : (FixedExecution.atView drv v).read ≠ none) :
    bodyAt b m v = none ∧ FixedInputs.status sel prog v = .truncated := by
  have act : (FixedExecution.atView drv v).state.phase.active = true :=
    pending drv (drv).count [] v askMore
  have active (q : FixedExecution.Phase B) (yes : q.active = true) :
      q.visible = none ∧ q.exit = .truncated := by
    cases q <;> simp [FixedExecution.Phase.active,FixedExecution.Phase.visible,
      FixedExecution.Phase.exit] at yes ⊢
  exact ⟨(active _ act).1,(FixedExecution.handoff b drv v).2.1.trans (active _ act).2⟩

/-- Only a converged final loop can contribute a nonempty body.
Reached uses the driver's actual schedule including empty segments. -/
theorem reached_body (v : Seen Request) :
    ∃ pre, FixedExecution.Reached drv pre ∧
      let z := FixedExecution.pipeline b.app m pre
      (FixedExecution.atView drv v).state = z ∧
      bodyAt b m v = z.phase.visible ∧
      ∀ x, z.phase.visible = some x →
        ∃ r rs, z.frames = r :: rs ∧ FixedExecution.Chain rs ∧
          FixedExecution.frontier rs = .proving r.task ∧
          ∃ n prev child, r.task = .loop n prev child ∧ r.product.body = x ∧
            r.product.machines = 1 ∧ r.product.delegations = 1 := by
  obtain ⟨pre,path,eq⟩ := FixedExecution.reached drv (drv).count [] v .start
  have done : (FixedExecution.atView drv v).state = FixedExecution.pipeline b.app m pre :=
    eq.trans (FixedExecution.pipeline_eq _ _ _)
  refine ⟨pre,path,done,congrArg (fun z : FixedExecution.State B => z.phase.visible) done,?_⟩
  intro x hx
  have ok := FixedExecution.journal_safe drv pre
  rw [FixedExecution.pipeline_eq] at ok
  exact FixedExecution.source ok hx

/-- The first residual exposes the actual extra callback, which can
inspect more than the visible history. No property of it is inferred
from the candidate status, the selected key, or the command archive. -/
theorem extra_iff (a : Assignment) (rs : Journal) (u : Code) :
    u ∈ missing (LocalPrices.extraTags sel prog a) (bill sel prog rs bits fallback).extra ↔
      u ∉ names rs ∧ ∃ g : VectorTable Request,
        let h := trace cpuGame g
        m.extra h = true ∧ code (tagAt cpuGame g (a.extraPick h)) = u :=
  ReleaseDebits.missing_iff cpuGame a.extraPick (fun h => m.extra h = true) (names rs) u

theorem transfer_iff (a : Assignment) (paid : Finset Code) (u : Code) :
    u ∈ missing (LocalPrices.transferTags sel prog a bits fallback) paid ↔
      u ∉ paid ∧ registered sel = true ∧ ∃ g : VectorTable Request,
        let h := trace cpuGame g
        acceptsBody b m bits fallback (bodyAt b m (visible cpuGame h)) = false ∧
        code (tagAt cpuGame g (a.transferPick h)) = u := by
  rw [LocalPrices.transferTags,ReleaseDebits.missing_iff,ReleaseDebits.registered_iff]
  constructor
  · rintro ⟨out,g,⟨reg,bad⟩,eq⟩
    exact ⟨out,reg,g,Bool.eq_false_iff.mpr
      (fun yes => bad ((wire_at b m bits fallback _).mpr yes)),eq⟩
  · rintro ⟨out,reg,g,fail,eq⟩
    exact ⟨out,g,⟨reg,fun yes =>
      Bool.false_ne_true (fail.symm.trans ((wire_at b m bits fallback _).mp yes))⟩,eq⟩

theorem no_candidate (h : Log Request)
    (stop : FixedInputs.status sel prog (visible cpuGame h) ≠ .candidate) :
    LocalPrices.transportCheck sel prog bits fallback h ↔
      registered sel = true ∧ acceptsBody b m bits fallback none = false := by
  rw [LocalPrices.transportCheck,wire_at,(none_iff b m _).mpr stop,
    ReleaseDebits.registered_iff,Bool.eq_false_iff]

/-- The agreement class is defined by export bytes. It can contain
many distinct raw and visible histories, with arbitrary projections. -/
theorem replay_class (rs : Journal)
    (pass : ReleaseDebits.wire sel prog rs bits fallback = true) (h : Log Request)
    (bad : LocalPrices.transportCheck sel prog bits fallback h) :
    wireAt b m (bodyAt b m (visible cpuGame h)) ≠ wireAt b m (bodyAt b m (Chronology.seen rs)) ∧
    bodyAt b m (visible cpuGame h) ≠ bodyAt b m (Chronology.seen rs) := by
  rw [ReleaseDebits.wire,decide_eq_true_eq,finish_wire] at pass
  have ne : wireAt b m (bodyAt b m (visible cpuGame h)) ≠
      wireAt b m (bodyAt b m (Chronology.seen rs)) := by
    intro eq
    apply bad.2
    rw [wire_at,acceptsBody,decide_eq_true_eq,eq]
    exact pass
  exact ⟨ne,fun eq => ne (congrArg (wireAt b m) eq)⟩

/-- Optional finite-body sufficient test. No enumeration of oracle
tables or command histories. Useful only if the body type is small. -/
def allExports [Fintype B] : Bool :=
  !registered sel || (acceptsBody b m bits fallback none &&
    decide (((univ : Finset B).filter fun x =>
      acceptsBody b m bits fallback (some x) = false).card = 0))

/-- The executable failure count implements the original universal
test, including the separate export of none and every possible body. -/
theorem allExports_iff [Fintype B] :
    allExports b m bits fallback = true ↔ (!registered sel) = true ∨
      (acceptsBody b m bits fallback none = true ∧
       ∀ x ∈ (univ : Finset B), acceptsBody b m bits fallback (some x) = true) := by
  have checks :
      ((univ : Finset B).filter fun x =>
        acceptsBody b m bits fallback (some x) = false).card = 0 ↔
      ∀ x ∈ (univ : Finset B), acceptsBody b m bits fallback (some x) = true := by
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    constructor
    · intro h x hx
      by_contra no
      exact h hx (Bool.eq_false_iff.mpr no)
    · intro h x hx bad
      exact Bool.false_ne_true (bad.symm.trans (h x hx))
  rw [allExports,Bool.or_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq,checks]

theorem allExports_sound [Fintype B] (a : Assignment)
    (yes : allExports b m bits fallback = true) :
    LocalPrices.transferTags sel prog a bits fallback = ∅ := by
  rw [allExports_iff] at yes
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨g,bad,_⟩ := (tag_mem_iff cpuGame a.transferPick
    (LocalPrices.transportCheck sel prog bits fallback) x).mp hx
  rcases yes with off | all
  · rw [(ReleaseDebits.registered_iff sel).mpr bad.1] at off
    exact Bool.false_ne_true off
  · apply bad.2
    rw [wire_at]
    obtain ⟨noBody,withBody⟩ := all
    cases bodyAt b m (visible cpuGame (trace cpuGame g)) with
    | none => exact noBody
    | some x => exact withBody x (Finset.mem_univ x)

end Motion

/-! ## Exact original-population pricing and independent review -/

noncomputable section

section Family
variable (f : Family C T W S K α) (valid : Digest → Prop)
    (cs : Finset C) (a : C → Assignment) (bits : Nat) (fallback : Adapter.Reader)

/-- All three missing counts for any proposed covers. -/
def shortfalls (b : C → ReleaseDebits.Covers) (c : C) : ReleaseDebits.Counts :=
  let i := f.selected c
  let p := f.program c
  let s := FixedInputs.stopped i p
  ⟨unpaid s (a c).extraPick (fun h => p.extra h = true) (b c).extra,
   unpaid s (a c).boundaryPick (LocalPrices.boundaryCheck i p valid bits fallback) (b c).boundary,
   unpaid s (a c).transferPick (LocalPrices.transportCheck i p bits fallback) (b c).transfer⟩

theorem shortfalls_eq (b : C → ReleaseDebits.Covers) :
    shortfalls f valid a bits fallback b = ReleaseDebits.residual f valid a bits fallback b := by
  funext c
  have eq (s : Scenario Request K) (pick : Pick) (E : Event) (z : Finset Code) :=
    unpaid_eq s pick E (a c).initial z
  simp only [shortfalls,ReleaseDebits.residual,LocalPrices.extraTags,LocalPrices.boundaryTags,
    LocalPrices.transferTags,eq]

/-- Charge only the occurring names. Take each maximum over the
original cs before its own ceiling. -/
def debit : Nat :=
  ReceiptCoverage.outside
    (cs.sup fun c => count (FixedInputs.stopped (f.selected c) (f.program c))
      (a c).extraPick (fun h => (f.program c).extra h = true))
    (cs.sup fun c => count (FixedInputs.stopped (f.selected c) (f.program c))
      (a c).boundaryPick (LocalPrices.boundaryCheck (f.selected c) (f.program c) valid bits fallback))
    (cs.sup fun c => count (FixedInputs.stopped (f.selected c) (f.program c))
      (a c).transferPick (LocalPrices.transportCheck (f.selected c) (f.program c) bits fallback))

theorem debit_eq :
    debit f valid cs a bits fallback = ReceiptCoverage.actualDebit f valid cs a bits fallback := by
  have eq (c : C) (pick : Pick) (E : Event) :=
    count_eq (FixedInputs.stopped (f.selected c) (f.program c)) pick E (a c).initial
  simp only [debit,ReceiptCoverage.actualDebit,ReceiptCoverage.tagPeak,LocalPrices.extraTags,
    LocalPrices.boundaryTags,LocalPrices.transferTags,eq]

theorem no_overcharge (b : C → ReleaseDebits.Covers) :
    debit f valid cs a bits fallback ≤
      ReleaseDebits.prices cs b (shortfalls f valid a bits fallback b) := by
  rw [debit_eq,shortfalls_eq]
  exact ReleaseDebits.dominates f valid cs a bits fallback b _
    (fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩)

/-- One probe-only transfer failure on one original coin rules out
the count test, even with no exceptional reports. -/
theorem probe_excludes (c : C) (hc : c ∈ cs) (g : VectorTable Request)
    (fail : let s := FixedInputs.stopped (f.selected c) (f.program c)
            LocalPrices.transportCheck (f.selected c) (f.program c) bits fallback (trace s g))
    (bare : let s := FixedInputs.stopped (f.selected c) (f.program c)
            (visible s (trace s g)).filterMap ReleaseDebits.readCode = [])
    (faults : Nat) : ¬ ReceiptCoverage.countsFit cs.card faults (debit f valid cs a bits fallback) := by
  intro ok
  have cap := ((ReceiptCoverage.countsFit_iff _ _ _ (card_pos.mpr ⟨c,hc⟩)).mp ok).1
  rw [debit_eq,← ReceiptCoverage.units_eq] at cap
  have low := (probe_transfer (f.selected c) (f.program c) (a c) bits fallback g fail bare).2.1
  have high : 2^177 ≤ LocalPrices.transferUnits f cs a bits fallback :=
    low.trans (Finset.le_sup (f := fun k => LocalPrices.rounded
      (LocalPrices.transferTags (f.selected k) (f.program k) (a k) bits fallback)) hc)
  rw [MeasuredBudget.publicRoom] at cap
  omega

/-- The entire public allowance is strictly smaller than one hidden
lane. In particular it cannot pay for any complete column. -/
theorem logged_only (s : Scenario Request K) (pick : Pick) (E : Event)
    (g : VectorTable Request) (lt : (LocalPrices.tags s pick E).card < 2^224) :
    free s pick E = ∅ ∧ (LocalPrices.tags s pick E).image code = logged s pick E := by
  have empty : free s pick E = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    have le := card_le_card (free_forces s pick E j hj)
    rw [column_size s j (g j),card_image_of_injective _ ReleaseDebits.code_inj] at le
    exact (Nat.not_le_of_gt lt) le
  exact ⟨empty,by simp [log_image,wide,empty]⟩

/-- Necessary conditions on every coin even when its external report is
absent. The sum bound follows from the unchanged three separate ceilings.
The visible witness in the second implication can come from extra, since
the extra flag can change between two lifts of one visible history. -/
theorem affordable (faults : Nat)
    (paid : ReceiptCoverage.countsFit cs.card faults (debit f valid cs a bits fallback))
    (c : C) (hc : c ∈ cs) :
    let i := f.selected c
    let p := f.program c
    let s := FixedInputs.stopped i p
    let x := LocalPrices.extraTags i p (a c)
    let y := LocalPrices.boundaryTags i p valid (a c) bits fallback
    let z := LocalPrices.transferTags i p (a c) bits fallback
    x.card + y.card + z.card ≤ MeasuredBudget.publicRoom * 32768 ∧
      x.image code = logged s (a c).extraPick (fun h => p.extra h = true) ∧
      y.image code = logged s (a c).boundaryPick (LocalPrices.boundaryCheck i p valid bits fallback) ∧
      z.image code = logged s (a c).transferPick (LocalPrices.transportCheck i p bits fallback) ∧
      ∀ g : VectorTable Request,
        (LocalPrices.transportCheck i p bits fallback (trace s g) → shown (visible s (trace s g)) z) ∧
        (LocalPrices.boundaryCheck i p valid bits fallback (trace s g) →
          shown (visible s (trace s g)) (x ∪ y)) := by
  intro i p s x y z
  have cap := ((ReceiptCoverage.countsFit_iff _ _ _ (card_pos.mpr ⟨c,hc⟩)).mp paid).1
  rw [debit_eq,← ReceiptCoverage.units_eq] at cap
  have ex : x.card ≤ LocalPrices.extraUnits f cs a * 32768 :=
    (LocalPrices.rounded_iff x).mp (Finset.le_sup (f := fun k =>
      LocalPrices.rounded (LocalPrices.extraTags (f.selected k) (f.program k) (a k))) hc)
  have bd : y.card ≤ LocalPrices.boundaryUnits f valid cs a bits fallback * 32768 :=
    (LocalPrices.rounded_iff y).mp (Finset.le_sup (f := fun k =>
      LocalPrices.rounded (LocalPrices.boundaryTags (f.selected k) (f.program k)
        valid (a k) bits fallback)) hc)
  have tr : z.card ≤ LocalPrices.transferUnits f cs a bits fallback * 32768 :=
    (LocalPrices.rounded_iff z).mp (Finset.le_sup (f := fun k =>
      LocalPrices.rounded (LocalPrices.transferTags (f.selected k) (f.program k)
        (a k) bits fallback)) hc)
  have limit : x.card + y.card + z.card ≤ MeasuredBudget.publicRoom * 32768 := by omega
  have small : MeasuredBudget.publicRoom * 32768 < 2^192 := by
    rw [MeasuredBudget.publicRoom]
    decide
  have lx : x.card < 2^224 := by omega
  have ly : y.card < 2^224 := by omega
  have lz : z.card < 2^224 := by omega
  refine ⟨limit,(logged_only s (a c).extraPick (fun h => p.extra h = true) (a c).initial lx).2,
    (logged_only s (a c).boundaryPick (LocalPrices.boundaryCheck i p valid bits fallback)
      (a c).initial ly).2,
    (logged_only s (a c).transferPick (LocalPrices.transportCheck i p bits fallback)
      (a c).initial lz).2,?_⟩
  intro g
  constructor
  · intro bad
    have less : z.card < 2^192 := by omega
    exact (transfer_visible i p (a c) bits fallback g bad).resolve_right (Nat.not_le_of_gt less)
  · intro bad
    have less : x.card + y.card < 2^192 := by omega
    exact (boundary_visible i p (a c) bits fallback valid g bad).resolve_right
      (Nat.not_le_of_gt less)

end Family

/-- Retain the table enumeration and the log equality decision of
Bridge.fiber. Neither is reconstructed using equality on Request. -/
private theorem fiber_mem_iff {J : Type} [Fintype J] (q : Scenario J K)
    (g f : VectorTable J) :
    f ∈ WorkStops.CPU.Bridge.fiber q g ↔ trace q f = trace q g := by
  simp only [WorkStops.CPU.Bridge.fiber,Finset.mem_filter,tables,Finset.mem_univ,true_and]

private theorem table_mem {J : Type} [Fintype J] (g : VectorTable J) :
    g ∈ tables J space := by
  simp only [tables,Finset.mem_univ]

/-- Exclude a whole positive-mass class of tables. This strict decrease
in table count need not decrease the image under a tag selector. -/
theorem fewer_tables (s : Scenario Request K) (E : Event) (g : VectorTable Request)
    (no : ¬ E (trace s g)) :
    0 < weight s g ∧
      ((tables Request space).filter fun f => E (trace s f)).card + weight s g ≤
        (tables Request space).card := by
  let bad := (tables Request space).filter fun f => E (trace s f)
  have dis : Disjoint bad (fiber s g) := by
    apply disjoint_left.mpr
    intro f h k
    have yes : E (trace s f) := (mem_filter.mp h).2
    have same : trace s f = trace s g := (fiber_mem_iff s g f).mp k
    exact no ((congrArg E same).mp yes)
  have sub : bad ∪ fiber s g ⊆ tables Request space := by
    intro f _
    exact table_mem f
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,fiber_size] at le
  refine ⟨?_,le⟩
  rw [← fiber_size]
  exact card_pos.mpr ⟨g,(fiber_mem_iff s g g).mpr rfl⟩

section Registered
variable [DecidableEq U] (labels : C → T) (jobs : T → Bound U)
  (build : C → App U → Engine B K α) (obs : C → Evidence β)
  (slot : C → Option Nat) (bits : Nat) (fallback : Adapter.Reader)
  (raw : C → ReleaseIndependent.Readback) (result : C → Result)
  (qs : List (Command U)) (cs : Finset C)

local notation "fam" => FixedExecution.family labels jobs build
local notation "reviewAt" => ReleaseIndependent.checkAt labels jobs build obs
  (ReleaseIndependent.prepare qs) slot bits fallback raw result

/-- A ready replay excludes all equal-export histories, including
histories differing in their discarded reads. The numerical exclusion
below takes just the fiber of one fixed execution for any padding. -/
theorem ready_excludes (width : 32 ≤ bits) (c : C) (ready : (reviewAt c).ready = true)
    (e : Nat) (padding : Request → Raw) :
    let b := jobs (labels c)
    let m := build c b.app
    let i := (fam).selected c
    let p := (fam).program c
    let s := FixedInputs.stopped i p
    let g := FixedInputs.fixedVector i p e padding
    let E := LocalPrices.transportCheck i p bits fallback
    (∀ h, E h → bodyAt b m (visible s h) ≠ bodyAt b m (Chronology.seen (obs c).journal)) ∧
      0 < weight s g ∧
      ((tables Request space).filter fun f => E (trace s f)).card + weight s g ≤
        (tables Request space).card := by
  intro b m i p s g E
  have live := (OuterDelivery.ready_iff fam obs c).mp
    ((ReleaseIndependent.ready_iff labels jobs build obs (ReleaseIndependent.prepare qs)
      slot bits fallback raw result c).mp ready)
  have pass := (ReleaseDebits.replay_flags fam obs c bits fallback width live).2
  have stop := (BudgetProjection.replay_stop fam obs c live).2.1
  have eq : visible s (trace s g) = Chronology.seen (obs c).journal :=
    (WorkView.blake s.next s.req s.fuel s.test (e := e) padding).trans stop.symm
  refine ⟨fun h bad => (replay_class b m bits fallback (obs c).journal pass h bad).2,?_⟩
  exact fewer_tables s E g fun bad =>
    bad.2 ((ReleaseDebits.wire_iff i p (obs c).journal bits fallback _ eq).mp pass)

/-- Same denominator, same review predicate and separate ceilings.
No assumption on spare CPU capacity or guessed residual counts. -/
theorem receipt (valid : Digest → Prop) (a : C → Assignment) (live : cs.Nonempty)
    (ok : ReleaseIndependent.fits cs.card
      (cs.filter fun c => (reviewAt c).review = true).card
      (debit fam valid cs a bits fallback) = true) :
    0 < cs.card ∧
      (cs.filter fun c => Ledger.NativeReceiptBudget.wrong (ReleaseReadback.model valid)
        (ReleaseCertificate.observation (jobs (labels c)).guest (result c))).card * 2^140 ≤
        cs.card := by
  rw [debit_eq] at ok
  exact AcceptedClasses.production obs cs result labels jobs build qs valid a bits fallback live
    ((ReleaseIndependent.fits_iff labels jobs build obs slot bits fallback raw result qs cs _).mp ok)

end Registered
end

/-! ## Short exports and concrete controls -/

section Short
variable {bits : Nat} (fallback : Adapter.Reader)

theorem short_output (width : 32 ≤ bits) (w : V33.Guest.Buf) (short : w.length < 9)
    (out : V33.Guest.Buf) : V33.NativeRoute.Release.output bits fallback w ≠ some out := by
  intro yes
  rw [V33.NativeRoute.Release.all_outputs width,V33.NativeRoute.Release.evidence,
    RetainedEpilogue.Entry.check_iff] at yes
  obtain ⟨_,_,_,run,_,_⟩ := yes
  exact (Nat.not_le_of_gt short) (NC4.Wire.verify_iff.mp run).2.1

theorem short_boundary (i : Selection W) (p : Program S K α) (valid : Digest → Prop)
    (width : 32 ≤ bits) (h : Log Request)
    (short : (LocalPrices.chosenOutput i p h).wire.length < 9) :
    ¬ LocalPrices.boundaryCheck i p valid bits fallback h := by
  intro bad
  obtain ⟨_,run⟩ := (Ledger.NativeReceiptBudget.Machine.bounded_accept fallback
    (ReturnBridge.profile (ReleaseReadback.deployment valid width))
    (LocalPrices.chosenOutput i p h)).mp bad.2.2.1
  exact (Nat.not_le_of_gt short) (NC4.Wire.verify_iff.mp run.1).2.1

/-- A short export on none is enough to settle both reader predicates
for *every* noncandidate, independently of the candidate path. -/
theorem short_none (b : Bound U) (m : Engine B K α) (valid : Digest → Prop)
    (width : 32 ≤ bits) (short : (m.exportProof none).wire.length < 9)
    (h : Log Request)
    (stop : FixedInputs.status (selection b) (OuterSource.program b m)
      (visible (FixedExecution.stopped b (driver b.app m)) h) ≠ .candidate) :
    let i := selection b
    let p := OuterSource.program b m
    ¬ LocalPrices.boundaryCheck i p valid bits fallback h ∧
    (LocalPrices.transportCheck i p bits fallback h ↔ registered i = true) := by
  intro i p
  have small : (LocalPrices.chosenOutput i p h).wire.length < 9 := by
    change (FixedInputs.finish (selection b) (OuterSource.program b m)
      (visible (FixedExecution.stopped b (driver b.app m)) h)).wire.length < 9
    rw [finish_wire,(none_iff b m _).mpr stop]
    exact short
  exact ⟨short_boundary fallback i p valid width h small,
    ⟨fun yes => (ReleaseDebits.registered_iff i).mpr yes.1,
     fun yes => ⟨(ReleaseDebits.registered_iff i).mp yes,
       short_output fallback width _ small (queryBytes i.batch)⟩⟩⟩

/-- When an indexed, stopped, probe-only prefix is still requesting a
read, the none export alone can rule out the entire outside allowance. -/
theorem short_pause (b : Bound U) (m : Engine B K α) (a : Assignment)
    (width : 32 ≤ bits) (short : (m.exportProof none).wire.length < 9)
    (reg : registered (selection b) = true) (g : VectorTable Request)
    (pendingRead : (FixedExecution.atView (driver b.app m)
      (visible (FixedExecution.stopped b (driver b.app m))
        (trace (FixedExecution.stopped b (driver b.app m)) g))).read ≠ none)
    (bare : let s := FixedExecution.stopped b (driver b.app m)
            (visible s (trace s g)).filterMap ReleaseDebits.readCode = []) :
    2^177 ≤ ReceiptCoverage.tagUnits (LocalPrices.transferTags (selection b)
      (OuterSource.program b m) a bits fallback).card := by
  let s := FixedExecution.stopped b (driver b.app m)
  have stop := (none_iff b m (visible s (trace s g))).mp (pause b m _ pendingRead).1
  have bad := (short_none fallback b m (fun _ => True) width short (trace s g) stop).2.mpr reg
  exact (probe_transfer (selection b) (OuterSource.program b m) a bits fallback g bad bare).2.1

end Short

noncomputable section

/-- Even arbitrarily many repeated full visits in a genuine recording
can buy at most one name from each complete column. -/
theorem column_paid (s : Scenario Request K) (g : VectorTable Request) (rs : Journal)
    (same : visible s (trace s g) = Chronology.seen rs) (paid : Finset Code)
    (sub : paid ⊆ names rs) (j : Request) :
    (column s j ∩ paid).card ≤ 1 := by
  have one : column s j ∩ paid ⊆ {code (tagAt s g j)} := by
    intro u hu
    obtain ⟨hc,hp⟩ := mem_inter.mp hu
    obtain ⟨x,rfl⟩ := (mem_column s j _).mp hc
    obtain ⟨⟨k,v⟩,row,full⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp (sub hp))
    have seen : (k,v) ∈ visible s (trace s g) := same.symm ▸ row
    have eq := ReleaseDebits.visible_name s g k v _ seen full
    have keys : (atKey s k (g k)).1 = (atKey s j x).1 :=
      congrArg Prod.fst (ReleaseDebits.code_inj eq)
    rw [key_eq,key_eq] at keys
    subst k
    exact mem_singleton.mpr eq.symm
  exact (card_le_card one).trans_eq (card_singleton _)

theorem column_left (s : Scenario Request K) (g : VectorTable Request) (rs : Journal)
    (same : visible s (trace s g) = Chronology.seen rs) (paid : Finset Code)
    (sub : paid ⊆ names rs) (j : Request) (z : Finset (Tag Request))
    (full : column s j ⊆ z.image code) :
    2^224 - 1 ≤ (missing z paid).card := by
  have le : column s j \ paid ⊆ missing z paid := by
    intro u hu
    obtain ⟨hit,out⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨full hit,out⟩
  have cover := card_le_card le
  have bound := column_paid s g rs same paid sub j
  have eq := card_sdiff_add_card_inter (column s j) paid
  rw [column_size s j (g j)] at eq
  omega

section Sample
variable (i : Selection W) (p : Program S K α) (valid : Digest → Prop)
  (a : Assignment) {bits : Nat} (fallback : Adapter.Reader)

def Tiny (p : Program S K α) : Prop :=
  (∀ h, p.extra h = false) ∧ (∀ state v, (p.close state v).2.wire.length < 9)

theorem tiny_wire (t : Tiny p) (v : Seen Request) :
    (FixedInputs.finish i p v).wire.length < 9 := by
  rw [FixedInputs.finish_eq]
  exact t.2 (FixedInputs.replay i p v).state v

theorem tiny_zero (width : 32 ≤ bits) (t : Tiny p) :
    LocalPrices.extraTags i p a = ∅ ∧
    LocalPrices.boundaryTags i p valid a bits fallback = ∅ := by
  constructor
  · apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨g,on,_⟩ := (tag_mem_iff (FixedInputs.stopped i p) a.extraPick
      (fun h => p.extra h = true) x).mp hx
    exact Bool.false_ne_true ((t.1 (trace (FixedInputs.stopped i p) g)).symm.trans on)
  · apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨g,bad,_⟩ := (tag_mem_iff (FixedInputs.stopped i p) a.boundaryPick
      (LocalPrices.boundaryCheck i p valid bits fallback) x).mp hx
    exact short_boundary fallback i p valid width (trace (FixedInputs.stopped i p) g)
      (tiny_wire i p t (visible (FixedInputs.stopped i p) (trace (FixedInputs.stopped i p) g)))
      bad

theorem tiny_event (width : 32 ≤ bits) (t : Tiny p) (h : Log Request) :
    LocalPrices.transportCheck i p bits fallback h ↔ registered i = true := by
  have short : (LocalPrices.chosenOutput i p h).wire.length < 9 :=
    tiny_wire i p t (visible (FixedInputs.stopped i p) h)
  exact ⟨fun yes => (ReleaseDebits.registered_iff i).mpr yes.1,fun yes =>
    ⟨(ReleaseDebits.registered_iff i).mp yes,short_output fallback width _ short _⟩⟩

theorem tiny_bill (width : 32 ≤ bits) (t : Tiny p) (reg : registered i = true)
    (rs : Journal) : (bill i p rs bits fallback).transfer = names rs := by
  have off : ReleaseDebits.wire i p rs bits fallback = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    rw [ReleaseDebits.wire,decide_eq_true_eq] at yes
    exact short_output fallback width _ (tiny_wire i p t (Chronology.seen rs)) _ yes
  simp [bill,reg,off]

theorem tiny_price (width : 32 ≤ bits) (t : Tiny p) (reg : registered i = true) :
    let z := LocalPrices.transferTags i p a bits fallback
    2^224 ≤ z.card ∧ 2^209 ≤ ReceiptCoverage.tagUnits z.card ∧
    ∀ (rs : Journal) (g : VectorTable Request),
      visible (FixedInputs.stopped i p) (trace (FixedInputs.stopped i p) g) = Chronology.seen rs →
      2^224 - 1 ≤ (missing z (bill i p rs bits fallback).transfer).card := by
  intro z
  obtain ⟨⟨j,full⟩,low⟩ := everywhere (FixedInputs.stopped i p) a.transferPick
    (LocalPrices.transportCheck i p bits fallback) a.initial
    (fun _ => (tiny_event i p fallback width t _).mpr reg)
  have bound := (ReceiptCoverage.tagUnits_iff z.card (ReceiptCoverage.tagUnits z.card)).mp le_rfl
  have size : 2^224 ≤ z.card := low
  refine ⟨size,by omega,?_⟩
  intro rs g same
  rw [tiny_bill i p fallback width t reg rs]
  exact column_left _ g rs same _ (fun _ hu => hu) j z full

end Sample

namespace Pinned

theorem retry_tiny : Tiny FixedInputs.Retry.program :=
  ⟨fun _ => rfl,fun _ _ => show 4 < 9 by decide⟩

theorem control_tiny (app : App U) : Tiny (compile (driver app FixedExecution.Control.engine)) :=
  ⟨fun _ => rfl,fun _ _ => show 4 < 9 by decide⟩

variable (i : Selection W) (a : Assignment) (valid : Digest → Prop)
  {bits : Nat} (fallback : Adapter.Reader)

section ControlWord

/-- The control body is a 32-bit word. This instance is local to
the finite export test and leaves the oracle table instances alone. -/
local instance controlWordFintype : Fintype NC4.Sidecar.Word :=
  Fintype.ofEquiv (Fin (2^32)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

/-- The pinned engine is a dependency control with a four-byte payload.
Use the original engine on any bound input, with no assumed guest image. -/
theorem control (b : Bound U) (width : 32 ≤ bits) :
    let p := OuterSource.program b FixedExecution.Control.engine
    let z := LocalPrices.transferTags (selection b) p a bits fallback
    LocalPrices.extraTags (selection b) p a = ∅ ∧
    LocalPrices.boundaryTags (selection b) p valid a bits fallback = ∅ ∧
    (registered (selection b) = false → z = ∅) ∧
    (registered (selection b) = true →
      2^224 ≤ z.card ∧ 2^209 ≤ ReceiptCoverage.tagUnits z.card ∧
      allExports b FixedExecution.Control.engine bits fallback = false) := by
  intro p z
  have t : Tiny p := control_tiny b.app
  have zero := tiny_zero (selection b) p valid a fallback width t
  refine ⟨zero.1,zero.2,fun off =>
    (ReleaseDebits.inactive (selection b) p bits fallback a valid off).2,?_⟩
  intro reg
  have size := tiny_price (selection b) p a fallback width t reg
  refine ⟨size.1,size.2.1,Bool.eq_false_iff.mpr ?_⟩
  intro pass
  have empty : z = ∅ := allExports_sound b FixedExecution.Control.engine bits fallback a pass
  have low : 2^224 ≤ z.card := size.1
  rw [empty,card_empty] at low
  omega

end ControlWord

/-- A concrete choice for the otherwise external projection. The
scheduler, table, program, counts and other assignments are unchanged. -/
def focus (a : Assignment) : Assignment :=
  {a with transferPick := fun _ => LocalPrices.Secondary.request}

local notation "retryGame" => FixedInputs.stopped i FixedInputs.Retry.program
local notation "rows" => BudgetProjection.secondary

def left (rs : Journal) :=
  (missing (LocalPrices.transferTags i FixedInputs.Retry.program a bits fallback)
    (bill i FixedInputs.Retry.program rs bits fallback).transfer).card

theorem focus_image (width : 32 ≤ bits) (reg : registered i = true) :
    (LocalPrices.transferTags i FixedInputs.Retry.program (focus a) bits fallback).image code =
      column retryGame LocalPrices.Secondary.request :=
  constant_column retryGame LocalPrices.Secondary.request
    (LocalPrices.transportCheck i FixedInputs.Retry.program bits fallback)
    (fun _ => (tiny_event i FixedInputs.Retry.program fallback width retry_tiny _).mpr reg)

theorem secondary_mem (initial : VectorTable Request) :
    code LocalPrices.Secondary.tag ∈ column retryGame LocalPrices.Secondary.request := by
  have yes : LocalPrices.Secondary.tag ∈ LocalPrices.tags retryGame (fun _ => LocalPrices.Secondary.request)
      (fun h => LocalPrices.Secondary.window (visible retryGame h)) := by
    rw [(LocalPrices.Secondary.projected i initial).1]
    exact mem_singleton_self _
  obtain ⟨g,_,eq⟩ := (tag_mem_iff retryGame (fun _ => LocalPrices.Secondary.request)
    (fun h => LocalPrices.Secondary.window (visible retryGame h)) LocalPrices.Secondary.tag).mp yes
  exact (mem_column retryGame LocalPrices.Secondary.request _).mpr
    ⟨g LocalPrices.Secondary.request,congrArg code eq⟩

/-- A paused prefix supplies no full name. A genuine completion supplies
exactly one. Repeating the recording is only a multiplicity control. -/
theorem secondary_counts (width : 32 ≤ bits) (reg : registered i = true) :
    LocalPrices.extraTags i FixedInputs.Retry.program a = ∅ ∧
    LocalPrices.boundaryTags i FixedInputs.Retry.program valid a bits fallback = ∅ ∧
    2^224 ≤ left i a (bits := bits) fallback ((rows).take 2) ∧
    2^224 - 1 ≤ left i a (bits := bits) fallback rows ∧
    left i (focus a) (bits := bits) fallback ((rows).take 2) = 2^224 ∧
    left i (focus a) (bits := bits) fallback rows = 2^224 - 1 ∧
    left i (focus a) (bits := bits) fallback (rows ++ rows) = 2^224 - 1 ∧
    ReleaseDebits.journalCost ((rows).take 2) = 436403490784542720 ∧
    ReleaseDebits.journalCost (rows ++ rows) = 2 * ReleaseDebits.journalCost rows := by
  have zero := tiny_zero i FixedInputs.Retry.program valid a fallback width retry_tiny
  obtain ⟨_,_,_,cost,bare,full⟩ := ReleaseDebits.secondary i
  have twice := ReleaseDebits.twice rows
  have empty : names ((rows).take 2) = ∅ := by simp [names,bare]
  have single : names rows = {code LocalPrices.Secondary.tag} := by simp [names,full]
  have low := (tiny_price i FixedInputs.Retry.program a fallback width retry_tiny reg).1
  have size := column_size retryGame LocalPrices.Secondary.request (a.initial LocalPrices.Secondary.request)
  have included : names rows ⊆ column retryGame LocalPrices.Secondary.request := by
    rw [single]
    intro u hu
    obtain rfl := Finset.mem_singleton.mp hu
    exact secondary_mem i a.initial
  have len : (names rows).card = 1 := by rw [single,card_singleton]
  have fee (rs : Journal) := tiny_bill i FixedInputs.Retry.program fallback width retry_tiny reg rs
  have exactLeft (rs : Journal) (sub : names rs ⊆ column retryGame LocalPrices.Secondary.request) :
      left i (focus a) (bits := bits) fallback rs = 2^224 - (names rs).card := by
    rw [left,fee,missing,focus_image i a fallback width reg,card_sdiff_of_subset sub,size]
  refine ⟨zero.1,zero.2,?_,?_,?_,?_,?_,cost,twice.1⟩
  · rw [left,fee,empty]
    have le := ReleaseDebits.split_le
      (LocalPrices.transferTags i FixedInputs.Retry.program a bits fallback) ∅
    rw [Finset.card_empty,Nat.zero_add] at le
    exact low.trans le
  · rw [left,fee]
    have le := ReleaseDebits.split_le
      (LocalPrices.transferTags i FixedInputs.Retry.program a bits fallback) (names rows)
    omega
  · have sub : names ((rows).take 2) ⊆ column retryGame LocalPrices.Secondary.request := by
      simp [empty]
    rw [exactLeft _ sub,empty,Finset.card_empty,Nat.sub_zero]
  · rw [exactLeft _ included,len]
  · rw [exactLeft (rows ++ rows) (by rw [twice.2.2]; exact included),twice.2.2,len]

/-- Strict inclusion of the two residual code sets. The removed
witness is the actual seven-word secondary name. -/
theorem strict (width : 32 ≤ bits) (reg : registered i = true) :
    let z := LocalPrices.transferTags i FixedInputs.Retry.program (focus a) bits fallback
    let paused := missing z (bill i FixedInputs.Retry.program ((rows).take 2) bits fallback).transfer
    let complete := missing z (bill i FixedInputs.Retry.program rows bits fallback).transfer
    complete ⊆ paused ∧ code LocalPrices.Secondary.tag ∈ paused ∧
      code LocalPrices.Secondary.tag ∉ complete := by
  have fee (rs : Journal) := tiny_bill i FixedInputs.Retry.program fallback width retry_tiny reg rs
  obtain ⟨_,_,_,_,bare,full⟩ := ReleaseDebits.secondary i
  have empty : names ((rows).take 2) = ∅ := by simp [names,bare]
  have single : names rows = {code LocalPrices.Secondary.tag} := by simp [names,full]
  dsimp only
  simp only [fee,empty,single,missing,focus_image i a fallback width reg]
  refine ⟨?_,mem_sdiff.mpr ⟨secondary_mem i a.initial,by simp⟩,?_⟩
  · intro u hu
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,by simp⟩
  · intro hu
    exact (mem_sdiff.mp hu).2 (mem_singleton_self _)

/-- Check the closed failure trace separately from the proof for
arbitrary padding, assignments and registered inputs. -/
private theorem failed_no_full :
    (FixedInputs.Retry.playTable FixedInputs.Retry.fail).filterMap ReleaseDebits.readCode = [] := by
  decide +kernel

/-- Explicit rejected stop of the same two-search rule. Both starts
remain charged. This is a table control, independent of the journal. -/
theorem rejected (width : 32 ≤ bits) (reg : registered i = true) (padding : Request → Raw) :
    let s := retryGame
    let g := answers (mode s) fun j => observe (mode s j) (s.req j) FixedInputs.Retry.fail (padding j)
    let h := trace s g
    let v := visible s h
    FixedInputs.status i FixedInputs.Retry.program v = .rejected ∧
    ReleaseDebits.cpu (issued (FixedInputs.plan FixedInputs.Retry.program) v) = 872806981569085440 ∧
    v.filterMap ReleaseDebits.readCode = [] ∧
    LocalPrices.transportCheck i FixedInputs.Retry.program bits fallback h ∧
    code (tagAt s g (a.transferPick h)) ∈
      missing (LocalPrices.transferTags i FixedInputs.Retry.program a bits fallback)
        (bill i FixedInputs.Retry.program ((rows).take 2) bits fallback).transfer := by
  intro s g h v
  have view : v = DecisionTransfer.tablePlay 0 retryGame FixedInputs.Retry.fail :=
    WorkView.shared (mode s) s.next s.req s.fuel FixedInputs.Retry.fail padding
  have replay : v = FixedInputs.Retry.playTable FixedInputs.Retry.fail :=
    view.trans (FixedInputs.Retry.actual i FixedInputs.Retry.fail)
  have bad := (tiny_event i FixedInputs.Retry.program fallback width retry_tiny h).mpr reg
  have past := (FixedInputs.Retry.failed i).2.2.2.1
  refine ⟨?_,?_,?_,bad,?_⟩
  · rw [replay,(FixedInputs.Retry.final_state i (FixedInputs.Retry.playTable FixedInputs.Retry.fail)).1]
    have project (h : Seen Request) (eq : FixedInputs.Retry.describe h = (.rejected,2,2)) :
        FixedInputs.Retry.report h = .rejected := by
      have p := congrArg Prod.fst eq
      exact p
    exact project _ FixedInputs.Retry.branches.2.2
  · rw [view,past]
    rfl
  · exact (congrArg (fun w : Seen Request => w.filterMap ReleaseDebits.readCode) replay).trans
      failed_no_full
  · have bare := (ReleaseDebits.secondary i).2.2.2.2.1
    rw [tiny_bill i FixedInputs.Retry.program fallback width retry_tiny reg]
    apply (ReleaseDebits.missing_iff s a.transferPick
      (LocalPrices.transportCheck i FixedInputs.Retry.program bits fallback) _ _).mpr
    exact ⟨by simp [names,bare],g,bad,rfl⟩

end Pinned
end

#print axioms projected_size
#print axioms inr_injective
#print axioms inl_injective
#print axioms pair_size
#print axioms free_iff
#print axioms tag_mem_iff
#print axioms used_iff
#print axioms allExports_iff
#print axioms fiber_mem_iff
#print axioms table_mem
#print axioms Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount.Pinned.controlWordFintype
#print axioms Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount.Pinned.failed_no_full
#print axioms Pick
#print axioms Event
#print axioms atKey
#print axioms key_eq
#print axioms at_lookup
#print axioms at_memory
#print axioms column
#print axioms mem_column
#print axioms lookup_size
#print axioms column_size
#print axioms apart
#print axioms stops
#print axioms mem_stops
#print axioms free
#print axioms wide
#print axioms rawCode
#print axioms raw_eq
#print axioms logged
#print axioms mem_logged
#print axioms mem_codes
#print axioms free_forces
#print axioms log_image
#print axioms wide_size
#print axioms count
#print axioms count_eq
#print axioms unpaid
#print axioms unpaid_eq
#print axioms cheap_iff
#print axioms one_key
#print axioms chosen
#print axioms everywhere
#print axioms constant_column
#print axioms answer
#print axioms played
#print axioms retained
#print axioms same_play
#print axioms probe_size
#print axioms shown
#print axioms full_or_large
#print axioms same_output
#print axioms transfer_visible
#print axioms boundary_visible
#print axioms probe_transfer
#print axioms bodyAt
#print axioms wireAt
#print axioms acceptsBody
#print axioms finish_wire
#print axioms wire_at
#print axioms pending
#print axioms none_iff
#print axioms pause
#print axioms reached_body
#print axioms extra_iff
#print axioms transfer_iff
#print axioms no_candidate
#print axioms replay_class
#print axioms allExports
#print axioms allExports_sound
#print axioms shortfalls
#print axioms shortfalls_eq
#print axioms debit
#print axioms debit_eq
#print axioms no_overcharge
#print axioms probe_excludes
#print axioms logged_only
#print axioms affordable
#print axioms fewer_tables
#print axioms ready_excludes
#print axioms receipt
#print axioms short_output
#print axioms short_boundary
#print axioms short_none
#print axioms short_pause
#print axioms column_paid
#print axioms column_left
#print axioms Tiny
#print axioms tiny_wire
#print axioms tiny_zero
#print axioms tiny_event
#print axioms tiny_bill
#print axioms tiny_price
#print axioms Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount.Pinned.retry_tiny
#print axioms Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount.Pinned.control_tiny
#print axioms Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount.Pinned.control
#print axioms Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount.Pinned.focus
#print axioms Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount.Pinned.left
#print axioms Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount.Pinned.focus_image
#print axioms Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount.Pinned.secondary_mem
#print axioms Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount.Pinned.secondary_counts
#print axioms Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount.Pinned.strict
#print axioms Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount.Pinned.rejected

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCoverageCount
