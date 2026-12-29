import NativeWorkTraceEvents

/-!
Price the residual of one fixed FF09 schedule, using either events on
full tables or tests on representative stopped transcripts. A first-visit
frame is determined by the keys that were read. The context
used to build a WHIR list can inspect other keys. A representative shift
therefore needs evidence that its opening argument survives completion.
No counts below are conditional on a successful stop.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ResidualRows
open QueryOracle FreshTrials WorkStops.CPU Finset
open Bridge (trace fiber weight)
open NativeMemoryTrials (space)
open NativeReceiptBudget
open RetainedEpilogue.Unified
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable Family)
open TraceEvents (Schedule frames shifts room Rows)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J K ι I : Type} {n : Nat}
  {t : Scenario J K} {v : Release} {p : Schedule J ι n}
  {f g : VectorTable J}

abbrev remaining (t : Scenario J K) (v : Release) (p : Schedule J ι n) :=
  LocalComposition.residual t v (frames t p) p.ids (shifts p)

abbrev pending (t : Scenario J K) (v : Release) :=
  Audit.pending (ask t) t.fuel t.test (t.finish ∘ visible t) v t.extra

/-- The selected key is read by the strategy, even if the selection
stops before the strategy does. Repeated reads still consume fuel. -/
theorem view_eq (pick : FirstVisit.Pick J) (same : trace t g = trace t f) :
    FirstVisit.view (ask t) pick t.fuel g = FirstVisit.view (ask t) pick t.fuel f := by
  have go (q : Nat) (h : Log J)
      (agree : ∀ i ∈ seen (ask t) (fun j => (f j).val) q h, g i = f i) :
      (FirstVisit.select (ask t) pick g q h).map (fun x => (x.2,FirstVisit.lane (g x.1))) =
      (FirstVisit.select (ask t) pick f q h).map (fun x => (x.2,FirstVisit.lane (f x.1))) := by
    induction q generalizing h with
    | zero => rfl
    | succ q ih =>
      cases step : ask t h with
      | none => simp only [FirstVisit.select,step,Option.map_none]
      | some i =>
        simp only [seen,step] at agree
        have eq := agree i (mem_insert_self ..)
        simp only [FirstVisit.select,step,eq]
        cases test : (if i ∈ h.map Prod.fst then none else pick h i) with
        | none => exact ih _ (fun j hj => agree j (mem_insert_of_mem hj))
        | some b => simp only [Option.map_some,eq]
  apply go t.fuel []
  intro i hi
  apply (Bridge.trace_iff t f g).mp same i
  rw [Bridge.used,trace,Audit.calls,Procedure.keys]
  exact mem_union_left _ hi

/-- Any completion still in the residual forces the representative
to be pending and outside the entire Unified main case. -/
theorem after_main (same : trace t g = trace t f) (bad : remaining t v p g) :
    LocalComposition.afterMain t v (frames t p) f := by
  have calls : Audit.calls (ask t) t.fuel g = Audit.calls (ask t) t.fuel f := same
  have input : Adapter.actual (ask t) t.fuel (t.finish ∘ visible t) g =
      Adapter.actual (ask t) t.fuel (t.finish ∘ visible t) f :=
    congrArg (t.finish ∘ visible t) same
  obtain ⟨⟨yes,no⟩,_⟩ := bad
  refine ⟨?_,?_⟩
  · unfold Audit.pending Audit.rest at yes
    rwa [calls,input] at yes
  · intro main
    apply no
    rw [input]
    obtain ⟨i,h,ctx,c,s,front,last,xs,ys,post,ts,pre,tail,stage,events,ok,wrong,opened,atF⟩ := main
    refine ⟨i,h,ctx,c,s,front,last,xs,ys,post,ts,pre,tail,stage,events,ok,wrong,opened,?_⟩
    intro j
    exact (view_eq (p.pick (i,j)) same).trans (atF j)

/-- Positive shift evidence on a representative. The word slots and
delta must be observed. Agreement and vector membership only have to
persist in the forward direction. Sizes alone do not establish this. -/
structure Shift (t : Scenario J K) (p : Schedule J ι n) (i : ι) (f : VectorTable J) : Prop where
  checked : WhirLocal.checkedShift (shifts p i f)
  words : ∀ k, (p.slots i).key k ∈ Bridge.used t f
  delta : (p.slots i).delta ∈ Bridge.used t f
  lists : ∀ g : VectorTable J, (∀ j ∈ Bridge.used t f, g j = f j) →
    (shifts p i f).agree ⊆ (shifts p i g).agree ∧
      (shifts p i f).vectors ⊆ (shifts p i g).vectors

open WhirLocal.Packing in
theorem shift_on_fiber {i : ι} (w : Shift t p i f) (same : trace t g = trace t f) :
    WhirLocal.checkedShift (shifts p i g) := by
  have agree := (Bridge.trace_iff t f g).mp same
  have work : (shifts p i g).workWord = (shifts p i f).workWord := by
    rw [shifts,work_coordinate,work_coordinate,agree _ (w.words none)]
  have tail : (productTable (p.slots i) g).2.2.1 = (productTable (p.slots i) f).2.2.1 := by
    funext k
    apply Fin.ext
    rw [tail_coordinate,tail_coordinate,agree _ (w.words (some k))]
  have raw : (shifts p i g).raw = (shifts p i f).raw :=
    congrArg (fun a => Whir.bitsAt (words a)) tail
  have block : (shifts p i g).block = (shifts p i f).block := by
    rw [shifts,delta_coordinate,delta_coordinate,agree _ w.delta]
  obtain ⟨ag,vs⟩ := w.lists g agree
  obtain ⟨cache,init,o,es,r,x,xs,b,ev,word,queries,delta,link⟩ := w.checked
  refine ⟨cache,init,o,es,r,x,xs,b,ev,work.trans word,?_,block.trans delta,?_⟩
  · intro j hj
    rw [raw]
    exact queries j hj
  · intro y hy miss
    obtain ⟨a,ha,ne,zero⟩ := link y hy (fun h => miss (ag h))
    exact ⟨a,vs ha,ne,by rwa [block]⟩

/-- Representative alternatives. Only a shift with a transport proof
can remove a whole fiber. In particular an unobserved slot, an ineligible
GKR repeat, or an unsupported list must still be covered if pending. -/
def Classified (t : Scenario J K) (v : Release) (p : Schedule J ι n)
    (ids : Finset I) (event : I → Log J → Prop) (f : VectorTable J) : Prop :=
  pending t v f →
    LocalComposition.main t v (frames t p) f ∨
    (∃ i ∈ p.ids, Shift t p i f) ∨
    ∃ a ∈ ids, event a (trace t f)

theorem lift_residual {ids : Finset I} {event : I → Log J → Prop}
    (casesAt : Classified t v p ids event f)
    (same : trace t g = trace t f) (bad : remaining t v p g) :
    ∃ a ∈ ids, event a (trace t g) := by
  have left := after_main same bad
  rcases casesAt left.1 with main | ⟨i,hi,w⟩ | rest
  · exact (left.2 main.2).elim
  · exact (bad.2 i hi (shift_on_fiber w same)).elim
  · rwa [same]

variable [Fintype J] {rs : Finset (VectorTable J)} {width : Nat} {plan : Plan J}

/-- For events that depend on hidden coordinates, count their union
inside each fiber. Overlapping occurrences do not duplicate a completion. -/
def eventCap (t : Scenario J K) (occurs : VectorTable J → Prop) (f : VectorTable J) :=
  ((fiber t f).filter occurs).card

/-- The cap is a raw count. Sum over the full cover before scaling.
Only the individual event estimates and their joint allocation are inputs. -/
theorem rows_of_events (cert : Bridge.Cover t rs width plan)
    (slots : n ≤ 54) (paired : p.ids.card ≤ n)
    (sizes : ∀ i ∈ p.ids, WhirLocal.Packing.Sizes (p.slots i) (p.lists i))
    (F : Family J) (cover : ∀ g, remaining t v p g → F.occurs g)
    (each : F.Counted) (budget : F.total ≤ room p) :
    Rows t v rs p (eventCap t F.occurs) := by
  refine ⟨slots,paired,sizes,?_,?_⟩
  · intro f _
    apply card_le_card
    intro g hg
    obtain ⟨mem,bad⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨mem,cover g bad⟩
  · unfold eventCap
    rw [← TraceEvents.split_count cert F.occurs]
    exact Nat.le_trans (Composition.family_bound each) (Nat.mul_le_mul_right _ budget)

def observed (t : Scenario J K) (ids : Finset I) (event : I → Log J → Prop)
    (g : VectorTable J) : Prop := ∃ a ∈ ids, event a (trace t g)

/-- The cap counts the entire fiber when any indexed test fires.
An occurrence may use positions in the ordered log, including rereads. -/
def traceCap (t : Scenario J K) (ids : Finset I) (event : I → Log J → Prop)
    (f : VectorTable J) :=
  if ∃ a ∈ ids, event a (trace t f) then weight t f else 0

theorem trace_cap_eq (t : Scenario J K) (ids : Finset I) (event : I → Log J → Prop) :
    eventCap t (observed t ids event) = traceCap t ids event := by
  funext f
  unfold eventCap traceCap
  have test (g : VectorTable J) (hg : g ∈ fiber t f) :
      observed t ids event g ↔ ∃ a ∈ ids, event a (trace t f) := by
    rw [observed,(mem_filter.mp hg).2]
  split
  · rename_i hit
    rw [filter_eq_self.mpr (fun g hg => (test g hg).mpr hit),Bridge.fiber_size]
  · rename_i none
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun g hg h => none ((test g hg).mp h))

/-- Raw per-event bounds count completions, without rounding per test
or per fiber. Each cap charges a trace at most once even if the sum of
the separate event bounds is conservative. The full cover is required
downstream when converting these rows to unconditional local evidence. -/
theorem rows_of_tallies (slots : n ≤ 54) (paired : p.ids.card ≤ n)
    (sizes : ∀ i ∈ p.ids, WhirLocal.Packing.Sizes (p.slots i) (p.lists i))
    (ids : Finset I) (event : I → Log J → Prop) (upper : I → Nat)
    (casesAt : ∀ f ∈ rs, Classified t v p ids event f)
    (each : ∀ a ∈ ids, TraceEvents.tally t rs (event a) ≤ upper a)
    (budget : (∑ a ∈ ids, upper a) * 2^209 ≤ room p * (tables J space).card) :
    Rows t v rs p (traceCap t ids event) := by
  refine ⟨slots,paired,sizes,?_,?_⟩
  · intro f hf
    rw [← trace_cap_eq]
    apply card_le_card
    intro g hg
    obtain ⟨mem,bad⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨mem,lift_residual (casesAt f hf) (mem_filter.mp mem).2 bad⟩
  · refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) budget
    refine Nat.le_trans ?_ (sum_le_sum each)
    unfold TraceEvents.tally
    rw [sum_comm (s := ids)]
    refine sum_le_sum fun f _ => ?_
    unfold traceCap
    split
    · rename_i hit
      obtain ⟨a,ha,yes⟩ := hit
      have one := single_le_sum
        (f := fun i => if event i (trace t f) then weight t f else 0)
        (fun _ _ => Nat.zero_le _) ha
      rwa [ite_eq_left yes] at one
    · exact Nat.zero_le _

/-- Alternative for providers whose prices are already in units of
2⁻²⁰⁹ against the same unconditional table denominator. -/
theorem rows_of_traces (slots : n ≤ 54) (paired : p.ids.card ≤ n)
    (sizes : ∀ i ∈ p.ids, WhirLocal.Packing.Sizes (p.slots i) (p.lists i))
    (ids : Finset I) (event : I → Log J → Prop) (cost : I → Nat)
    (casesAt : ∀ f ∈ rs, Classified t v p ids event f)
    (each : ∀ a ∈ ids, TraceEvents.Priced t rs (event a) (cost a))
    (budget : (∑ a ∈ ids, cost a) ≤ room p) :
    Rows t v rs p (traceCap t ids event) := by
  refine rows_of_tallies slots paired sizes ids event
    (fun a => TraceEvents.tally t rs (event a)) casesAt (fun _ _ => Nat.le_refl _) ?_
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ budget)
  rw [sum_mul,sum_mul]
  exact sum_le_sum each

#print axioms view_eq
#print axioms after_main
#print axioms shift_on_fiber
#print axioms lift_residual
#print axioms rows_of_events
#print axioms trace_cap_eq
#print axioms rows_of_tallies
#print axioms rows_of_traces
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ResidualRows
end
