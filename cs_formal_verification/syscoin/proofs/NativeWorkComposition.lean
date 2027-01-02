import NativeWorkGate
import NativeWorkReservation

/-!
FF09 receipt composition. Fix one external sample before selecting the
scenario, its request map and the indexed events. All ideal counts below
use the full vector table space, including rejected and stopped runs.
Occurrences have separate indices even when they share a kind or value.

Only a successful real return needs publication and replay evidence.
It cannot provide execution witnesses for the ideal tables. The comparison
of the fixed hash with the shared oracle remains a separate input.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition
open QueryOracle FreshTrials WorkView WorkStops.CPU
open NativeMemoryTrials (space)
open NativeChain NativeReceiptBudget NativeReceiptBudget.Machine Adapter Finset
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J K C : Type}

/-- A charge in units of 2⁻²⁰⁹, always relative to the original samples. -/
def Bound {Ω : Type} (samples : Finset Ω) (event : Ω → Prop) (cost : Nat) : Prop :=
  (samples.filter event).card * 2^209 ≤ cost * samples.card

section Counting
variable {Ω I : Type} {samples : Finset Ω} {bad : Ω → Prop}

/-- No independence, disjointness or positive lower bound on a slice is needed. -/
theorem count_cover (indices : Finset I) (event : I → Ω → Prop) (cost : I → Nat)
    (cover : ∀ x ∈ samples, bad x → ∃ i ∈ indices, event i x)
    (each : ∀ i ∈ indices, Bound samples (event i) (cost i)) :
    Bound samples bad (∑ i ∈ indices, cost i) := by
  have sub : samples.filter bad ⊆ indices.biUnion (fun i => samples.filter (event i)) := by
    intro x hx
    obtain ⟨mem,fail⟩ := mem_filter.mp hx
    obtain ⟨i,hi,yes⟩ := cover x mem fail
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem,yes⟩⟩
  unfold Bound
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul,sum_mul]
  exact sum_le_sum each

theorem count_pair {left right : Ω → Prop} {u w : Nat}
    (cover : ∀ x ∈ samples, bad x → left x ∨ right x)
    (first : Bound samples left u) (second : Bound samples right w) :
    Bound samples bad (u + w) := by
  have sub : samples.filter bad ⊆ samples.filter left ∪ samples.filter right := by
    intro x hx
    obtain ⟨mem,fail⟩ := mem_filter.mp hx
    exact mem_union.mpr ((cover x mem fail).imp
      (fun h => mem_filter.mpr ⟨mem,h⟩) (fun h => mem_filter.mpr ⟨mem,h⟩))
  unfold Bound
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add first second

/-- A local provider may count after fixing an earlier transcript.
Sum over every reached transcript with its actual mass, then extend
back to the original samples. A missed position contributes zero. -/
theorem count_reached (reached : Finset Ω) (prior : Ω → I) {u : Nat}
    (within : reached ⊆ samples) (needed : ∀ x ∈ samples, bad x → x ∈ reached)
    (each : ∀ i ∈ reached.image prior, Bound (reached.filter fun x => prior x = i) bad u) :
    Bound samples bad u := by
  have allPaths : Set.MapsTo prior ↑reached ↑(reached.image prior) :=
    fun _ hx => mem_image_of_mem _ hx
  have badPaths : Set.MapsTo prior ↑(samples.filter bad) ↑(reached.image prior) := by
    intro x hx
    obtain ⟨mem,fail⟩ := mem_filter.mp hx
    exact allPaths (needed x mem fail)
  unfold Bound
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left u (card_le_card within))
  rw [card_eq_sum_card_fiberwise badPaths,card_eq_sum_card_fiberwise allPaths,sum_mul,mul_sum]
  refine sum_le_sum fun i hi => Nat.le_trans ?_ (each i hi)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x hx
  obtain ⟨h,eq⟩ := mem_filter.mp hx
  obtain ⟨mem,fail⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨needed x mem fail,eq⟩,fail⟩

/-- Convert a six-word estimate to ledger units, retaining the sampler
multiplicity. The provider must justify the count on these samples. -/
theorem count_ext6 (degree : Nat)
    (h : (samples.filter bad).card * 2^192 ≤ 729 * degree * samples.card) :
    Bound samples bad (729 * degree * 2^17) := by
  unfold Bound
  rw [show 209 = 192 + 17 by rfl,Nat.pow_add,← Nat.mul_assoc,Nat.mul_right_comm (729 * degree)]
  exact Nat.mul_le_mul_right _ h

/-- Apply one saved floor only to an event counted at that floor. -/
theorem count_floor (bits : Nat) (le : bits ≤ 209)
    (h : (samples.filter bad).card * 2^bits ≤ samples.card) :
    Bound samples bad (2^(209 - bits)) := by
  unfold Bound
  rw [← whir_single_exact bits le, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ h
end Counting

abbrev VectorTable (J : Type) := J → Answer space

/-- Index by occurrences, for example by round and query position.
The set and costs are fixed before the table is drawn. An event can
depend on the whole stopped path, including whether it was reached. -/
structure Family (J : Type) where
  Index : Type
  indices : Finset Index
  event : Index → VectorTable J → Prop
  cost : Index → Nat

def Family.total (F : Family J) := ∑ i ∈ F.indices, F.cost i
def Family.occurs (F : Family J) (f : VectorTable J) := ∃ i ∈ F.indices, F.event i f
def Family.Counted [Fintype J] (F : Family J) : Prop :=
  ∀ i ∈ F.indices, Bound (tables J space) (F.event i) (F.cost i)

/-- One GKR family and one WHIR family per component occurrence. -/
structure LocalEvents (J : Type) where
  size : Nat
  gkr : Fin size → Family J
  whir : Fin size → Family J

def LocalEvents.occurs (E : LocalEvents J) (f : VectorTable J) : Prop :=
  ∃ i, (E.gkr i).occurs f ∨ (E.whir i).occurs f

def LocalEvents.total (E : LocalEvents J) :=
  ∑ i, ((E.gkr i).total + (E.whir i).total)

def LocalEvents.Counted [Fintype J] (E : LocalEvents J) : Prop :=
  ∀ i, (E.gkr i).Counted ∧ (E.whir i).Counted

/-- The two sums for one slot must fit the *same* FF09 row.
No lookup work discount enters this local charge. -/
theorem ff09_cost (E : LocalEvents J) (kind : Fin E.size → Kind) {n : Nat}
    (slots : E.size ≤ n)
    (gkr : ∀ i, (E.gkr i).total ≤ 729 * (table .ff09 (kind i)).layer * 2^17)
    (whir : ∀ i, (E.whir i).total ≤ Ledger.whir (table .ff09 (kind i)).floors) :
    E.total ≤ n * localPrice := by
  have one (i : Fin E.size) : (E.gkr i).total + (E.whir i).total ≤ localPrice := by
    rw [Nat.add_comm]
    exact (Nat.add_le_add (whir i) (gkr i)).trans (serial_lookups (kind i)).2.2
  refine (sum_le_sum (s := univ) fun i _ => one i).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ slots

theorem family_bound [Fintype J] {F : Family J} (counts : F.Counted) :
    Bound (tables J space) F.occurs F.total :=
  count_cover F.indices F.event F.cost (fun _ _ h => h) counts

/-- Sum over the component positions, then over the two families and
their indices. A single table can trigger multiple events. -/
theorem local_bound [Fintype J] {E : LocalEvents J} {bad : VectorTable J → Prop}
    {a : Nat} (cover : ∀ f, bad f → E.occurs f) (counts : E.Counted) (fits : E.total ≤ a) :
    Bound (tables J space) bad a := by
  suffices h : Bound (tables J space) bad E.total from
    Nat.le_trans h (Nat.mul_le_mul_right _ fits)
  refine count_cover univ (fun i f => (E.gkr i).occurs f ∨ (E.whir i).occurs f)
    (fun i => (E.gkr i).total + (E.whir i).total) ?_ ?_
  · intro f _ fail
    obtain ⟨i,yes⟩ := cover f fail
    exact ⟨i,mem_univ i,yes⟩
  · intro i _
    exact count_pair (fun _ _ h => h) (family_bound (counts i).1) (family_bound (counts i).2)


def receiptTrial (s : Scenario J K) (v : Release) (f : VectorTable J) : Trial K :=
  trial v (actual (ask s) s.fuel (s.finish ∘ visible s) f)

/-- Context supplied to a deterministic local argument. Both the calls
and the selected receipt come from this very table. -/
structure Checked (s : Scenario J K) (v : Release) (f : VectorTable J) : Prop where
  rows : Audit.checkedRows s.test (Audit.calls (ask s) s.fuel f)
  extra : s.extra (Audit.calls (ask s) s.fuel f) = false
  selected : accepted v (receiptTrial s v f)
  boundary : ¬ boundaryFault v (receiptTrial s v f)

/-- Concrete obligations for the reduction to the indexed local events.
Opening is required along every admitted prefix. The application argument
may use the complete chain recovered *after* opening those nodes. -/
structure Reduction (s : Scenario J K) (v : Release) (E : LocalEvents J) : Prop where
  node : ∀ f, Checked s v f → ¬ E.occurs f →
    let t := receiptTrial s v f
    ∀ d k, Below (checks v t) t.projected t.root d k → d < 10 →
      atDepth t.projected d t.root = some k →
      (t.projected.receipt t.root).statement = (t.projected.receipt k).statement →
      t.projected.admitted k → Opens (checks v t) t.projected k
  app : ∀ f, Checked s v f → ¬ E.occurs f →
    let t := receiptTrial s v f
    BaseChecked (checks v t) v.app t.claim →
    ∀ artifact count, NativeChain.Complete (checks v t) v.image t.projected t.root
      artifact count → v.valid t.claim

variable {s : Scenario J K} {v : Release} {key : Boundary.Hash} {E : LocalEvents J}
  {bits width a r d e delta m : Nat} {fallback : Adapter.Reader}

theorem local_recovery (red : Reduction s v E) {f : VectorTable J}
    (ok : Checked s v f) (clean : ¬ E.occurs f) :
    let t := receiptTrial s v f
    ¬ Missing (checks v t) t.projected t.root ∧ v.valid t.claim ∧
      ∃ artifact count, NativeChain.Complete (checks v t) v.image t.projected t.root
        artifact count := by
  intro t
  have opened : ¬ Missing (checks v t) t.projected t.root := by
    rintro ⟨depth,k,path,limit,atK,same,admitted,missing⟩
    exact missing (red.node f ok clean depth k path limit atK same admitted)
  obtain ⟨_,_,base,artifact,count,chain⟩ := recover v t ok.selected ok.boundary opened
  exact ⟨opened,red.app f ok clean base artifact count chain,artifact,count,chain⟩

theorem pending_cover (red : Reduction s v E) (f : VectorTable J)
    (bad : Audit.pending (ask s) s.fuel s.test (s.finish ∘ visible s) v s.extra f) :
    E.occurs f := by
  obtain ⟨rows,no,yes,fault⟩ := bad
  have ok : Checked s v f :=
    ⟨rows,Bool.eq_false_iff.mpr (fun h => no (.inl h)),yes,fun h => no (.inr ⟨yes,h⟩)⟩
  by_contra clean
  obtain ⟨opened,valid,_⟩ := local_recovery red ok clean
  exact fault.elim opened (fun h => h.2 valid)

/-- The exact local field of Concrete.Paid. Neither a pending count
nor a bound conditional on acceptance occurs among the hypotheses. -/
theorem pending_bound [Fintype J] (red : Reduction s v E) (counts : E.Counted)
    (fits : E.total ≤ a) :
    ((tables J space).filter
      (Audit.pending (ask s) s.fuel s.test (s.finish ∘ visible s) v s.extra)).card * 2^209 ≤
      a * (tables J space).card :=
  local_bound (pending_cover red) counts fits

/-- Separate ideal-table estimates for one already stopped scenario. -/
structure Estimates [Fintype J] (t : Scenario J K) (v : Release) (key : Boundary.Hash)
    (bits : Nat) (fallback : Adapter.Reader) (a r d : Nat) : Prop where
  events : ∃ E : LocalEvents J, Reduction t v E ∧ E.Counted ∧ E.total ≤ a
  outside : Bound (tables J space)
    (Audit.rest (ask t) t.fuel (t.finish ∘ visible t) v t.extra) r
  transport : Bound (tables J space) (fun f =>
    discrepancy v key bits fallback (actual (ask t) t.fuel (t.finish ∘ visible t) f)
      (t.executes (visible t (Audit.calls (ask t) t.fuel f)))) d

/-- An alternative to supplying either aggregate error count directly.
Charge boundary faults only when the extra flag is clear. On a hit with
a carrier, the profile gives acceptance, so the second transport case
only needs the execution implication on accepted inputs. -/
theorem ff09_estimates [Fintype J] {n rExtra rBoundary dCarrier dExecution : Nat}
    (p : Profile v key bits) (red : Reduction s v E) (counts : E.Counted)
    (kind : Fin E.size → Kind) (slots : E.size ≤ n)
    (gkr : ∀ i, (E.gkr i).total ≤ 729 * (table .ff09 (kind i)).layer * 2^17)
    (whir : ∀ i, (E.whir i).total ≤ Ledger.whir (table .ff09 (kind i)).floors)
    (extra : Bound (tables J space) (fun f =>
      s.extra (Audit.calls (ask s) s.fuel f) = true) rExtra)
    (boundary : Bound (tables J space) (fun f =>
      s.extra (Audit.calls (ask s) s.fuel f) = false ∧
      accepted v (receiptTrial s v f) ∧ boundaryFault v (receiptTrial s v f)) rBoundary)
    (missing : Bound (tables J space) (fun f =>
      let x := actual (ask s) s.fuel (s.finish ∘ visible s) f
      hit v key x ∧ ¬ carrier v key bits fallback x) dCarrier)
    (execution : Bound (tables J space) (fun f =>
      let t := receiptTrial s v f
      accepted v t ∧ v.valid t.claim ∧
        ¬ s.executes (visible s (Audit.calls (ask s) s.fuel f)) t.claim) dExecution) :
    Estimates s v key bits fallback (n * localPrice) (rExtra + rBoundary)
      (dCarrier + dExecution) := by
  refine ⟨⟨E,red,counts,ff09_cost E kind slots gkr whir⟩,
    count_pair ?_ extra boundary,count_pair ?_ missing execution⟩
  · intro f _ bad
    by_cases flag : s.extra (Audit.calls (ask s) s.fuel f) = true
    · exact .inl flag
    · exact .inr ⟨Bool.eq_false_iff.mpr flag,Or.resolve_left bad flag⟩
  · intro f _ bad
    let x := actual (ask s) s.fuel (s.finish ∘ visible s) f
    obtain ⟨yes,loss⟩ := bad
    by_cases present : carrier v key bits fallback x
    · exact .inr ⟨(Machine.selected fallback p x).mpr ⟨yes,present⟩,
        loss.resolve_left (fun no => no present)⟩
    · exact .inl ⟨yes,present⟩

/-- One execution per table, including rejections. The start list is
computed from prefixes before the corresponding replies are visible. -/
def Runs (b : Quota) (plan : Plan J) (s : Scenario J K) (width : Nat) : Prop :=
  ∀ f, let t := gated b plan s
    Execution t.test t.trace t.req (ask t) f t.fuel width
      (issued plan (visible t (Audit.calls (ask t) t.fuel f)))

theorem paid [Fintype J] (b : Quota) (plan : Plan J) (s : Scenario J K)
    (unique : Function.Injective s.req) (runs : Runs b plan s width)
    (est : Estimates (gated b plan s) v key bits fallback a r d) :
    Paid (gated b plan s) v key bits fallback width b.lookups b.components b.programs a r d := by
  obtain ⟨events,red,counts,fits⟩ := est.events
  exact ⟨unique,gated_histories b plan s width runs,pending_bound red counts fits,
    est.outside,est.transport⟩


/-- Two sources of evidence for a real return. Both require the actual
start permutation. The reservation case requires a returned output, so
an interrupted or merely claimed directory does not suffice. -/
inductive Publication (b : Quota) (starts : List Start) : Prop where
  | post {lookups : Nat} {sizes : List Nat}
      (matched : starts.Perm (grouped lookups sizes))
      (passed : outputCheck b lookups sizes = true)
  | reserved {α : Type} {used : Bool} {xs : List (Reservation.Attempt α)}
      {out : Reservation.Output α} (ok : Reservation.replay b used xs = true)
      (returned : out ∈ Reservation.returned xs)
      (matched : starts.Perm (Reservation.launches xs))

theorem publication_check {b : Quota} {starts : List Start} (ok : Publication b starts) :
    check b starts = true := by
  cases ok with
  | post matched passed => exact (output_spec b _ _ _ matched).mp passed
  | reserved replay returned matched =>
    exact (check_perm b matched).mpr (Reservation.sole_output replay returned).2.2.2.2.2.2

/-- Facts needed only on returns outside the implementation exception.
Use the original caller here, before replay under the gate. -/
structure ReturnFacts (b : Quota) (plan : Plan J) (s : Scenario J K) (v : Release)
    (key : Boundary.Hash) (h : Seen J) (out : Outcome) : Prop where
  publication : Publication b (issued plan h)
  reads : authentic s h
  length : h.length ≤ s.fuel
  stopped : s.next h = none
  result : ∀ id claim, out.result = some (id,claim) →
    id = v.id ∧ claim = (trial v (s.finish h)).claim ∧ hit v key (s.finish h) ∧
      (s.executes h claim → out.executes claim)

theorem returned_certified {b : Quota} {plan : Plan J} {h : Seen J} {out : Outcome}
    (p : Profile v key bits) (facts : ReturnFacts b plan s v key h out) :
    certified b plan s v key h out := by
  intro _
  refine ⟨publication_check facts.publication,⟨facts.reads,facts.length,facts.stopped⟩,?_⟩
  intro id claim returned
  obtain ⟨identity,statement,yes,exec⟩ := facts.result id claim returned
  exact ⟨by simp only [outcome,yes,ite_true,identity,p.keyEq,statement],exec⟩

variable {b : Quota} {coins : Finset C} {plans : C → Plan J} {game : C → Scenario J K}
  {logbook : C → Seen J} {impl : C → Outcome} {exception : C → Prop}

def returnedException (impl : C → Outcome) (exception : C → Prop) (c : C) : Prop :=
  (impl c).result ≠ none ∧ exception c

/-- Mismatch is measured over the entire external sample. Even the
exception predicate need only be charged where the implementation returns. -/
theorem certified_count (p : Profile v key bits)
    (faithful : ∀ c ∈ coins, (impl c).result ≠ none → ¬ exception c →
      ReturnFacts b (plans c) (game c) v key (logbook c) (impl c))
    (mismatch : Bound coins (returnedException impl exception) m) :
    (coins.filter fun c =>
      ¬ certified b (plans c) (game c) v key (logbook c) (impl c)).card * 2^209 ≤
      m * coins.card := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) mismatch
  intro c hc
  obtain ⟨mem,fail⟩ := mem_filter.mp hc
  have ret : (impl c).result ≠ none := fun h => fail (fun returned => (returned h).elim)
  refine mem_filter.mpr ⟨mem,ret,?_⟩
  by_contra good
  exact fail (returned_certified p (faithful c mem ret good))

/-- Use the given one-sided hash comparison once. The pinned gate
performs both the upward rounding and the final conversion to 140 bits. -/
theorem compose_140 [Fintype J] (live : coins.Nonempty) (p : Profile v key bits)
    (unique : ∀ c ∈ coins, Function.Injective (game c).req)
    (runs : ∀ c ∈ coins, Runs b (plans c) (game c) width)
    (est : ∀ c ∈ coins, Estimates (gated b (plans c) (game c)) v key bits fallback a r d)
    (advantage : excess v key coins (fun c => gated b (plans c) (game c)) e * 2^256 ≤
      delta * (coins.card * Fintype.card (Table e)))
    (faithful : ∀ c ∈ coins, (impl c).result ≠ none → ¬ exception c →
      ReturnFacts b (plans c) (game c) v key (logbook c) (impl c))
    (mismatch : Bound coins (returnedException impl exception) m)
    (room : price width b.lookups b.components b.programs a r d + units delta + m ≤ target) :
    0 < coins.card ∧ (coins.filter fun c => wrong v (impl c)).card * 2^140 ≤ coins.card :=
  gated_140 b coins live plans game logbook impl p
    (fun c hc => paid b (plans c) (game c) (unique c hc) (runs c hc) (est c hc))
    advantage (certified_count p faithful mismatch) room

/-- The fixture has one shared remainder. No WHIR search-start count
or observed number of nonce probes is used as a local probability. -/
theorem ff09_140 [Fintype J] (live : coins.Nonempty) (p : Profile v key bits)
    (unique : ∀ c ∈ coins, Function.Injective (game c).req)
    (runs : ∀ c ∈ coins, Runs ⟨54,54,5⟩ (plans c) (game c) workers)
    (est : ∀ c ∈ coins, Estimates (gated ⟨54,54,5⟩ (plans c) (game c)) v key bits fallback
      (54 * localPrice) r d)
    (advantage : excess v key coins (fun c => gated ⟨54,54,5⟩ (plans c) (game c)) e * 2^256 ≤
      delta * (coins.card * Fintype.card (Table e)))
    (faithful : ∀ c ∈ coins, (impl c).result ≠ none → ¬ exception c →
      ReturnFacts ⟨54,54,5⟩ (plans c) (game c) v key (logbook c) (impl c))
    (mismatch : Bound coins (returnedException impl exception) m)
    (room : r + d + units delta + m ≤ 30084127145704030207) :
    0 < coins.card ∧ (coins.filter fun c => wrong v (impl c)).card * 2^140 ≤ coins.card :=
  compose_140 live p unique runs est advantage faithful mismatch
    ((fixture_room r d delta m).mpr room)

#print axioms count_cover
#print axioms count_pair
#print axioms count_reached
#print axioms count_ext6
#print axioms count_floor
#print axioms ff09_cost
#print axioms family_bound
#print axioms local_bound
#print axioms local_recovery
#print axioms pending_cover
#print axioms pending_bound
#print axioms ff09_estimates
#print axioms paid
#print axioms publication_check
#print axioms returned_certified
#print axioms certified_count
#print axioms compose_140
#print axioms ff09_140
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition
end
