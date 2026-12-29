import NativeWorkJointBound

/-!
Local prices for the ideal FF09 worker tree. A potential depends only
on the log already read. Its unit can have any positive denominator.
A fresh request averages over complete vector answers, even on a probe.
A reread follows its cached reply. A stop pays for the event on the
whole remaining fiber, including rejected or exceptional outcomes.

The terminal event can be the union of all residual labels. A single
potential covering every label pays once when several hold together.
No distribution for the concrete hash is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ResidualBudget
open Finset QueryOracle FreshTrials WorkStops.CPU Bridge Bridge.Adaptive
open NativeMemoryTrials (space Draw)
open NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

local notation "A" => Answer space

variable {J K I ι : Type} {s : Scenario J K} {width : Nat} {plan : Plan J}
  {tail : Log J → List Start} {f : VectorTable J} {h : Log J} {xs : List (Cursor J)}
  {V : Log J → Nat} {P : Log J → Prop} {D u : Nat}

/-- Local supermartingale inequalities. No child budget may depend on
an answer beyond the prefix passed to that child. -/
structure Flow (s : Scenario J K) (width : Nat) (plan : Plan J) (V : Log J → Nat) : Prop where
  reread : ∀ {g log cs j}, Prefix s width g plan log cs → ask s log = some j →
    log.length < s.fuel → j ∈ keys log → V ((j,(g j).val) :: log) ≤ V log
  fresh : ∀ {g log cs j}, Prefix s width g plan log cs → ask s log = some j →
    log.length < s.fuel → j ∉ keys log →
    (∑ a : A, V ((j,a.val) :: log)) ≤ V log * Fintype.card A

/-- Only a genuinely stopped prefix needs to meet the terminal payment.
The premise is pointwise and does not mention counts. -/
def Pays (s : Scenario J K) (width : Nat) (plan : Plan J)
    (V : Log J → Nat) (D : Nat) (P : Log J → Prop) : Prop :=
  ∀ {g log cs}, Prefix s width g plan log cs → log.length ≤ s.fuel →
    ask s log = none → P log → D ≤ V log

/-- Independent reserves can be combined before any rounding. -/
theorem Flow.sum (ids : Finset I) (w : I → Log J → Nat)
    (ok : ∀ i ∈ ids, Flow s width plan (w i)) :
    Flow s width plan (fun log => ∑ i ∈ ids, w i log) where
  reread run read fuel old :=
    sum_le_sum fun i hi => (ok i hi).reread run read fuel old
  fresh := by
    intro g log cs j run read fuel new
    rw [sum_comm,sum_mul]
    exact sum_le_sum fun i hi => (ok i hi).fresh run read fuel new

/-- The same reserve can instead cover several overlapping labels,
without adding their prices. -/
theorem Pays.union (ids : Finset I) (event : I → Log J → Prop)
    (each : ∀ i ∈ ids, Pays s width plan V D (event i)) :
    Pays s width plan V D (fun log => ∃ i ∈ ids, event i log) := by
  rintro g log cs run short stop ⟨i,hi,hit⟩
  exact each i hi run short stop hit

section Tally
variable [Fintype J]

private theorem split_value {j : J} (new : j ∉ keys h)
    (step : (∑ a : A, V ((j,a.val) :: h)) ≤ V h * Fintype.card A) :
    (∑ a : A, V ((j,a.val) :: h) * ways ((j,a.val) :: h)) ≤ V h * ways h := by
  have eq (a : A) : ways ((j,a.val) :: h) =
      Fintype.card A ^ (Fintype.card J - ((keys h).card + 1)) := by
    have cons : keys ((j,a.val) :: h) = insert j (keys h) := by
      rw [keys,List.map_cons,List.toFinset_cons]
      rfl
    rw [ways,cons,card_insert_of_notMem new]
  rw [← fresh_mass new]
  simp only [eq,sum_const,card_univ,smul_eq_mul,← sum_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ step

/-- The conditional numerator at every reached cut, in raw completions.
Only a fresh edge splits mass. Both edge kinds consume fuel. -/
theorem Flow.tally_le (flow : Flow s width plan V) (pay : Pays s width plan V D P)
    (t : Tree s width plan tail f h xs) (run : Prefix s width f plan h xs)
    (short : h.length ≤ s.fuel) :
    t.tally P * D ≤ V h * ways h := by
  induction t with
  | @halt f h xs ys stop last =>
    rw [Tree.tally]
    split
    · rename_i hit
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (pay run short stop hit)
    · rw [Nat.zero_mul]
      exact Nat.zero_le _
  | @reread f h xs ys j read fuel old step next ih =>
    rw [Tree.tally]
    refine (ih (.reply run read step) fuel).trans ?_
    rw [reread_mass old (f j)]
    exact Nat.mul_le_mul_right _ (flow.reread run read fuel old)
  | @fresh f h xs ys j read fuel new step next ih =>
    rw [Tree.tally,sum_mul]
    refine Nat.le_trans ?_ (split_value new (flow.fresh run read fuel new))
    exact sum_le_sum fun a _ => ih a (fresh_prefix run read new step a) fuel

/-- Complementary tallies exhaust the prefix mass, even when one side
consists entirely of rejections. No reachability assumption is needed. -/
theorem tally_split (t : Tree s width plan tail f h xs) (P : Log J → Prop) :
    t.tally P + t.tally (fun log => ¬ P log) = ways h := by
  induction t with
  | @halt f h xs ys stop last =>
    by_cases hit : P h <;> simp [Tree.tally,hit]
  | @reread f h xs ys j read fuel old step next ih =>
    exact ih.trans (reread_mass old (f j))
  | fresh read fuel new step next ih =>
    rw [Tree.tally,Tree.tally,← sum_add_distrib,← fresh_mass new]
    exact sum_congr rfl fun a _ => ih a

/-- A single conversion to ledger units at the empty log. -/
theorem Flow.fits (flow : Flow s workers plan V) (pay : Pays s workers plan V D P)
    (live : 0 < D) (root : V [] * 2^209 ≤ u * D) (t : TreeReceipt.Full s plan f) :
    TreeReceipt.fits t P u := by
  have bill := flow.tally_le pay t .nil (Nat.zero_le _)
  rw [← t.mass .nil (Nat.zero_le _),t.full] at bill
  apply Nat.le_of_mul_le_mul_right _ live
  calc
    t.tally P * 2^209 * D = t.tally P * D * 2^209 := Nat.mul_right_comm ..
    _ ≤ V [] * (tables J space).card * 2^209 := Nat.mul_le_mul_right _ bill
    _ = V [] * 2^209 * (tables J space).card := Nat.mul_right_comm ..
    _ ≤ u * D * (tables J space).card := Nat.mul_le_mul_right _ root
    _ = u * (tables J space).card * D := Nat.mul_right_comm ..

/-- Package a local proof in the form needed for a receipt price. -/
structure Budget (s : Scenario J K) (plan : Plan J) (P : Log J → Prop) (u : Nat) where
  scale : Nat
  live : 0 < scale
  value : Log J → Nat
  flow : Flow s workers plan value
  pays : Pays s workers plan value scale P
  root : value [] * 2^209 ≤ u * scale

theorem Budget.fits (b : Budget s plan P u) (t : TreeReceipt.Full s plan f) :
    TreeReceipt.fits t P u :=
  b.flow.fits b.pays b.live b.root t

/-- Work with one common reserve and a separate terminal implication
for each indexed case. No pairwise disjointness proof is needed. -/
def shared (ids : Finset I) (event : I → Log J → Prop)
    (flow : Flow s workers plan V) (live : 0 < D)
    (each : ∀ i ∈ ids, Pays s workers plan V D (event i))
    (root : V [] * 2^209 ≤ u * D) :
    Budget s plan (fun log => ∃ i ∈ ids, event i log) u :=
  ⟨D,live,V,flow,Pays.union ids event each,root⟩

/-- Optionally allocate separate reserves to groups of labels. -/
def grouped (ids : Finset I) (event : I → Log J → Prop) (w : I → Log J → Nat)
    (flow : ∀ i ∈ ids, Flow s workers plan (w i)) (live : 0 < D)
    (each : ∀ i ∈ ids, Pays s workers plan (w i) D (event i))
    (root : (∑ i ∈ ids, w i []) * 2^209 ≤ u * D) :
    Budget s plan (fun log => ∃ i ∈ ids, event i log) u := by
  refine shared ids event (Flow.sum ids w flow) live ?_ root
  intro i hi g log cs run short stop hit
  exact (each i hi run short stop hit).trans
    (single_le_sum (f := fun j => w j log) (fun _ _ => Nat.zero_le _) hi)

section Receipt
open RetainedEpilogue.Unified.Statement (iterations)
open V33.Guest (key)
open ReleaseReadback (model)
variable {bits r₁ r₂ d n : Nat} {fallback : Adapter.Reader} {valid : Digest → Prop}

/-- Each of the three other ideal charges has its own scale and local
flow. The release comparison and exceptions are still separate. -/
theorem estimates (t : TreeReceipt.Full s plan f)
    (extra : Budget s plan (fun h => s.extra h = true) r₁)
    (boundary : Budget s plan (fun h =>
      let x := s.finish (visible s h)
      s.extra h = false ∧ accepted (model valid) (trial (model valid) x) ∧
        boundaryFault (model valid) (trial (model valid) x)) r₂)
    (transfer : Budget s plan (fun h =>
      let x := s.finish (visible s h)
      hit (model valid) key x ∧ (¬ ReturnBridge.passes iterations (model valid) key bits fallback x ∨
        ((model valid).valid (trial (model valid) x).claim ∧
          ¬ s.executes (visible s h) (trial (model valid) x).claim))) d) :
    TreeReceipt.Estimates iterations t (model valid) key bits fallback r₁ r₂ d :=
  ⟨extra.fits t,boundary.fits t,transfer.fits t⟩

/-- Drop the aggregate union premise of JointBound.prepare. Its residual
alternatives and the original 54-slot allocation are unchanged. -/
theorem prepare (inv : Invariant s workers plan (fun _ => []))
    (g : VectorTable J) (p : TraceEvents.Schedule J ι n)
    (src : GkrVisit.Sources J n) (schedule : p.pick = GkrVisit.picks src)
    (slots : n ≤ 54) (paired : p.ids.card ≤ n)
    (sizes : ∀ i ∈ p.ids, WhirLocal.Packing.Sizes (p.slots i) (p.lists i))
    (link : ι → Log J → WhirLocal.Transcript.Link)
    (ids : Finset I) (event : I → Log J → Prop)
    (rest : ∀ r ∈ (inv.tree g).leaves, ResidualRows.pending s (model valid) r →
      GkrVisit.Outstanding s (model valid) src (trace s r) →
      (∃ i ∈ p.ids, RoundCases.FirstShift s p i (link i) r) ∨
        ∃ a ∈ ids, event a (trace s r))
    (bill : Budget s plan (fun h => ∃ i ∈ ids, event i h) (TraceEvents.room p))
    (est : TreeReceipt.Estimates iterations (inv.tree g) (model valid) key bits fallback r₁ r₂ d) :
    ReleaseCertificate.Prepared s plan valid bits fallback r₁ r₂ d :=
  JointBound.prepare inv g p src schedule slots paired sizes link ids event rest
    (bill.fits (inv.tree g)) est

end Receipt
end Tally

section Local
/-- Number of complete native answers triggering a given step. -/
def count (E : Reply Draw → Prop) := (univ.filter fun a : A => E a.val).card

def Rate (E : Reply Draw → Prop) (D q : Nat) := count E * D ≤ q * Fintype.card A

private theorem count_le (E : Reply Draw → Prop) (S : Finset (Reply Draw))
    (sub : ∀ x, E x → x ∈ S) : count E ≤ S.card := by
  unfold count
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro a ha
  exact sub a.val (mem_filter.mp ha).2

/-- Lookup and memory exceptional sets from the existing native ledger
can be selected from a pre-reply prefix. -/
theorem choice_rate (c : Choice space) :
    Rate (fun x => x ∈ hits c) (2^209) (FreshTrials.price c) := by
  unfold Rate
  rw [Fintype.card_coe]
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (FreshTrials.priced c)
  exact count_le _ _ fun _ h => h

/-- A trigger at any fresh request. A later reread can expose a value
but cannot create a second independent opportunity. -/
def Marked (bad : Log J → J → Reply Draw → Prop) : Log J → Prop
  | [] => False
  | (j,x) :: log => Marked bad log ∨ (j ∉ keys log ∧ bad log j x)

variable {bad : Log J → J → Reply Draw → Prop} {reserve : Log J → Nat}

/-- Prior to the first trigger, spend a local price on a new key.
The post-reply reserve is constrained only on branches that missed. -/
structure Spending (s : Scenario J K) (width : Nat) (plan : Plan J)
    (bad : Log J → J → Reply Draw → Prop) (D : Nat) (reserve : Log J → Nat) : Prop where
  reread : ∀ {g log cs j}, Prefix s width g plan log cs → ask s log = some j →
    log.length < s.fuel → j ∈ keys log → ¬ Marked bad log →
    reserve ((j,(g j).val) :: log) ≤ reserve log
  fresh : ∀ {g log cs j}, Prefix s width g plan log cs → ask s log = some j →
    log.length < s.fuel → j ∉ keys log → ¬ Marked bad log →
    ∃ q, Rate (bad log j) D q ∧ q ≤ reserve log ∧
      ∀ a : A, ¬ bad log j a.val → reserve ((j,a.val) :: log) ≤ reserve log - q

def potential (bad : Log J → J → Reply Draw → Prop) (D : Nat) (reserve : Log J → Nat)
    (log : Log J) := if Marked bad log then D else reserve log

private theorem pay_step {X : Type} [Fintype X] (E : X → Prop) [DecidablePred E]
    (child : X → Nat) {q b : Nat}
    (rate : (univ.filter E).card * D ≤ q * Fintype.card X)
    (enough : q ≤ b) (miss : ∀ a, ¬ E a → child a ≤ b - q) :
    (∑ a, if E a then D else child a) ≤ b * Fintype.card X := by
  calc
    _ ≤ ∑ a, ((if E a then D else 0) + (b - q)) := by
      refine sum_le_sum fun a _ => ?_
      by_cases e : E a
      · rw [ite_eq_left e,ite_eq_left e]
        exact Nat.le_add_right _ _
      · rw [ite_eq_right e,ite_eq_right e,zero_add]
        exact miss a e
    _ = (univ.filter E).card * D + (b - q) * Fintype.card X := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
        card_univ,Nat.mul_comm (Fintype.card X)]
    _ ≤ q * Fintype.card X + (b - q) * Fintype.card X := Nat.add_le_add_right rate _
    _ = _ := by rw [← Nat.add_mul,Nat.add_sub_of_le enough]

theorem Spending.flow (b : Spending s width plan bad D reserve) :
    Flow s width plan (potential bad D reserve) where
  reread := by
    intro g log cs j run read fuel old
    by_cases paid : Marked bad log
    · simp only [potential,Marked,paid,true_or,↓reduceIte,le_refl]
    · simpa only [potential,Marked,paid,old,not_true_eq_false,false_and,or_self,↓reduceIte]
        using b.reread run read fuel old paid
  fresh := by
    intro g log cs j run read fuel new
    by_cases paid : Marked bad log
    · simp only [potential,Marked,paid,true_or,↓reduceIte,sum_const,card_univ,smul_eq_mul]
      exact (Nat.mul_comm _ _).le
    · obtain ⟨q,rate,enough,miss⟩ := b.fresh run read fuel new paid
      simp only [potential,Marked,paid,false_or,new,not_false_eq_true,true_and,↓reduceIte]
      exact pay_step (fun a : A => bad log j a.val) (fun a => reserve ((j,a.val) :: log))
        rate enough miss

/-- Each terminal label must exhibit a trigger in the same stopped log.
All labels may share a trigger and a single initial reserve. -/
def Spending.budget (b : Spending s workers plan bad D reserve)
    (ids : Finset I) (event : I → Log J → Prop) (live : 0 < D)
    (witness : ∀ i ∈ ids, ∀ {g log cs}, Prefix s workers g plan log cs →
      log.length ≤ s.fuel → ask s log = none → event i log → Marked bad log)
    (root : reserve [] * 2^209 ≤ u * D) :
    Budget s plan (fun log => ∃ i ∈ ids, event i log) u := by
  refine shared ids event b.flow live ?_ (by simpa only [potential,Marked,↓reduceIte] using root)
  intro i hi g log cs run short stop hit
  exact (ite_eq_left (witness i hi run short stop hit)).ge

end Local

section Lookup
open NativeSampler (support limit)
open NativeSampler.LookupWork (domain accepted_count)
attribute [local irreducible] support

private theorem count_as (E : Reply Draw → Prop) (S : Finset (Reply Draw))
    (eq : ∀ x, x ∈ S ↔ x ∈ draws space ∧ E x) : count E = S.card := by
  unfold count
  refine card_bij' (fun a _ => a.val) (fun x hx => ⟨x,((eq x).mp hx).1⟩)
    (fun a ha => (eq a.val).mpr ⟨a.property,(mem_filter.mp ha).2⟩)
    (fun x hx => mem_filter.mpr ⟨mem_univ _,((eq x).mp hx).2⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Lookup work passes and the first six raw challenge words lie in S.
The set is fixed before the reply. This tests raw words, before reduction. -/
def lookupEvent (k : Kind) (S : Finset (List Nat)) (x : Reply Draw) : Prop :=
  x.1.1 ≤ (limit - 1) / 2^(table .ff09 k).work ∧ x.1.2.1 ∈ S

private theorem lookup_arithmetic (a b c d e r : Nat) (mass : a * b = r) :
    a * (c * d) * e * (b * d) = c * (r * (d * d) * e) := by
  rw [← mass]
  ac_rfl

/-- Exact local price, with all other coordinates free. This is a joint
count on a fresh key, even when the challenge is read on a later call. -/
theorem lookup_count (k : Kind) (S : Finset (List Nat)) (inside : S ⊆ support limit) :
    count (lookupEvent k S) * (2^(table .ff09 k).work * 2^192) =
      S.card * Fintype.card A := by
  let w := (table .ff09 k).work
  have eq : count (lookupEvent k S) =
      ((NativeSampler.LookupWork.accepted w ×ˢ (S ×ˢ support limit)) ×ˢ
        (range limit ×ˢ space)).card := by
    apply count_as
    intro x
    simp only [draws,NativeSampler.LookupWork.all,domain,NativeSampler.LookupWork.accepted,
      mem_product,mem_filter,lookupEvent,w]
    constructor
    · rintro ⟨⟨⟨a,b⟩,c,d⟩,e⟩
      exact ⟨⟨⟨a,inside c,d⟩,e⟩,b,c⟩
    · rintro ⟨⟨⟨a,_,d⟩,e⟩,b,c⟩
      exact ⟨⟨⟨a,b⟩,c,d⟩,e⟩
  rw [eq,Fintype.card_coe,draws,NativeSampler.LookupWork.all,domain]
  simp only [card_product,card_range,NativeSampler.size,NativeSampler.ext6_scale]
  have acc := accepted_count ((NativeSampler.LookupWork.work_limit k).trans (by decide : 17 ≤ 32))
  exact lookup_arithmetic _ _ _ _ _ _ acc

/-- Preselect a set per fresh request. Counting the union of raw words
removes overlaps between the labels assigned to that request. -/
theorem lookup_rate (k : Kind) (ids : Finset I) (words : I → Finset (List Nat))
    (inside : ∀ i ∈ ids, words i ⊆ support limit) :
    Rate (lookupEvent k (ids.biUnion words)) (2^(table .ff09 k).work * 2^192)
      (ids.biUnion words).card := by
  apply Nat.le_of_eq
  apply lookup_count
  intro x hx
  obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hx
  exact inside i hi mem

end Lookup

section Keys
variable [Fintype J]

/-- One reserve per distinct key. Prices can be zero on irrelevant keys.
A caller may use a smaller adaptive reserve via Spending directly. -/
def unused (q : J → Nat) (log : Log J) := ∑ j ∈ (keys log)ᶜ, q j

theorem unused_start (q : J → Nat) : unused q [] = ∑ j, q j := by
  simp [unused,keys]

private theorem unused_step (q : J → Nat) {j : J} (new : j ∉ keys h) (a : A) :
    unused q ((j,a.val) :: h) + q j = unused q h := by
  have eq : (keys ((j,a.val) :: h))ᶜ = (keys h)ᶜ.erase j := by
    ext i
    simp [keys]
  rw [unused,eq]
  exact sum_erase_add _ q (mem_compl.mpr new)

/-- A direct adaptive constructor from a fresh price at each key. The
event predicate may change with every earlier answer and with the order
of visits. No upper bound on the number of rereads is used for pricing. -/
theorem by_key {bad : Log J → J → Reply Draw → Prop} (q : J → Nat)
    (rate : ∀ {g log cs j}, Prefix s width g plan log cs → ask s log = some j →
      log.length < s.fuel → j ∉ keys log → ¬ Marked bad log → Rate (bad log j) D (q j)) :
    Spending s width plan bad D (unused q) where
  reread := by
    intro g log cs j run read fuel old clear
    have eq : keys ((j,(g j).val) :: log) = keys log := by
      rw [keys,List.map_cons,List.toFinset_cons]
      exact insert_eq_of_mem old
    rw [unused,eq,unused]
  fresh := by
    intro g log cs j run read fuel new clear
    refine ⟨q j,rate run read fuel new clear,?_,?_⟩
    · exact single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_compl.mpr new)
    · intro a _
      exact (Nat.eq_sub_of_add_eq (unused_step q new a)).le

/-- Prefix-selected raw lookup patterns, merged before charging each
key. For another action the caller may supply the empty set. Actual
terminal labels must still imply a trigger, as in Spending.budget. -/
theorem lookup_spending (k : Kind) (ids : Finset I)
    (words : Log J → J → I → Finset (List Nat)) (q : J → Nat)
    (inside : ∀ log j i, i ∈ ids → words log j i ⊆ NativeSampler.support NativeSampler.limit)
    (size : ∀ log j, (ids.biUnion (words log j)).card ≤ q j) :
    Spending s width plan (fun log j => lookupEvent k (ids.biUnion (words log j)))
      (2^(table .ff09 k).work * 2^192) (unused q) := by
  apply by_key
  intro g log cs j run read fuel new clear
  exact Nat.le_trans (lookup_rate k ids (words log j) (inside log j))
    (Nat.mul_le_mul_right _ (size log j))
end Keys

section First

/-- A first-call trigger, retained through all later reads. -/
def initial (E : Reply Draw → Prop) : Log J → J → Reply Draw → Prop
  | [] => fun _ => E
  | _ :: _ => fun _ _ => False

def initialFund (q : Nat) : Log J → Nat
  | [] => q
  | _ :: _ => 0

/-- Applicable to any caller, including one that halts without a query. -/
theorem first_spending {E : Reply Draw → Prop} {q : Nat} (price : Rate E D q) :
    Spending s width plan (initial E) D (initialFund q) where
  reread := by
    intro g log cs j run read fuel old clear
    exact Nat.zero_le _
  fresh := by
    intro g log cs j run read fuel new clear
    cases log with
    | nil => exact ⟨q,price,le_rfl,fun _ _ => Nat.zero_le _⟩
    | cons x log =>
      refine ⟨0,?_,Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
      have no : count (initial E (x :: log) j) = 0 := by
        apply card_eq_zero.mpr
        exact filter_eq_empty_iff.mpr fun _ _ hit => hit
      rw [Rate,no,Nat.zero_mul,Nat.zero_mul]

/-- The initial price is charged at most once, even if a later check
reopens the same key. -/
theorem first_fits [Fintype J] {E : Reply Draw → Prop} {q : Nat}
    (t : TreeReceipt.Full s plan f) (price : Rate E D q) (live : 0 < D)
    (root : q * 2^209 ≤ u * D) :
    TreeReceipt.fits t (Marked (initial E)) u := by
  have steps : Spending s workers plan (initial E) D (initialFund q) := first_spending price
  refine steps.flow.fits ?_ live ?_ t
  · intro g log cs run short stop hit
    exact (ite_eq_left hit).ge
  · simpa only [potential,Marked,↓reduceIte,initialFund] using root

end First

namespace Probe
open CertificateChecks.Example
open WorkStops (passing passing_mass multiplier passing_iff_reveal)

/-- The independent example asks for a full check precisely on a pass.
Both possible stopped histories keep the first reply. -/
theorem branch (E : Reply Draw → Prop) (g : VectorTable Bool) :
    Marked (initial E) (trace demo g) ↔ E (g false).val := by
  rw [terminal]
  split <;> simp [CertificateChecks.Example.twice,CertificateChecks.Example.first,Marked,initial,keys]

private theorem two_columns {X : Type} [Fintype X] (E : X → Prop) [DecidablePred E]
    (U : Finset (Bool → X)) (all : ∀ g, g ∈ U)
    (P : (Bool → X) → Prop) [DecidablePred P] (eq : ∀ g, P g ↔ E (g false)) :
    (U.filter P).card = (univ.filter E).card * Fintype.card X := by
  rw [← card_univ,← card_product]
  apply card_equiv (Equiv.boolArrowEquivProd X)
  intro g
  simp only [mem_filter,mem_product,mem_univ,all,true_and,and_true]
  exact eq g

private theorem table_mem [Fintype J] (g : VectorTable J) : g ∈ tables J space := mem_univ g

private theorem table_card [Fintype J] (two : Fintype.card J = 2) :
    (tables J space).card = Fintype.card A * Fintype.card A := by
  rw [tables,card_univ,Fintype.card_fun,two,pow_two]

/-- Independently compute the numerator. The unused key is free on the
one-call rejection and on the two-call recheck alike. -/
theorem exact_count (E : Reply Draw → Prop) (g : VectorTable Bool) :
    (localRule.tree g).tally (Marked (initial E)) = count E * Fintype.card A := by
  rw [← Tree.observed_count]
  exact two_columns (fun a : A => E a.val) (tables Bool space) table_mem _ (branch E)

def pass (x : Reply Draw) := x.1.1 < 2^27

private theorem count_set (E : Reply Draw → Prop) (S : Finset A)
    (eq : ∀ a : A, a ∈ S ↔ E a.val) : count E = S.card := by
  unfold count
  apply congrArg Finset.card
  ext a
  rw [mem_filter,and_iff_right (mem_univ _),eq]

/-- The five-bit test in the example uses the native FF09 word law. -/
theorem pass_count : count pass * 32 = Fintype.card A := by
  have eq (a : A) : a ∈ passing (demo.test false).slot ↔ pass a.val := by
    rw [passing_iff_reveal _ _ (by intro h; cases h)]
    simp [demo,Blocks.Probe.reveal,Nat.shiftRight_eq_div_pow,lookup_threshold,pass]
  have mass := passing_mass (demo.test false).slot 1
  rw [show 1 * multiplier (demo.test false).slot = 32 by rfl,Nat.mul_one] at mass
  have c := count_set pass (passing (demo.test false).slot) eq
  exact (congrArg (fun n : Nat => n * 32) c).trans mass

private theorem exact_mass (E : Reply Draw → Prop) (g : VectorTable Bool)
    (factor : count E * D = Fintype.card A) :
    (localRule.tree g).tally (Marked (initial E)) * D = (tables Bool space).card := by
  rw [exact_count,Nat.mul_right_comm,factor,table_card Fintype.card_bool]

/-- The tree price and a separate equality showing that it is attained.
The work-pass event alone is far too frequent to use as a residual. -/
theorem first_probe (g : VectorTable Bool) :
    TreeReceipt.fits (localRule.tree g) (Marked (initial pass)) (2^204) ∧
    (localRule.tree g).tally (Marked (initial pass)) * 32 = (tables Bool space).card := by
  have rate : Rate pass 32 1 := by rw [Rate,pass_count,Nat.one_mul]
  exact ⟨first_fits _ rate (by decide) (by decide +kernel),exact_mass _ _ pass_count⟩

/-- Every failed first word is a one-call stop and keeps its full
multiplicity. The work-pass numerator has the same denominator. -/
theorem rejected (g : VectorTable Bool) :
    (localRule.tree g).tally (fun h => h.length = 1) * 32 =
      (tables Bool space).card * 31 := by
  let t := localRule.tree g
  have same : t.tally (fun h => h.length = 1) =
      t.tally (fun h => ¬ Marked (initial pass) h) := by
    rw [← Tree.observed_count,← Tree.observed_count]
    apply congrArg Finset.card
    ext u
    simp only [mem_filter,branch]
    rw [terminal]
    apply and_congr_right
    intro _
    split
    · rename_i good
      change (2:Nat) = 1 ↔ ¬ word (u false) < 2^27
      exact ⟨fun h => (by contradiction),fun h => (h good).elim⟩
    · rename_i miss
      exact ⟨fun _ => miss,fun _ => rfl⟩
  have total := tally_split t (Marked (initial pass))
  rw [← same,← t.mass .nil (Nat.zero_le _),t.full] at total
  have paid : t.tally (Marked (initial pass)) * 32 = (tables Bool space).card :=
    (first_probe g).2
  change t.tally _ * 32 = _
  omega

/-- A concrete raw six-word pattern in the first lookup challenge.
The probe exposes only the work word. The successful reread exposes
the paired challenge from that same key. -/
def zeros := NativeSampler.words (fun _ : Fin 6 =>
  (⟨0,by unfold NativeSampler.limit; decide⟩ : Fin NativeSampler.limit))

local notation "rare" => (lookupEvent Kind.unified_reduced_machine (Singleton.singleton zeros))

theorem rare_count : count rare * 2^197 = Fintype.card A := by
  have inside : ({zeros} : Finset (List Nat)) ⊆ NativeSampler.support NativeSampler.limit := by
    intro x hx
    rw [mem_singleton.mp hx]
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have fact := lookup_count .unified_reduced_machine {zeros} inside
  rw [card_singleton,Nat.one_mul,
    show (2:Nat)^(table .ff09 .unified_reduced_machine).work * 2^192 = 2^197
      by decide +kernel] at fact
  exact fact

theorem rechecked (g : VectorTable Bool) :
    Marked (initial rare) (trace demo g) ↔
      trace demo g = CertificateChecks.Example.twice (g false) ∧
        (g false).val.1.2.1 = zeros := by
  rw [branch,lookupEvent,lookup_threshold,mem_singleton,terminal]
  change (word (g false) < 2^27 ∧ _) ↔ _
  split
  · rename_i passWord
    simp only [passWord,true_and]
  · rename_i failed
    have ne : CertificateChecks.Example.first (g false) ≠
        CertificateChecks.Example.twice (g false) := by
      intro eq
      exact (by decide : (1:Nat) ≠ 2) (congrArg List.length eq)
    simp only [failed,ne,false_and]

/-- One label includes all these rechecks. The other also requires
the second challenge to have the same raw pattern. -/
def label (i : Bool) (log : Log Bool) : Prop :=
  Marked (initial rare) log ∧
    (i = false ∨ ∃ x, (false,x) ∈ log ∧ x.1.2.2 = zeros)

def eitherLabel (log : Log Bool) := ∃ i ∈ (univ : Finset Bool), label i log

/-- The overlap is inhabited on an actual stopped log of the example. -/
theorem both : ∀ i : Bool, label i (trace demo (constTable win)) := by
  intro i
  refine ⟨(rechecked _).mpr ⟨two_branches.1,rfl⟩,Or.inr ?_⟩
  rw [two_branches.1]
  exact ⟨win.val,List.mem_cons_self,rfl⟩

/-- The potential pays the two labels jointly at an attained price of
4096 ledger units. No event here asserts that a receipt was accepted. -/
theorem overlap (g : VectorTable Bool) :
    TreeReceipt.fits (localRule.tree g) eitherLabel 4096 ∧
    0 < (localRule.tree g).tally eitherLabel ∧
    (localRule.tree g).tally eitherLabel * 2^197 = (tables Bool space).card := by
  have rate : Rate rare (2^197) 1 := by rw [Rate,rare_count,Nat.one_mul]
  have steps : Spending demo workers plan (initial rare) (2^197) (initialFund 1) :=
    first_spending rate
  have budget : Budget demo plan eitherLabel 4096 :=
    steps.budget univ label (by decide)
      (by intro i hi f log cs run short stop hit; exact hit.1)
      (by change 1 * 2^209 ≤ 4096 * 2^197; decide +kernel)
  have eq : eitherLabel = Marked (J := Bool) (initial rare) := by
    funext log
    exact propext ⟨fun ⟨_,_,h⟩ => h.1, fun h => ⟨false,mem_univ _,h,Or.inl rfl⟩⟩
  have mass := exact_mass rare g rare_count
  rw [← eq] at mass
  refine ⟨budget.fits _,?_,mass⟩
  have pos := card_pos.mpr (show (tables Bool space).Nonempty from ⟨g,table_mem g⟩)
  rw [← mass] at pos
  exact Nat.pos_of_mul_pos_right pos

theorem within_room {n : Nat} (p : TraceEvents.Schedule Bool ι n) (g : VectorTable Bool) :
    TreeReceipt.fits (localRule.tree g) eitherLabel (TraceEvents.room p) := by
  have room : 4096 ≤ TraceEvents.room p := by
    unfold TraceEvents.room
    cases n with
    | zero =>
      exact (by decide +kernel : 4096 ≤ (54 - 0) * localPrice).trans (Nat.le_add_left _ _)
    | succ n =>
      have floor : 4096 ≤ LocalComposition.otherUnified := by decide +kernel
      have enough := floor.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
      exact (enough.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  exact Nat.le_trans (overlap g).1 (Nat.mul_le_mul_right _ room)
end Probe

#print axioms Flow.sum
#print axioms Pays.union
#print axioms Flow.tally_le
#print axioms tally_split
#print axioms Flow.fits
#print axioms Budget.fits
#print axioms shared
#print axioms grouped
#print axioms estimates
#print axioms prepare
#print axioms choice_rate
#print axioms Spending.flow
#print axioms Spending.budget
#print axioms lookup_count
#print axioms lookup_rate
#print axioms unused_start
#print axioms by_key
#print axioms lookup_spending
#print axioms first_spending
#print axioms first_fits
#print axioms Probe.branch
#print axioms Probe.exact_count
#print axioms Probe.pass_count
#print axioms Probe.first_probe
#print axioms Probe.rejected
#print axioms Probe.rare_count
#print axioms Probe.rechecked
#print axioms Probe.both
#print axioms Probe.overlap
#print axioms Probe.within_room
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ResidualBudget
end
