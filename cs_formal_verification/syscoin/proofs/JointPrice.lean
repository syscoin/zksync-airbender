import ChildCount

/-!
SYSCOIN. A first-visit test can inspect several digest outputs. Its cost
must cover every table pool left free on all inputs outside the prefix.
This condition lets a single strategy interleave arbitrary primitive
types and choose an entire test family from the preceding history.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ledger.QueryOracle.Joint
open Finset History Block
open scoped Classical
variable {K A : Type} [DecidableEq K] [DecidableEq A] [Fintype A]

abbrev Test (K A : Type) := Rule K A ((K → A) → Prop)

def prior (h : Past K A) : Finset K := (h.map Prod.fst).toFinset

def capture {X : Type} (pool : Finset X) (test : X → Prop) := pool.filter test

theorem captured {X : Type} {p : Finset X} {t : X → Prop} {x : X} :
    x ∈ capture p t ↔ x ∈ p ∧ t x := mem_filter

def Priced (test : Test K A) (cost : Rule K A Nat) :=
  ∀ h k (pool : Finset (K → A)), Free pool (prior h) → k ∉ prior h →
    (capture pool (test h k)).card * Fintype.card A ≤ pool.card * cost h k

omit [DecidableEq A] in
theorem either {s t : Test K A} {u v : Rule K A Nat}
    (left : Priced s u) (right : Priced t v) :
    Priced (fun h k f => s h k f ∨ t h k f) (fun h k => u h k + v h k) := by
  intro h k pool avail fresh
  let combined : Test K A := fun h k f => s h k f ∨ t h k f
  have sub : capture pool (combined h k) ⊆
      capture pool (s h k) ∪ capture pool (t h k) := by
    intro f hf
    simp only [capture,mem_filter,mem_union,combined] at hf ⊢
    exact hf.2.elim (fun x => Or.inl ⟨hf.1,x⟩) (fun x => Or.inr ⟨hf.1,x⟩)
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_union_le _ _))).trans
  rw [Nat.add_mul,Nat.mul_add]
  exact Nat.add_le_add (left h k pool avail fresh) (right h k pool avail fresh)

theorem direct (events : Rule K A (Finset A)) :
    Priced (fun h k f => f k ∈ events h k) (fun h k => (events h k).card) := by
  intro h k pool avail fresh
  let selectedEvent : Test K A := fun h k f => f k ∈ events h k
  have hm : Set.MapsTo (fun f : K → A => f k)
      ↑(capture pool (selectedEvent h k)) ↑(events h k) := fun _ hf => (captured.mp hf).2
  rw [card_eq_sum_card_fiberwise hm,sum_mul,Nat.mul_comm,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun a _ => ?_
  apply le_trans _ (selected avail fresh a).le
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro f hf
  obtain ⟨both,eq⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨(captured.mp both).1,eq⟩

theorem block {step : A → K} (inj : Function.Injective step) {k : K}
    (apart : ∀ a, step a ≠ k) {n : Nat} (bad : Finset (Fin (n+1) → A))
    (base : Nat) (price : bad.card ≤ base * Fintype.card A ^ n)
    {pool : Finset (K → A)} {known : Finset K}
    (avail : Free pool known) (fresh : k ∉ known) (pos : 0 < Fintype.card A) :
    (hits pool step k bad).card * Fintype.card A ≤
      pool.card * (base + penalty n (children step known).card) := by
  have old : (children step (insert k known)).card ≤ (children step known).card :=
    (congrArg Finset.card (root_children apart known)).le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card A ^ n from Nat.pow_pos pos)
  rw [Nat.mul_assoc,← Nat.pow_succ',Nat.mul_assoc _ (base + _),Nat.add_mul]
  exact (walk inj n bad avail fresh _ old).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right price _))

variable [Fintype K]

def incident (ask : Strategy K A) (q : Nat) (k : K) (test : Test K A) :=
  (asked ask q k).filter fun f => test (before ask f k q []) k f

def firstHits (ask : Strategy K A) (q : Nat) (test : Test K A) :=
  univ.biUnion fun k => incident ask q k test

def bill (ask : Strategy K A) (q : Nat) (cost : Rule K A Nat) (f : K → A) :=
  ∑ k ∈ seen ask f q [], cost (before ask f k q []) k

theorem membership (ask : Strategy K A) (q : Nat) (test : Test K A) (f : K → A) :
    f ∈ firstHits ask q test ↔ ∃ k, k ∈ seen ask f q [] ∧ test (before ask f k q []) k f := by
  simp [firstHits,incident,asked]

theorem bucket_price (ask : Strategy K A) (q : Nat) (k : K) {test : Test K A}
    {cost : Rule K A Nat} (paid : Priced test cost) :
    (incident ask q k test).card * Fintype.card A ≤
      ∑ f ∈ asked ask q k, cost (before ask f k q []) k := by
  let prefixOf := fun f => before ask f k q []
  let past := (asked ask q k).image prefixOf
  have hp : Set.MapsTo prefixOf ↑(asked ask q k) ↑past := fun _ hf => mem_image_of_mem _ hf
  have ht : Set.MapsTo prefixOf ↑(incident ask q k test) ↑past :=
    fun _ hf => hp (mem_filter.mp hf).1
  rw [card_eq_sum_card_fiberwise ht,sum_mul,← sum_fiberwise_of_maps_to hp]
  refine sum_le_sum fun h hh => ?_
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hh
  have fresh : k ∉ prior (prefixOf f) :=
    fun h => fresh_prefix ask f k q [] (by simp) (List.mem_toFinset.mp h)
  have price := paid _ k _ (free_bucket ask q k (prefixOf f)) fresh
  apply le_trans _ (price.trans ?_)
  · apply Nat.mul_le_mul_right
    refine card_le_card fun g hg => ?_
    obtain ⟨t,eq⟩ := mem_filter.mp hg
    obtain ⟨used,hit⟩ := mem_filter.mp t
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨used,eq⟩,eq ▸ hit⟩
  · rw [← smul_eq_mul,← sum_const]
    exact (sum_congr rfl fun g hg => congrArg (fun p => cost p k) (mem_filter.mp hg).2.symm).le

theorem accounting (ask : Strategy K A) (q : Nat) {test : Test K A}
    {cost : Rule K A Nat} (paid : Priced test cost) :
    (firstHits ask q test).card * Fintype.card A ≤ ∑ f : K → A, bill ask q cost f := by
  unfold firstHits
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  apply (sum_le_sum fun k _ => bucket_price ask q k paid).trans
  simp only [asked,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun f _ => ?_
  rw [← sum_filter]
  exact le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl)

theorem bounded (ask : Strategy K A) (q b : Nat) {test : Test K A}
    {cost : Rule K A Nat} (paid : Priced test cost)
    (budget : ∀ f, bill ask q cost f ≤ b) :
    (firstHits ask q test).card * Fintype.card A ≤ Fintype.card (K → A) * b := by
  apply (accounting ask q paid).trans
  apply (sum_le_sum (s := univ) (g := fun _ => b) (fun f _ => budget f)).trans
  rw [sum_const,smul_eq_mul,card_univ]

#print axioms captured
#print axioms either
#print axioms direct
#print axioms block
#print axioms membership
#print axioms bucket_price
#print axioms accounting
#print axioms bounded
end Ledger.QueryOracle.Joint
end
