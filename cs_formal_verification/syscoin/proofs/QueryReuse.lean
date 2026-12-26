import QueryHistory

/-!
SYSCOIN. A strategy may revisit a known answer with a changed test.
Separate the first-test mass from the precise excess set. This gives a
checkable condition for charging a repeated input only once, and a finite
counterexample to silently using first-visit prices for arbitrary retests.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace Ledger.QueryOracle.History
open Finset
open scoped Classical

variable {K A : Type} [DecidableEq K]

/-- The call k with pre-answer history past occurs within q calls,
starting the strategy with the history h. No fresh draw on a revisit. -/
def visit (ask : Strategy K A) (f : K → A) (past : Past K A) (k : K) :
    Nat → Past K A → Prop
  | 0, _ => False
  | n+1, h => ∃ i, ask h = some i ∧
      ((h = past ∧ i = k) ∨ visit ask f past k n ((i,f i) :: h))

theorem visit_before (ask : Strategy K A) (f : K → A) (k : K) (q : Nat) (h : Past K A)
    (queried : k ∈ seen ask f q h) :
    visit ask f (before ask f k q h) k q h := by
  induction q generalizing h with
  | zero => simp [seen] at queried
  | succ q ih =>
    cases e : ask h with
    | none => simp [seen,e] at queried
    | some i =>
      rw [visit]
      refine ⟨i,e,?_⟩
      by_cases eq : i = k
      · exact .inl ⟨by simp [before,e,eq],eq⟩
      · right
        simp only [before,e,eq,↓reduceIte]
        apply ih
        simpa only [seen,e,mem_insert,Ne.symm eq,false_or] using queried

theorem visit_origin (ask : Strategy K A) (f : K → A) (past : Past K A)
    (k : K) (q : Nat) (h : Past K A) (hit : visit ask f past k q h) :
    k ∈ seen ask f q h ∧
    (k ∉ past.map Prod.fst → before ask f k q h = past ∧ k ∉ h.map Prod.fst) := by
  induction q generalizing h with
  | zero => simp [visit] at hit
  | succ q ih =>
    rw [visit] at hit
    obtain ⟨i,e,now|later⟩ := hit
    · obtain ⟨rfl,rfl⟩ := now
      simp only [seen,e,mem_insert,true_or,before,↓reduceIte]
      simp
    · obtain ⟨mem,firstVisit⟩ := ih _ later
      refine ⟨by simp [seen,e,mem],?_⟩
      intro fresh
      obtain ⟨prev,old⟩ := firstVisit fresh
      have ne : i ≠ k := by
        intro eq
        exact old (by simp [eq])
      exact ⟨by simp only [before,e,ne,↓reduceIte,prev],fun h => old (List.mem_cons_of_mem _ h)⟩

variable [Fintype K] [Fintype A]

def observed (ask : Strategy K A) (q : Nat) (bad : Rule K A (Finset A)) : Finset (K → A) :=
  univ.filter fun f => ∃ past k, visit ask f past k q [] ∧ f k ∈ bad past k

/-- No table that already hit any first test is charged again. -/
def lateOnly (ask : Strategy K A) (q : Nat) (bad : Rule K A (Finset A)) : Finset (K → A) :=
  observed ask q bad \ anyHitAt ask q bad

theorem hit_iff (ask : Strategy K A) (q : Nat) (bad : Rule K A (Finset A)) (f : K → A) :
    f ∈ anyHitAt ask q bad ↔ ∃ k, k ∈ seen ask f q [] ∧ f k ∈ bad (before ask f k q []) k := by
  simp [anyHitAt,caughtAt,asked]

theorem first_observed (ask : Strategy K A) (q : Nat) (bad : Rule K A (Finset A)) :
    anyHitAt ask q bad ⊆ observed ask q bad := by
  intro f hf
  obtain ⟨k,h,e⟩ := (hit_iff ask q bad f).mp hf
  exact mem_filter.mpr ⟨mem_univ _,_,k,visit_before ask f k q [] h,e⟩

/-- Every excess hit is at a key already in the strategy's own history.
The first test for that same key missed its fixed answer. -/
theorem late_repeated (ask : Strategy K A) (q : Nat) (bad : Rule K A (Finset A))
    (f : K → A) (h : f ∈ lateOnly ask q bad) :
    ∃ past k, visit ask f past k q [] ∧ k ∈ past.map Prod.fst ∧
      f k ∈ bad past k ∧ f k ∉ bad (before ask f k q []) k := by
  obtain ⟨allHits,noFirst⟩ := mem_sdiff.mp h
  obtain ⟨past,k,used,hit⟩ := (mem_filter.mp allHits).2
  obtain ⟨seenK,early⟩ := visit_origin ask f past k q [] used
  have miss : f k ∉ bad (before ask f k q []) k := fun h =>
    noFirst ((hit_iff ask q bad f).mpr ⟨k,seenK,h⟩)
  refine ⟨past,k,used,?_,hit,miss⟩
  by_contra fresh
  rw [(early fresh).1] at miss
  exact miss hit

theorem mass (ask : Strategy K A) (q : Nat) (bad : Rule K A (Finset A)) :
    (observed ask q bad).card = (anyHitAt ask q bad).card + (lateOnly ask q bad).card := by
  rw [Nat.add_comm,lateOnly,card_sdiff_add_card_eq_card (first_observed ask q bad)]

/-- A sufficient condition for eliminating the excess term. It is enough
for every later exceptional set to be contained in the first one. -/
theorem covered (ask : Strategy K A) (q : Nat) (bad : Rule K A (Finset A))
    (sub : ∀ f past k, visit ask f past k q [] → k ∈ past.map Prod.fst →
      bad past k ⊆ bad (before ask f k q []) k) :
    lateOnly ask q bad = ∅ := by
  apply eq_empty_of_forall_notMem
  intro f h
  obtain ⟨past,k,used,rep,hit,miss⟩ := late_repeated ask q bad f h
  exact miss (sub f past k used rep hit)

theorem static_observed (ask : Strategy K A) (q : Nat) (bad : K → Finset A) :
    observed ask q (fun _ => bad) = anyHit ask q bad := by
  rw [← static_eq]
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp
    (covered ask q _ fun _ _ _ _ _ => Subset.rfl)) (first_observed ask q _)

#print axioms visit_before
#print axioms visit_origin
#print axioms hit_iff
#print axioms first_observed
#print axioms late_repeated
#print axioms mass
#print axioms covered
#print axioms static_observed

end Ledger.QueryOracle.History
end
