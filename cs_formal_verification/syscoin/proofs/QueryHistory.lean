import QueryOracle

/-!
SYSCOIN. A test chosen at the first visit to an oracle input may depend on
the entire preceding history, including earlier repeated or discarded calls.
The coins of the strategy are fixed. Only the *first* test for each input
is charged here. Repeated tests require coverage by that first event, or
a separate loss. The oracle is an ideal finite table.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace Ledger.QueryOracle.History
open Finset
open scoped Classical

variable {K A : Type} [DecidableEq K]

abbrev Past (K A : Type) := List (K × A)
abbrev Rule (K A X : Type) := Past K A → K → X

/-- Most recent first. An unqueried input yields the final prefix and
never incurs a charge. The current answer is deliberately absent. -/
def before (ask : Strategy K A) (f : K → A) (k : K) : Nat → Past K A → Past K A
  | 0, h => h
  | n+1, h =>
    match ask h with
    | none => h
    | some i => if i = k then h else before ask f k n ((i, f i) :: h)

/-- Changing only the answer for k cannot change its first test, even
when the strategy takes an entirely different path after querying k. -/
theorem before_update (ask : Strategy K A) (f : K → A) (k : K) (a : A)
    (q : Nat) (h : Past K A) :
    before ask (Function.update f k a) k q h = before ask f k q h := by
  induction q generalizing h with
  | zero => rfl
  | succ q ih =>
    cases e : ask h with
    | none => simp [before,e]
    | some i =>
      by_cases eq : i = k
      · simp [before,e,eq]
      · simp only [before,e,eq, ↓reduceIte, Function.update_of_ne eq,ih]

theorem fresh_prefix (ask : Strategy K A) (f : K → A) (k : K)
    (q : Nat) (h : Past K A) (fresh : k ∉ h.map Prod.fst) :
    k ∉ (before ask f k q h).map Prod.fst := by
  induction q generalizing h with
  | zero => exact fresh
  | succ q ih =>
    cases e : ask h with
    | none => simpa only [before,e] using fresh
    | some i =>
      by_cases eq : i = k
      · simpa only [before,e,eq,↓reduceIte] using fresh
      · simp only [before,e,eq,↓reduceIte]
        exact ih _ (by simp [Ne.symm eq, fresh])

theorem chosen (ask : Strategy K A) (f : K → A) (k : K)
    (q : Nat) (h : Past K A) (hit : k ∈ seen ask f q h) :
    ask (before ask f k q h) = some k := by
  induction q generalizing h with
  | zero => simp [seen] at hit
  | succ q ih =>
    cases e : ask h with
    | none => simp [seen,e] at hit
    | some i =>
      by_cases eq : i = k
      · simp only [before,e,eq,↓reduceIte]
      · simp only [before,e,eq,↓reduceIte]
        apply ih
        simpa only [seen,e,mem_insert,Ne.symm eq,false_or] using hit

variable [Fintype K] [Fintype A]

def caughtAt (ask : Strategy K A) (q : Nat) (k : K) (bad : Rule K A (Finset A)) :
    Finset (K → A) :=
  (asked ask q k).filter fun f => f k ∈ bad (before ask f k q []) k

def anyHitAt (ask : Strategy K A) (q : Nat) (bad : Rule K A (Finset A)) : Finset (K → A) :=
  univ.biUnion fun k => caughtAt ask q k bad

theorem static_eq (ask : Strategy K A) (q : Nat) (bad : K → Finset A) :
    anyHitAt ask q (fun _ => bad) = anyHit ask q bad := rfl

/-- Exact first-visit mass. Swap one coordinate with a separate draw.
The factor can vary with f, so one cannot take it outside the sum. -/
theorem factor_at (ask : Strategy K A) (q : Nat) (k : K) (bad : Rule K A (Finset A)) :
    (caughtAt ask q k bad).card * Fintype.card A =
      ∑ f ∈ asked ask q k, (bad (before ask f k q []) k).card := by
  rw [← card_univ, ← card_product]
  let s := (asked ask q k ×ˢ (univ : Finset A)).filter
    fun x => x.2 ∈ bad (before ask x.1 k q []) k
  calc
    _ = s.card := by
      apply card_equiv (exchange k)
      rintro ⟨f,a⟩
      simp [s,exchange,caughtAt,asked,first,before_update]
    _ = _ := by
      unfold s
      rw [card_filter, sum_product]
      refine sum_congr rfl fun f _ => ?_
      rw [sum_boole]
      simp

/-- Only reachable first histories require a valid conditional price. -/
theorem accounting_at (ask : Strategy K A) (q : Nat) (bad : Rule K A (Finset A))
    (cost : Rule K A Nat) (d : Nat) (pos : 0 < Fintype.card A)
    (priced : ∀ f k, k ∈ seen ask f q [] →
      (bad (before ask f k q []) k).card * d ≤ cost (before ask f k q []) k * Fintype.card A) :
    (anyHitAt ask q bad).card * d ≤
      ∑ f : K → A, ∑ k ∈ seen ask f q [], cost (before ask f k q []) k := by
  have single (k : K) : (caughtAt ask q k bad).card * d ≤
      ∑ f ∈ asked ask q k, cost (before ask f k q []) k := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_right_comm, factor_at, sum_mul, sum_mul]
    exact sum_le_sum fun f h => priced f k (mem_filter.mp h).2
  calc
    _ ≤ (∑ k, (caughtAt ask q k bad).card) * d :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ ∑ k, ∑ f ∈ asked ask q k, cost (before ask f k q []) k := by
      rw [sum_mul]
      exact sum_le_sum fun k _ => single k
    _ = _ := by
      simp only [asked,sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [← sum_filter]
      congr 1
      ext k
      simp

theorem bounded_at (ask : Strategy K A) (q : Nat) (bad : Rule K A (Finset A))
    (cost : Rule K A Nat) (d b : Nat) (pos : 0 < Fintype.card A)
    (priced : ∀ f k, k ∈ seen ask f q [] →
      (bad (before ask f k q []) k).card * d ≤ cost (before ask f k q []) k * Fintype.card A)
    (budget : ∀ f, ∑ k ∈ seen ask f q [], cost (before ask f k q []) k ≤ b) :
    (anyHitAt ask q bad).card * d ≤ b * Fintype.card (K → A) := by
  apply (accounting_at ask q bad cost d pos priced).trans
  apply (sum_le_sum (s := univ) (g := fun _ => b) (fun f _ => budget f)).trans
  rw [sum_const,smul_eq_mul,card_univ,Nat.mul_comm]

open FreshTrials
variable {M : Type} {space : Finset M}

attribute [local irreducible] draws

abbrev Tests (K : Type) {M : Type} (s : Finset M) := Rule K (Answer s) (Choice s)

def faults (tests : Tests K space) : Rule K (Answer space) (Finset (Answer space)) :=
  fun h k => exceptional (tests h k)

/-- Bound the count of first-visit hits using the actual distinct inputs.
The history used by different tests can have different lengths and contents. -/
theorem distinct_at (ask : Strategy K (Answer space)) (tests : Tests K space)
    (q r : Nat) (hD : (draws space).Nonempty)
    (resources : ∀ f, (seen ask f q []).card ≤ r) :
    (anyHitAt ask q (faults tests)).card * 2^209 ≤
      r * FreshTrials.peak * Fintype.card (K → Answer space) := by
  have pos : 0 < Fintype.card (Answer space) := by
    rw [Fintype.card_coe]
    exact card_pos.mpr hD
  apply bounded_at ask q _ (fun h k => price (tests h k)) _ _ pos
    (fun f k _ => answer_cost (tests (before ask f k q []) k))
  intro f
  calc
    _ ≤ ∑ _k ∈ seen ask f q [], FreshTrials.peak :=
      sum_le_sum fun k _ => FreshTrials.ceiling (tests _ k)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (resources f)

theorem calls_at (ask : Strategy K (Answer space)) (tests : Tests K space)
    (q : Nat) (hD : (draws space).Nonempty) :
    (anyHitAt ask q (faults tests)).card * 2^209 ≤
      q * 25433366102802432 * Fintype.card (K → Answer space) := by
  rw [← FreshTrials.prices.1]
  exact distinct_at ask tests q q hD fun f => count ask f q []

#print axioms bounded_at
#print axioms distinct_at
#print axioms calls_at
#print axioms before_update
#print axioms fresh_prefix
#print axioms chosen
#print axioms static_eq
#print axioms factor_at
#print axioms accounting_at
end Ledger.QueryOracle.History
end
