import FreshTrials

/-!
SYSCOIN. Count finite classical oracle tables, including repeated and
discarded queries. Fix the coins of the strategy. Each oracle input has
one test, fixed before any answer is known. Returning to an input gives
the same answer and cannot change its test. This is an ideal vector
oracle. Binding these inputs and answers to the hash transcript is a
separate obligation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Ledger.QueryOracle
open Finset
open scoped Classical

variable {K A : Type} [DecidableEq K]

abbrev Strategy (K A : Type) := List (K × A) → Option K

def seen (ask : Strategy K A) (f : K → A) : Nat → List (K × A) → Finset K
  | 0, _ => ∅
  | n+1, h =>
    match ask h with
    | none => ∅
    | some i => insert i (seen ask f n ((i, f i) :: h))

theorem count (ask : Strategy K A) (f : K → A) (q : Nat) (h : List (K × A)) :
    (seen ask f q h).card ≤ q := by
  induction q generalizing h with
  | zero => simp [seen]
  | succ q ih =>
    rw [seen]
    split
    · simp
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

/-- Whether a key gets queried at all cannot depend on its own answer.
The rest of the history may change after the first such query. -/
theorem first (ask : Strategy K A) (f : K → A) (k : K) (a : A)
    (q : Nat) (h : List (K × A)) :
    k ∈ seen ask (Function.update f k a) q h ↔ k ∈ seen ask f q h := by
  induction q generalizing h with
  | zero => simp [seen]
  | succ q ih =>
    cases e : ask h with
    | none => simp [seen, e]
    | some i =>
      by_cases eq : i = k
      · subst i
        simp [seen, e]
      · simp only [seen, e, mem_insert, Function.update_of_ne eq, ih]

def exchange (k : K) : ((K → A) × A) ≃ ((K → A) × A) :=
  let flip : (K → A) × A → (K → A) × A := fun (f, x) => (Function.update f k x, f k)
  have inv : Function.Involutive flip := by
    rintro ⟨f, x⟩
    simp [flip]
  ⟨flip, flip, inv, inv⟩

def restrict (pool event : Finset A) : Finset ↥pool :=
  pool.attach.filter fun a => a.val ∈ event

theorem restrict_le (pool event : Finset A) : (restrict pool event).card ≤ event.card :=
  card_le_card_of_injOn Subtype.val
    (fun _ h => (mem_filter.mp h).2) Subtype.val_injective.injOn

variable [Fintype K] [Fintype A]

def asked (ask : Strategy K A) (q : Nat) (k : K) : Finset (K → A) :=
  univ.filter fun f => k ∈ seen ask f q []

def caught (ask : Strategy K A) (q : Nat) (k : K) (bad : Finset A) : Finset (K → A) :=
  (asked ask q k).filter fun f => f k ∈ bad

theorem factor (ask : Strategy K A) (q : Nat) (k : K) (bad : Finset A) :
    (caught ask q k bad).card * Fintype.card A = (asked ask q k).card * bad.card := by
  rw [← card_univ, ← card_product, ← card_product]
  apply card_equiv (exchange k)
  rintro ⟨f, a⟩
  simp [exchange, caught, asked, first]

def anyHit (ask : Strategy K A) (q : Nat) (bad : K → Finset A) : Finset (K → A) :=
  univ.biUnion fun k => caught ask q k (bad k)

/-- The sum on the right is over actual distinct requests on each table,
including answers the strategy discarded. -/
theorem accounting (ask : Strategy K A) (q : Nat) (bad : K → Finset A)
    (cost : K → Nat) (d : Nat) (hA : 0 < Fintype.card A)
    (priced : ∀ k, (bad k).card * d ≤ cost k * Fintype.card A) :
    (anyHit ask q bad).card * d ≤
      ∑ f : K → A, ∑ k ∈ seen ask f q [], cost k := by
  have single (k : K) : (caught ask q k (bad k)).card * d ≤ (asked ask q k).card * cost k := by
    apply Nat.le_of_mul_le_mul_right _ hA
    rw [Nat.mul_right_comm, factor, Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (priced k)
  calc
    _ ≤ (∑ k, (caught ask q k (bad k)).card) * d :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ ∑ k, (asked ask q k).card * cost k := by
      rw [sum_mul]
      exact sum_le_sum fun k _ => single k
    _ = ∑ k, ∑ f : K → A, if k ∈ seen ask f q [] then cost k else 0 := by
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [← sum_filter]
      congr 1
      ext k
      simp

theorem bounded (ask : Strategy K A) (q : Nat) (bad : K → Finset A)
    (cost : K → Nat) (d b : Nat) (hA : 0 < Fintype.card A)
    (priced : ∀ k, (bad k).card * d ≤ cost k * Fintype.card A)
    (budget : ∀ f, ∑ k ∈ seen ask f q [], cost k ≤ b) :
    (anyHit ask q bad).card * d ≤ b * Fintype.card (K → A) := by
  apply (accounting ask q bad cost d hA priced).trans
  apply (sum_le_sum (s := univ) (g := fun _ => b) (fun f _ => budget f)).trans
  rw [sum_const, smul_eq_mul, card_univ, Nat.mul_comm]

open FreshTrials
variable {M : Type} {space : Finset M}

attribute [local irreducible] draws

abbrev Answer {M : Type} (s : Finset M) := ↥(draws s)
def exceptional (c : Choice space) : Finset (Answer space) :=
  restrict (draws space) (hits c)

theorem answer_cost (c : Choice space) :
    (exceptional c).card * 2^209 ≤ price c * Fintype.card (Answer space) := by
  rw [Fintype.card_coe]
  exact (Nat.mul_le_mul_right _ (restrict_le _ _)).trans (priced c)

/-- A resource bound on the number of distinct oracle entries. The
query strategy may revisit existing entries and can stop at any time. -/
theorem distinct (ask : Strategy K (Answer space)) (tests : K → Choice space)
    (q r : Nat) (hD : (draws space).Nonempty)
    (resources : ∀ f, (seen ask f q []).card ≤ r) :
    (anyHit ask q (exceptional ∘ tests)).card * 2^209 ≤
      r * FreshTrials.peak * Fintype.card (K → Answer space) := by
  have pos : 0 < Fintype.card (Answer space) := by
    rw [Fintype.card_coe]
    exact card_pos.mpr hD
  apply bounded ask q _ (price ∘ tests) _ _ pos (fun k => answer_cost (tests k))
  intro f
  calc
    _ ≤ ∑ _k ∈ seen ask f q [], FreshTrials.peak := sum_le_sum fun k _ => FreshTrials.ceiling (tests k)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (resources f)

/-- Count all queries, including final verification. Using a smaller
resource bound requires a proof about the distinct inputs. -/
theorem calls (ask : Strategy K (Answer space)) (tests : K → Choice space)
    (q : Nat) (hD : (draws space).Nonempty) :
    (anyHit ask q (exceptional ∘ tests)).card * 2^209 ≤
      q * 25433366102802432 * Fintype.card (K → Answer space) := by
  rw [← FreshTrials.prices.1]
  exact distinct ask tests q q hD fun f => count ask f q []

#print axioms count
#print axioms first
#print axioms factor
#print axioms accounting
#print axioms bounded
#print axioms answer_cost
#print axioms distinct
#print axioms calls
end Ledger.QueryOracle
end
