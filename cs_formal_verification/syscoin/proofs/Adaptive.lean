import Gkr
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
SYSCOIN: Count complete transcripts in the ideal experiment. The next
exceptional set depends on all earlier draws (most recent first). Once a
draw is exceptional the entire suffix counts, so a transcript counts at
most once. There is no independence assumption on the events.
-/

set_option autoImplicit false

namespace NativeSampler
open Finset

variable {A : Type} [DecidableEq A]

def affected (draws : Finset A) (rule : List A → Finset A) : Nat → List A → Nat
  | 0, _ => 0
  | n + 1, past =>
    ∑ x ∈ draws, if x ∈ rule past then draws.card ^ n else affected draws rule n (x :: past)

theorem adaptive (draws : Finset A) (rule : List A → Finset A) (b : Nat)
    (small : ∀ history, (rule history).card ≤ b)
    (n : Nat) (past : List A) :
    affected draws rule n past * draws.card ≤ n * b * draws.card ^ n := by
  induction n generalizing past with
  | zero => simp [affected]
  | succ n ih =>
    have sub : (draws.filter fun x => x ∈ rule past) ⊆ rule past :=
      fun x hx => (mem_filter.mp hx).2
    have cover : (draws.filter fun x => x ∈ rule past).card ≤ b :=
      (card_le_card sub).trans (small past)
    rw [affected, sum_mul]
    calc
      _ ≤ ∑ x ∈ draws, ((if x ∈ rule past then draws.card ^ n * draws.card else 0) +
            n * b * draws.card ^ n) := by
          refine sum_le_sum fun x _ => ?_
          by_cases h : x ∈ rule past
          · simp only [ite_eq_left h, Nat.le_add_right]
          · simpa only [ite_eq_right h, zero_add] using ih (x :: past)
      _ = (draws.filter fun x => x ∈ rule past).card * (draws.card ^ n * draws.card)
              + draws.card * (n * b * draws.card ^ n) := by
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const]
          simp only [smul_eq_mul]
      _ ≤ b * (draws.card ^ n * draws.card) + draws.card * (n * b * draws.card ^ n) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ cover) (Nat.le_refl _)
      _ = (n+1) * b * draws.card ^ (n+1) := by rw [pow_succ]; ring

abbrev Draw (n : Nat) := Fin 6 → Fin n
def words {n : Nat} (x : Draw n) : List Nat := List.ofFn fun i => (x i).val
theorem words_injective (n : Nat) : Function.Injective (@words n) := by
  intro x y h
  funext i
  exact Fin.ext (congrFun (List.ofFn_injective h) i)

noncomputable def support (n : Nat) := (univ : Finset (Draw n)).image words

theorem size (n : Nat) : (support n).card = n ^ 6 := by
  rw [support, card_image_of_injective _ (words_injective n), card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]

theorem valid {n : Nat} {xs : List Nat} (h : xs ∈ support n) :
    xs.length = 6 ∧ ∀ x ∈ xs, x < n := by
  unfold support at h
  rcases mem_image.mp h with ⟨y, _, rfl⟩
  refine ⟨List.length_ofFn, ?_⟩
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
  exact (y i).isLt

attribute [local irreducible] support

variable {K : Type} [CommRing K] [IsDomain K]

noncomputable def exceptional (e : Encoding K) (s : Option (Discrepancy K)) :
    Finset (List Nat) := by
  classical
  exact match s with
  | none => ∅
  | some d => (support limit).filter fun xs => d.zeroAt (e.point xs)

theorem small_exceptional (e : Encoding K) (s : Option (Discrepancy K)) :
    (exceptional e s).card ≤ 729 * 4 := by
  classical
  cases s with
  | none => simp [exceptional]
  | some d =>
    let hit := (support limit).filter fun xs => d.zeroAt (e.point xs)
    have included : ∀ x ∈ hit.toList, x ∈ support limit ∧ d.zeroAt (e.point x) := by
      simp only [hit, mem_toList, mem_filter]
      exact fun _ hx => hx
    have h := d.weighted_round e hit.toList hit.nodup_toList
      (fun x hx => (valid (included x hx).1).1)
      (fun x hx => (valid (included x hx).1).2)
      (fun x hx => (included x hx).2)
    simpa only [length_toList, exceptional, hit] using h

/-- A stopped or inactive history returns none. Every active history must
supply a discrepancy before the next draw. -/
theorem gkr_count (e : Encoding K) (next : List (List Nat) → Option (Discrepancy K))
    (n : Nat) :
    affected (support limit) (fun past => exceptional e (next past)) n [] * 2^192 ≤
      n * (729 * 4) * (2^192)^n := by
  have h := adaptive (support limit) (fun past => exceptional e (next past))
    (729 * 4) (fun past => small_exceptional e (next past)) n []
  rw [size, ext6_scale] at h
  exact h

#print axioms adaptive
#print axioms words_injective
#print axioms size
#print axioms valid
#print axioms small_exceptional
#print axioms gkr_count
end NativeSampler
