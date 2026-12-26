import LookupBivariate
import LookupClearing
import LookupWork

/-!
SYSCOIN. Price agreement of fixed signed lookup fractions at regular
challenge pairs. The work factor here applies to one fresh trial, including
its work check. Poles and correctness of the fraction list are separate.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.LookupWork
open Finset Polynomial LookupClearing
open scoped Classical

variable {K : Type} [Field K]

attribute [local irreducible] domain support

def agrees (e : Encoding K) (xs : List (K × K[X])) :=
  domain.filter fun p =>
    let α := e.point p.1
    let γ := e.point p.2
    (∀ t ∈ xs, eval α t.2 + γ ≠ 0) ∧ (xs.map fun t => t.1 / (eval α t.2 + γ)).sum = 0

theorem eval_pair (α γ : K) (P : K[X][X]) :
    (P.map (evalRingHom α)).eval γ = eval α (eval (C γ) P) := by
  simpa using (Polynomial.eval_map_apply (p := P) (evalRingHom α) (C γ))

theorem agrees_subset (e : Encoding K) (xs : List (K × K[X])) :
    agrees e xs ⊆ vanishingPairs e (numerator xs) := by
  intro p hp
  unfold agrees at hp
  have ro := mem_filter.mp hp
  dsimp only at ro
  obtain ⟨hd, regular, eq⟩ := ro
  unfold vanishingPairs
  apply mem_filter.mpr
  unfold domain at hd
  refine ⟨hd, ?_⟩
  rw [eval_pair]
  exact (numerator_zero_iff xs _ _ regular).mpr eq

attribute [local irreducible] agrees vanishingPairs

structure Fixed (k : Ledger.Kind) (xs : List (K × K[X])) : Prop where
  nonzero : numerator xs ≠ 0
  bounded : ∃ w, 1 ≤ w ∧ (∀ t ∈ xs, t.2.natDegree < w) ∧
    xs.length * w ≤ (Ledger.table .ff09 k).lookup

theorem count (e : Encoding K) {k : Ledger.Kind} {xs : List (K × K[X])}
    (fixed : Fixed k xs) :
    (agrees e xs).card ≤ (Ledger.table .ff09 k).lookup * 729 * 2^192 := by
  obtain ⟨w,hw,width,cost⟩ := fixed.bounded
  exact (card_le_card (agrees_subset e xs)).trans (bivariate_count e (numerator xs)
    _ fixed.nonzero (fun i h => (numerator_degree xs hw width i h).trans cost))

theorem work_limit (k : Ledger.Kind) : (Ledger.table .ff09 k).work ≤ 17 := by
  cases k <;> decide

def charge (k : Ledger.Kind) :=
  let r := Ledger.table .ff09 k
  weight r.lookup r.work

theorem bounded (e : Encoding K) {k : Ledger.Kind} {xs : List (K × K[X])}
    (fixed : Fixed k xs) :
    (trials (Ledger.table .ff09 k).work (agrees e xs)).card * 2^209 ≤ charge k * all.card :=
  per_trial (work_limit k) _ (count e fixed)

theorem adaptive_bound (e : Encoding K) (k : Ledger.Kind)
    (fractions : List (Nat × Pair) → List (K × K[X]))
    (fixed : ∀ past, Fixed k (fractions past)) (n : Nat) (h : List (Nat × Pair)) :
    affected all (fun past => trials (Ledger.table .ff09 k).work (agrees e (fractions past))) n h *
      2^209 ≤ n * charge k * all.card ^ n :=
  attempts (work_limit k) _ (fun past => count e (fixed past)) n h

theorem charged_once (k : Ledger.Kind) :
    Ledger.cost .ff09 k =
    Ledger.whir (Ledger.table .ff09 k).floors +
      729 * (Ledger.table .ff09 k).layer * 2^17 + charge k := by
  unfold Ledger.cost charge weight
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

#print axioms eval_pair
#print axioms agrees_subset
#print axioms count
#print axioms work_limit
#print axioms bounded
#print axioms adaptive_bound
#print axioms charged_once
end NativeSampler.LookupWork
end
