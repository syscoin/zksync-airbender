import QueryHistory

/-!
SYSCOIN. Two consecutive outputs in a single finite oracle table. The
root is queried adaptively, and its first answer selects the next input.
There is no independent second oracle. A pair with a prequeried child is
excluded from this exchange and charged separately.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace Ledger.QueryOracle.History.Chain
open Finset
open scoped Classical

variable {K A : Type} [DecidableEq K]

theorem stays (ask : Strategy K A) (f : K → A) (k : K) (q : Nat)
    (h : Past K A) : h.map Prod.fst ⊆ (before ask f k q h).map Prod.fst := by
  induction q generalizing h with
  | zero => exact List.Subset.refl _
  | succ q ih =>
    cases e : ask h with
    | none => simp [before,e]
    | some i =>
      by_cases eq : i = k
      · simp [before,e,eq]
      · simp only [before,e,eq,↓reduceIte]
        exact fun _ mem => ih _ (List.mem_cons_of_mem _ mem)

/-- If both tables answer all prior requests identically, they reach k
with exactly the same prior requests, including repetitions. -/
theorem follows (ask : Strategy K A) (f g : K → A) (k : K) (q : Nat)
    (h : Past K A) (hit : k ∈ seen ask f q h)
    (same : ∀ i ∈ (before ask f k q h).map Prod.fst, g i = f i) :
    k ∈ seen ask g q h ∧ before ask g k q h = before ask f k q h := by
  induction q generalizing h with
  | zero => simp [seen] at hit
  | succ q ih =>
    cases e : ask h with
    | none => simp [seen,e] at hit
    | some i =>
      by_cases eq : i = k
      · simp [seen,before,e,eq]
      · simp only [before,e,eq,↓reduceIte] at same
        have agree : g i = f i := same i
          (stays ask f k q ((i,f i) :: h) (by simp))
        have next := ih _ (by simpa only [seen,e,mem_insert,Ne.symm eq,false_or] using hit) same
        simpa only [seen,e,before,mem_insert,Ne.symm eq,false_or,eq,↓reduceIte,agree]

theorem prior_seen (ask : Strategy K A) (f : K → A) (k : K) (q : Nat)
    (h : Past K A) {i : K} (mem : i ∈ (before ask f k q h).map Prod.fst) :
    i ∈ seen ask f q h ∨ i ∈ h.map Prod.fst := by
  induction q generalizing h with
  | zero => exact .inr mem
  | succ q ih =>
    cases e : ask h with
    | none => exact .inr (by simpa only [before,e] using mem)
    | some j =>
      by_cases eq : j = k
      · exact .inr (by simpa only [before,e,eq,↓reduceIte] using mem)
      · simp only [before,e,eq,↓reduceIte] at mem
        rcases ih _ mem with next|old
        · left
          simp [seen,e,next]
        · simp only [List.map_cons,List.mem_cons] at old
          simp only [seen,e,mem_insert]
          tauto

/-- Swap a fixed root coordinate, then swap the child selected by
the displaced root answer. Each individual swap is an involution. -/
def mix (k : K) (child : A → K) : ((K → A) × A × A) ≃ ((K → A) × A × A) :=
  let one : ((K → A) × A × A) → ((K → A) × A × A) :=
    fun (f,a,b) => (Function.update f k a,f k,b)
  let two : ((K → A) × A × A) → ((K → A) × A × A) :=
    fun (f,a,b) => (Function.update f (child a) b,a,f (child a))
  have i₁ : Function.Involutive one := by
    rintro ⟨f,a,b⟩
    simp [one]
  have i₂ : Function.Involutive two := by
    rintro ⟨f,a,b⟩
    simp [two]
  Equiv.trans ⟨one,one,i₁,i₁⟩ ⟨two,two,i₂,i₂⟩

variable [Fintype K] [Fintype A]

def clean (ask : Strategy K A) (q : Nat) (k : K)
    (bad : Rule K A (Finset (A × A))) (child : A → K) : Finset (K → A) :=
  (asked ask q k).filter fun f =>
    child (f k) ≠ k ∧ child (f k) ∉ (before ask f k q []).map Prod.fst ∧
    (f k, f (child (f k))) ∈ bad (before ask f k q []) k

/-- Upper bound for the pair seen at a fresh child. The strategy need
not actually request the second word. Any query of k incurs the full
pair price, even when it was discarded or failed the work gate. -/
theorem pair_mass (ask : Strategy K A) (q : Nat) (k : K)
    (bad : Rule K A (Finset (A × A))) (child : A → K) :
    (clean ask q k bad child).card * (Fintype.card A * Fintype.card A) ≤
      ∑ f ∈ asked ask q k, (bad (before ask f k q []) k).card := by
  let s := (asked ask q k ×ˢ (univ : Finset (A × A))).filter
    fun x => x.2 ∈ bad (before ask x.1 k q []) k
  rw [← Fintype.card_prod,← card_univ, ← card_product]
  calc
    _ ≤ s.card := by
      refine card_le_card_of_injOn (mix k child) ?_ (mix k child).injective.injOn
      rintro ⟨f,a,b⟩ hx
      obtain ⟨queried,ne,fresh,hit⟩ := mem_filter.mp (mem_product.mp hx).1
      let g := Function.update (Function.update f k a) (child (f k)) b
      have eq : ∀ i ∈ (before ask f k q []).map Prod.fst, g i = f i := by
        intro i hi
        have old : i ≠ k := fun h => fresh_prefix ask f k q [] (by simp) (h ▸ hi)
        have new : i ≠ child (f k) := fun h => fresh (h ▸ hi)
        simp only [g, Function.update_of_ne new,Function.update_of_ne old]
      obtain ⟨again,same⟩ := follows ask f g k q [] (mem_filter.mp queried).2 eq
      change (g,f k,Function.update f k a (child (f k))) ∈ s
      simp only [s,mem_filter,mem_product,asked,mem_univ,true_and,and_true,
        again,same,Function.update_of_ne ne]
      exact hit
    _ = _ := by
      unfold s
      rw [card_filter,sum_product]
      refine sum_congr rfl fun f _ => ?_
      rw [sum_boole]
      simp

#print axioms stays
#print axioms follows
#print axioms prior_seen
#print axioms mix
#print axioms pair_mass
end Ledger.QueryOracle.History.Chain
end
