import OracleChain

/-!
SYSCOIN. Charge each observed root, even without a subsequent child
request. The additional loss is the number of earlier distinct possible
child inputs divided by the answer-space size. This counts prequeries
and cross-trial reuse in the same table.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace Ledger.QueryOracle.History.Chain
open Finset
open scoped Classical

variable {K A : Type} [DecidableEq K] [Fintype K] [Fintype A]

def prior (child : A → K) (h : Past K A) : Finset A :=
  univ.filter fun a => child a ∈ h.map Prod.fst

def triggered (ask : Strategy K A) (q : Nat) (k : K)
    (bad : Rule K A (Finset (A × A))) (child : A → K) : Finset (K → A) :=
  (asked ask q k).filter fun f =>
    (f k, f (child (f k))) ∈ bad (before ask f k q []) k

def exposure (ask : Strategy K A) (q : Nat) (roots : Finset K)
    (bad : Rule K A (Finset (A × A))) (child : A → K) : Finset (K → A) :=
  roots.biUnion fun k => triggered ask q k bad child

theorem at_root {ask : Strategy K A} {q : Nat} {roots : Finset K}
    {bad : Rule K A (Finset (A × A))} {child : A → K} {k : K} {f : K → A}
    (h : k ∈ roots) (hit : f ∈ triggered ask q k bad child) :
    f ∈ exposure ask q roots bad child :=
  mem_biUnion.mpr ⟨k,h,hit⟩

theorem trial (ask : Strategy K A) (q : Nat) (k : K)
    (bad : Rule K A (Finset (A × A))) (child : A → K)
    (cost : Rule K A Nat) (pos : 0 < Fintype.card A) (apart : ∀ a, child a ≠ k)
    (prices : ∀ f, k ∈ seen ask f q [] →
      (bad (before ask f k q []) k).card ≤
        cost (before ask f k q []) k * Fintype.card A) :
    (triggered ask q k bad child).card * Fintype.card A ≤
      ∑ f ∈ asked ask q k,
        (cost (before ask f k q []) k + (prior child (before ask f k q [])).card) := by
  let risk : Rule K A (Finset A) := fun h _ => prior child h
  have cover : triggered ask q k bad child ⊆ clean ask q k bad child ∪ caughtAt ask q k risk := by
    intro f hit
    obtain ⟨used,ok⟩ := mem_filter.mp hit
    by_cases seenChild : child (f k) ∈ (before ask f k q []).map Prod.fst
    · exact mem_union_right _ (mem_filter.mpr ⟨used,mem_filter.mpr ⟨mem_univ _,seenChild⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨used,apart _,seenChild,ok⟩)
  apply (Nat.mul_le_mul_right _ ((card_le_card cover).trans (card_union_le _ _))).trans
  rw [Nat.add_mul,sum_add_distrib]
  refine Nat.add_le_add ?_ (le_of_eq (factor_at ask q k risk))
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc,sum_mul]
  exact (pair_mass ask q k bad child).trans
    (sum_le_sum fun f h => prices f (mem_filter.mp h).2)

theorem weighted (ask : Strategy K A) (q : Nat) (roots : Finset K)
    (bad : Rule K A (Finset (A × A))) (child : A → K)
    (cost : Rule K A Nat) (pos : 0 < Fintype.card A) (apart : ∀ a, child a ∉ roots)
    (prices : ∀ f k, k ∈ roots → k ∈ seen ask f q [] →
      (bad (before ask f k q []) k).card ≤
        cost (before ask f k q []) k * Fintype.card A) :
    (exposure ask q roots bad child).card * Fintype.card A ≤
      ∑ f, ∑ k ∈ roots ∩ seen ask f q [],
        (cost (before ask f k q []) k + (prior child (before ask f k q [])).card) := by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ k ∈ roots, ∑ f ∈ asked ask q k,
          (cost (before ask f k q []) k + (prior child (before ask f k q [])).card) := by
      refine sum_le_sum fun k hk =>
        trial ask q k bad child cost pos (fun a e => apart a (e.symm ▸ hk)) ?_
      exact fun f => prices f k hk
    _ = _ := by
      simp only [asked,sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [← sum_filter]
      congr 1

omit [Fintype K] in
theorem old_bound (ask : Strategy K A) (q : Nat) (roots : Finset K) (child : A → K)
    (apart : ∀ a, child a ∉ roots) (inject : Function.Injective child)
    (f : K → A) (k : K) :
    (prior child (before ask f k q [])).card ≤ (seen ask f q [] \ roots).card := by
  refine card_le_card_of_injOn child ?_ inject.injOn
  intro a ha
  refine mem_sdiff.mpr ⟨?_,apart a⟩
  simpa using prior_seen ask f k q [] (mem_filter.mp ha).2

/-- The earlier-child penalty is at most R times C per table, where
R and C count disjoint sets of distinct keys. This includes queries from
the final verifier whenever they are part of the strategy. -/
theorem resources (ask : Strategy K A) (q : Nat) (roots : Finset K)
    (bad : Rule K A (Finset (A × A))) (child : A → K)
    (cost : Rule K A Nat) (pos : 0 < Fintype.card A) (apart : ∀ a, child a ∉ roots)
    (inject : Function.Injective child)
    (prices : ∀ f k, k ∈ roots → k ∈ seen ask f q [] →
      (bad (before ask f k q []) k).card ≤
        cost (before ask f k q []) k * Fintype.card A)
    (b : Nat) (budget : ∀ f, (∑ k ∈ roots ∩ seen ask f q [], cost (before ask f k q []) k) +
      (roots ∩ seen ask f q []).card * (seen ask f q [] \ roots).card ≤ b) :
    (exposure ask q roots bad child).card * Fintype.card A ≤ b * Fintype.card (K → A) := by
  apply (weighted ask q roots bad child cost pos apart prices).trans
  have tot (f : K → A) :
      ∑ k ∈ roots ∩ seen ask f q [],
        (cost (before ask f k q []) k + (prior child (before ask f k q [])).card) ≤ b := by
    rw [sum_add_distrib]
    apply le_trans _ (budget f)
    refine Nat.add_le_add (le_refl _) ?_
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun k _ => old_bound ask q roots child apart inject f k
  apply (sum_le_sum (s := univ) (g := fun _ => b) (fun f _ => tot f)).trans
  rw [sum_const,smul_eq_mul,card_univ,Nat.mul_comm]

omit [Fintype K] [Fintype A] in
/-- With R roots and C other keys the price is bounded by
R × peak + R × C = (R + C) × peak + (R − peak) × C.
When q ≤ peak the earlier-child cost therefore fits within q × peak.
Natural subtraction truncates the remaining correction at zero. -/
theorem crude (ask : Strategy K A) (q : Nat) (roots : Finset K)
    (cost : Rule K A Nat) (peak : Nat) (ceiling : ∀ h k, cost h k ≤ peak)
    (f : K → A) :
    (∑ k ∈ roots ∩ seen ask f q [], cost (before ask f k q []) k) +
      (roots ∩ seen ask f q []).card * (seen ask f q [] \ roots).card ≤
      q * peak + (q - peak)^2 / 4 := by
  let r := (roots ∩ seen ask f q []).card
  let c := (seen ask f q [] \ roots).card
  have total : r + c ≤ q := by
    unfold r c
    rw [inter_comm,Nat.add_comm,card_sdiff_add_card_inter]
    exact count ask f q []
  have charge : (∑ k ∈ roots ∩ seen ask f q [], cost (before ask f k q []) k) ≤ r * peak := by
    apply (sum_le_sum (s := roots ∩ seen ask f q []) (g := fun _ => peak)
      (fun k _ => ceiling _ k)).trans
    unfold r
    rw [sum_const,smul_eq_mul]
  apply (Nat.add_le_add charge (Nat.le_refl (r*c))).trans
  rcases le_or_gt r peak with small|large
  · calc
      _ ≤ r * peak + c * peak := by
        rw [Nat.mul_comm c]
        exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right c small)
      _ ≤ q * peak := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ total
      _ ≤ _ := Nat.le_add_right _ _
  · let d := r - peak
    have deq : r = d + peak := by omega
    have product : d * c ≤ (q - peak)^2 / 4 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
      have bound := Nat.mul_self_le_mul_self (show d + c ≤ q - peak by omega)
      nlinarith [sq_nonneg ((c : ℤ) - d)]
    calc
      _ = (r + c) * peak + d * c := by rw [deq]; ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ total) product

#print axioms at_root
#print axioms trial
#print axioms weighted
#print axioms old_bound
#print axioms resources
#print axioms crude
end Ledger.QueryOracle.History.Chain
end
