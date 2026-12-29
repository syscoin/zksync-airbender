import NativeWorkBalance

/-!
Repeated visits can extend the log without creating child addresses.
Bound the number of old addresses using the largest distinct-key count,
then sum the first-visit charges using the mean distinct-key count.
Both bounds concern the same finite table experiment.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks
open NativeSampler.DrawLayout NativeSampler.DrawLayout.Paired
open NativeMemoryTrials (Draw space)
open Finset QueryOracle QueryOracle.History FreshTrials
open scoped Classical
attribute [local irreducible] Fintype.card draws space NativeSampler.limit

variable {J : Type}

/-- The table supplies one answer per key. Deduplicating the recorded
pairs before a first visit preserves every address in the overlap test. -/
theorem distinct_price (next : Strategy J Raw) (y : J → Raw) (q : Nat)
    (k : J) (used : k ∈ seen next y q []) :
    (repeats (before next y k q []) k).card * 2^256 ≤
      5 * (5 * (seen next y q []).card + 4) * Fintype.card Raw := by
  let h := before next y k q []
  have keys : (h.map Prod.fst).toFinset ⊆ seen next y q [] := by
    have sub := subset_union_right (s₁ := seen next y (q + 0 - h.length) h)
      (s₂ := (h.map Prod.fst).toFinset)
    have restart : Procedure.terminal next y (q + 0 - h.length) h = Procedure.terminal next y q [] :=
      Procedure.restart next y k q [] used
    rw [← Procedure.keys,restart,Procedure.keys] at sub
    simpa using sub
  have small : h.toFinset.card ≤ (seen next y q []).card := by
    have ok : Procedure.records y h := Procedure.initial_records next y k q [] (by simp [Procedure.records])
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact keys (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp hp)))
    · intro a ha b hb eq
      exact Prod.ext eq ((ok a (List.mem_toFinset.mp ha)).symm.trans
        ((congrArg y eq).trans (ok b (List.mem_toFinset.mp hb))))
  have eq : repeats h k = repeats h.dedup k := by
    have same : repeatAt h = repeatAt h.dedup := by
      funext i
      ext x
      rw [repeatAt,repeatAt,mem_filter,mem_filter]
      simp only [olds,List.toFinset_dedup]
    rw [repeats,repeats,same]
  rw [← digest_size,eq]
  apply (repeat_price h.dedup k).trans
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup h),List.toFinset_dedup]
  exact Nat.mul_le_mul_right _ (by omega)

variable (mode : J → Bool) (ask : Strategy J (Reply Draw)) (q : Nat)

theorem lifted_visits (y : J → Raw) :
    seen (liftAsk mode ask) y q [] = WorkStops.visits ask q (answers mode y) := by
  have go (n : Nat) (h : Past J Raw) :
      seen (liftAsk mode ask) y n h =
      seen ask (fun i => (answers mode y i).val) n (reveal mode h) := by
    induction n generalizing h with
    | zero => rfl
    | succ n ih =>
      cases e : ask (reveal mode h) with
      | none => simp only [seen,liftAsk,e]
      | some i =>
        simp only [seen,liftAsk,e]
        exact congrArg (insert i) (ih ((i,y i)::h))
  rw [WorkStops.visits,Audit.calls,Procedure.keys]
  simpa only [reveal,List.map_nil,List.toFinset_nil,union_empty] using go q []

variable [Fintype J]

theorem lifted_mean {mean : Nat}
    (average : (∑ f ∈ tables J space, (WorkStops.visits ask q f).card) ≤
      mean * (tables J space).card) :
    (∑ y : J → Raw, (seen (liftAsk mode ask) y q []).card) ≤
      mean * Fintype.card (J → Raw) := by
  let g := fun z : (J → Answer space) × (J → Tail) => (WorkStops.visits ask q z.1).card
  simp only [lifted_visits]
  change (∑ y, g (splitTable mode y)) ≤ _
  rw [Equiv.sum_comp,Fintype.sum_prod_type,Fintype.card_congr (splitTable mode),
    Fintype.card_prod,← Nat.mul_assoc]
  simp only [g,sum_const,card_univ,smul_eq_mul,← mul_sum]
  rw [Nat.mul_comm]
  simpa only [tables,card_univ] using Nat.mul_le_mul_right (Fintype.card (J → Tail)) average

/-- A large deterministic fuel limit need not also be charged as the
average number of distinct first visits. -/
theorem mean_overlap (req : J → Request) (mode : J → Bool) (ask : Strategy J (Reply Draw))
    (q e : Nat) (unique : Function.Injective req) {peak mean : Nat}
    (maximum : ∀ f : J → Answer space, (WorkStops.visits ask q f).card ≤ peak)
    (average : (∑ f ∈ tables J space, (WorkStops.visits ask q f).card) ≤
      mean * (tables J space).card) :
    (overlap req mode ask q e).card * 2^256 ≤
      mean * (5 * (5 * peak + 4)) * Fintype.card (J → Raw) := by
  let next := liftAsk mode ask
  have sub : overlap req mode ask q e ⊆ anyHitAt next q repeats := by
    intro y hy
    exact Classical.byContradiction fun fresh => (mem_filter.mp hy).2
      (separate_of_fresh y req mode ask q e unique fresh)
  have : Nonempty Word := ⟨⟨0,by unfold NativeSampler.limit; decide⟩⟩
  refine (Nat.mul_le_mul_right _ (card_le_card sub)).trans ?_
  apply (accounting_at next q repeats (fun _ _ => 5 * (5 * peak + 4)) _ Fintype.card_pos ?_).trans
  · simp only [sum_const,smul_eq_mul,← sum_mul]
    rw [Nat.mul_right_comm mean]
    exact Nat.mul_le_mul_right _ (lifted_mean mode ask q average)
  · intro y k used
    apply (distinct_price next y q k used).trans
    have size : (seen next y q []).card ≤ peak :=
      (congrArg Finset.card (lifted_visits mode ask q y)).le.trans (maximum _)
    exact Nat.mul_le_mul_right _ (by omega)

#print axioms distinct_price
#print axioms lifted_visits
#print axioms lifted_mean
#print axioms mean_overlap
end Ledger.NativeAdaptiveOracle.Blocks
end
