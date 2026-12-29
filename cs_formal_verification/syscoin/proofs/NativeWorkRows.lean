import NativeWorkCoverage

/-!
FF09 shared memory. Carry each trace's larger multiset cardinality through
the product estimate and the 19-bit work test. Keep the factor of two in
reserve for the chained-digest argument.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops
open Finset NativeSampler NativeSampler.Memory
open NativeMemoryTrials (space)
open Syscoin.BabyBear6.E39610A6 Syscoin.BabyBear6.E39610A6.Native
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] limit support LookupWork.accepted LookupWork.all space

def rows (t : Trace) := max t.reads.card t.writes.card

private theorem pair_size (A : Type) [Fintype A] :
    Fintype.card (Challenges A) = Fintype.card (Linear A) * Fintype.card A :=
  Fintype.card_prod (Linear A) A

private theorem trace_uncredited (t : Trace) :
    (2 * (bad t).card) * 2^192 ≤ 729 * (4 * rows t) * space.card := by
  by_cases eq : t.reads = t.writes
  · rw [bad,ite_eq_left eq,card_empty,Nat.mul_zero,Nat.zero_mul]
    exact Nat.zero_le _
  have bound := product_price (value encoding) (one_value encoding) (vanishing encoding) eq
  rw [bad,ite_eq_right eq,NativeMemoryTrials.size,pair_size,lane_size]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 bound)).trans
  unfold rows
  exact le_of_eq (by ring)

private theorem trace_credited (t : Trace) :
    (LookupWork.accepted 19).card * (2 * (bad t).card) * 2^209 ≤
      729 * rows t * (limit * space.card) := by
  have scale : (LookupWork.accepted 19).card * (729 * (4 * rows t) * 2^17) =
      729 * rows t * limit := by
    rw [← LookupWork.accepted_count (w := 19) (by decide)]
    ring
  rw [Nat.mul_assoc,← Nat.mul_assoc (729 * rows t),← scale,
    Nat.mul_assoc (LookupWork.accepted 19).card]
  apply Nat.mul_le_mul_left
  rw [show (2:Nat)^209 = 2^192 * 2^17 from Nat.pow_add 2 192 17,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (trace_uncredited t)).trans_eq (by ac_rfl)

theorem double_trace_rate (t : Trace) :
    2 * (QueryOracle.exceptional (NativeMemoryTrials.action t).choice).card * 2^209 ≤
      (729 * rows t) * Fintype.card (QueryOracle.Answer space) := by
  rw [Fintype.card_coe,QueryOracle.exceptional]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (QueryOracle.restrict_le _ _))).trans
  simp only [NativeMemoryTrials.action,NativeAttempts.Action.choice,FreshTrials.hits,
    FreshTrials.draws,card_product,card_range]
  rw [Nat.mul_left_comm 2,Nat.mul_left_comm 2,Nat.mul_assoc,Nat.mul_left_comm (729 * rows t)]
  exact Nat.mul_le_mul_left _ (trace_credited t)

theorem trace_rate (t : Trace) :
    (QueryOracle.exceptional (NativeMemoryTrials.action t).choice).card * 2^209 ≤
      (729 * rows t) * Fintype.card (QueryOracle.Answer space) := by
  apply le_trans _ (double_trace_rate t)
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))

#print axioms double_trace_rate
#print axioms trace_rate
end Ledger.NativeAdaptiveOracle.WorkStops
end
