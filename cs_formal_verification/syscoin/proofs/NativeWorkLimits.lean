import NativeWorkBalance

/-!
The original flat memory price can be evaluated without a runtime mean.
These results concern the size of a sufficient upper bound only.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops
open Finset QueryOracle NativeAttempts FreshTrials
open NativeMemoryTrials (Draw space)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

theorem live : (draws space).Nonempty := by
  let z : NativeSampler.DrawLayout.Digest := fun _ => ⟨0,by unfold NativeSampler.limit; decide⟩
  exact ⟨_,(Blocks.reply true (fun _ => z,z,z)).property⟩

variable {J : Type} [Fintype J] (ask : Strategy J (Reply Draw)) (q : Nat) (test : J → Action space)

/-- The fixed price for any strategy with a common request limit. -/
theorem by_count :
    (∑ f ∈ tables J space, Meter.cost test (Audit.calls ask q f)) ≤
      q * FreshTrials.peak * (tables J space).card := by
  refine (sum_le_sum (g := fun _ => q * FreshTrials.peak) ?_).trans_eq ?_
  · intro f _
    unfold Meter.cost
    refine (sum_le_sum (g := fun _ => FreshTrials.peak) (fun i _ => FreshTrials.ceiling (test i).choice)).trans ?_
    rw [sum_const,smul_eq_mul,Blocks.supported_keys]
    exact Nat.mul_le_mul_right _ (QueryOracle.count _ _ _ _)
  · rw [sum_const,smul_eq_mul,Nat.mul_comm]

def memoryKeys (s : Finset J) := s.filter fun i => (test i).slot = some .memory

def attempts (f : J → Answer space) := (memoryKeys test (visits ask q f)).card
def successes (f : J → Answer space) := (memoryKeys test (passes ask q test f)).card

private def memPrice (i : J) := if (test i).slot = some .memory then program else 0

omit [Fintype J] in
theorem memory_le (f : J → Answer space) :
    attempts ask q test f * program ≤ Meter.cost test (Audit.calls ask q f) := by
  unfold attempts memoryKeys
  rw [← smul_eq_mul,← sum_const,sum_filter]
  apply sum_le_sum
  intro i _
  rw [Action.fee_eq]
  split
  · next h => rw [h]; exact Nat.le_refl _
  · exact Nat.zero_le _

/-- Other keys may be interleaved arbitrarily. Every distinct work pass counts. -/
theorem memory_balance :
    (∑ f ∈ tables J space, attempts ask q test f * program) =
    ∑ f ∈ tables J space, successes ask q test f * SharedCharge.raw := by
  calc
    _ = ∑ f ∈ tables J space, ∑ i ∈ visits ask q f, memPrice test i := by
      refine sum_congr rfl fun f _ => ?_
      unfold attempts memoryKeys
      rw [← smul_eq_mul,← sum_const,sum_filter]
      rfl
    _ = _ := by
      rw [expected ask q test live]
      refine sum_congr rfl fun f _ => ?_
      unfold successes memoryKeys
      rw [← smul_eq_mul,← sum_const,sum_filter]
      refine sum_congr rfl fun i _ => ?_
      unfold memPrice
      split
      · next h => rw [h,multiplier,SharedCharge.scale]
      · rw [Nat.zero_mul]

theorem memory_cap (n : Nat)
    (stop : ∀ f, successes ask q test f ≤ n) :
    (∑ f ∈ tables J space, attempts ask q test f * program) ≤
      n * SharedCharge.raw * (tables J space).card := by
  rw [memory_balance]
  refine (sum_le_sum (g := fun _ => n * SharedCharge.raw)
    (fun f _ => Nat.mul_le_mul_right _ (stop f))).trans_eq ?_
  rw [sum_const,smul_eq_mul,Nat.mul_comm]

/-- Example service guarantee for two jobs with separate keys. Each
missing pass is backed by at least 2^21 fresh probes. Even this finite
guarantee already costs more than the target at the global flat price. -/
theorem two_jobs (service : ∀ f, 2 * 2^21 ≤
    attempts ask q test f + successes ask q test f * 2^21) :
    target * (tables J space).card <
      ∑ f ∈ tables J space, Meter.cost test (Audit.calls ask q f) := by
  let T := tables J space
  let A := ∑ f ∈ T, attempts ask q test f * program
  have pos : 0 < T.card := card_pos.mpr (have_table J live)
  have bill : T.card * (8 * SharedCharge.raw) ≤ A + A * 4 := by
    have per (f : J → Answer space) : 8 * SharedCharge.raw ≤
        attempts ask q test f * program + successes ask q test f * SharedCharge.raw * 4 := by
      have h := Nat.mul_le_mul_right program (service f)
      rw [Nat.add_mul,Nat.mul_assoc (successes _ _ _ _)] at h
      rw [show 2^21 * program = SharedCharge.raw * 4 by decide +kernel,
        show 2 * 2^21 * program = 8 * SharedCharge.raw by decide +kernel,← Nat.mul_assoc] at h
      exact h
    have h := sum_le_sum (s := T) (fun f _ => per f)
    rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_mul _ _ 4,← memory_balance] at h
    exact h
  have above : T.card * (5 * target) < A + A * 4 :=
    (Nat.mul_lt_mul_of_pos_left (by decide +kernel : 5 * target < 8 * SharedCharge.raw) pos).trans_le bill
  rw [Nat.mul_left_comm,Nat.mul_comm T.card] at above
  have over : target * T.card < A := by omega
  exact over.trans_le (sum_le_sum fun f _ => memory_le ask q test f)

#print axioms live
#print axioms by_count
#print axioms memory_le
#print axioms memory_balance
#print axioms memory_cap
#print axioms two_jobs
end Ledger.NativeAdaptiveOracle.WorkStops
end
