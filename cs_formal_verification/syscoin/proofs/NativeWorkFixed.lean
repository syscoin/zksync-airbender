import NativeWorkLimits
import NativeWorkProbe
import NativeWorkStopRule

/-!
Direct discharge of the original flat-price hypothesis for jobs which
stop probing new keys after their first pass. This section does not
change the memory price or require a trace-specific product estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops
open Finset QueryOracle FreshTrials NativeAttempts
open NativeMemoryTrials (Draw space)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J B : Type} [Fintype J] [Fintype B] (ask : Strategy J (Reply Draw))
    (q : Nat) (test : J → Action space) (bucket : J → B)

def flatUnits (slots : B → Slot) :=
  ∑ b, fee (slots b) * multiplier (some (slots b))

/-- This is the budget premise of Blocks.average_140 itself. The number
of jobs is fixed across all tables. All jobs share the q request limit. -/
theorem fixed_budget (slots : B → Slot)
    (stop : PrefixStop ask test bucket)
    (tagged : ∀ i, (test i).slot ≠ none → (test i).slot = some (slots (bucket i))) :
    (∑ f ∈ tables J space, Meter.cost test (Audit.calls ask q f)) ≤
      flatUnits slots * (tables J space).card := by
  refine budget ask q test live (fun i => price (test i).choice) _ ?_
  intro f
  let active := (passes ask q test f).filter fun i => (test i).slot ≠ none
  have trim : passingCost ask q test (fun i => price (test i).choice) f =
      ∑ i ∈ active, price (test i).choice * multiplier (test i).slot := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi h
    have idle : (test i).slot = none := by
      by_contra ne
      exact h (mem_filter.mpr ⟨hi,ne⟩)
    rw [Action.fee_eq,idle]
    exact Nat.zero_mul _
  rw [trim,flatUnits]
  refine sum_le_sum_of_injOn bucket (prefix_injective ask q test bucket stop f) (subset_univ _)
    ?_ (fun _ _ _ => Nat.zero_le _)
  intro i hi
  rw [Action.fee_eq,tagged i (mem_filter.mp hi).2]
  exact Nat.le_refl _

/-- A single search. The next nonce may depend on all preceding
answers. A successful work probe terminates the search. -/
def untilPass : Strategy J (Reply Draw) := fun h =>
  if ∃ p ∈ h, Blocks.Probe.reveal (test p.1) p.2 ≠ none then none else ask h

omit [Fintype J] in
theorem untilPass_stop : PrefixStop (untilPass ask test) test (fun _ => ()) := by
  intro h i issued _ _ j x earlier active passed _
  have done : ∃ p ∈ h, Blocks.Probe.reveal (test p.1) p.2 ≠ none :=
    ⟨(j,x.val),earlier,(passing_iff_reveal _ _ active).mp passed⟩
  rw [untilPass,ite_eq_left done] at issued
  contradiction

/-- Uniform-table mean over the entire stopped memory search, with
no assumption on its empirical length or on finding a passing nonce. -/
theorem single_memory (mem : ∀ i, (test i).slot = some .memory) :
    (∑ f ∈ tables J space, Meter.cost test (Audit.calls (untilPass ask test) q f)) ≤
      SharedCharge.raw * (tables J space).card := by
  have h := fixed_budget (untilPass ask test) q test (fun _ => ())
    (fun _ => .memory) (untilPass_stop ask test) (fun i _ => mem i)
  rw [flatUnits,Fintype.sum_unique,fee,multiplier,SharedCharge.scale] at h
  exact h

theorem single_room :
    SharedCharge.raw + 1 ≤ target ∧
    (subtotal - program) + SharedCharge.raw > target := by decide +kernel

#print axioms fixed_budget
#print axioms untilPass_stop
#print axioms single_memory
#print axioms single_room
end Ledger.NativeAdaptiveOracle.WorkStops
end
