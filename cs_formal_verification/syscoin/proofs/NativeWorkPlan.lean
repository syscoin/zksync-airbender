import NativeWorkLimits
import NativeWorkRows

/-!
Work budgets for complete histories. Every distinct active work pass
needs its own place in the inventory, even on a rejected table. A place
can cover many failed probes of the same job. The proof of the mean
uses the adaptive first-visit identity, never a sampled stopping time.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops
open Finset QueryOracle FreshTrials NativeAttempts NativeSampler
open NativeMemoryTrials (Draw space)
open scoped Classical
attribute [local irreducible] draws hits space limit Fintype.card

/-- The trace discount applies only to a test proved equal to the
modeled product event. Other tests retain the original unit price. -/
def rate (a : Action space) (t : Memory.Trace) : Nat :=
  if a = NativeMemoryTrials.action t then 729 * rows t else price a.choice

theorem priced (a : Action space) (t : Memory.Trace) :
    (exceptional a.choice).card * 2^209 ≤ rate a t * Fintype.card (Answer space) := by
  unfold rate
  split
  · next h => rw [h]; exact trace_rate t
  · exact answer_cost a.choice

inductive Place where
  | lookup (k : Kind)
  | memory (maxRows : Nat)

/-- The work part and the local part stay separate in the receipt theorem. -/
def Place.work : Place → Nat
  | .lookup k => LookupWork.charge k * 2^(table .ff09 k).work
  | .memory n => 729 * n * 2^19

def Place.localUnits : Place → Nat
  | .lookup k => other k
  | .memory _ => 0

theorem no_credit (k : Kind) :
    (Place.lookup k).work + (Place.lookup k).localUnits = Sensitivity.component .none k := by
  cases k <;> decide +kernel

def Place.covers (a : Action space) (t : Memory.Trace) : Place → Prop
  | .lookup k => a.slot = some (.lookup k)
  | .memory n => a = NativeMemoryTrials.action t ∧ rows t ≤ n

theorem fits {a : Action space} {t : Memory.Trace} {p : Place} (matchKey : p.covers a t) :
    rate a t * multiplier a.slot ≤ p.work := by
  cases p with
  | lookup k =>
    have h : a.slot = some (.lookup k) := matchKey
    have ne : a ≠ NativeMemoryTrials.action t := by
      intro eq
      rw [eq,(NativeMemoryTrials.charge t).1] at h
      cases h
    rw [rate,ite_eq_right ne,Action.fee_eq,h]
    exact Nat.le_refl _
  | memory n =>
    obtain ⟨eq,small⟩ := matchKey
    rw [rate,ite_eq_left eq,eq,(NativeMemoryTrials.charge t).1]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)

variable {J B : Type} [Fintype J] [Fintype B]
    (ask : Strategy J (Reply Draw)) (q : Nat) (test : J → Action space)
    (trace : J → Memory.Trace) (bucket : J → B) (plan : B → Place)

def active (f : J → Answer space) :=
  (passes ask q test f).filter fun i => (test i).slot ≠ none

/-- Distinct workers, abandoned winners and independent restarts must
have separate places if they can both pass on the same table. -/
def Covered : Prop :=
  ∀ f, Set.InjOn bucket ↑(active ask q test f) ∧
    ∀ i ∈ active ask q test f, (plan (bucket i)).covers (test i) (trace i)

def workUnits := ∑ b, (plan b).work
def localUnits := ∑ b, (plan b).localUnits

omit [Fintype J] in
theorem passing_bound (cover : Covered ask q test trace bucket plan) (f : J → Answer space) :
    passingCost ask q test (fun i => rate (test i) (trace i)) f ≤ workUnits plan := by
  have trim : passingCost ask q test (fun i => rate (test i) (trace i)) f =
      ∑ i ∈ active ask q test f, rate (test i) (trace i) * multiplier (test i).slot := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi h
    have idle : (test i).slot = none := by
      by_contra ne
      exact h (mem_filter.mpr ⟨hi,ne⟩)
    have ne : test i ≠ NativeMemoryTrials.action (trace i) := by
      intro eq
      rw [eq,(NativeMemoryTrials.charge _).1] at idle
      contradiction
    rw [rate,ite_eq_right ne,Action.fee_eq,idle]
    exact Nat.zero_mul _
  rw [trim]
  exact sum_le_sum_of_injOn bucket (cover f).1 (subset_univ _)
    (fun i hi => fits ((cover f).2 i hi)) (fun _ _ _ => Nat.zero_le _)

/-- No hypothesis on the total or average number of unsuccessful probes. -/
theorem plan_budget (cover : Covered ask q test trace bucket plan) :
    (∑ f ∈ tables J space, ∑ i ∈ visits ask q f, rate (test i) (trace i)) ≤
      workUnits plan * (tables J space).card :=
  budget ask q test live _ _ (passing_bound ask q test trace bucket plan cover)

theorem plan_unchecked (cover : Covered ask q test trace bucket plan) :
    ((tables J space).filter fun f => ¬ Audit.checkedRows test (Audit.calls ask q f)).card *
      2^209 ≤ workUnits plan * (tables J space).card :=
  (Blocks.units_by ask q test live (fun i => rate (test i) (trace i))
    (fun i => priced (test i) (trace i))).trans (plan_budget ask q test trace bucket plan cover)

#print axioms priced
#print axioms no_credit
#print axioms fits
#print axioms passing_bound
#print axioms plan_budget
#print axioms plan_unchecked
end Ledger.NativeAdaptiveOracle.WorkStops
end
