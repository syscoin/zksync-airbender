import NativeWorkPlan
import NativeWorkProbe
import NativeWorkStopRule

/-!
Apply the work estimate to the shared-table receipt experiment. The
component and program counts illustrate the 320-transfer fixture. They
are not inferred for all histories from the size of an accepted proof.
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

/-- A local stopping discipline suffices. A parallel search can reserve
a distinct place for each worker. -/
theorem from_prefix {J B : Type} (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space) (trace : J → Memory.Trace) (bucket : J → B)
    (plan : B → Place) (stop : PrefixStop ask test bucket)
    (fixed : ∀ i, (test i).slot ≠ none → (plan (bucket i)).covers (test i) (trace i)) :
    Covered ask q test trace bucket plan :=
  fun f => ⟨prefix_injective ask q test bucket stop f,fun i hi => fixed i (mem_filter.mp hi).2⟩

/-- Alternatively, establish uniqueness on the actual visible log of
the modeled probes, including those that were subsequently discarded. -/
theorem from_visible {J B : Type} (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space) (trace : J → Memory.Trace) (bucket : J → B)
    (plan : B → Place)
    (logs : ∀ f, let s := {i : J | (test i).slot ≠ none ∧
        ∃ d, (i,some d) ∈ Blocks.Probe.visible test (Audit.calls ask q f)}
      Set.InjOn bucket s ∧ ∀ i ∈ s, (plan (bucket i)).covers (test i) (trace i)) :
    Covered ask q test trace bucket plan := by
  intro f
  have sub : (↑(active ask q test f) : Set J) ⊆ {i : J | (test i).slot ≠ none ∧
        ∃ d, (i,some d) ∈ Blocks.Probe.visible test (Audit.calls ask q f)} := by
    intro i hi
    obtain ⟨ok,h⟩ := mem_filter.mp hi
    exact ⟨h,(passes_iff_visible ask q test f i h).mp ok⟩
  exact ⟨(logs f).1.mono sub, fun i h => (logs f).2 i (sub h)⟩

/-- An application at the global cap and a separate cap for each recursive trace. -/
abbrev Places (n m : Nat) := Fin n ⊕ (Unit ⊕ Fin m)

def schedule {n m : Nat} (layout : Fin n → Kind) (recRows : Fin m → Nat) :
    Places n m → Place
  | .inl j => .lookup (layout j)
  | .inr (.inl _) => .memory Memory.cap
  | .inr (.inr j) => .memory (recRows j)

theorem schedule_exact {n m : Nat} (layout : Fin n → Kind) (recRows : Fin m → Nat) :
    workUnits (schedule layout recRows) + localUnits (schedule layout recRows) =
    (∑ i, Sensitivity.component .none (layout i)) +
      (SharedCharge.raw + ∑ j, 729 * recRows j * 2^19) := by
  rw [workUnits,localUnits,← sum_add_distrib,Fintype.sum_sum_type,
    Fintype.sum_sum_type (α₁ := Unit) (α₂ := Fin m),Fintype.sum_unique (ι := Unit)]
  refine congrArg₂ Nat.add (sum_congr rfl fun i _ => no_credit (layout i)) ?_
  have h : 729 * Memory.cap * 2^19 = SharedCharge.raw := by decide +kernel
  simp only [schedule,Place.work,Place.localUnits,Nat.add_zero,h]

def recursionRows (n : Nat) := n * 2^26 + 2^30 + 33

/-- Supply both inclusions for each tested trace, including initialization.
The 54-component count alone would not imply either inclusion. -/
theorem recursion_limit (t : Memory.Trace) (n main deleg init : Nat)
    (meter : 4 * main + deleg ≤ n * 2^26) (it : init ≤ 2^30)
    (reads : t.reads.card ≤ 4 * main + deleg + init + 32 + 1)
    (writes : t.writes.card ≤ 4 * main + deleg + init + 32 + 1) :
    rows t ≤ recursionRows n := by
  unfold rows recursionRows
  omega

def envelope (n m : Nat) :=
  n * Sensitivity.component .none (Sensitivity.maximum .none) +
    (SharedCharge.raw + m * (729 * recursionRows n * 2^19))

def uniformPlan {n : Nat} (layout : Fin n → Kind) (m : Nat) :=
  schedule layout (fun _ : Fin m => recursionRows n)

theorem schedule_bound {n : Nat} (layout : Fin n → Kind) (m : Nat) :
    workUnits (uniformPlan layout m) + localUnits (uniformPlan layout m) ≤ envelope n m := by
  rw [uniformPlan,schedule_exact,envelope]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  refine Nat.add_le_add ?_ (Nat.le_refl _)
  refine (sum_le_sum (fun i _ => Sensitivity.maximum_charge .none (layout i))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem example_units :
    recursionRows 54 = 4697620513 ∧
    envelope 54 4 + 1 = 456002930636990447617 ∧
    envelope 54 4 + 134292879721715204096 = target ∧
    target < 2 * SharedCharge.raw ∧
    target < Sensitivity.cap .none 4095 10 := by decide +kernel

#print axioms from_prefix
#print axioms from_visible
#print axioms schedule_exact
#print axioms recursion_limit
#print axioms schedule_bound
#print axioms example_units
end Ledger.NativeAdaptiveOracle.WorkStops

namespace Ledger.NativeAdaptiveOracle.Blocks
open NativeChain NativeAttempts NativeReceiptBudget NativeReceiptBudget.Machine
open QueryOracle FreshTrials Finset Adapter Audit
open NativeMemoryTrials (Draw space)
open scoped Classical
attribute [local irreducible] draws hits space Fintype.card NativeSampler.limit

open WorkStops

/-- The remaining local, outside and transport bounds have their original event definitions. -/
theorem planned_140 {J K B : Type} [Fintype J] [Fintype B]
    (req : J → Request) (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space)
    (finish : Log J → Input K) (executes : Log J → Digest → Prop)
    (v : Release) (extra : Log J → Bool)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) {r d : Nat}
    (trace : J → NativeSampler.Memory.Trace) (bucket : J → B) (plan : B → Place)
    (cover : WorkStops.Covered ask q test trace bucket plan)
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      localUnits plan * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))).card *
        2^209 ≤ d * (tables J space).card)
    (e : Nat) (unique : Function.Injective req)
    (room : workUnits plan + localUnits plan + r + d + overlapUnits q ≤ target) :
    0 < Fintype.card (Joint J e) ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^140 ≤
        Fintype.card (Joint J e) := by
  exact from_unchecked_140 req ask q test finish executes v extra fallback p
    (plan_unchecked ask q test trace bucket plan cover) localBound outside transport e unique room

/-- Fixture-sized inventory. The allowance covers all remaining terms together. -/
theorem example_140 {J K : Type} [Fintype J]
    (req : J → Request) (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space)
    (finish : Log J → Input K) (executes : Log J → Digest → Prop)
    (v : Release) (extra : Log J → Bool)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) {r d : Nat}
    (trace : J → NativeSampler.Memory.Trace) (bucket : J → Places 54 4)
    (layout : Fin 54 → Kind)
    (cover : WorkStops.Covered ask q test trace bucket (uniformPlan layout 4))
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      localUnits (uniformPlan layout 4) * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))).card *
        2^209 ≤ d * (tables J space).card)
    (e : Nat) (unique : Function.Injective req)
    (room : r + d + overlapUnits q ≤ 134292879721715204096) :
    0 < Fintype.card (Joint J e) ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^140 ≤
        Fintype.card (Joint J e) := by
  refine planned_140 req ask q test finish executes v extra fallback p trace bucket
    (uniformPlan layout 4) cover localBound outside transport e unique ?_
  rw [Nat.add_assoc _ r d,Nat.add_assoc _ (r+d) (overlapUnits q)]
  exact (Nat.add_le_add (schedule_bound layout 4) room).trans_eq example_units.2.2.1

#print axioms planned_140
#print axioms example_140
end Ledger.NativeAdaptiveOracle.Blocks
end
