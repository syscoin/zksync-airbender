import NativeWorkPlan

/-!
A worker's scan exits at its first work pass. A place represents one
worker in one job, including an abandoned job. Rechecks of keys issued
by the worker require no separate place.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops
open Finset QueryOracle FreshTrials NativeAttempts NativeSampler
open NativeMemoryTrials (Draw space)
open NativeWorkSchedule (scan)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

theorem scan_unique (stop wins : Nat → Bool) (xs : List Nat) {i j : Nat}
    (hi : i ∈ scan stop wins xs) (hj : j ∈ scan stop wins xs)
    (wi : wins i = true) (wj : wins j = true) : i = j := by
  induction xs with
  | nil => simp [scan] at hi
  | cons x xs ih =>
    rw [scan] at hi hj
    split at hi
    · contradiction
    · next run =>
      rw [ite_eq_right run] at hj
      split at hi
      · next win =>
        rw [ite_eq_left win] at hj
        exact (List.mem_singleton.mp hi).trans (List.mem_singleton.mp hj).symm
      · next miss =>
        rw [ite_eq_right miss] at hj
        apply ih
        · exact (List.mem_cons.mp hi).resolve_left (fun eq => miss (eq ▸ wi))
        · exact (List.mem_cons.mp hj).resolve_left (fun eq => miss (eq ▸ wj))

/-- A table-specific scan must cover every active visit assigned to the
place. No assumption on the nonce encoding or order between places. -/
theorem scan_covered {J B : Type} (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space) (bucket : J → B) (plan : B → Place)
    (trace : J → Memory.Trace) (key : B → Nat → J)
    (issued : ∀ (f : J → Answer space) (b : B), ∃ (stop : Nat → Bool) (xs : List Nat),
      ∀ i ∈ visits ask q f, (test i).slot ≠ none → bucket i = b →
        ∃ n ∈ scan stop (fun n => decide (f (key b n) ∈ passing (test (key b n)).slot)) xs,
          key b n = i)
    (fixed : ∀ i, (test i).slot ≠ none → (plan (bucket i)).covers (test i) (trace i)) :
    Covered ask q test trace bucket plan := by
  intro f
  constructor
  · intro i hi j hj eq
    simp only [mem_coe,active,passes,mem_filter] at hi hj
    obtain ⟨stop,xs,cover⟩ := issued f (bucket j)
    obtain ⟨x,hx,kx⟩ := cover i hi.1.1 hi.2 eq
    obtain ⟨y,hy,ky⟩ := cover j hj.1.1 hj.2 rfl
    have same := scan_unique _ _ _ hx hy
      (by apply decide_eq_true; rw [kx]; exact hi.1.2)
      (by apply decide_eq_true; rw [ky]; exact hj.1.2)
    exact kx.symm.trans ((congrArg (key (bucket j)) same).trans ky)
  · exact fun i h => fixed i (mem_filter.mp h).2

#print axioms scan_unique
#print axioms scan_covered
end Ledger.NativeAdaptiveOracle.WorkStops
end
