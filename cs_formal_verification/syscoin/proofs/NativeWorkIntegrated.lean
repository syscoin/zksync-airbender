import NativeWorkLocalComposition
import NativeWorkExecutionBridge
import NativeWorkDecisionTransfer
import NativeWorkReturnBridge

/-!
One external sample determines the scenario, the projection of its starts
and the log of the actual run. Only the ideal side ranges over all stopped
worker executions. The receipt comparison on the fixed side is required
only on returns and is indexed by the pair actually returned.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.Integrated
open QueryOracle FreshTrials Finset WorkView WorkStops.CPU
open NativeMemoryTrials (space)
open NativeChain NativeReceiptBudget NativeReceiptBudget.Machine Adapter
open RetainedEpilogue RetainedEpilogue.Unified
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (Bound VectorTable)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

abbrev quota : Quota := ⟨54,54,5⟩

/-- Compare the two hash charges before rounding. Each other unit uses
exactly 2^47 of the finer units, so a single ceiling gives an equivalence. -/
theorem room_iff (r d pub sem m : Nat) :
    price workers 54 54 5 (54 * localPrice) r d + units (pub + sem) + m ≤ target ↔
      (r + d + m) * 2^47 + pub + sem ≤ 30084127145704030207 * 2^47 := by
  rw [fixture_room]
  unfold units
  omega

variable {U B J K C L σ : Type} [Fintype J] {it : Counted.Iterations U B}
  {v : Release} {key : Boundary.Hash} {bits : Nat} {fallback : Adapter.Reader}
  {r₁ r₂ d m pub sem : Nat}

/-- The views may depend on the external sample. They must account for
the whole table distribution of this same stopped caller. The residual
includes every local event outside the two covered classes. -/
def LocalEvidence (t : Scenario J K) (v : Release) : Prop :=
  ∃ (n : Nat) (view : Gkr.Local.MainIndex n → Gkr.Local.View J)
    (ι : Type) (ids : Finset ι) (tr : ι → VectorTable J → WhirLocal.Trial),
    Nonempty (∀ i, Gkr.Local.Fresh (view i)) ∧
    (∀ i ∈ ids, WhirLocal.Laws (tables J space) (tr i)) ∧
    ∃ F : Composition.Family J,
      (∀ f, LocalComposition.residual t v view ids tr f → F.occurs f) ∧ F.Counted ∧
      LocalComposition.charge n ids.card F.total ≤ 54 * localPrice

/-- The deployment fixes the reader and key on both sides. Split off the
extra flag before charging boundary faults. Count reader and execution
transport on hits even for coins whose real execution never returns. -/
structure Ideal (it : Counted.Iterations U B) (t : Scenario J K) (v : Release)
    (key : Boundary.Hash) (bits : Nat) (fallback : Adapter.Reader) (r₁ r₂ d : Nat) : Prop where
  localEvents : LocalEvidence t v
  extra : Bound (tables J space) (fun f => t.extra (Audit.calls (ask t) t.fuel f) = true) r₁
  boundary : Bound (tables J space) (fun f =>
    let x := actual (ask t) t.fuel (t.finish ∘ visible t) f
    t.extra (Audit.calls (ask t) t.fuel f) = false ∧
      accepted v (trial v x) ∧ boundaryFault v (trial v x)) r₂
  transfer : ((tables J space).filter fun f =>
    let x := actual (ask t) t.fuel (t.finish ∘ visible t) f
    hit v key x ∧ (¬ ReturnBridge.passes it v key bits fallback x ∨
      (v.valid (trial v x).claim ∧
        ¬ t.executes (visible t (Audit.calls (ask t) t.fuel f)) (trial v x).claim))).card *
          2^209 ≤ d * (tables J space).card

theorem paid_of_simulation (dep : ReturnBridge.Deployment v key bits it)
    (s : Scenario J K) (plan : Plan J) (unique : Function.Injective s.req)
    (sim : ∀ f, Bridge.Simulates (gated quota plan s) workers f plan)
    (est : Ideal it (gated quota plan s) v key bits fallback r₁ r₂ d) :
    Paid (gated quota plan s) v key bits fallback workers 54 54 5
      (54 * localPrice) (r₁ + r₂) d := by
  let t := gated quota plan s
  obtain ⟨n,view,ι,ids,tr,⟨fresh⟩,laws,F,cover,counts,fits⟩ := est.localEvents
  have residual := LocalComposition.residual_bound t v view ids tr F cover counts
  refine LocalComposition.paid v view ids tr plan s unique
    (fun f => Bridge.issued_execution t workers f plan (sim f)) fresh laws residual fits ?_ ?_
  · refine Composition.count_pair ?_ est.extra est.boundary
    intro f _ bad
    by_cases flag : t.extra (Audit.calls (ask t) t.fuel f) = true
    · exact .inl flag
    · exact .inr ⟨Bool.eq_false_iff.mpr flag,Or.resolve_left bad flag⟩
  · unfold Composition.Bound
    exact ReturnBridge.transport dep (tables J space)
      (actual (ask t) t.fuel (t.finish ∘ visible t))
      (fun f => t.executes (visible t (Audit.calls (ask t) t.fuel f))) fallback (units := d) est.transfer

/-- The numerical conclusion is conditional on the simulation, event laws,
uncovered mass, fixed-hash comparison and concrete return evidence below.
The exception set is intersected with actual returns. All external coins
remain in the denominator, including those that rejected or timed out. -/
theorem receipt_140 (dep : ReturnBridge.Deployment v key bits it)
    (coins : Finset C) (live : coins.Nonempty) (game : C → Scenario J K)
    (plans : C → Plan J) (book : C → Seen J) (impl : C → Outcome)
    (apps : C → ReturnBridge.Application σ) (exception : C → Prop)
    (e : Nat) (tag : C → L) (policy : L → Digest → Prop)
    (unique : ∀ c ∈ coins, Function.Injective (game c).req)
    (sim : ∀ c ∈ coins, ∀ f, Bridge.Simulates (gated quota (plans c) (game c)) workers f (plans c))
    (ideal : ∀ c ∈ coins, Ideal it (gated quota (plans c) (game c)) v key bits fallback r₁ r₂ d)
    (dist : DecisionTransfer.Comparison coins e v key (fun c => gated quota (plans c) (game c))
      tag policy pub sem)
    (records : ∀ c ∈ coins, ¬ exception c → ∀ id claim,
      (impl c).result = some (id,claim) →
      HashRead.Evidence (game c) (book c) ∧
      (book c).length ≤ (game c).fuel ∧ (game c).next (book c) = none ∧
      ∃ a lookups sizes,
        ReturnBridge.OutputLink it v key bits fallback (game c) (book c) (impl c) a (apps c) id claim ∧
        (issued (plans c) (book c)).Perm (grouped lookups sizes) ∧
        outputCheck quota lookups sizes = true)
    (exceptions : (coins.filter fun c => (impl c).result ≠ none ∧ exception c).card *
      2^209 ≤ m * coins.card)
    (room : (r₁ + r₂ + d + m) * 2^47 + pub + sem ≤ 30084127145704030207 * 2^47) :
    0 < coins.card ∧ (coins.filter fun c => wrong v (impl c)).card * 2^140 ≤ coins.card :=
  DecisionTransfer.compared_140 coins e v key game tag policy quota plans (delta := pub + sem) live book impl
    (width := workers) (a := 54 * localPrice) (r := r₁ + r₂) (d := d) (m := m) (fallback := fallback)
    (ReturnBridge.profile dep)
    (fun c hc => paid_of_simulation dep (game c) (plans c) (unique c hc) (sim c hc) (ideal c hc))
    dist (Nat.le_refl _)
    (ReturnBridge.correspondence_of_records dep coins exception plans game book impl apps fallback
      (b := quota) (m := m) records exceptions)
    ((room_iff (r₁ + r₂) d pub sem m).mpr room)

#print axioms room_iff
#print axioms paid_of_simulation
#print axioms receipt_140
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.Integrated
end
