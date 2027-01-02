import NativeWorkCertified
import NativeWorkAdaptiveCover
import NativeWorkResidualRows

/-!
Assemble the table-side certificate directly from an adaptive worker
tree. Its leaves supply the cover. The same recursion counts the
transcript events, including the remainder after the covered rounds.
The tree must represent the gated caller with no extra trailing starts.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.TreeReceipt
open Finset WorkStops.CPU NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open Bridge.Adaptive
open NativeMemoryTrials (space)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open RetainedEpilogue
open scoped Classical
attribute [local irreducible] space Fintype.card NativeSampler.limit

variable {J K U B I ι : Type} [Fintype J] {s : Scenario J K} {plan : Plan J}
  {v : Release} {key : Boundary.Hash} {bits n r₁ r₂ d : Nat}
  {it : Counted.Iterations U B} {fallback : Adapter.Reader} {f : VectorTable J}

abbrev Full (s : Scenario J K) (plan : Plan J) (f : VectorTable J) :=
  Tree s workers plan (fun _ => []) f [] []

def fits (t : Full s plan f) (P : Log J → Prop) (cost : Nat) :=
  t.tally P * 2^209 ≤ cost * (tables J space).card

structure Estimates (it : Counted.Iterations U B) (t : Full s plan f) (v : Release)
    (key : Boundary.Hash) (bits : Nat) (fallback : Adapter.Reader) (r₁ r₂ d : Nat) : Prop where
  extra : fits t (fun h => s.extra h = true) r₁
  boundary : fits t (fun h =>
    let x := s.finish (visible s h)
    s.extra h = false ∧ accepted v (trial v x) ∧ boundaryFault v (trial v x)) r₂
  transfer : fits t (fun h =>
    let x := s.finish (visible s h)
    hit v key x ∧ (¬ ReturnBridge.passes it v key bits fallback x ∨
      (v.valid (trial v x).claim ∧ ¬ s.executes (visible s h) (trial v x).claim))) d

theorem charges (t : Full s plan f) (est : Estimates it t v key bits fallback r₁ r₂ d) :
    TraceEvents.Charges it s v key bits fallback t.leaves r₁ r₂ d :=
  ⟨(t.priced_iff _ _).mpr est.extra,(t.priced_iff _ _).mpr est.boundary,
    (t.priced_iff _ _).mpr est.transfer⟩

/-- Charge the union of residual labels once per stopped trace. A case may
satisfy multiple labels without paying for each one separately. -/
theorem audited (t : Full s plan f) (est : Estimates it t v key bits fallback r₁ r₂ d)
    (p : TraceEvents.Schedule J ι n) (slots : n ≤ 54) (paired : p.ids.card ≤ n)
    (sizes : ∀ i ∈ p.ids, WhirLocal.Packing.Sizes (p.slots i) (p.lists i))
    (ids : Finset I) (event : I → Log J → Prop)
    (casesAt : ∀ r ∈ t.leaves, ResidualRows.Classified s v p ids event r)
    (union : fits t (fun h => ∃ i ∈ ids, event i h) (TraceEvents.room p)) :
    Certificates.Audited it s plan v key bits fallback r₁ r₂ d := by
  let bad := fun h => ∃ i ∈ ids, event i h
  let cap := fun g => if bad (Bridge.trace s g) then Bridge.weight s g else 0
  have rows : TraceEvents.Rows s v t.leaves p cap := by
    refine ⟨slots,paired,sizes,?_,?_⟩
    · intro r hr
      by_cases hit : bad (Bridge.trace s r)
      · rw [show cap r = Bridge.weight s r from ite_eq_left hit,← Bridge.fiber_size]
        exact card_filter_le _ _
      · apply le_trans (b := 0) _ (Nat.zero_le _)
        rw [Nat.le_zero,card_eq_zero,filter_eq_empty_iff]
        intro g hg residual
        have same := (mem_filter.mp hg).2
        have yes := ResidualRows.lift_residual (casesAt r hr) same residual
        exact hit (by rw [same] at yes; exact yes)
    · have bill := (t.priced_iff bad _).mpr union
      unfold TraceEvents.Priced TraceEvents.tally at bill
      refine (Nat.mul_le_mul_right _ (sum_le_sum ?_)).trans bill
      intro r _
      by_cases hit : bad (Bridge.trace s r) <;> simp only [cap,hit,↓reduceIte,le_refl]
  exact ⟨t.leaves,ι,n,p,cap,t.cover,rows,charges t est⟩

#print axioms charges
#print axioms audited
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.TreeReceipt
end
