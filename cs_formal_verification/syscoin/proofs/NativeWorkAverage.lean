import NativeQueryCost
import NativeStreamAudit

/-!
SYSCOIN. Charge a failed lookup or memory implication by the total
distinct-key bill over all ideal answer tables. Each key has a fixed test.
The first visit is decided before its answer is seen, even if the caller
abandons that answer or changes its later requests based on it.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks
open Finset QueryOracle QueryOracle.History NativeAttempts FreshTrials
open NativeMemoryTrials (Draw space)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit

variable {J : Type} [Fintype J] (ask : Strategy J (Reply Draw)) (q : Nat) (test : J → Action space)

private def forgetSupport (h : Past J (Answer space)) : Log J :=
  h.map fun p => (p.1,p.2.val)

def supportedAsk : Strategy J (Answer space) := fun h => ask (forgetSupport h)

omit [Fintype J] in
theorem supported_keys (f : J → Answer space) :
    ((Audit.calls ask q f).map Prod.fst).toFinset = seen (supportedAsk ask) f q [] := by
  have same (n : Nat) (h : Past J (Answer space)) :
      seen (supportedAsk ask) f n h = seen ask (fun i => (f i).val) n (forgetSupport h) := by
    induction n generalizing h with
    | zero => rfl
    | succ n ih =>
      cases step : ask (forgetSupport h) with
      | none => simp only [seen,supportedAsk,step]
      | some i =>
        simp only [seen,supportedAsk,step]
        exact congrArg (insert i) (ih ((i,f i) :: h))
  simpa only [Audit.calls,Procedure.keys,forgetSupport,List.map_nil,List.toFinset_nil,union_empty]
    using (same q []).symm

private theorem checked_outside (f : J → Answer space)
    (outside : f ∉ anyHit (supportedAsk ask) q (fun i => exceptional (test i).choice)) :
    Audit.checkedRows test (Audit.calls ask q f) := by
  have recorded := Procedure.recorded ask (fun i => (f i).val) q [] (by simp [Procedure.records])
  intro z mem
  have draw : z.2 ∈ draws space := (recorded z mem) ▸ (f z.1).property
  have miss : z.2 ∉ hits (test z.1).choice := by
    intro hit
    apply outside
    have key : z.1 ∈ seen (supportedAsk ask) f q [] := by
      rw [← supported_keys,List.mem_toFinset]
      exact List.mem_map_of_mem mem
    have actual : (f z.1).val = z.2 := recorded z mem
    simp only [anyHit,mem_biUnion,mem_univ,caught,asked,mem_filter,true_and,
      exceptional,QueryOracle.restrict,mem_attach]
    exact ⟨z.1,key,actual.symm ▸ hit⟩
  constructor
  · intro k xs sz chosen paid eq
    rw [chosen] at miss
    exact Lookup.paid_clean (size := sz) draw paid miss eq
  · intro t chosen paid eq
    rw [chosen,NativeMemoryTrials.hit_iff _ _ draw] at miss
    exact Classical.byContradiction fun ne => miss ⟨paid,ne,eq⟩

/-- The exchange argument only needs a proved price for each key.
This allows a memory test to use its own trace length. -/
theorem units_by (live : (draws space).Nonempty) (rate : J → Nat)
    (priced : ∀ i, (exceptional (test i).choice).card * 2^209 ≤
      rate i * Fintype.card (Answer space)) :
    ((tables J space).filter fun f => ¬ Audit.checkedRows test (Audit.calls ask q f)).card *
      2^209 ≤ ∑ f ∈ tables J space,
        ∑ i ∈ ((Audit.calls ask q f).map Prod.fst).toFinset, rate i := by
  have pos : 0 < Fintype.card (Answer space) := by
    rw [Fintype.card_coe]
    exact card_pos.mpr live
  have bill := QueryOracle.accounting (supportedAsk ask) q
    (fun i => exceptional (test i).choice) rate (2^209) pos priced
  refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans (bill.trans ?_)
  · intro f hf
    exact Classical.byContradiction fun outside =>
      (mem_filter.mp hf).2 (checked_outside ask q test f outside)
  · simp only [tables,supported_keys,le_refl]

/-- Both sides count each table once. The bill includes distinct failed
work attempts and all other visited keys, regardless of final selection. -/
theorem unchecked_units (live : (draws space).Nonempty) :
    ((tables J space).filter fun f => ¬ Audit.checkedRows test (Audit.calls ask q f)).card *
      2^209 ≤ ∑ f ∈ tables J space, Meter.cost test (Audit.calls ask q f) := by
  exact units_by ask q test live (fun i => price (test i).choice)
    (fun i => answer_cost (test i).choice)

#print axioms supported_keys
#print axioms units_by
#print axioms unchecked_units
end Ledger.NativeAdaptiveOracle.Blocks
end
