import NativeWorkBalance

/-!
SYSCOIN. A local rule on each next request is enough to count at most
one distinct passing work key per bucket. Failed queries, idle calls and
rechecks do not consume a second success. No condition here identifies
a bucket with a program, worker or nonce range.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops
open Finset QueryOracle QueryOracle.History NativeAttempts FreshTrials
open NativeMemoryTrials (Draw space)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J B : Type} (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space) (bucket : J → B)

/-- Before a fresh active request, no earlier active key in the bucket
may already have passed its own work test. A reread is unrestricted. -/
def PrefixStop : Prop :=
  ∀ (h : Past J (Reply Draw)) (i : J), ask h = some i →
    i ∉ h.map Prod.fst → (test i).slot ≠ none →
    ∀ (j : J) (x : Answer space), (j,x.val) ∈ h →
      (test j).slot ≠ none → x ∈ passing (test j).slot → bucket i ≠ bucket j

theorem prefix_injective (rule : PrefixStop ask test bucket) (f : J → Answer space) :
    Set.InjOn bucket ↑((passes ask q test f).filter fun i => (test i).slot ≠ none) := by
  let reply := fun i => (f i).val
  let valid := fun h : Past J (Reply Draw) =>
    ∀ i ∈ h.map Prod.fst, ∀ j ∈ h.map Prod.fst,
      (test i).slot ≠ none → (test j).slot ≠ none →
      f i ∈ passing (test i).slot → f j ∈ passing (test j).slot →
      bucket i = bucket j → i = j
  have preserve (n : Nat) (h : Past J (Reply Draw)) (rec : Procedure.records reply h)
      (prev : valid h) : valid (Procedure.terminal ask reply n h) := by
    induction n generalizing h with
    | zero => exact prev
    | succ n ih =>
      cases next : ask h with
      | none => simpa only [Procedure.terminal,next] using prev
      | some k =>
        simp only [Procedure.terminal,next]
        apply ih _ (Procedure.push rec k)
        have step (j : J) (old : j ∈ h.map Prod.fst)
            (ak : (test k).slot ≠ none) (aj : (test j).slot ≠ none)
            (wk : f k ∈ passing (test k).slot) (wj : f j ∈ passing (test j).slot)
            (eq : bucket k = bucket j) : k = j := by
          by_cases known : k ∈ h.map Prod.fst
          · exact prev k known j old ak aj wk wj eq
          obtain ⟨⟨l,x⟩,hx,hl⟩ := List.mem_map.mp old
          change l = j at hl
          subst l
          have same : (f j).val = x := rec _ hx
          exact (rule h k next known ak j (f j) (same.symm ▸ hx) aj wj eq).elim
        intro i hi j hj ai aj wi wj eq
        simp only [List.map_cons,List.mem_cons] at hi hj
        rcases hi with rfl|hi <;> rcases hj with rfl|hj
        · rfl
        · exact step j hj ai aj wi wj eq
        · exact (step i hi aj ai wj wi eq.symm).symm
        · exact prev i hi j hj ai aj wi wj eq
  have done := preserve q [] (by simp [Procedure.records]) (by simp [valid])
  intro i hi j hj eq
  simp only [mem_coe,mem_filter,passes,visits,List.mem_toFinset] at hi hj
  exact done i hi.1.1 j hj.1.1 hi.2 hj.2 hi.1.2 hj.1.2 eq

#print axioms prefix_injective
end Ledger.NativeAdaptiveOracle.WorkStops
end
