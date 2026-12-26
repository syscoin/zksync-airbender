import Routing
/-!
SYSCOIN. Specialize the adaptive reduction argument to the physical slot
order for each counted native family. The remaining (main, commitment)
suffix enters with its own false-claim budget.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer

def bill (n : Nat) : List (List Gate) → Nat
  | [] => 0
  | gs :: ls => width gs + 3*n + 1 + bill (n+1) ls

theorem charge_eq {K : Type} (n : Nat) (ls : Levels K) :
    charge n ls = bill n (ls.map Prod.fst) := by
  induction ls generalizing n with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨gs,m⟩ := a
    simp only [charge, List.map_cons, bill, ih]

set_option maxHeartbeats 1000000 in
theorem prices (k : Ledger.Kind) :
    bill 4 (routing k) ≤ (Ledger.table .ff09 k).layer ∧
    foldSchedule k = NC4.Whir.blocks k := by cases k <;> decide

#print axioms charge_eq
#print axioms prices
end NativeSampler.Layer

namespace Syscoin.BabyBear6.E39610A6.Native
attribute [local instance] pPrime quadFact cubicFact
open scoped Classical
open NativeSampler NativeSampler.Layer
attribute [local irreducible] support

theorem counted_reductions (k : Ledger.Kind) (bottom : List (Table L))
    (last : Next L) (t cost : Nat) (binding : Budgeted (support limit) bottom t cost last)
    (ls : Levels L) (shape : ls.map Prod.fst = routing k)
    (h : History) (ps xs : List L) (diff : xs ≠ valuesAt (target bottom ls) ps) :
    runAll (support limit) encoding bottom last 4 ls h ps xs * 2^192 ≤
      (729 * bill 4 (routing k) + cost) * ((2^192) ^ draws 4 ls * t) := by
  have r := (cascade (support limit) encoding (by intro _ hx; exact hx)
    bottom last t cost binding 4 ls).wrong h ps xs diff
  rw [size,ext6_scale,charge_eq,shape] at r
  exact r

#print axioms counted_reductions
end Syscoin.BabyBear6.E39610A6.Native
end
