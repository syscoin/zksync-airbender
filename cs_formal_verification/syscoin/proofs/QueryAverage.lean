import QueryMass
import QueryMenus

/-!
SYSCOIN. Average bills over all terminal histories with their exact
multiplicities. A short run need not pay the maximum call budget. At
each root the price still includes every continuation that was possible
at the first visit, even if the eventual decision retains no tests.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2048
noncomputable section
namespace NativeSampler.Joint.Return
open Finset DrawLayout DrawLayout.Paired Ledger Ledger.QueryOracle Ledger.QueryOracle.History
open scoped Classical
attribute [local irreducible] limit Fintype.card
local instance : DecidableEq Digest := inferInstance
local instance : Nonempty Digest := Fintype.card_pos_iff.mp (by rw [digest_size]; exact Nat.two_pow_pos _)

variable {extra : Nat} {B R : Type} [DecidableEq B] [Fintype B] (p : Plan extra B R)

def charge (z : Record extra B) :=
  ∑ k ∈ (z.map Prod.fst).toFinset,
    (debitAt (menu p) (Procedure.cut k z) k + localCost (Procedure.cut k z) k)

/-- Each first visit on the transcript reproduces the original bill. -/
theorem charge_eq (f : Table extra B) :
    let a := offers (selected p) p.next p.budget
    charge p (p.transcript f) =
      QueryOracle.Joint.bill p.next p.budget (debitAt a) f +
      QueryOracle.Joint.bill p.next p.budget localCost f := by
  intro a
  rw [charge,(p.observed f).2.1,QueryOracle.Joint.bill,QueryOracle.Joint.bill,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have cut : Procedure.cut k (p.transcript f) = before p.next f k p.budget [] :=
    Procedure.cut_first _ _ _ _ _ (by simp) hk
  have eq := first_menu p f k hk
  dsimp only at eq
  unfold a debitAt
  rw [cut,eq]

/-- Only the tests and same-primitive duplicates are priced. -/
theorem averaged :
    (charged (selected p) p.next p.budget).card * 2^256 ≤ p.total (charge p) := by
  let a := offers (selected p) p.next p.budget
  rw [charged,same_history,← digest_size,Procedure.total_eq]
  apply (QueryOracle.Joint.accounting p.next p.budget
    (QueryOracle.Joint.either (metered a) same_primitive)).trans
  refine sum_le_sum fun f _ => ?_
  rw [charge_eq]
  unfold QueryOracle.Joint.bill
  rw [sum_add_distrib]

theorem within_curve :
    p.total (charge p) ≤ Fintype.card (Table extra B) *
      Curve.envelope p.budget (lookupWidth p) (memoryWidth p) := by
  let a := offers (selected p) p.next p.budget
  obtain ⟨l,m⟩ := exact_maxima p
  rw [Procedure.total_eq,← l,← m,← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun f _ => ?_
  rw [charge_eq]
  exact Curve.price a p.next p.budget f (Curve.actual _ _ _ _)

theorem width_mono {q l m l' m' : Nat} (x : l ≤ l') (y : m ≤ m') :
    Curve.envelope q l m ≤ Curve.envelope q l' m' := by
  unfold Curve.envelope Curve.menuPrice
  refine Nat.add_le_add (Nat.mul_le_mul_left q (Nat.add_le_add ?_ (Nat.le_refl _))) (Nat.le_refl _)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ x))
    (Nat.mul_le_mul_right _ y)

#print axioms charge_eq
#print axioms averaged
#print axioms within_curve
#print axioms width_mono
end NativeSampler.Joint.Return
end
