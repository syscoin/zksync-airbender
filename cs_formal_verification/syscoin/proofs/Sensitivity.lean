import LookupCost
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

/-!
SYSCOIN. Vary only the lookup charge. Each counterfactual preserves the
WHIR floors, layer term, shared challenge price and both caps. The larger
work value is a hypothetical cost model, never a verifier setting here.
-/
namespace Ledger.Sensitivity

inductive Credit where
  | none
  | scheduled
  | extraFour

def work (s : Credit) (r : Row) : Nat :=
  match s with
  | .none => 0
  | .scheduled => r.work
  | .extraFour => if r.lookup = 0 then 0 else r.work + 4

def component (s : Credit) (k : Kind) : Nat :=
  let r := table .ff09 k
  whir r.floors + 729 * r.layer * 2^17 +
    NativeSampler.LookupWork.weight r.lookup (work s r)

def maximum : Credit → Kind
  | .none => .unified_reduced_machine
  | .scheduled => worst .ff09
  | .extraFour => .blake2_with_extended_control

def cap (s : Credit) (n p : Nat) := n * component s (maximum s) + p * program

theorem scheduled (k : Kind) : component .scheduled k = cost .ff09 k :=
  (NativeSampler.LookupWork.charged_once k).symm

theorem uncredited (k : Kind) :
    component .none k = whir (table .ff09 k).floors +
      729 * ((table .ff09 k).layer + (table .ff09 k).lookup) * 2^17 := by
  cases k <;> decide +kernel

theorem work_bounded (s : Credit) (k : Kind) : work s (table .ff09 k) ≤ 17 := by
  cases s <;> cases k <;> decide +kernel

theorem more_work (k : Kind) :
    component .extraFour k ≤ cost .ff09 k ∧ cost .ff09 k ≤ component .none k := by
  cases k <;> decide +kernel

theorem maximum_charge (s : Credit) (k : Kind) :
    component s k ≤ component s (maximum s) := by
  cases s <;> cases k <;> decide +kernel

theorem upper_bound (s : Credit) (ks : List Kind) {p n m : Nat}
    (hn : ks.length ≤ n) (hp : p ≤ m) :
    (ks.map (component s)).sum + p * program ≤ cap s n m := by
  have per : (ks.map (component s)).sum ≤ ks.length * component s (maximum s) := by
    clear hn
    induction ks with
    | nil => simp
    | cons k rest ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (maximum_charge s k)
  exact Nat.add_le_add (per.trans (Nat.mul_le_mul_right _ hn)) (Nat.mul_le_mul_right _ hp)

theorem matched (n m : Nat) : cap .scheduled n m = envelope .ff09 n m := by
  unfold cap
  rw [scheduled]
  rfl

theorem exact_subtotals :
    cap .none 4095 10 = 2136295024442506193850 ∧
    cap .scheduled 4095 10 = 446280248749810232250 ∧
    cap .extraFour 4095 10 = 360105059889107676090 := by decide +kernel

theorem compare_target :
    3 * target < cap .none 4095 10 ∧
    cap .extraFour 4095 10 < subtotal ∧ subtotal < target := by decide +kernel

#print axioms scheduled
#print axioms uncredited
#print axioms work_bounded
#print axioms more_work
#print axioms maximum_charge
#print axioms upper_bound
#print axioms matched
#print axioms exact_subtotals
#print axioms compare_target

end Ledger.Sensitivity
