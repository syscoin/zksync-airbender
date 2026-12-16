import NativeWeights

/-!
SYSCOIN. The existing FF09 profile cap assumes one discounted BLAKE
component. Restoring that discount gives an exact identity for every
completed loop, even when there is no BLAKE call. The numeric inputs and
the external coverage obligations of NativeWeights are unchanged.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NativeWeights
open NativeChain Ledger

def unpairedCap := profileCap + delta .blake2_with_extended_control

theorem unpaired_value :
    unpairedCap = 446206901263081977828 ∧ unpairedCap < subtotal := by decide +kernel

/-- Discount for every family that the four role counters do not track. -/
def otherDiscount (k : Kind) := delta k -
  (mark .it k * delta .inits_and_teardowns +
   mark .machine k * delta .unified_reduced_machine +
   mark .blake k * delta .blake2_with_extended_control +
   mark .sha k * delta .sha256_group4)

private theorem row_exact (k : Kind) :
    weight k + mark .it k * delta .inits_and_teardowns +
    mark .machine k * delta .unified_reduced_machine +
    mark .blake k * delta .blake2_with_extended_control +
    mark .sha k * delta .sha256_group4 + otherDiscount k = ceiling := by
  cases k <;> decide +kernel

private theorem rows_exact (ks : List Kind) :
    (ks.map weight).sum + (ks.map (mark .it)).sum * delta .inits_and_teardowns +
    (ks.map (mark .machine)).sum * delta .unified_reduced_machine +
    (ks.map (mark .blake)).sum * delta .blake2_with_extended_control +
    (ks.map (mark .sha)).sum * delta .sha256_group4 + (ks.map otherDiscount).sum =
      ks.length * ceiling := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have item := row_exact k
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_mul]
    omega

/-- The prior slack already counts all BLAKE occurrences after the first,
all SHA calls, extra loop stages and every unused component slot. -/
def bonus (k : Nat) (ls : List Layer) :=
  (occurrences .it ls - 2) * delta .inits_and_teardowns +
  (occurrences .machine ls - (k+2)) * delta .unified_reduced_machine +
  min (occurrences .blake ls) 1 * delta .blake2_with_extended_control +
  ((components ls).map otherDiscount).sum

theorem exact_price {k : Nat} {ls : List Layer}
    (depth : ls.length = k+4) (cap : (components ls).length ≤ 4095)
    (hi : 2 ≤ occurrences .it ls) (hm : k+2 ≤ occurrences .machine ls) :
    budget ls + slack k ls + bonus k ls = unpairedCap := by
  have total := rows_exact (components ls)
  change ((components ls).map weight).sum +
    occurrences .it ls * delta .inits_and_teardowns +
    occurrences .machine ls * delta .unified_reduced_machine +
    occurrences .blake ls * delta .blake2_with_extended_control +
    occurrences .sha ls * delta .sha256_group4 + _ = _ at total
  obtain ⟨di,dm,db,ds⟩ := deltas
  obtain ⟨price,_,_,_,_,shared⟩ := prices
  obtain ⟨_,_,_,_,saving⟩ := cap_values
  rw [budget_exact]
  change ((components ls).map weight).sum + ls.length * program +
    slack k ls + bonus k ls = unpairedCap
  simp only [slack,bonus,di,dm,db,ds,price,shared,saving,unpaired_value.1] at total ⊢
  omega

theorem accepted_price {c : Checks} {k : Nat} {ls : List Layer}
    {out : Receipt} {seen : List Image} (a : Accepted c (.loop k) ls out seen) :
    budget ls + slack k ls + bonus k ls = unpairedCap := by
  have depth := a.depth
  simp [NC1.depth, Stage.state, NC1.bits] at depth
  have cap := a.run.limits.2.1
  rw [← coverage] at cap
  exact exact_price (by omega) cap (role_minima a).1 (role_minima a).2

theorem price_iff {k : Nat} {ls : List Layer}
    (price : budget ls + slack k ls + bonus k ls = unpairedCap) :
    budget ls + slack k ls ≤ profileCap ↔ delta .blake2_with_extended_control ≤ bonus k ls := by
  unfold unpairedCap at price
  omega

#print axioms unpaired_value
#print axioms exact_price
#print axioms accepted_price
#print axioms price_iff
end NativeWeights
