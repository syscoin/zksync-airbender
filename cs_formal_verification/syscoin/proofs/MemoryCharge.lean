import MemoryProduct
import SharedCharge

/-!
SYSCOIN. Obtain the pre-work count required in SharedCharge directly
from distinct read and write multisets at native Ext6. Preserve half
the conservative margin for the chained-digest argument.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace NativeSampler.Memory
open Finset Ledger Ledger.SharedCharge Ledger.Sensitivity
open Syscoin.BabyBear6.E39610A6 Syscoin.BabyBear6.E39610A6.Native
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] limit support LookupWork.accepted

def cap : Nat := 2^40 + 2^30 + 33

/-- The per-side count includes regular and delegation accesses,
initialization words, 32 registers and the program counter. -/
theorem row_count (main deleg init count : Nat)
    (meter : 4 * main + deleg < 2^40) (it : init ≤ 2^30)
    (included : count ≤ 4 * main + deleg + init + 32 + 1) : count ≤ cap := by
  unfold cap
  omega

structure Trace where
  reads : Rows L
  writes : Rows L
  r : reads.card ≤ cap
  w : writes.card ≤ cap

def bad (t : Trace) : Finset (Challenges Lane) :=
  if t.reads = t.writes then ∅ else badProduct (value encoding) t.reads t.writes

theorem mem_bad (t : Trace) (d : Challenges Lane) :
    d ∈ bad t ↔ t.reads ≠ t.writes ∧
      accumulated (value encoding) d t.reads = accumulated (value encoding) d t.writes := by
  by_cases eq : t.reads = t.writes <;> simp [bad,eq,badProduct]

private theorem pair_size (A : Type) [Fintype A] :
    Fintype.card (Challenges A) = Fintype.card (Linear A) * Fintype.card A :=
  Fintype.card_prod (Linear A) A

theorem double_uncredited (t : Trace) :
    (2 * (bad t).card) * 2^192 ≤ 729 * degree * Fintype.card (Challenges Lane) := by
  by_cases eq : t.reads = t.writes
  · rw [bad,ite_eq_left eq,card_empty,Nat.mul_zero,Nat.zero_mul]
    exact Nat.zero_le _
  have bound := (product_price (value encoding) (one_value encoding)
    (vanishing encoding) eq).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 (max_le t.r t.w)))
  rw [bad,ite_eq_right eq,pair_size,lane_size]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 bound)).trans
  rw [show degree = 4 * cap from rfl]
  exact le_of_eq (by ring)

theorem uncredited (t : Trace) :
    (bad t).card * 2^192 ≤ 729 * degree * Fintype.card (Challenges Lane) :=
  (Nat.mul_le_mul_right _ (by omega : (bad t).card ≤ 2 * (bad t).card)).trans
    (double_uncredited t)

theorem credited_twice (t : Trace) :
    2 * ((LookupWork.accepted 19).card * (bad t).card) * 2^209 ≤
      program * (limit * Fintype.card (Challenges Lane)) := by
  rw [Nat.mul_left_comm 2]
  exact fresh_attempt _ _ (double_uncredited t)

#print axioms row_count
#print axioms mem_bad
#print axioms double_uncredited
#print axioms uncredited
#print axioms credited_twice
end NativeSampler.Memory
end
