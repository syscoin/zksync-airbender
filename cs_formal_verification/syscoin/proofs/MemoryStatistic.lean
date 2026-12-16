import MemoryProjection
import MemoryHistory
import DigestTable

/-!
SYSCOIN. A precommitted read and write multiset at each queried root.
The chained memory draw uses one finite digest function and charges every
first query, including trials discarded before the work word was used.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 1024
noncomputable section
namespace NativeSampler.Memory
open DrawLayout DrawLayout.Paired Ledger Ledger.QueryOracle Ledger.QueryOracle.History Finset
open scoped Classical
attribute [local irreducible] limit support LookupWork.accepted paid Fintype.card
variable {extra : Nat}

abbrev Plan (extra : Nat) := Rule (Key extra) Digest Trace

def events (plan : Plan extra) : Block.Event (Key extra) Digest 5 :=
  fun h k => paid (plan h k)

def firstHits (plan : Plan extra) (ask : Strategy (Key extra) Digest) (q : Nat) :=
  Block.exposure ask q (link extra) (roots extra) (events plan)

private theorem word_scale (x n P : Nat) (size : n = 2^256)
    (h : 2*x*2^209 ≤ P*n^6) : x ≤ P*2^46*n^5 := by
  rw [size] at *
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < (2:Nat) * 2^209)
  rw [← Nat.mul_assoc, Nat.mul_comm x 2]
  exact h.trans (le_of_eq (by ring))

private theorem compress (x n P total q : Nat) (size : n = 2^256)
    (h : x*n^(5+1) ≤ total*q*(P*2^46*n^5+Block.slack 5 q*n^5)) :
    x*n ≤ total*q*(P*2^46+(5*q+15)) := by
  have pos : 0 < n^5 := by rw [size]; decide +kernel
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc,← Nat.pow_succ',Nat.mul_assoc _ (P * 2^46 + _),Nat.add_mul]
  rw [Block.six] at h
  exact h

private theorem spend (x n P total q : Nat) (size : n = 2^256)
    (h : x*n ≤ total*q*(P*2^46+(5*q+15))) (room : 5*q + 15 ≤ P * 2^46) :
    x * 2^209 ≤ total*q*P := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < (2:Nat)^47)
  rw [Nat.mul_assoc,← Nat.pow_add,show (209:Nat)+47 = 256 from rfl,← size]
  apply h.trans
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add_left room (P * 2^46))).trans
  exact le_of_eq (by ring)

theorem price (t : Trace) :
    (paid t).card ≤ program * 2^46 * Fintype.card Digest ^ 5 :=
  word_scale _ _ _ digest_size (paid_price t)

/-- The explicit term prices any earlier root, earlier child and
return to a previous digest within the same stream. -/
theorem explicit_bound (plan : Plan extra) (ask : Strategy (Key extra) Digest) (q : Nat) :
    (firstHits plan ask q).card * Fintype.card Digest ≤
      Fintype.card (Key extra → Digest) * q * (program * 2^46 + (5*q + 15)) := by
  have h := Block.aggregate ask q (link_injective extra) (roots extra)
    (events plan) (program * 2^46 * Fintype.card Digest ^ 5) (fun h k _ => price (plan h k))
  exact compress _ _ _ _ _ digest_size h

/-- Preserve the original full fourfold program allowance whenever
the explicit revisit term fits its unused half. -/
theorem credited (plan : Plan extra) (ask : Strategy (Key extra) Digest) (q : Nat)
    (room : 5*q + 15 ≤ program * 2^46) :
    (firstHits plan ask q).card * 2^209 ≤ Fintype.card (Key extra → Digest) * q * program :=
  spend _ _ _ _ _ digest_size (explicit_bound plan ask q) room

#print axioms price
#print axioms explicit_bound
#print axioms credited
end NativeSampler.Memory
end
