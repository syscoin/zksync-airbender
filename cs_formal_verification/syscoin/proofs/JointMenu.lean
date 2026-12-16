import PrefixCost
import MemoryStatistic
import LookupBridge
import LookupPoles

/-!
SYSCOIN. A ten-word Blake input can have several memory and lookup
purposes. All of them see the same first two digests. Price the union
on one six-digest space, keeping the shorter special case for lookups.
-/
set_option autoImplicit false
set_option maxHeartbeats 235000
set_option maxRecDepth 1024
noncomputable section
namespace NativeSampler.Joint
open Finset DrawLayout DrawLayout.Paired Ledger
open Syscoin.BabyBear6.E39610A6
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] limit support LookupWork.accepted Fintype.card

structure Lookup where
  kind : Kind
  terms : List (L × LookupWork.Tuple kind)
  within : terms.length ≤ (lookupLayout kind).fractions

def Lookup.bad (x : Lookup) :=
  covered (table .ff09 x.kind).work (LookupWork.exceptions x.terms)

theorem lookup_price (x : Lookup) :
    x.bad.card ≤ LookupWork.charge x.kind * 2^47 * Fintype.card Digest :=
  covered_price (LookupWork.work_limit x.kind) _ (LookupWork.layout_exceptions x.within)

structure Menu where
  lookups : Finset Lookup
  memories : Finset Memory.Trace

variable (m : Menu)

def amount := ∑ x ∈ m.lookups, LookupWork.charge x.kind

def pairs := m.lookups.biUnion Lookup.bad

def short := QueryOracle.Block.short (pairs m)

def padded := QueryOracle.Block.padded (pairs m)

def long := padded m ∪ m.memories.biUnion Memory.paid

def base := amount m * 2^47 + m.memories.card * (program * 2^46)

theorem pairs_price : (pairs m).card ≤ amount m * 2^47 * Fintype.card Digest := by
  unfold amount pairs
  rw [sum_mul,sum_mul]
  exact card_biUnion_le.trans (sum_le_sum fun x _ => lookup_price x)

theorem short_price :
    (short m).card ≤ amount m * 2^47 * Fintype.card Digest ^ 1 :=
  QueryOracle.Block.short_price _ (pairs_price m)

theorem padded_price :
    (padded m).card ≤ amount m * 2^47 * Fintype.card Digest ^ 5 :=
  QueryOracle.Block.padded_price _ (pairs_price m)

private theorem from_each {X Y : Type} [DecidableEq Y] (s : Finset X) (f : X → Finset Y)
    (rate : Nat) (price : ∀ x, (f x).card ≤ rate) :
    (s.biUnion f).card ≤ s.card * rate := by
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ => price x

private theorem mix_price {X Y : Type} [DecidableEq Y] (s : Finset X) (f : X → Finset Y)
    (p : Finset Y) (a b factor : Nat) (left : p.card ≤ a * factor)
    (right : ∀ x, (f x).card ≤ b * factor) :
    (p ∪ s.biUnion f).card ≤ (a + s.card * b) * factor := by
  rw [Nat.add_mul,Nat.mul_assoc s.card]
  exact (card_union_le p (s.biUnion f)).trans (Nat.add_le_add left (from_each s f _ right))

theorem long_price :
    (long m).card ≤ base m * Fintype.card Digest ^ 5 :=
  mix_price m.memories Memory.paid (padded m) (amount m * 2^47) (program * 2^46)
    (Fintype.card Digest ^ 5) (padded_price m) Memory.price

theorem long_event (d : Memory.Batch) :
    d ∈ long m ↔ (∃ x ∈ m.lookups, (d 0,d 1) ∈ x.bad) ∨
      (∃ t ∈ m.memories, d ∈ Memory.paid t) := by
  simp only [long,padded,QueryOracle.Block.padded,pairs,mem_union,mem_biUnion,mem_filter,mem_univ,true_and]

#print axioms lookup_price
#print axioms pairs_price
#print axioms short_price
#print axioms padded_price
#print axioms long_price
#print axioms long_event
end NativeSampler.Joint
end
