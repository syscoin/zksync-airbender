import FirstOffers

/-!
SYSCOIN. Project the table-specific price to separate resource counts.
Lookup units use the actual FF09 circuit mix. Count all proposed memory
tests, but only one revisit penalty per active root. Calls to a second
primitive and repeated calls contribute no new Blake child coordinates.
-/
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 1024
noncomputable section
namespace NativeSampler.Joint
open Finset DrawLayout Ledger Ledger.QueryOracle Ledger.QueryOracle.History
open scoped Classical
attribute [local irreducible] limit Fintype.card

def memoryWalk (m : Menu) := if m.memories = ∅ then 0 else 1
def lookupWalk (m : Menu) := if m.memories = ∅ ∧ m.lookups ≠ ∅ then 1 else 0

private theorem bill_le (empty noLookup : Prop) [Decidable empty] [Decidable noLookup]
    (u y c C : Nat) (le : c ≤ C) :
    (if empty then if noLookup then 0 else u + c else u + y + (5*c+10)) ≤
      u + y + (if empty then 0 else 1) * (5*C+10) +
      (if empty ∧ ¬ noLookup then 1 else 0) * C := by
  by_cases a : empty <;> by_cases b : noLookup <;> simp [a,b] <;> omega

theorem detailed (m : Menu) (c C : Nat) (le : c ≤ C) :
    debit m c ≤ amount m * 2^47 + m.memories.card * (program * 2^46) +
      memoryWalk m * (5*C+10) + lookupWalk m * C :=
  bill_le (m.memories = ∅) (m.lookups = ∅) (amount m * 2^47)
    (m.memories.card * (program * 2^46)) c C le

theorem enough {C : Nat} (bound : C ≤ 2^93) : 5*C + 10 ≤ program * 2^46 :=
  (Nat.add_le_add_right (Nat.mul_le_mul_left 5 bound) 10).trans (by decide +kernel)

def invoiced (L M R U C : Nat) :=
  L * 2^47 + M * (program * 2^46) + R * (5*C+10) + U * C

theorem carried {L M R U C : Nat} (room : 5*C + 10 ≤ program * 2^46) (once : R ≤ M) :
    invoiced L M R U C ≤ (L + M * program) * 2^47 + U * C := by
  unfold invoiced
  apply Nat.add_le_add_right
  apply (Nat.add_le_add_left (Nat.mul_le_mul once room) _).trans
  exact le_of_eq (by ring)

private theorem prior_sub {K A : Type} [DecidableEq K] [Fintype A]
    (step : A → K) (ask : Strategy K A) (f : K → A) (q : Nat) (k : K) :
    (Block.children step (QueryOracle.Joint.prior (before ask f k q []))).card ≤
      (Block.children step (seen ask f q [])).card := by
  apply card_le_card
  intro a ha
  have old : step a ∈ (before ask f k q []).map Prod.fst :=
    List.mem_toFinset.mp (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,by simpa using Chain.prior_seen ask f k q [] old⟩

variable {extra : Nat} {B : Type} [DecidableEq B]
variable (p : Schedule extra B) (ask : Strategy (Address extra B) Digest) (q : Nat)
    (f : Table extra B)

def children :=
  (Block.children (branch extra B) (seen ask f q [])).card

theorem earlier_children (k : Address extra B) :
    (Block.children (branch extra B) (QueryOracle.Joint.prior (before ask f k q []))).card ≤
      children ask q f := prior_sub _ ask f q k

def roots := (seen ask f q []).filter IsRoot

def tally (w : Menu → Nat) :=
  ∑ k ∈ roots ask q f, w (p (before ask f k q []) k)

def units := tally p ask q f amount
def tests := tally p ask q f fun m => m.memories.card
def longWalks := tally p ask q f memoryWalk
def shortWalks := tally p ask q f lookupWalk

theorem walks : longWalks p ask q f ≤ tests p ask q f := by
  apply sum_le_sum
  intro k _
  unfold memoryWalk
  split
  · exact Nat.zero_le _
  · rename_i hs
    exact card_pos.mpr (nonempty_iff_ne_empty.mpr hs)

theorem total (C : Nat) (bound : children ask q f ≤ C) :
    QueryOracle.Joint.bill ask q (debitAt p) f ≤
      invoiced (units p ask q f) (tests p ask q f) (longWalks p ask q f)
        (shortWalks p ask q f) C := by
  unfold QueryOracle.Joint.bill debitAt
  rw [← sum_filter]
  unfold invoiced units tests longWalks shortWalks tally roots
  simp only [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun k _ => detailed _ _ C ((earlier_children ask q f k).trans bound)

theorem compact (C : Nat) (bound : children ask q f ≤ C)
    (room : 5*C+10 ≤ program * 2^46) :
    QueryOracle.Joint.bill ask q (debitAt p) f ≤
      (units p ask q f + tests p ask q f * program) * 2^47 + shortWalks p ask q f * C :=
  (total p ask q f C bound).trans (carried room (walks p ask q f))

#print axioms detailed
#print axioms enough
#print axioms carried
#print axioms earlier_children
#print axioms walks
#print axioms total
#print axioms compact
end NativeSampler.Joint
end
