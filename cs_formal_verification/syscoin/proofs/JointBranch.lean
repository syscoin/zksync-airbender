import JointMenu
import JointPrice

/-!
SYSCOIN. The first answer is shared by all selected uses of a root.
Charge a single chain revisit allowance for that root. The allowance
depends only on already queried Blake child coordinates.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 1024
noncomputable section
namespace NativeSampler.Joint
open Finset DrawLayout DrawLayout.Paired Ledger Ledger.QueryOracle Ledger.QueryOracle.Block
open scoped Classical
attribute [local irreducible] limit Fintype.card

def debit (m : Menu) (c : Nat) :=
  if m.memories = ∅ then
    if m.lookups = ∅ then 0 else amount m * 2^47 + c
  else base m + (5*c + 10)

variable {K : Type} [DecidableEq K] {step : Digest → K} {k : K}

def hit (m : Menu) (step : Digest → K) (k : K) (f : K → Digest) :=
  (∃ x ∈ m.lookups, (f k, f (step (f k))) ∈ x.bad) ∨
  (∃ t ∈ m.memories, run f step 6 k ∈ Memory.paid t)

omit [DecidableEq K] in
theorem as_long (m : Menu) (f : K → Digest) :
    hit m step k f ↔ run f step 6 k ∈ long m := by
  rw [long_event]
  rfl

omit [DecidableEq K] in
theorem as_short (m : Menu) (empty : m.memories = ∅) (f : K → Digest) :
    hit m step k f ↔ run f step 2 k ∈ short m := by
  simp only [hit,empty,notMem_empty,false_and,exists_false,or_false,
    NativeSampler.Joint.short,Block.short,pairs,mem_filter,mem_univ,true_and,mem_biUnion]
  rfl

theorem summed (m : Menu) (inject : Function.Injective step) (apart : ∀ a, step a ≠ k)
    {pool : Finset (K → Digest)} {known : Finset K}
    (avail : Free pool known) (fresh : k ∉ known) :
    (QueryOracle.Joint.capture pool (hit m step k)).card * Fintype.card Digest ≤
      pool.card * debit m (children step known).card := by
  have pos : 0 < Fintype.card Digest := by rw [digest_size]; exact Nat.two_pow_pos _
  unfold debit
  by_cases emp : m.memories = ∅
  · rw [ite_eq_left emp]
    by_cases none : m.lookups = ∅
    · rw [ite_eq_left none]
      have nil : QueryOracle.Joint.capture pool (hit m step k) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro f hf
        have h := (QueryOracle.Joint.captured.mp hf).2
        simp [hit,emp,none] at h
      rw [nil,card_empty,Nat.zero_mul,Nat.mul_zero]
    · rw [ite_eq_right none, ← one (children step known).card]
      apply le_trans _ (QueryOracle.Joint.block inject apart (short m) _ (short_price m)
        avail fresh pos)
      apply Nat.mul_le_mul_right
      apply card_le_card
      intro f hf
      obtain ⟨ok,h⟩ := QueryOracle.Joint.captured.mp hf
      exact mem_filter.mpr ⟨ok,(as_short m emp f).mp h⟩
  · rw [ite_eq_right emp, ← five (children step known).card]
    apply le_trans _ (QueryOracle.Joint.block inject apart (long m) _ (long_price m)
      avail fresh pos)
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro f hf
    obtain ⟨ok,h⟩ := QueryOracle.Joint.captured.mp hf
    exact mem_filter.mpr ⟨ok,(as_long m f).mp h⟩

#print axioms as_long
#print axioms as_short
#print axioms summed
end NativeSampler.Joint
end
