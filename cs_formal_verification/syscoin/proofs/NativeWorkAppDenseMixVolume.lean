import NativeWorkAppDenseMixSchedule

/-!
The reference experiment gives each original table weight w i for
schedule i. Policy, selector and mixed fuel are fixed per schedule.
The address sum includes every final frame, including live cutoffs.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixVolume

open Finset
open scoped Classical
open DenseMix (Policy)
open DenseMixChoice (Select submit)
open DenseDomain (oracle)
open DenseEightKeys (keys)
open DenseMixSchedule (failed old mass actual excess)

attribute [local irreducible] DenseMix.run DenseMix.advance DenseMix.boot DenseMix.proceed
attribute [local irreducible] DenseMixChoice.submit DenseMixChoice.others DenseEightKeys.keys
attribute [local irreducible] DenseWorkerCharge.losses DenseWorkerCharge.residual
attribute [local irreducible] DenseVisitReceipt.compatible Fintype.card

noncomputable section
variable {m : Nat} {ι : Type} [Fintype ι]
variable (p : ι → Policy m) (b : ι → Select) (n : ι → Nat)

/-- Deduplicate within each actual prefix, then sum over all tables. -/
def reach (q : Policy m) (fuel : Nat) : Nat :=
  ∑ t : Blocks.Table m, (keys (DenseMixChoice.others q fuel (oracle t))).toFinset.card

def volume (w : ι → Nat) : Nat :=
  ∑ i, w i * reach (p i) (n i)

def base224 (w : ι → Nat) : Nat :=
  22599 * mass w m * 2^32 + 31 * volume p n w

theorem weighted (w : ι → Nat) :
    DenseMixSchedule.cost w (failed p b n) * 2^224 ≤
      base224 p n w + DenseMixSchedule.cost w (old p b n) * 2^224 := by
  simp only [base224, DenseMixSchedule.cost, mass, volume, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have one : (failed p b n i).card * 2^224 ≤
      22599 * Fintype.card (Blocks.Table m) * 2^32 +
      31 * reach (p i) (n i) + (old p b n i).card * 2^224 :=
    DenseMixChoice.count (p i) (b i) (n i)
  have h := Nat.mul_le_mul_left (w i) one
  rw [Nat.mul_add, Nat.mul_add] at h
  simp only [Nat.mul_assoc] at h ⊢
  rw [Nat.mul_left_comm (w i) 22599, Nat.mul_left_comm (w i) 31] at h
  exact h

/-- Transfer once for the entire target event, including any additional
reference mass needed to cover the unfinished prefixes. -/
theorem transfer224 (w : ι → Nat) (joint : ι → Blocks.Table m → Nat)
    (event : ι → Finset (Blocks.Table m)) (extra : Nat)
    (cover : DenseMixSchedule.cost w event ≤ DenseMixSchedule.cost w (failed p b n) + extra) :
    actual joint event * 2^224 ≤ base224 p n w +
      (DenseMixSchedule.cost w (old p b n) + (extra + excess w joint)) * 2^224 := by
  have h := (DenseMixSchedule.transfer w joint event).trans
    (Nat.add_le_add_right cover _)
  rw [Nat.add_assoc] at h
  have le := Nat.mul_le_mul_right (2^224) h
  rw [Nat.add_mul] at le
  rw [Nat.add_mul, ← Nat.add_assoc]
  exact le.trans (Nat.add_le_add_right (weighted p b n w) _)

theorem charged224 (w : ι → Nat) (joint : ι → Blocks.Table m → Nat) :
    actual joint (failed p b n) * 2^224 ≤ base224 p n w +
      (DenseMixSchedule.cost w (old p b n) + excess w joint) * 2^224 := by
  simpa only [Nat.zero_add] using
    transfer224 p b n w joint (failed p b n) 0 (Nat.le_add_right _ 0)

theorem convert209 {x y : Nat} (h : x * 2^224 ≤ y * 2^15) :
    x * 2^209 ≤ y := by
  rw [show 224 = 209 + 15 by rfl, pow_add, ← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (by decide)

/-- The noncached allowance is tested once on the weighted sum. -/
theorem charged (w : ι → Nat) (joint : ι → Blocks.Table m → Nat) {a : Nat}
    (same : (∑ i, ∑ t, joint i t) = mass w m)
    (paid : base224 p n w ≤ a * mass w m * 2^15) :
    actual joint (failed p b n) * 2^209 ≤
      a * (∑ i, ∑ t, joint i t) +
        (DenseMixSchedule.cost w (old p b n) + excess w joint) * 2^209 := by
  rw [same]
  apply convert209
  rw [Nat.add_mul, Nat.mul_assoc _ (2^209) (2^15), ← pow_add]
  exact (charged224 p b n w joint).trans (Nat.add_le_add_right paid _)

/-- Sufficient test for the original fixed-fuel event, including the
cached residual and positive schedule excess in the allowance. -/
theorem units (w : ι → Nat) (joint : ι → Blocks.Table m → Nat) {a : Nat}
    (same : (∑ i, ∑ t, joint i t) = mass w m)
    (paid : base224 p n w + (DenseMixSchedule.cost w (old p b n) + excess w joint) * 2^224 ≤
      a * mass w m * 2^15) :
    actual joint (failed p b n) * 2^209 ≤ a * (∑ i, ∑ t, joint i t) := by
  rw [same]
  exact convert209 ((charged224 p b n w joint).trans paid)

/-- A live frame still able to proceed used up the prefix fuel.
A fifth join on the very last instruction is already terminal. -/
def exhausted (i : ι) : Finset (Blocks.Table m) :=
  univ.filter fun t : Blocks.Table m =>
    DenseMix.proceed (DenseMix.run (p i) (n i) DenseMix.boot (oracle t)).value = true

def uncovered (i : ι) : Finset (Blocks.Table m) :=
  exhausted p n i \ failed p b n i

/-- Extra fuel preserves the whole entry after a stop, including its log. -/
theorem freeze (q : Policy m) (fuel more : Nat) (s : DenseMix.Frame)
    (H : DenseDispatch.Oracle)
    (halt : DenseMix.proceed (DenseMix.run q fuel s H).value = false) :
    DenseMix.run q (fuel + more) s H = DenseMix.run q fuel s H := by
  induction fuel generalizing s with
  | zero =>
    rw [Nat.zero_add]
    cases more with
    | zero => rfl
    | succ k =>
      simp only [DenseMix.run, DenseJournal.fixed] at halt
      simp only [DenseMix.run, halt, Bool.false_eq_true, ↓reduceIte]
  | succ fuel ih =>
    rw [Nat.succ_add]
    by_cases live : DenseMix.proceed s = true
    · simp only [DenseMix.run, ite_eq_left live, DenseJournal.nextCall] at halt ⊢
      rw [ih _ halt]
    · simp only [DenseMix.run, ite_eq_right live]

theorem stopped_loss (q : Policy m) (z : Select) (fuel more : Nat)
    (t : Blocks.Table m)
    (halt : DenseMix.proceed (DenseMix.run q fuel DenseMix.boot (oracle t)).value = false)
    (hit : t ∈ DenseWorkerCharge.losses m (submit q z (fuel + more))) :
    t ∈ DenseWorkerCharge.losses m (submit q z fuel) := by
  have eq : submit q z (fuel + more) (oracle t) = submit q z fuel (oracle t) := by
    simp only [submit, freeze q fuel more DenseMix.boot (oracle t) halt]
  simpa only [DenseWorkerCharge.losses, mem_filter, DenseVisitReceipt.compatible, eq]
    using hit

/-- Only exhaustion outside the already counted event needs extra mass. -/
theorem prefix224 (w : ι → Nat) (joint : ι → Blocks.Table m → Nat)
    (event : ι → Finset (Blocks.Table m))
    (cover : ∀ i, event i ⊆ failed p b n i ∪ exhausted p n i) :
    actual joint event * 2^224 ≤ base224 p n w +
      (DenseMixSchedule.cost w (old p b n) + (DenseMixSchedule.cost w (uncovered p b n) + excess w joint)) * 2^224 := by
  apply transfer224 p b n w joint event (DenseMixSchedule.cost w (uncovered p b n))
  simp only [DenseMixSchedule.cost, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have sub : event i ⊆ failed p b n i ∪ uncovered p b n i := by
    intro t ht
    by_cases h : t ∈ failed p b n i
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr
        ⟨(mem_union.mp (cover i ht)).resolve_left h, h⟩)
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))

/-- A conservative test counting every still-live prefix as a loss. -/
theorem including_exhaustion (w : ι → Nat) (joint : ι → Blocks.Table m → Nat)
    {a : Nat} (same : (∑ i, ∑ t, joint i t) = mass w m)
    (paid : base224 p n w +
      (DenseMixSchedule.cost w (old p b n) + (DenseMixSchedule.cost w (uncovered p b n) + excess w joint)) * 2^224 ≤
        a * mass w m * 2^15) :
    actual joint (fun i => failed p b n i ∪ exhausted p n i) * 2^209 ≤
      a * (∑ i, ∑ t, joint i t) := by
  rw [same]
  apply convert209
  refine (prefix224 p b n w joint (fun i => failed p b n i ∪ exhausted p n i) ?_).trans paid
  intro i t ht
  exact ht

/-- One test covers even the union over all longer runs of the same
policy and selector. The witness k may depend on the table. -/
theorem sufficient (w : ι → Nat) (joint : ι → Blocks.Table m → Nat)
    (event : ι → Finset (Blocks.Table m)) {a : Nat}
    (same : (∑ i, ∑ t, joint i t) = mass w m)
    (link : ∀ i t, t ∈ event i → ∃ k : Nat, t ∈ failed p b (fun j => n j + k) i)
    (paid : 22599 * mass w m * 2^32 + 31 * volume p n w +
      (DenseMixSchedule.cost w (old p b n) + (DenseMixSchedule.cost w (uncovered p b n) + excess w joint)) * 2^224 ≤
        a * mass w m * 2^15) :
    actual joint event * 2^209 ≤ a * (∑ i, ∑ t, joint i t) := by
  have cover : ∀ i, event i ⊆ failed p b n i ∪ exhausted p n i := by
    intro i t ht
    obtain ⟨k, hk⟩ := link i t ht
    cases h : DenseMix.proceed (DenseMix.run (p i) (n i) DenseMix.boot (oracle t)).value with
    | false => exact mem_union_left _ (stopped_loss (p i) (b i) (n i) k t h hk)
    | true => exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  rw [same]
  exact convert209 ((prefix224 p b n w joint event cover).trans paid)

#print axioms reach
#print axioms volume
#print axioms base224
#print axioms weighted
#print axioms transfer224
#print axioms charged224
#print axioms convert209
#print axioms charged
#print axioms units
#print axioms exhausted
#print axioms uncovered
#print axioms freeze
#print axioms stopped_loss
#print axioms prefix224
#print axioms including_exhaustion
#print axioms sufficient

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixVolume
