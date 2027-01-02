import NativeReceiptBudget
import DelegationCoverage
import MemoryProjection

/-!
FF09 shared memory in the native trial ledger. The exceptional set comes
from the two actual multisets in the model, including repeated factors.
A clean step implies matching whenever the 19-bit work and product checks
both succeed. The six-digest calculation below concerns a uniform product
of digests. A concrete hash chain still needs an oracle reduction.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeMemoryTrials
open Finset NativeAttempts FreshTrials
open NativeSampler (limit support)
open NativeSampler.Memory
open Syscoin.BabyBear6.E39610A6 Syscoin.BabyBear6.E39610A6.Native
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] limit NativeSampler.LookupWork.all Fintype.card support

abbrev Draw := Challenges Lane
def space : Finset Draw := univ
theorem size : space.card = Fintype.card Draw := @card_univ Draw _
attribute [local irreducible] bad space paid

private theorem small (t : Trace) :
    (bad t).card * 2^192 ≤ 729 * SharedCharge.degree * space.card :=
  (uncredited t).trans (Nat.mul_le_mul_left _ size.ge)

/-- No supplied small-event or multiset-matching hypothesis. Trace
carries the checked per-side bounds required by the product theorem. -/
def action (t : Trace) : Action space :=
  .memory (bad t) (small t)

theorem charge (t : Trace) :
    (action t).slot = some Slot.memory ∧ price (action t).choice = program :=
  ⟨rfl,rfl⟩

def agrees (t : Trace) (d : Draw) : Prop :=
  accumulated (value encoding) d t.reads = accumulated (value encoding) d t.writes

theorem hit_iff (t : Trace) (x : Reply Draw)
    (live : x ∈ draws space) :
    x ∈ hits (action t).choice ↔ x.2.1 ≤ (limit - 1) >>> 19 ∧
      t.reads ≠ t.writes ∧ agrees t x.2.2 := by
  rw [draws,mem_product,mem_product] at live
  obtain ⟨left,right⟩ := live
  have work := right.1
  rw [action,Action.choice,hits,mem_product,and_iff_right left,mem_product,
    NativeSampler.LookupWork.accepted,mem_filter,and_iff_right work,mem_bad,
    Nat.shiftRight_eq_div_pow,agrees]

/-- Later history is stored newest first, so any earlier clean step carries
the same guarantee. No requirement that all programs share a trace. -/
theorem clean_rows (plan : NativeAttempts.Plan space) (t : Trace)
    (later prior : List (Reply Draw)) (x : Reply Draw)
    (clean : NativeReceiptBudget.clean plan (later ++ x :: prior))
    (atStep : plan prior = action t) (live : x ∈ draws space)
    (work : x.2.1 ≤ (limit - 1) >>> 19) (productOK : agrees t x.2.2) :
    t.reads = t.writes := by
  induction later with
  | nil =>
    have miss := clean.2
    rw [atStep,hit_iff _ _ live] at miss
    exact Classical.byContradiction fun ne => miss ⟨work,ne,productOK⟩
  | cons _ _ ih => exact ih clean.1

/-- Exact compatibility with the six-digest projection. The lookup
coordinates only pad out the common reply domain. -/
theorem projected_hit (t : Trace) (b : Batch)
    {left : Nat × NativeSampler.LookupWork.Pair} (ok : left ∈ NativeSampler.LookupWork.all) :
    (left,(view b).1) ∈ hits (action t).choice ↔ b ∈ paid t := by
  rw [action,Action.choice,hits,mem_product,and_iff_right ok,
    paid,mem_filter,and_iff_right (mem_univ b)]

open Syscoin.DelegationCoverage in
/-- The single decoder must describe the emitted ports on both sides.
Call decoding, activity, timestamp ranges and separation of ordinary
traffic remain explicit. No caller/worker matching premise is used. -/
structure Ports (t : NativeSampler.Memory.Trace) (logical : Syscoin.DelegationCoverage.Trace) where
  decode : NativeSampler.Memory.Row L → Token
  reads : t.reads.map decode = (logical.reads : Multiset Token)
  writes : t.writes.map decode = (logical.writes : Multiset Token)
  machine : ∀ c ∈ logical.machine, c.Valid
  workers : ∀ w ∈ logical.workers, w.Valid
  readSpace : ∀ x ∈ logical.otherReads, Ordinary x
  writeSpace : ∀ x ∈ logical.otherWrites, Ordinary x

theorem Ports.valid {t : Trace} {logical : Syscoin.DelegationCoverage.Trace}
    (p : Ports t logical) (equal : t.reads = t.writes) :
    Syscoin.DelegationCoverage.Valid logical := by
  refine ⟨p.machine,p.workers,p.readSpace,p.writeSpace,Multiset.coe_eq_coe.mp ?_⟩
  rw [← p.writes,← p.reads,equal]

open Syscoin.DelegationCoverage in
theorem clean_coverage (plan : NativeAttempts.Plan space)
    (t : NativeSampler.Memory.Trace) {logical : Syscoin.DelegationCoverage.Trace}
    (ports : Ports t logical) (later prior : List (Reply Draw)) (x : Reply Draw)
    (clean : NativeReceiptBudget.clean plan (later ++ x :: prior))
    (atStep : plan prior = action t) (live : x ∈ draws space)
    (work : x.2.1 ≤ (limit - 1) >>> 19) (productOK : agrees t x.2.2) :
    (calls logical.machine).Perm (events logical.workers) ∧
    (logical.machine.Pairwise (fun a b => a.cycle ≠ b.cycle) →
      ∀ c ∈ logical.machine, ((events logical.workers).map Request.time).count (c.start + 1) = 1) := by
  have valid := ports.valid (clean_rows plan t later prior x clean atStep live work productOK)
  exact ⟨coverage valid,exactly_once valid⟩

#print axioms size
#print axioms charge
#print axioms hit_iff
#print axioms clean_rows
#print axioms projected_hit
#print axioms Ports.valid
#print axioms clean_coverage
end Ledger.NativeMemoryTrials
end
