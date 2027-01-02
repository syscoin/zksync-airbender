import NativeWorkCoreDescent
import NativeWorkBudgetProjection

/-!
Transfer the existing bounded-caller estimate to the three-state Core
model. An observation only covers its selected batch and its own NC4
wire. A successful comparison alone does not select a journal. Missing
or different evidence remains in the original population.

This is a separate route from the full-cap slot theorem. It uses the
existing measured positions, prices and fixed-input assumptions.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreMeasured

open Finset WorkView WorkStops.CPU
open FixedInputs (Family)
open BudgetProjection (Evidence)
open CoreDescent (Trial)
open NativeChain.Boundary (typed)
open V33.Guest (Buf key regs receiptId queryBytes outputStatement)
open ReleaseCertificate (observation)
open ReleaseReadback (model)
open scoped Classical

attribute [local irreducible] V33.Guest.keccak V33.NativeRoute.Release.output
  ReleaseStream.readWire Fintype.card NativeSampler.limit NativeMemoryTrials.space

variable {C L W S K α β U : Type}
variable (a : Family C L W S K α) (obs : C → Evidence β)

/-- Reconstruct the wire of the actual recorded stop, before projecting
any output. The definition also covers an aborted journal. -/
def wire (x : C) : Buf :=
  (FixedInputs.finish (a.selected x) (a.program x)
    (Chronology.seen (obs x).journal)).wire

/-- Recover the full worker bytes and the public pair from a successful
replay. No injectivity of the carrier hash or of the journal map is used. -/
theorem replay_bytes (x : C) (ok : BudgetProjection.replay a obs x ≠ none) :
    (CoreStatus.invoke true true .joined (wire a obs x)).output =
      some (queryBytes (a.selected x).batch) ∧
    BudgetProjection.replay a obs x = some
      (regs key, regs (outputStatement (a.selected x).batch)) := by
  obtain ⟨_,_,o,⟨ticket,h,d⟩,_,verified,result⟩ :=
    BudgetProjection.replay_stop a obs x ok
  obtain ⟨_,_,_,_,cpu,_⟩ := HistoryRead.checks (BudgetProjection.checked verified).1
  obtain ⟨_,_,_,_,_,_,_,run⟩ := HistoryRead.cpu_checked cpu
  have pass := (ReleaseStream.cpu_checked run).1
  have inspection := (ReleaseStream.inspect_stream (bits := 32) le_rfl (fun _ => 0) pass).1
  obtain ⟨bytes,_,_,pair,_⟩ := ReleaseReadback.layout inspection
  have eq := Option.some.inj
    ((ReleaseStream.layout (ReleaseStream.validate_iff.mp pass).1).1.symm.trans pair)
  have batch :
      ((FixedInputs.game (a.selected x) (a.program x)).finish
        (Chronology.seen (obs x).journal)).batch = (a.selected x).batch := by
    change (FixedInputs.finish (a.selected x) (a.program x)
      (Chronology.seen (obs x).journal)).batch = _
    have stop := FixedInputs.finish_eq (a.selected x) (a.program x)
      (Chronology.seen (obs x).journal)
    exact congrArg (fun q => q.batch) stop
  rw [batch] at bytes eq
  constructor
  · rw [CoreStatus.outputs,CoreResult.returned (bits := 32) le_rfl (fun _ => 0)]
    exact bytes
  · exact result.trans (congrArg some eq)

/-- Same job, same proof bytes and an accepted history. This predicate
is external evidence. Core itself does not run the history checker. -/
def Matched (t : Trial U) (x : C) : Prop :=
  t.job.batch = (a.selected x).batch ∧ t.wire = wire a obs x ∧
    BudgetProjection.replay a obs x ≠ none

def accepts (t : Trial U) : Prop :=
  CoreStatus.verify t.path t.wire (typed (receiptId t.job.batch)) = .valid

theorem matched_iff {t : Trial U} {x : C} (m : Matched a obs t x) :
    accepts t ↔ t.path = .joined := by
  have bytes := (replay_bytes a obs x m.2.2).1
  rw [CoreStatus.outputs] at bytes
  unfold accepts
  rw [CoreStatus.valid_iff]
  constructor
  · exact fun pass => ((CoreResult.checked_iff ..).mp pass).1
  · intro joined
    rw [joined,m.1,m.2.1]
    exact (CoreResult.call_iff ..).mpr ⟨_,bytes,rfl⟩

/-- A checked guest tape is an alternative source of execution evidence,
even when an observation is missing. The expected output is always
computed for the actual trial's batch. -/
def independent (a : Family C L W S K α) (t : Trial U) (x : C) : Bool :=
  let p := a.input (a.tag x)
  CoreStatus.checkReplay t.path t.wire (GuestRun.compile p.image) p.text
    p.budget p.raw t.job.batch

def unsupported (a : Family C L W S K α) (t : Trial U) (x : C) : Prop :=
  let p := a.input (a.tag x)
  CoreDescent.wrong t p.image p.text p.budget

theorem no_independent {t : Trial U} {x : C} (bad : unsupported a t x) :
    independent a t x = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  unfold independent at ok
  exact bad.2 ⟨_,((CoreStatus.replay_iff ..).mp ok).2.2⟩

/-- On a replayed job the ledger tests the fixed tape. Absence of
any suitable tape in particular implies failure of that tape. -/
def recorded (valid : NativeChain.Digest → Prop) (x : C) : Prop :=
  NativeReceiptBudget.wrong (model valid)
    (observation (a.input (a.tag x)) (BudgetProjection.replay a obs x))

theorem recorded_iff (valid : NativeChain.Digest → Prop) (x : C)
    (ok : BudgetProjection.replay a obs x ≠ none) :
    recorded a obs valid x ↔ ¬ GuestInput.runs (a.input (a.tag x))
      (regs (outputStatement (a.selected x).batch)) := by
  unfold recorded
  rw [(replay_bytes a obs x ok).2]
  constructor
  · rintro ⟨id,claim,res,why⟩
    change some (regs key,regs (outputStatement (a.selected x).batch)) =
      some (id,claim) at res
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj res)
    rcases why with mismatch | failed
    · exact (mismatch V33.Pinned.registered).elim
    · exact failed
  · intro failed
    exact ⟨_,_,rfl,.inr failed⟩

def missing (t : Trial U) (x : C) : Prop :=
  accepts t ∧ ¬ Matched a obs t x ∧ independent a t x = false

/-- Compare the input preimage and the full output encoding. Equality
of two receipt digests alone would give no such constructor equality. -/
def sameBatch (u v : V33.Guest.Batch) : Bool :=
  decide (V33.Guest.inputBytes u = V33.Guest.inputBytes v ∧
    V33.Guest.out u = V33.Guest.out v)

theorem sameBatch_iff (u v : V33.Guest.Batch) : sameBatch u v = true ↔ u = v := by
  rw [sameBatch,decide_eq_true_eq]
  constructor
  · rintro ⟨inputs,fields⟩
    rw [V33.Guest.inputBytes_eq,V33.Guest.inputBytes_eq] at inputs
    obtain ⟨prior,next,_⟩ := V33.Guest.public_eq V33.Guest.keccak u v inputs
    exact V33.Guest.encoded_eq u v prior next fields
  · rintro rfl
    exact ⟨rfl,rfl⟩

/-- Only an affirmative native result requires evidence. Test the exact
batch and wire before using an observation. Otherwise try the guest. -/
def flag (t : Trial U) (x : C) : Bool :=
  if CoreStatus.verify t.path t.wire (typed (receiptId t.job.batch)) = .valid then
    if sameBatch t.job.batch (a.selected x).batch = true ∧
        t.wire = wire a obs x ∧ (BudgetProjection.replay a obs x).isSome = true
    then false
    else !(independent a t x)
  else false

theorem flag_iff (t : Trial U) (x : C) :
    flag a obs t x = true ↔ missing a obs t x := by
  have link : (sameBatch t.job.batch (a.selected x).batch = true ∧
      t.wire = wire a obs x ∧ (BudgetProjection.replay a obs x).isSome = true) ↔
      Matched a obs t x := by
    unfold Matched
    rw [sameBatch_iff,Option.isSome_iff_ne_none]
  unfold flag missing accepts
  split
  · rename_i pass
    split
    · rename_i hit
      exact iff_of_false (by decide) (fun bad => bad.2.1 (link.mp hit))
    · rename_i miss
      have gap : ¬ Matched a obs t x := fun h => miss (link.mpr h)
      rw [and_iff_right pass,and_iff_right gap]
      cases independent a t x <;> decide
  · rename_i rejected
    exact iff_of_false (by decide) (fun bad => rejected bad.1)

theorem split_loss (valid : NativeChain.Digest → Prop) {t : Trial U} {x : C}
    (bad : unsupported a t x) : recorded a obs valid x ∨ missing a obs t x := by
  by_cases m : Matched a obs t x
  · left
    apply (recorded_iff a obs valid x m.2.2).mpr
    intro ran
    rw [← m.1] at ran
    exact bad.2 ⟨_,(GuestInput.input_iff _ _).mp ran⟩
  · exact .inr ⟨bad.1,m,no_independent a bad⟩

variable (trial : C → Trial U) (cs : Finset C)

def uncovered : Nat := (cs.filter fun x => flag a obs (trial x) x = true).card

/-- The loss in the measured model and all uncovered
native returns are added on the original population. A rejected or
unavailable trial never has to supply a replay or an execution. -/
theorem count (valid : NativeChain.Digest → Prop) :
    (cs.filter fun x => unsupported a (trial x) x).card ≤
      (cs.filter (recorded a obs valid)).card + uncovered a obs trial cs := by
  unfold uncovered
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨mem,bad⟩ := mem_filter.mp hx
  exact mem_union.mpr ((split_loss a obs valid bad).imp
    (fun h => mem_filter.mpr ⟨mem,h⟩)
    (fun h => mem_filter.mpr ⟨mem,(flag_iff a obs (trial x) x).mpr h⟩))

variable {bits r₁ r₂ transport : Nat} {fallback : Adapter.Reader}
variable (joined : ∀ c, WorkStops.CPU.Bridge.Sequence.Joined
  (FixedInputs.policy (a.program c)) (a.program c).count [])

/-- Reuse the existing scheduled bound for the replay population.
Any loss from transferring to Core is accounted for separately. -/
theorem measured [DecidableEq L] (valid : NativeChain.Digest → Prop)
    (width : 32 ≤ bits) (live : cs.Nonempty) (e : Nat)
    (localData : ∀ x ∈ cs, MeasuredBudget.LocalEvidence
      (BudgetProjection.runOf a joined x) (a.input (a.tag x))
      valid bits fallback r₁ r₂ transport)
    (paid : r₁ + r₂ + transport ≤ MeasuredBudget.publicRoom) :
    0 < cs.card ∧
      (cs.filter (recorded a obs valid)).card * 2^140 ≤ cs.card := by
  exact BudgetProjection.admitted_140 a obs joined valid width
    cs live (fun _ => true) e localData paid

/-- This transfer uses the existing scheduled 140-bit hypotheses.
The extra term is measured relative
to all trials. Its bound is a separate obligation. -/
theorem native_138 [DecidableEq L] (valid : NativeChain.Digest → Prop)
    (width : 32 ≤ bits) (live : cs.Nonempty) (e : Nat)
    (localData : ∀ x ∈ cs, MeasuredBudget.LocalEvidence
      (BudgetProjection.runOf a joined x) (a.input (a.tag x))
      valid bits fallback r₁ r₂ transport)
    (paid : r₁ + r₂ + transport ≤ MeasuredBudget.publicRoom)
    (outside : uncovered a obs trial cs * 2^140 ≤ 3 * cs.card) :
    0 < cs.card ∧
      (cs.filter fun x => unsupported a (trial x) x).card * 2^138 ≤ cs.card := by
  obtain ⟨pos,inside⟩ := measured a obs cs joined valid width live e localData paid
  have total := Nat.mul_le_mul_right (2^140) (count a obs trial cs valid)
  rw [Nat.add_mul] at total
  have cost := total.trans (Nat.add_le_add inside outside)
  refine ⟨pos,Nat.le_of_mul_le_mul_right ?_ (by decide : 0 < (4:Nat))⟩
  rw [Nat.mul_assoc,show (2:Nat)^138 * 4 = 2^140 by decide]
  exact cost.trans (by omega)

#print axioms replay_bytes
#print axioms matched_iff
#print axioms no_independent
#print axioms recorded_iff
#print axioms sameBatch_iff
#print axioms flag_iff
#print axioms split_loss
#print axioms count
#print axioms measured
#print axioms native_138

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.CoreMeasured
end
