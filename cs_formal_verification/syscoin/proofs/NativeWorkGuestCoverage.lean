import NativeWorkLocalPrices
import NativeWorkGuestCycles

/-!
Bind independently checked guest executions to the fixed selections of
the release population. A certificate records the measured cycle count
and the original execution limit separately.

The execution check includes the stationary instruction. The bounded
execution predicate can already hold at the first visit to the halt PC.
Use GuestRun.threshold to retain that distinction.

Certificates may be shared by population members with the same selected
input. The original population and all receipt costs remain unchanged.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GuestCoverage

open WorkStops
open V33.Guest (inputBytes out regs outputStatement)
open V33.Guest.Boot (InputExecution)
open FixedInputs (Selection Family)
open BudgetProjection (Evidence Result errors)
open ReleaseCertificate (observation)
open ReleaseReadback (model)

attribute [local irreducible] GuestCycles.execute GuestSample.check
  GuestRun.step V33.Group4.Guest.accepts V33.Guest.keccak
  V33.Guest.inputBytes V33.Guest.out ReleaseReadback.model

variable {W S K α C T β : Type} {n bits : Nat}

/-- A successful cycle check, retaining the actual computation and its
input. The budget is the scan limit, not the measured cycle count. -/
structure Certified where
  code : GuestRun.Code
  text : ByteArray
  budget : Nat
  sample : GuestSample.Input
  cycles : Nat
  report : GuestSample.Report
  checked :
    GuestCycles.execute code text budget sample = some (cycles, report)

/-- Build a certificate directly from the captured executable inputs. -/
def certify (image text : ByteArray) (budget : Nat)
    (sample : GuestSample.Input) : Option Certified :=
  let code := GuestRun.compile image
  match h : GuestCycles.execute code text budget sample with
  | none => none
  | some (cycles, report) =>
    some ⟨code, text, budget, sample, cycles, report, h⟩

/-- Check the complete selected image, text and serialized input.
The two batch encodings allow GuestSample.unique to recover equality
of the actual Batch values without assuming hash injectivity. -/
def sameInput (r : Certified) (image text : ByteArray) (raw : V33.Guest.Buf)
    (budget : Nat) (b : V33.Guest.Batch) : Bool :=
  decide (
    r.code.image.data = image.data ∧
    r.text.data = text.data ∧
    r.sample.tape = raw ∧
    r.budget = budget ∧
    inputBytes b = r.sample.preimage ∧
    out b = r.sample.fields)

def binds (r : Certified) (i : Selection W) : Bool :=
  sameInput r i.guest.image i.guest.text i.guest.raw i.guest.budget i.batch

/-- Equality of the entire underlying arrays determines the byte strings. -/
theorem bytes_equal {x y : ByteArray} (h : x.data = y.data) :
    x = y := by
  cases x
  cases y
  exact congrArg (fun a : Array UInt8 => (⟨a⟩ : ByteArray)) h

/-- The executable binding test is equivalent to agreement of the five
semantic inputs of the guest execution predicate. -/
theorem binds_iff (r : Certified) (i : Selection W) :
    binds r i = true ↔
      r.code.image = i.guest.image ∧
      r.text = i.guest.text ∧
      r.sample.tape = i.guest.raw ∧
      r.budget = i.guest.budget ∧
      r.report.b = i.batch := by
  rw [binds, sameInput, decide_eq_true_eq]
  have checked := (GuestCycles.verified r.checked).1
  constructor
  · rintro ⟨image, text, tape, budget, preimage, fields⟩
    exact ⟨bytes_equal image, bytes_equal text, tape, budget,
      GuestSample.unique checked i.batch preimage fields⟩
  · rintro ⟨image, text, tape, budget, batch⟩
    obtain ⟨_, fields, preimage, _⟩ := GuestSample.exact_data checked
    exact ⟨congrArg ByteArray.data image,
      congrArg ByteArray.data text, tape, budget,
      (congrArg inputBytes batch.symm).trans preimage,
      (congrArg out batch.symm).trans fields⟩

/-- Extract an exact execution threshold from the successful cycle run.
The first halt visit can precede the stationary instruction counted by
GuestCycles. No equality between these two counts is required. -/
theorem execution_threshold (r : Certified) :
    0 < r.cycles ∧ r.cycles ≤ r.budget ∧
    ∃ j : Nat, j ≤ r.cycles ∧
      ∀ k : Nat,
        InputExecution r.code.image r.text k r.sample.tape r.report.b ↔
          j ≤ k := by
  obtain ⟨_, pos, le, execution, _⟩ := GuestCycles.verified r.checked
  obtain ⟨inventory, j, u, hit, done⟩ :=
    (GuestRun.halt_iff (c := r.code) (text := r.text)
      (budget := r.cycles) (bs := r.sample.tape)
      (b := r.report.b)).mp execution
  have output :=
    (GuestRun.output_iff (c := r.code) (s := u)
      (b := r.report.b)).mpr done
  refine ⟨pos, le, j, (GuestRun.halt_sound hit).1, ?_⟩
  intro k
  rw [GuestRun.threshold hit, and_iff_right inventory,
    and_iff_left output]

/-- A replay establishes execution at every budget covering its
measured cycle count. No extra instructions need to be executed. -/
theorem execution_at (r : Certified) (k : Nat)
    (enough : r.cycles ≤ k) :
    InputExecution r.code.image r.text k r.sample.tape r.report.b := by
  obtain ⟨_, _, j, early, threshold⟩ := execution_threshold r
  exact (threshold k).mpr (Nat.le_trans early enough)

/-- Recover the selected decoded tape and the original bounded
execution predicate from one successful binding test. -/
theorem selected_execution (r : Certified) (i : Selection W)
    (ok : binds r i = true) :
    NC4.Sparse.wordsOf r.sample.tape = some i.guest.tape ∧
    InputExecution i.guest.image i.guest.text i.guest.budget
      i.guest.raw i.batch := by
  obtain ⟨image, text, tape, budget, batch⟩ :=
    (binds_iff r i).mp ok
  have le := (GuestCycles.verified r.checked).2.2.1
  have execution := execution_at r r.budget le
  rw [image, text, tape, budget, batch] at execution
  exact ⟨by rw [tape, i.guest.decoded], execution⟩

/-- The same machine execution supplies the original application
semantics on the selected guest input. -/
theorem selected_runs (r : Certified) (i : Selection W)
    (ok : binds r i = true) :
    GuestInput.runs i.guest (regs (outputStatement i.batch)) := by
  exact (GuestInput.input_iff i.guest i.batch).mpr
    (selected_execution r i ok).2

/-- Individual selection constructor for the existing LocalPrices
implication. Its antecedents are unnecessary once the machine
execution has been established for the selected batch. -/
theorem guestLink (r : Certified) (i : Selection W)
    (valid : NativeChain.Digest → Prop)
    (ok : binds r i = true) :
    LocalPrices.guestLink i valid := by
  intro _ _
  exact (selected_execution r i ok).2

/-- Direct interface for callers holding the raw GuestCycles result
instead of a preconstructed certificate. -/
theorem guestLink_of_execute (i : Selection W)
    (valid : NativeChain.Digest → Prop)
    {code : GuestRun.Code} {text : ByteArray} {budget cycles : Nat}
    {sample : GuestSample.Input} {report : GuestSample.Report}
    (checked : GuestCycles.execute code text budget sample =
      some (cycles, report))
    (image : code.image = i.guest.image)
    (text_eq : text = i.guest.text)
    (tape : sample.tape = i.guest.raw)
    (budget_eq : budget = i.guest.budget)
    (batch : report.b = i.batch) :
    LocalPrices.guestLink i valid := by
  let r : Certified :=
    ⟨code, text, budget, sample, cycles, report, checked⟩
  apply guestLink r i valid
  exact (binds_iff r i).mpr
    ⟨image, text_eq, tape, budget_eq, batch⟩

section Population

variable [DecidableEq T]

/-- Coverage is indexed by the preselected public class. The two
guards are precisely those in LocalPrices.guestLink. A certificate
can cover arbitrarily many coins in the same class.

The certificate index is unrelated to the sampled coin, its eventual
return, the number of attempts, or the proof's acceptance status. -/
def Covered (family : Family C T W S K α)
    (valid : NativeChain.Digest → Prop) (cs : Finset C)
    (book : Fin n → Certified) : Prop :=
  ∀ t ∈ cs.image family.tag,
    LocalPrices.indexed (family.pick t) →
    valid (regs (outputStatement (family.pick t).batch)) →
    ∃ j : Fin n, binds (book j) (family.pick t) = true

/-- A complete cover of the selected classes also suffices. -/
theorem covered_all (family : Family C T W S K α)
    (valid : NativeChain.Digest → Prop) (cs : Finset C)
    (book : Fin n → Certified)
    (all : ∀ t ∈ cs.image family.tag,
      ∃ j : Fin n, binds (book j) (family.pick t) = true) :
    Covered family valid cs book := by
  intro t ht _ _
  exact all t ht

/-- Lift the certified class cover back to every occurrence in the
original finite experiment. No injectivity of family.tag is needed. -/
theorem population (family : Family C T W S K α)
    (valid : NativeChain.Digest → Prop) (cs : Finset C)
    (book : Fin n → Certified)
    (cover : Covered family valid cs book) :
    ∀ c ∈ cs, LocalPrices.guestLink (family.selected c) valid := by
  intro c hc
  change LocalPrices.guestLink (family.pick (family.tag c)) valid
  intro indexed accepted
  have member : family.tag c ∈ cs.image family.tag :=
    Finset.mem_image_of_mem family.tag hc
  obtain ⟨j, ok⟩ := cover (family.tag c) member indexed accepted
  exact guestLink (book j) (family.pick (family.tag c))
    valid ok indexed accepted

open scoped Classical
noncomputable section

/-- Apply the original receipt theorem with its guest premise derived
from checked machine executions. Residual incidence and the combined
public allowance retain their original expressions and denominator. -/
theorem receipt_140 (family : Family C T W S K α)
    (obs : C → Evidence β)
    (join : ∀ c, CPU.Bridge.Sequence.Joined
      (FixedInputs.policy (family.program c))
      (family.program c).count [])
    (valid : NativeChain.Digest → Prop)
    (cs : Finset C) (a : C → LocalPrices.Assignment)
    (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (live : cs.Nonempty) (result : C → Result) (e : Nat)
    (book : Fin n → Certified)
    (cover : Covered family valid cs book)
    (room : ∀ c ∈ cs,
      (LocalPrices.residualTags (family.selected c)
        (family.program c) valid (join c) (a c)).card ≤
        (MeasuredBudget.remaining (a c).n -
          LocalPrices.debit (a c).sheet) * 32768)
    (shared :
      LocalPrices.extraUnits family cs a +
      LocalPrices.boundaryUnits family valid cs a bits fallback +
      LocalPrices.transferUnits family cs a bits fallback +
      ReleaseCertificate.cost (errors family obs cs result) cs.card ≤
        MeasuredBudget.publicRoom) :
    0 < cs.card ∧
    (cs.filter fun c =>
      NativeReceiptBudget.wrong (model valid)
        (observation (family.input (family.tag c)) (result c))).card *
          2^140 ≤ cs.card := by
  exact LocalPrices.receipt_140
    (family := family) (obs := obs) (join := join)
    (valid := valid) (cs := cs) (a := a) (bits := bits)
    width fallback live result e
    (population family valid cs book cover) room shared

end
end Population

#print axioms Certified
#print axioms certify
#print axioms sameInput
#print axioms binds
#print axioms bytes_equal
#print axioms binds_iff
#print axioms execution_threshold
#print axioms execution_at
#print axioms selected_execution
#print axioms selected_runs
#print axioms guestLink
#print axioms guestLink_of_execute
#print axioms Covered
#print axioms covered_all
#print axioms population
#print axioms receipt_140

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GuestCoverage
