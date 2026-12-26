import NativeSubmission
import QueryAverage
import QuerySlots

/-!
SYSCOIN. A single bounded, history-driven experiment for a modeled
direct singleton submission. The return function has both the expected
candidate and its retained tests. Its input is the terminal history,
including discarded and repeated requests. External callers no longer
supply functions of the hidden oracle table.

The accounting still uses a uniform ideal finite table. Its unresolved
mass is kept in full, including missing or inconsistent queries, missing
openings and failures to establish execution within the guest budget.
Nothing here implements extraction, authenticates a chain or proves
that a production strategy fits a given budget or slot discipline.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
noncomputable section
namespace V33.NativeRoute.Finalized.Submission.HistoryRun
open Finset NativeSampler NativeSampler.DrawLayout
open NativeSampler.Joint NativeSampler.Joint.Return Release.Events
open Ledger.QueryOracle
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit Pinned.digest Guest.keccak
local instance : Nonempty Digest :=
  Fintype.card_pos_iff.mp (by rw [Paired.digest_size]; exact Nat.two_pow_pos _)

abbrev Run (extra cap : Nat) := Plan extra (Domain cap) Submission
variable {extra cap bits budget : Nat} {env : NativeRoute.History.Policy}
  {app text : ByteArray} (p : Run extra cap)

theorem determined (f g : Oracle extra cap)
    (same : ∀ i ∈ seen p.next f p.budget [], g i = f i) :
    p.transcript g = p.transcript f ∧ returned p g = returned p f ∧
      Return.selected p g = Return.selected p f :=
  ⟨(p.transcript_iff f g).mpr same,agree p f g same⟩

/-- This sum has no hidden table argument. Distinct inputs determine
the multiplicity, while every call consumes one unit of the budget. -/
def failed (bits : Nat) (env : NativeRoute.History.Policy) (app text : ByteArray) (budget : Nat) :=
  p.total fun z => if fails bits env app text budget (p.finish z).value then 1 else 0

theorem failed_eq :
    failed p bits env app text budget =
      (wrong (returned p) bits env app text budget).card :=
  (p.mass (fun decision => fails bits env app text budget decision.value)).symm

variable (space : 54 ≤ extra) (room : 64 ≤ cap)

def remaining (bits : Nat) (env : NativeRoute.History.Policy) (app text : ByteArray)
    (budget : Nat) :=
  unpaid space room (Return.selected p) p.next p.budget (returned p) bits env app text budget

theorem curve (platform : 32 ≤ bits) (program : Execution.Program app text) :
    failed p bits env app text budget * 2^256 ≤
      Fintype.card (Oracle extra cap) * Curve.envelope p.budget (lookupWidth p) (memoryWidth p) +
      (remaining p space room bits env app text budget).card * 2^256 := by
  have bound := Submission.curve (budget:=budget) (env:=env) space room
    (Return.selected p) p.next p.budget (returned p) platform program
  obtain ⟨l,m⟩ := exact_maxima p
  dsimp only at bound
  rw [l,m,← failed_eq] at bound
  exact bound

/-- Price the same cases by the history-weighted bill instead of using
the worst-case width and length simultaneously. -/
theorem average (platform : 32 ≤ bits) (program : Execution.Program app text) :
    failed p bits env app text budget * 2^256 ≤ p.total (charge p) +
      (remaining p space room bits env app text budget).card * 2^256 := by
  rw [failed_eq]
  have sub : wrong (returned p) bits env app text budget ⊆
      charged (Return.selected p) p.next p.budget ∪
      remaining p space room bits env app text budget := by
    intro f h
    have fail := ((exact_path _).mp (mem_filter.mp h).2).2
    rcases decompose space room (Return.selected p) p.next p.budget platform program f fail
        with paid|gap
    · exact mem_union_left _ paid
    exact mem_union_right _ (mem_filter.mpr ⟨h,gap⟩)
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_union_le _ _))).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add (averaged p) (Nat.le_refl _)

/-- Several pre-answer candidates may be retained or dropped adaptively.
The type bounds alternatives at an address, independently of how often
the same address is revisited. -/
theorem alternatives {l m : Nat} (s : Slots extra (Domain cap) Submission l m)
    (platform : 32 ≤ bits) (program : Execution.Program app text) :
    failed s.plan bits env app text budget * 2^256 ≤
      Fintype.card (Oracle extra cap) * Curve.envelope s.budget l m +
      (remaining s.plan space room bits env app text budget).card * 2^256 := by
  obtain ⟨lo,me⟩ := s.limits
  apply (curve s.plan space room platform program).trans
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (width_mono lo me)) (Nat.le_refl _)

#print axioms determined
#print axioms failed_eq
#print axioms curve
#print axioms average
#print axioms alternatives
end V33.NativeRoute.Finalized.Submission.HistoryRun
end
