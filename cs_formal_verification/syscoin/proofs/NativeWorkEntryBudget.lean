import NativeWorkGkrEntry
import NativeWorkFirstJointResidual

/-! One transfer for the registered first dispatch and GKR entry.
The independently submitted history and the selectable files both
remain in scope. The conditional comparison uses the original table
population, including histories which never reach the sender. -/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 2000000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.EntryBudget

open DenseGkrEntry (Program Feed produced discrepancy)
open DenseFirstJoint (Population sample chance)
open DenseFirstSelection (Plan)
open DenseFirstResidual (Records observed book)
open DenseFirstCoverage (History)
open DenseCausalSchedule.Budget (Registry anywhere)
open DenseFirstAdaptive (idleAt)
open Finset
open scoped Classical

noncomputable section

variable {U B K A D : Type} {m : Nat}
variable (q : Program U B K) (p : Plan) (n : Nat) (f : Feed)

def owners (q : Program U B K) :=
  DenseFirstJointResidual.registered q.commands q.bound.app.scope q.table

def first (m : Nat) :=
  MemoryTail.together m (idleAt p.input.view) q.live (owners q)

def carrier (m : Nat) := first q p m ∪ DenseGkrEntry.tables q m n f

def extra (m : Nat) := DenseGkrEntry.tables q m n f \ first q p m

theorem exact_count (m : Nat) :
    (carrier q p n f m).card = (first q p m).card + (extra q p n f m).card :=
  DenseCallerCharge.union_count _ _

def allowance := DenseFirstJoint.units 1 * 2^47 - 2

theorem arithmetic :
    allowance = DenseFirstJointResidual.coefficient 1 + 70360154241300 ∧
    allowance + 2 = DenseFirstJoint.units 1 * 2^47 := by
  unfold allowance DenseFirstJointResidual.coefficient DenseFirstResidual.coefficient
    DenseFirstJoint.units
  decide +kernel

theorem first_cost (space : 1712 ≤ m+10) (reg : q.plan = some p) :
    (first q p m).card * 2^256 ≤
      DenseFirstJointResidual.coefficient 1 * Fintype.card (Blocks.Table m) := by
  have len : (owners q).length = 1 := by
    change (MemoryTail.owners q.plan).length = 1
    rw [reg, MemoryTail.owners]
    rfl
  have cost := DenseFirstJointResidual.mass (DenseGkrEntry.live_spec q space) space
    (idleAt p.input.view) (owners q)
  rw [len] at cost
  exact cost

def fits (m : Nat) :=
  (carrier q p n f m).card * 2^256 ≤ allowance * Fintype.card (Blocks.Table m)

/-- The exact additional test for this counting bound. Unused room from
the first table estimate is available even if the two events overlap. -/
theorem fits_iff (space : 1712 ≤ m+10) (reg : q.plan = some p) :
    fits q p n f m ↔
    (extra q p n f m).card * 2^256 ≤
      70360154241300 * Fintype.card (Blocks.Table m) +
      (DenseFirstJointResidual.coefficient 1 * Fintype.card (Blocks.Table m) -
        (first q p m).card * 2^256) := by
  have cap := first_cost q p space reg
  rw [fits, exact_count, arithmetic.1, Nat.add_mul, Nat.add_mul]
  omega

theorem generated_fits (space : 1712 ≤ m+10) (reg : q.plan = some p) (n : Nat) :
    fits q p n produced m := by
  rw [fits_iff q p n produced space reg, extra, DenseGkrEntry.generated_empty]
  simp

variable (h : Records m A) (k : History m D)
variable (g : Registry) (mix : DenseMix.Policy m) (limit : Nat)

/-- The work threshold and the GKR command count are distinct inputs. -/
def event (x : Population m) :=
  (anywhere k x ∨ observed q.calendar p h x ∨
    DenseFirstJointResidual.alarms q.live (owners q) g mix limit
      (book q.commands q.bound.app.scope q.table) (sample x)) ∨
  MemoryTail.risk (idleAt p.input.view) q.live (owners q) x ∨ discrepancy p h x

def due (x : Population m) :=
  sample x ∉ carrier q p n f m ∧
  (DenseFirstJointResidual.debt (idleAt p.input.view) q.live (owners q) q.calendar p h x ∨
   DenseFirstJointResidual.gap (idleAt p.input.view) q.live (owners q) q.calendar p h k x ∨
   DenseGkrEntry.rest q n f p h x)

theorem split_iff (space : 1712 ≤ m+10) (reg : q.plan = some p) (x : Population m) :
    due q p n f h k x ↔
    event q p h k g mix limit x ∧ sample x ∉ carrier q p n f m := by
  have cut := (DenseFirstJointResidual.independent_price q.commands q.table q.bound q.engine
    space q.calendar g mix limit h k p reg).2.2.1 x
  constructor
  · rintro ⟨off, cases⟩
    refine ⟨?_, off⟩
    rcases cases with debt | gap | ⟨d, sel, bad, _⟩
    · exact .inl ((cut.mp (.inl debt)).1)
    · exact .inl ((cut.mp (.inr gap)).1)
    · exact .inr (.inr ⟨d, sel, bad⟩)
  · rintro ⟨hit, off⟩
    refine ⟨off, ?_⟩
    have before : sample x ∉ first q p m := fun mem => off (mem_union_left _ mem)
    rcases hit with old | risk | err
    · have unpaid : sample x ∉ DenseFirstJointResidual.paid m (idleAt p.input.view)
          q.live (owners q) :=
        fun mem => before (DenseFirstJointResidual.carrier_iff.mpr (.inl mem))
      rcases cut.mpr ⟨old, unpaid⟩ with debt | gap
      · exact .inl debt
      · exact .inr (.inl gap)
    · exact (before (MemoryTail.registered_risk q.commands q.table q.bound q.engine
        q.calendar (idleAt p.input.view) x risk)).elim
    · rcases DenseGkrEntry.inclusion q space n f reg h x err with rest | paid
      · exact .inr (.inr rest)
      · exact (off (mem_union_right _ paid)).elim

theorem scale_units (u v : Nat) (ok : u + 2 = v * 2^47) :
    ((u : ℚ) + 2) / 2^256 = (v : ℚ) / 2^209 := by
  have value : (u : ℚ) + 2 = (v : ℚ) * 2^47 := by exact_mod_cast ok
  rw [value, show (256 : Nat) = 47 + 209 by rfl, pow_add, ← div_div,
    mul_div_cancel_right₀ _ (by positivity)]

theorem joint (space : 1712 ≤ m+10) (reg : q.plan = some p)
    (cap : fits q p n f m) :
    chance (event q p h k g mix limit) ≤ chance (due q p n f h k) +
      (DenseFirstJoint.units 1 : ℚ) / 2^209 := by
  have cover (x : Population m) (yes : event q p h k g mix limit x) :
      due q p n f h k x ∨ sample x ∈ carrier q p n f m := by
    by_cases inside : sample x ∈ carrier q p n f m
    · exact .inr inside
    · exact .inl ((split_iff q p n f h k g mix limit space reg x).mpr ⟨yes, inside⟩)
  have charge := (DenseFirstJointResidual.invoice _ allowance cap _ _ cover).2.2
  rw [scale_units _ _ arithmetic.2] at charge
  exact charge

/-- The generated stream needs no extra table premise. Its independently
received counterpart is still tested and can remain in the residual. -/
theorem generated (space : 1712 ≤ m+10) (reg : q.plan = some p) :
    chance (event q p h k g mix limit) ≤ chance (due q p n produced h k) +
      (DenseFirstJoint.units 1 : ℚ) / 2^209 :=
  joint q p n produced h k g mix limit space reg (generated_fits q p space reg n)

/-- A concrete comparison on the same selected occurrence replaces the
abstract GKR residual for the generated packet. Failure to reach a packet
is retained by the Boolean comparison. -/
theorem generated_due (space : 1712 ≤ m+10) (reg : q.plan = some p) (x : Population m) :
    due q p n produced h k x ↔ sample x ∉ first q p m ∧
    (DenseFirstJointResidual.debt (idleAt p.input.view) q.live (owners q) q.calendar p h x ∨
     DenseFirstJointResidual.gap (idleAt p.input.view) q.live (owners q) q.calendar p h k x ∨
     ∃ d, DenseGkrEntry.selected p h x d ∧ d.bad ∧
       DenseGkrEntry.compareWords
         (DenseGkrEntry.entry q m n produced (DenseDomain.oracle (sample x))).value
           d.e d.tape = false) := by
  rw [due, carrier, DenseGkrEntry.generated_empty, union_empty]
  apply and_congr_right
  intro _
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨d,sel,bad,_⟩
    exact DenseGkrEntry.generated_discrepancy q n reg ⟨d, sel, bad⟩
  · rintro ⟨d,sel,bad,_⟩
    rcases DenseGkrEntry.inclusion q space n produced reg h x ⟨d,sel,bad⟩ with yes | paid
    · exact yes
    · rw [DenseGkrEntry.generated_empty] at paid
      exact (notMem_empty _ paid).elim

#print axioms exact_count
#print axioms arithmetic
#print axioms first_cost
#print axioms fits_iff
#print axioms generated_fits
#print axioms split_iff
#print axioms scale_units
#print axioms generated_due
#print axioms joint
#print axioms generated

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.EntryBudget
