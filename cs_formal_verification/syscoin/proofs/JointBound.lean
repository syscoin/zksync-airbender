import JointImage

/-!
SYSCOIN. Lookup and memory failures on the same table as primitive
collisions or other paid events. Bounds count first histories including
prequeries. The current test can depend on all earlier replies.
-/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 1024
noncomputable section
namespace NativeSampler.Joint
open Finset DrawLayout Ledger Ledger.QueryOracle
open scoped Classical
attribute [local irreducible] limit Fintype.card

variable {extra : Nat} {B : Type} [DecidableEq B] [Fintype B]

abbrev Strategy256 (extra : Nat) (B : Type) := Strategy (Address extra B) Digest

variable (p : Schedule extra B) (ask : Strategy256 extra B) (q : Nat)

def combined (event : Event extra B) :=
  QueryOracle.Joint.firstHits ask q (exception p) ∪ QueryOracle.Joint.firstHits ask q event

theorem same_history (event : Event extra B) :
    combined p ask q event =
      QueryOracle.Joint.firstHits ask q (fun h k f => exception p h k f ∨ event h k f) := by
  ext f
  simp only [combined,mem_union,QueryOracle.Joint.membership,and_or_left,exists_or]

/-- The query budgets can trade off along different executions. No
independence assumption is made, even for additional first-use events. -/
theorem pointwise {event : Event extra B} {cost : Cost extra B}
    (meter : QueryOracle.Joint.Priced event cost) (bound : Nat)
    (budget : ∀ f, QueryOracle.Joint.bill ask q (debitAt p) f +
      QueryOracle.Joint.bill ask q cost f ≤ bound) :
    (combined p ask q event).card * 2^256 ≤ Fintype.card (Table extra B) * bound := by
  rw [same_history, ← Paired.digest_size]
  apply QueryOracle.Joint.bounded ask q _ (QueryOracle.Joint.either (metered p) meter)
  intro f
  unfold QueryOracle.Joint.bill
  rw [sum_add_distrib]
  exact budget f

variable (b : Limits)

/-- Scope the comparison of digest outputs to distinct inputs in each
primitive. This variant does not cover collisions across primitive tags. -/
theorem separate (room : 5*b.priorLinks+10 ≤ program * 2^46)
    (resources : ∀ f, Fits p ask q b f) :
    (combined p ask q localDup).card * 2^256 ≤ Fintype.card (Table extra B) * b.localPrice := by
  apply pointwise p ask q same_primitive
  intro f
  exact Nat.add_le_add (shared_price p ask q b f room (resources f))
    (scoped_price p ask q b f (resources f))

/-- If an output may be compared across primitive tags, use the price
of all distinct pairs irrespective of their primitive domains. -/
theorem together (room : 5*b.priorLinks+10 ≤ program * 2^46)
    (resources : ∀ f, Fits p ask q b f) :
    (combined p ask q (QueryOracle.Joint.duplicate univ)).card * 2^256 ≤
      Fintype.card (Table extra B) * b.fullPrice := by
  apply pointwise p ask q (QueryOracle.Joint.duplicate_price univ)
  intro f
  exact Nat.add_le_add (shared_price p ask q b f room (resources f))
    (all_scopes p ask q b f (resources f))

theorem cross_cost :
    b.fullPrice = b.localPrice + b.blakeQueries * b.keccakQueries := by
  unfold Limits.fullPrice Limits.localPrice
  rw [Nat.add_assoc b.challenges]
  apply congrArg (b.challenges + ·)
  have h (n : Nat) : 2 * n.choose 2 + n = n*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.choose,Nat.choose_one_right]
      nlinarith
  nlinarith [h b.blakeQueries,h b.keccakQueries,h (b.blakeQueries+b.keccakQueries)]

#print axioms same_history
#print axioms pointwise
#print axioms separate
#print axioms together
#print axioms cross_cost
end NativeSampler.Joint
end
