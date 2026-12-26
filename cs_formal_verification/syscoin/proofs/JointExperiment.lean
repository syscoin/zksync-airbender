import JointBound
import NativeExperiment

/-!
SYSCOIN. The native alternatives and the same-table first-use union.
A remaining fault has no paid choice on any queried Blake root. A hash
collision in that residual requires an unmodeled image call or answer.
No real Fiat–Shamir query bound or concrete extraction is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 1024
noncomputable section
namespace NativeSampler.Joint
open Finset DrawLayout Ledger Ledger.QueryOracle NativeChain.Experiment
open scoped Classical
attribute [local irreducible] limit Fintype.card
variable {extra : Nat} {B N : Type} [DecidableEq B] [Fintype B]

variable (choose : Selection extra B) (ask : Strategy256 extra B) (q : Nat)
  (v : Profile) (out : Table extra B → Outcome N)

def charged := combined (offers choose ask q) ask q localDup

def remainder := failures v out \ charged choose ask q

/-- Every hit selected retrospectively at a queried root belongs to the
charged union, even if lookup and memory reuse the same root. -/
theorem covered_root {f : Table extra B} {k : Address extra B}
    (seenK : k ∈ seen ask f q []) (bad : used choose f k) :
    f ∈ charged choose ask q := mem_union_left _ (paid_at choose ask q f k seenK bad)

theorem never_queried {f : Table extra B} (miss : f ∈ remainder choose ask q v out)
    {k : Address extra B} (bad : used choose f k) : k ∉ seen ask f q [] :=
  fun queried => (mem_sdiff.mp miss).2 (covered_root choose ask q queried bad)

omit [DecidableEq B] [Fintype B] in
def falseBase (o : Outcome N) : Prop :=
  NativeChain.BaseChecked o.c v.app o.claim ∧ ¬ v.valid o.claim ∧
    ∃ n, NativeChain.Complete o.c v.image o.p o.root o.artifact n

omit [Fintype B] in
def imagesPaid (space : 54 ≤ extra) (f : Table extra B) :=
  Realized space ask q f (out f).c (v.image :: NativeChain.images (out f).p 10 (out f).root)

/-- The three branches retain their original meanings. If a false base
is accompanied by any selected exceptional draw, that root was not queried. -/
theorem residual_scope (space : 54 ≤ extra) {f : Table extra B}
    (miss : f ∈ remainder choose ask q v out) :
    let o := out f
    NativeChain.Missing o.c o.p o.root ∨
    (NativeChain.Collision o.c v.image o.p o.root ∧ ¬ imagesPaid ask q v out space f) ∨
    (falseBase v o ∧ ((¬ ∃ k, used choose f k) ∨
      ∃ k, used choose f k ∧ k ∉ seen ask f q [])) := by
  have bad : FalseClaim v (out f) := (mem_filter.mp (mem_sdiff.mp miss).1).2
  rcases false_implies_fault v bad with m | col | base
  · exact .inl m
  · refine .inr (.inl ⟨col,fun real => (mem_sdiff.mp miss).2 ?_⟩)
    exact mem_union_right _ (image_projection space ask q f real col)
  · refine .inr (.inr ⟨base,?_⟩)
    by_cases present : ∃ k, used choose f k
    · obtain ⟨k,hk⟩ := present
      exact Or.inr ⟨k,hk,never_queried choose ask q v out miss hk⟩
    · exact Or.inl present

/-- Residual mass enters at full price. Resource limits apply to the
possible first-use families, not just tests retained by a final proof. -/
theorem bound (b : Limits) (room : 5*b.priorLinks + 10 ≤ program * 2^46)
    (resources : ∀ f, Fits (offers choose ask q) ask q b f) :
    (failures v out).card * 2^256 ≤ Fintype.card (Table extra B) * b.localPrice +
      (remainder choose ask q v out).card * 2^256 := by
  have sub : failures v out ⊆ charged choose ask q ∪ remainder choose ask q v out := by
    intro f hf
    by_cases h : f ∈ charged choose ask q
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hf,h⟩)
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_union_le _ _))).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add (separate (offers choose ask q) ask q b room resources) (Nat.le_refl _)

#print axioms covered_root
#print axioms never_queried
#print axioms residual_scope
#print axioms bound
end NativeSampler.Joint
end
