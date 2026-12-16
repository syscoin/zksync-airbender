import NativeUnwind
import QueryOracle

/-!
SYSCOIN. Finite classical experiment for the modeled outer checks.
The key tests are fixed before sampling. Projection and retained keys can
depend on the entire table. Discarded inputs still contribute. No claim
is made that the Rust transcript is this oracle or that the residual
events have a particular bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace NativeChain.Experiment
open Finset Ledger Ledger.QueryOracle
open scoped Classical

structure Profile where
  app : Digest
  unrolled : Digest
  bridge : Digest
  unified : Digest
  valid : Digest → Prop

def Profile.image (v : Profile) := trusted v.app v.unrolled v.bridge v.unified

structure Outcome (N : Type) where
  c : Checks
  p : Projection N
  root : N
  artifact : NC1.Regs
  claim : Digest

variable {N : Type} (v : Profile)

def FalseClaim (o : Outcome N) : Prop :=
  o.p.admitted o.root ∧ (o.p.receipt o.root).digest = o.c.hash v.image ∧
  (o.p.receipt o.root).statement = o.claim ∧ ¬ v.valid o.claim ∧
  ∃ r n, NC1.decode (o.p.receipt o.root).wire = some (r,n) ∧ matchesProfile o.artifact r

/-- Only charge failures along the selected path with the original claim. -/
def Fault (o : Outcome N) : Prop :=
  Missing o.c o.p o.root ∨ Collision o.c v.image o.p o.root ∨
  (BaseChecked o.c v.app o.claim ∧ ¬ v.valid o.claim ∧
    ∃ n, Complete o.c v.image o.p o.root o.artifact n)

theorem false_implies_fault {o : Outcome N} (h : FalseClaim v o) : Fault v o := by
  obtain ⟨a,dig,statement,wrong,r,n,dec,profile⟩ := h
  unfold Profile.image at dig
  rcases outer_alternatives a dig statement dec profile with miss | collision | good
  · exact .inl miss
  · exact .inr (.inl collision)
  · exact .inr (.inr ⟨good.1, wrong, n, good.2⟩)

variable {K A : Type} [Fintype K] [Fintype A] [DecidableEq K]
  (out : (K → A) → Outcome N) (ask : Strategy K A) (q : Nat)
  (bad : K → Finset A) (cost : K → Nat)

/-- Exceptions outside the priced oracle event are charged at full mass.
Even a proof that every bad answer is priced would not eliminate them. -/
def residual := univ.filter fun f =>
  Fault v (out f) ∧ f ∉ anyHit ask q bad

def failures := univ.filter fun f => FalseClaim v (out f)

theorem partition :
    (failures v out).card ≤ (anyHit ask q bad).card + (residual v out ask q bad).card := by
  apply le_trans _ (card_union_le (anyHit ask q bad) (residual v out ask q bad))
  apply card_le_card
  intro f hf
  by_cases h : f ∈ anyHit ask q bad
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ f,
      false_implies_fault v (mem_filter.mp hf).2, h⟩)

variable (retained : (K → A) → Finset K)

omit [Fintype K] [Fintype A] in
/-- Selection can be made after all answers are known. It does not select
the tests, and no independence of the survivors is assumed. -/
theorem split_cost (f : K → A) (sub : retained f ⊆ seen ask f q []) :
    ∑ k ∈ seen ask f q [], cost k =
      (∑ k ∈ retained f, cost k) + ∑ k ∈ seen ask f q [] \ retained f, cost k := by
  rw [Nat.add_comm, sum_sdiff sub]

theorem charged (scale : Nat) (pos : 0 < Fintype.card A)
    (prices : ∀ k, (bad k).card * scale ≤ cost k * Fintype.card A)
    (sub : ∀ f, retained f ⊆ seen ask f q []) :
    (failures v out).card * scale ≤
      (∑ f, ∑ k ∈ retained f, cost k) +
      (∑ f, ∑ k ∈ seen ask f q [] \ retained f, cost k) +
      (residual v out ask q bad).card * scale := by
  apply (Nat.mul_le_mul_right scale (partition v out ask q bad)).trans
  rw [Nat.add_mul]
  refine Nat.add_le_add ?_ (le_refl _)
  apply (accounting ask q bad cost scale pos prices).trans
  rw [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun f _ => split_cost ask q cost retained f (sub f))

open Ledger.FreshTrials

variable {M : Type} {space : Finset M}

theorem fresh (runs : (K → Answer space) → Outcome N) (strategy : Strategy K (Answer space))
    (tests : K → Choice space) (keep : (K → Answer space) → Finset K)
    (pos : (draws space).Nonempty) (sub : ∀ f, keep f ⊆ seen strategy f q []) :
    (failures v runs).card * 2^209 ≤
      (∑ f, ∑ k ∈ keep f, price (tests k)) +
      (∑ f, ∑ k ∈ seen strategy f q [] \ keep f, price (tests k)) +
      (residual v runs strategy q (exceptional ∘ tests)).card * 2^209 := by
  have h : 0 < Fintype.card (Answer space) := by
    rw [Fintype.card_coe]
    exact card_pos.mpr pos
  exact charged v runs strategy q (exceptional ∘ tests) (price ∘ tests)
    keep (2^209) h (fun k => answer_cost (tests k)) sub

#print axioms false_implies_fault
#print axioms partition
#print axioms split_cost
#print axioms charged
#print axioms fresh
end NativeChain.Experiment
end
