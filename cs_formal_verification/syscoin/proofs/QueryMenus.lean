import QueryLeaves
import JointCurve

/-!
SYSCOIN. Return one candidate and the retained uses of each address
together. Compute the exact first-visit menu and its maximal widths
from the strategy's own finite tree of histories. There is no oracle
argument to the terminal chooser, including on abandoned paths.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2048
noncomputable section
namespace NativeSampler.Joint.Return
open Finset DrawLayout DrawLayout.Paired Ledger.QueryOracle Ledger.QueryOracle.History
open scoped Classical
attribute [local irreducible] limit Fintype.card

structure Decision (K R : Type) where
  value : R
  keep : K → Menu

abbrev Plan (extra : Nat) (B R : Type) :=
  Procedure (Address extra B) Digest (Decision (Address extra B) R)
abbrev Record (extra : Nat) (B : Type) := Past (Address extra B) Digest

variable {extra : Nat} {B R : Type} (p : Plan extra B R)

def returned (f : Table extra B) := (p.result f).value
def selected : Selection extra B := fun f => (p.result f).keep

variable [DecidableEq B]
theorem agree (f g : Table extra B) (same : ∀ i ∈ seen p.next f p.budget [], g i = f i) :
    returned p g = returned p f ∧ selected p g = selected p f := by
  have both := p.result_fixed f g same
  exact ⟨congrArg Decision.value both,congrArg Decision.keep both⟩

def completions (h : Record extra B) :=
  Procedure.leaves p.next (p.budget - h.length) h

def menu (h : Record extra B) (k : Address extra B) : Menu :=
  ⟨(completions p h).biUnion fun z => ((p.finish z).keep k).lookups,
   (completions p h).biUnion fun z => ((p.finish z).keep k).memories⟩

def visited (z : Record extra B) := (z.map Prod.fst).toFinset.filter IsRoot

def width (w : Menu → Nat) :=
  (Procedure.leaves p.next p.budget []).sup fun z =>
    (visited z).sup fun k => w (menu p (Procedure.cut k z) k)

def lookupWidth := width p fun m => m.lookups.card
def memoryWidth := width p fun m => m.memories.card

theorem branch_cap (h : Record extra B) :
    (completions p h).card ≤
      (2^256)^Procedure.depth p.next (p.budget - h.length) h ∧
    Procedure.depth p.next (p.budget - h.length) h ≤ p.budget - h.length := by
  have pos : 0 < Fintype.card Digest := by rw [digest_size]; exact Nat.two_pow_pos _
  refine ⟨?_,Procedure.depth_le _ _ _⟩
  rw [← digest_size]
  exact Procedure.size _ _ _ pos

variable [Fintype B]

local instance : DecidableEq Digest := inferInstance

theorem first_menu (f : Table extra B) (k : Address extra B)
    (used : k ∈ seen p.next f p.budget []) :
    let h := before p.next f k p.budget []
    offers (selected p) p.next p.budget h k = menu p h k := by
  intro h
  have reached : (Block.bucket p.next p.budget k h).Nonempty :=
    ⟨f,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,used⟩,rfl⟩⟩
  have eq := Procedure.continuations p.next p.budget k h reached
  unfold menu completions
  rw [← eq,image_biUnion,image_biUnion]
  rfl

theorem exact_width (w : Menu → Nat) :
    Curve.width (offers (selected p) p.next p.budget) p.next p.budget w = width p w := by
  have : Nonempty Digest := Fintype.card_pos_iff.mp (by rw [digest_size]; exact Nat.two_pow_pos _)
  rw [width,← p.from_start,sup_image,Curve.width]
  refine sup_congr rfl fun f _ => ?_
  simp only [Function.comp_apply]
  have eq : visited (p.transcript f) = roots p.next p.budget f := by
    rw [visited,(p.observed f).2.1,roots]
  rw [eq]
  refine sup_congr rfl fun k hk => ?_
  have used := (mem_filter.mp hk).1
  have branch : Procedure.cut k (p.transcript f) = before p.next f k p.budget [] :=
    Procedure.cut_first _ _ _ _ _ (by simp) used
  rw [branch]
  exact congrArg w (first_menu p f k used)

theorem exact_maxima :
    let a := offers (selected p) p.next p.budget
    Curve.lookups a p.next p.budget = lookupWidth p ∧
    Curve.memories a p.next p.budget = memoryWidth p :=
  ⟨exact_width p _,exact_width p _⟩

#print axioms agree
#print axioms branch_cap
#print axioms first_menu
#print axioms exact_width
#print axioms exact_maxima
end NativeSampler.Joint.Return
end
