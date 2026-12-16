import QueryMenus

/-!
SYSCOIN. Optional bounded alternatives. Tests at a reached address are
generated from the prefix *preceding its first answer*. A terminal
policy can keep any subset of those alternatives, using the complete
history. It can revisit the query, drop selections, or keep several
distinct uses. Only alternatives retained on some reachable completion
enter the first menu. This is a restriction on the procedure, not a
consequence of the number of tests retained by one successful return.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
noncomputable section
namespace NativeSampler.Joint.Return
open Finset DrawLayout Ledger.QueryOracle Ledger.QueryOracle.History
open scoped Classical
attribute [local irreducible] limit Fintype.card
local instance : DecidableEq Digest := inferInstance

structure Slots (extra : Nat) (B R : Type) (l m : Nat) where
  budget : Nat
  next : Strategy256 extra B
  value : Record extra B → R
  lookups : Record extra B → Address extra B → Fin l → Option Lookup
  memories : Record extra B → Address extra B → Fin m → Option Memory.Trace
  keepL : Record extra B → Address extra B → Finset (Fin l)
  keepM : Record extra B → Address extra B → Finset (Fin m)

namespace Slots
variable {extra l m n : Nat} {B R X : Type} [DecidableEq B]
  (s : Slots extra B R l m)

def resolve (s : Finset (Fin n)) (pool : Fin n → Option X) :=
  s.biUnion fun i => (pool i).toFinset

theorem selected_cap (labels : Finset (Fin n)) (pool : Fin n → Option X) :
    (resolve labels pool).card ≤ labels.card ∧ labels.card ≤ n := by
  constructor
  · have small (i : Fin n) (_ : i ∈ labels) : (pool i).toFinset.card ≤ 1 := by
      cases pool i <;> simp
    simpa only [resolve,Nat.mul_one] using card_biUnion_le_card_mul labels _ 1 small
  · simpa only [Fintype.card_fin] using labels.card_le_univ

private theorem resolved_le (labels : Finset (Fin n)) (pool : Fin n → Option X) :
    (resolve labels pool).card ≤ n := by
  obtain ⟨a,b⟩ := selected_cap labels pool
  exact a.trans b

def plan : Plan extra B R :=
  ⟨s.budget,s.next,fun z => ⟨s.value z,fun k =>
    let h := Procedure.cut k z
    ⟨resolve (s.keepL z k) (s.lookups h k), resolve (s.keepM z k) (s.memories h k)⟩⟩⟩

def activeL (h : Record extra B) (k : Address extra B) :=
  (completions s.plan h).biUnion fun z => s.keepL z k
def activeM (h : Record extra B) (k : Address extra B) :=
  (completions s.plan h).biUnion fun z => s.keepM z k

variable [Fintype B]

private theorem same_prefix (f : Table extra B) (k : Address extra B)
    (seenK : k ∈ seen s.next f s.budget []) :
    let h := before s.next f k s.budget []
    ∀ z ∈ completions s.plan h, Procedure.cut k z = h := by
  intro h z mem
  have reached : (Block.bucket s.next s.budget k h).Nonempty :=
    ⟨f,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,seenK⟩,rfl⟩⟩
  have eq : _ = completions s.plan h :=
    Procedure.continuations s.next s.budget k h reached
  rw [← eq] at mem
  obtain ⟨g,hg,rfl⟩ := mem_image.mp mem
  obtain ⟨queried,pre⟩ := mem_filter.mp hg
  exact (Procedure.cut_first _ _ _ _ _ (by simp) (mem_filter.mp queried).2).trans pre

/-- The exact active selection uses the same bank on all continuations.
Reading an earlier reply again cannot create another bank. -/
theorem exact_selection (f : Table extra B) (k : Address extra B)
    (seenK : k ∈ seen s.next f s.budget []) :
    let h := before s.next f k s.budget []
    offers (selected s.plan) s.next s.budget h k =
      ⟨resolve (s.activeL h k) (s.lookups h k),resolve (s.activeM h k) (s.memories h k)⟩ := by
  intro h
  refine (first_menu s.plan f k seenK).trans ?_
  unfold menu activeL activeM resolve
  rw [biUnion_biUnion,biUnion_biUnion]
  refine congrArg₂ Menu.mk (biUnion_congr rfl ?_) (biUnion_congr rfl ?_)
  · intro z hz
    change resolve (s.keepL z k) (s.lookups (Procedure.cut k z) k) =
      resolve (s.keepL z k) (s.lookups h k)
    rw [same_prefix s f k seenK z hz]
  · intro z hz
    change resolve (s.keepM z k) (s.memories (Procedure.cut k z) k) =
      resolve (s.keepM z k) (s.memories h k)
    rw [same_prefix s f k seenK z hz]

theorem limits : lookupWidth s.plan ≤ l ∧ memoryWidth s.plan ≤ m := by
  obtain ⟨leq,meq⟩ := exact_maxima s.plan
  rw [← leq,← meq]
  constructor
  · refine Finset.sup_le fun f _ => Finset.sup_le fun k hk => ?_
    have use := (mem_filter.mp hk).1
    have v := exact_selection s f k use
    dsimp only at v
    change ((offers (selected s.plan) s.next s.budget
      (before s.next f k s.budget []) k).lookups).card ≤ l
    rw [v]
    exact resolved_le _ _
  · refine Finset.sup_le fun f _ => Finset.sup_le fun k hk => ?_
    have use := (mem_filter.mp hk).1
    have v := exact_selection s f k use
    dsimp only at v
    change ((offers (selected s.plan) s.next s.budget
      (before s.next f k s.budget []) k).memories).card ≤ m
    rw [v]
    exact resolved_le _ _

#print axioms selected_cap
#print axioms exact_selection
#print axioms limits
end Slots
end NativeSampler.Joint.Return
end
