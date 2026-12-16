import VerifierCalls
import JointExperiment

/-!
SYSCOIN. For a caller exposing a finite final list of requested roots and
image calls, append that list to the strategy. All earlier requests remain
in scope. No identity between the supplied list and the Rust verifier is
assumed proved here.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 1024
noncomputable section
namespace NativeSampler.Joint
open Finset DrawLayout Ledger Ledger.QueryOracle Ledger.QueryOracle.History
open NativeChain.Experiment
open scoped Classical
attribute [local irreducible] limit Fintype.card
variable {extra : Nat} {B N : Type} [DecidableEq B] [Fintype B]

structure FinalList (extra : Nat) (B : Type) where
  roots : List (Address extra B)
  images : List NativeChain.Image

variable (space : 54 ≤ extra)
def FinalList.inputs (s : FinalList extra B) :=
  s.roots ++ s.images.map (imageInput B space)

omit [DecidableEq B] [Fintype B] in
theorem appended (s : FinalList extra B) (r : Nat)
    (short : s.roots.length ≤ r) (slots : s.images.length ≤ 20) :
    (s.inputs space).length ≤ r + 20 := by
  rw [FinalList.inputs,List.length_append,List.length_map]
  exact Nat.add_le_add short slots

variable (adversary : QueryOracle.Joint.Caller (Address extra B) Digest)
    (finish : Past (Address extra B) Digest → FinalList extra B) (q r : Nat)

def audit : Strategy256 extra B :=
  QueryOracle.Joint.checkAfter adversary (fun h => (finish h).inputs space) q

def submitted (f : Table extra B) :=
  finish (QueryOracle.Joint.recorded adversary f q [])

omit [Fintype B] in
theorem requested (f : Table extra B)
    (enough : ((submitted adversary finish q f).inputs space).length ≤ r)
    (k : Address extra B) (mem : k ∈ (submitted adversary finish q f).inputs space) :
    k ∈ seen (audit space adversary finish q) f (q+r) [] :=
  QueryOracle.Joint.requested adversary (fun h => (finish h).inputs space) f q r enough mem

variable (choose : Selection extra B) (v : Profile) (out : Table extra B → Outcome N)

/-- Bounds concern the actual exposed candidate lists. The image-answer
hypothesis is local to the supplied projection and observed calls. -/
def Describes (f : Table extra B) : Prop :=
  let s := submitted adversary finish q f
  let o := out f
  (s.inputs space).length ≤ r ∧
  (∀ k, IsRoot k → ((choose f k).lookups.Nonempty ∨ (choose f k).memories.Nonempty) →
    k ∈ s.roots) ∧
  ∀ i ∈ v.image :: NativeChain.images o.p 10 o.root, i ∈ s.images ∧
    f (imageInput B space i) = toWords (o.c.hash i)

omit [Fintype B] in
theorem paid_images (f : Table extra B)
    (given : Describes space adversary finish q r choose v out f) :
    imagesPaid (audit space adversary finish q) (q+r) v out space f := by
  intro i hi
  obtain ⟨inside,eq⟩ := given.2.2 i hi
  refine ⟨requested space adversary finish q r f given.1 _ ?_,eq⟩
  exact List.mem_append_right _ (List.mem_map.mpr ⟨i,inside,rfl⟩)

omit [Fintype B] in
theorem paid_root (f : Table extra B)
    (given : Describes space adversary finish q r choose v out f)
    (k : Address extra B) (bad : used choose f k) :
    k ∈ seen (audit space adversary finish q) f (q+r) [] := by
  apply requested space adversary finish q r f given.1
  apply List.mem_append_left
  apply given.2.1 k bad.1
  rcases bad.2 with ⟨x,h,_⟩|⟨t,h,_⟩
  · exact Or.inl ⟨x,h⟩
  · exact Or.inr ⟨t,h⟩

/-- The uncovered cases reduce to absent openings or a completed false
base without an exceptional event in the modeled memory/lookup family. -/
theorem remaining (f : Table extra B)
    (given : Describes space adversary finish q r choose v out f)
    (miss : f ∈ remainder choose (audit space adversary finish q) (q+r) v out) :
    let o := out f
    NativeChain.Missing o.c o.p o.root ∨ (falseBase v o ∧ ¬ ∃ k, used choose f k) := by
  rcases residual_scope choose (audit space adversary finish q) (q+r) v out space miss
    with lost | ⟨_,wrong⟩ | ⟨base,none|⟨k,hit,absent⟩⟩
  · exact Or.inl lost
  · exact (wrong (paid_images space adversary finish q r choose v out f given)).elim
  · exact Or.inr ⟨base,none⟩
  · exact (absent (paid_root space adversary finish q r choose v out f given k hit)).elim

def gaps := (failures v out).filter fun f =>
  let o := out f
  NativeChain.Missing o.c o.p o.root ∨ (falseBase v o ∧ ¬ ∃ k, used choose f k)

/-- One combined bound. The terminal list and realized answer conditions
are needed only on false claims. The resource budget still prices every
table under the actual extended strategy, including discarded queries. -/
theorem final_ledger (b : Limits) (room : 5*b.priorLinks + 10 ≤ program * 2^46)
    (resources : ∀ f, Fits (offers choose (audit space adversary finish q) (q+r))
      (audit space adversary finish q) (q+r) b f)
    (listed : ∀ f, FalseClaim v (out f) → Describes space adversary finish q r choose v out f) :
    (failures v out).card * 2^256 ≤ Fintype.card (Table extra B) * b.localPrice +
      (gaps choose v out).card * 2^256 := by
  apply (bound choose (audit space adversary finish q) (q+r) v out b room resources).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro f miss
  have bad := (mem_sdiff.mp miss).1
  exact mem_filter.mpr ⟨bad,remaining space adversary finish q r choose v out f
    (listed f (mem_filter.mp bad).2) miss⟩

#print axioms appended
#print axioms requested
#print axioms paid_images
#print axioms paid_root
#print axioms remaining
#print axioms final_ledger
end NativeSampler.Joint
end
