import JointProjection

/-!
SYSCOIN. A final selection may depend on all answers, including those from
another primitive. Take the least first-query family that covers every such
selection on all tables with the same history. Its cardinality can be large.
Nothing is charged merely because a purpose was eventually retained.
-/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 1024
noncomputable section
namespace NativeSampler.Joint
open Finset DrawLayout Ledger Ledger.QueryOracle Ledger.QueryOracle.History
open scoped Classical
variable {extra : Nat} {B : Type} [DecidableEq B] [Fintype B]

omit [DecidableEq B] [Fintype B] in
private theorem bucket_mem {K A : Type} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    {ask : Strategy K A} {q : Nat} {k : K} {h : Past K A} {f : K → A} :
    f ∈ Block.bucket ask q k h ↔ k ∈ seen ask f q [] ∧ before ask f k q [] = h := by
  simp only [Block.bucket,asked,mem_filter,mem_univ,true_and]

abbrev Selection (extra : Nat) (B : Type) := Table extra B → Address extra B → Menu

variable (choose : Selection extra B) (ask : Strategy (Address extra B) Digest) (q : Nat)

def offers : Schedule extra B := fun h k =>
  let possible := Block.bucket ask q k h
  ⟨possible.biUnion fun f => (choose f k).lookups,
   possible.biUnion fun f => (choose f k).memories⟩

theorem contains (f : Table extra B) (k : Address extra B) (seenK : k ∈ seen ask f q []) :
    Includes (offers choose ask q (before ask f k q []) k) (choose f k) := by
  have mem : f ∈ Block.bucket ask q k (before ask f k q []) :=
    bucket_mem.mpr ⟨seenK,rfl⟩
  exact ⟨fun x hx => mem_biUnion.mpr ⟨f,mem,hx⟩,fun t ht => mem_biUnion.mpr ⟨f,mem,ht⟩⟩

/-- A smaller bound can be proved with any covering family, without
enumerating the completions of a transcript. -/
theorem least (p : Schedule extra B)
    (covers : ∀ f k, k ∈ seen ask f q [] → Includes (p (before ask f k q []) k) (choose f k))
    (h : Past (Address extra B) Digest) (k : Address extra B) :
    Includes (p h k) (offers choose ask q h k) := by
  have sub (f : Table extra B) (found : f ∈ Block.bucket ask q k h) :
      Includes (p h k) (choose f k) := by
    obtain ⟨used,rfl⟩ := bucket_mem.mp found
    exact covers f k used
  constructor
  · intro x hx
    obtain ⟨f,hf,hx⟩ := mem_biUnion.mp hx
    exact (sub f hf).1 hx
  · intro t ht
    obtain ⟨f,hf,ht⟩ := mem_biUnion.mp ht
    exact (sub f hf).2 ht

/-- This equality concerns menus that were fixed at the first use. -/
theorem constant (f : Table extra B) (k : Address extra B) (seenK : k ∈ seen ask f q [])
    (fixed : ∀ g, k ∈ seen ask g q [] → before ask g k q [] = before ask f k q [] →
      choose g k = choose f k) :
    offers choose ask q (before ask f k q []) k = choose f k := by
  obtain ⟨xs,ts⟩ := contains choose ask q f k seenK
  have same (g : Table extra B) (mem : g ∈ Block.bucket ask q k (before ask f k q [])) :
      choose g k = choose f k :=
    fixed g (bucket_mem.mp mem).1 (bucket_mem.mp mem).2
  have eq1 : (offers choose ask q (before ask f k q []) k).lookups = (choose f k).lookups := by
    apply Subset.antisymm _ xs
    intro x hx
    obtain ⟨g,hg,hx⟩ := mem_biUnion.mp hx
    exact (same g hg) ▸ hx
  have eq2 : (offers choose ask q (before ask f k q []) k).memories = (choose f k).memories := by
    apply Subset.antisymm _ ts
    intro t ht
    obtain ⟨g,hg,ht⟩ := mem_biUnion.mp ht
    exact (same g hg) ▸ ht
  exact congrArg₂ Menu.mk eq1 eq2

omit [Fintype B] [DecidableEq B] in
def used (f : Table extra B) (k : Address extra B) :=
  IsRoot k ∧ hit (choose f k) (branch extra B) k f

theorem paid_at (f : Table extra B) (k : Address extra B) (seenK : k ∈ seen ask f q [])
    (bad : used choose f k) :
    f ∈ QueryOracle.Joint.firstHits ask q (exception (offers choose ask q)) :=
  (QueryOracle.Joint.membership _ _ _ _).mpr
    ⟨k,seenK,bad.1,enlarge (contains choose ask q f k seenK) f k bad.2⟩

/-- Any hit selected after a prequery and any later reuse of an earlier root
are included. A never-requested root still has no such guarantee. -/
theorem excess (f : Table extra B) (k : Address extra B)
    (miss : f ∉ QueryOracle.Joint.firstHits ask q (exception (offers choose ask q)))
    (bad : used choose f k) : k ∉ seen ask f q [] :=
  fun hk => miss (paid_at choose ask q f k hk bad)

#print axioms contains
#print axioms least
#print axioms constant
#print axioms paid_at
#print axioms excess
end NativeSampler.Joint
end
