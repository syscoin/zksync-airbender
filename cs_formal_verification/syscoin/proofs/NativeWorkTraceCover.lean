import NativeWorkStoppedTraces

/-!
The full table experiment decomposes into disjoint fibers of the
terminal transcript. Require one prefix certificate per supplied
representative and test total coverage by an exact sum. Stopped,
rejected and zero-query plays are in the same denominator.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge
open QueryOracle FreshTrials Finset
open NativeMemoryTrials (space)
open Blocks.Concrete (Scenario Plan ask)
open scoped Classical
attribute [local irreducible] draws space NativeSampler.limit Fintype.card

variable {J K A : Type} (s : Scenario J K)

def used (f : J → Answer space) := ((trace s f).map Prod.fst).toFinset

theorem trace_iff (f g : J → Answer space) :
    trace s g = trace s f ↔ ∀ i ∈ used s f, g i = f i := by
  constructor
  · intro eq i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    have logOk (u : J → Answer space) :
        Procedure.records (fun j => (u j).val) (trace s u) :=
      Procedure.recorded (ask s) (fun j => (u j).val) s.fuel [] (by simp [Procedure.records])
    exact Subtype.ext ((logOk g p (eq.symm ▸ hp)).trans (logOk f p hp).symm)
  · intro same
    apply Procedure.fixed (ask s) (fun i => (f i).val) (fun i => (g i).val) s.fuel []
    intro i hi
    have h : i ∈ used s f := by
      rw [used,trace,Audit.calls,Procedure.keys]
      exact mem_union_left _ hi
    exact congrArg Subtype.val (same i h)

/-- A completion assigns arbitrary answers precisely off the observed keys. -/
def completions (f : J → A) (u : Finset J) :
    {g : J → A // ∀ i ∈ u, g i = f i} ≃ ({i : J // i ∉ u} → A) where
  toFun g i := g.val i.val
  invFun h := ⟨fun i => if hi : i ∈ u then f i else h ⟨i,hi⟩,
    fun i hi => dite_eq_left hi⟩
  left_inv g := by
    apply Subtype.ext
    funext i
    dsimp only
    split
    · exact (g.property _ (by assumption)).symm
    · rfl
  right_inv h := by
    funext i
    exact dite_eq_right i.property

variable [Fintype J]

def fiber (f : J → Answer space) := (tables J space).filter fun g => trace s g = trace s f

def weight (f : J → Answer space) :=
  Fintype.card (Answer space) ^ (Fintype.card J - (used s f).card)

theorem fiber_size (f : J → Answer space) : (fiber s f).card = weight s f := by
  have eq : fiber s f = univ.filter fun g => ∀ i ∈ used s f, g i = f i := by
    ext g
    simp only [fiber,tables,mem_filter,trace_iff]
  rw [eq,← Fintype.card_subtype,Fintype.card_congr (completions f (used s f)),
    Fintype.card_fun,Fintype.card_subtype_compl,Fintype.card_coe (used s f)]
  rfl

variable (reps : Finset (J → Answer space))

theorem mass (distinct : Set.InjOn (trace s) ↑reps) :
    (reps.biUnion (fiber s)).card = ∑ f ∈ reps, weight s f := by
  have apart : (↑reps : Set (J → Answer space)).PairwiseDisjoint (fiber s) := by
    intro f hf g hg ne
    apply disjoint_left.mpr
    intro t ht ht'
    exact ne (distinct hf hg (((mem_filter.mp ht).2).symm.trans (mem_filter.mp ht').2))
  rw [card_biUnion apart]
  exact sum_congr rfl fun f _ => fiber_size s f

theorem full_iff (distinct : Set.InjOn (trace s) ↑reps) :
    (∑ f ∈ reps, weight s f) = (tables J space).card ↔
      ∀ g, ∃ f ∈ reps, trace s g = trace s f := by
  rw [← mass s reps distinct]
  have sub : reps.biUnion (fiber s) ⊆ tables J space := fun _ _ => mem_univ _
  constructor
  · intro size g
    have h : g ∈ reps.biUnion (fiber s) := by
      rw [eq_of_subset_of_card_le sub size.ge]
      exact mem_univ _
    obtain ⟨f,hf,hm⟩ := mem_biUnion.mp h
    exact ⟨f,hf,(mem_filter.mp hm).2⟩
  · intro all
    apply congrArg card
    apply Subset.antisymm sub
    intro g hg
    obtain ⟨f,hf,eq⟩ := all g
    exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨hg,eq⟩⟩

/-- The sum checks completeness, separately from the cursor simulation
on each actual stopped transcript. No bound on the number of distinct
keys can replace this equality. -/
structure Cover (width : Nat) (plan : Plan J) : Prop where
  distinct : Set.InjOn (trace s) ↑reps
  full : (∑ f ∈ reps, weight s f) = (tables J space).card
  runs : ∀ f ∈ reps, ask s (trace s f) = none ∧ ∃ xs, Prefix s width f plan (trace s f) xs

theorem all_tables {width : Nat} {plan : Plan J} (cert : Cover s reps width plan)
    (g : J → Answer space) : Simulates s width g plan := by
  obtain ⟨f,hf,eq⟩ := (full_iff s reps cert.distinct).mp cert.full g
  obtain ⟨halt,xs,pref⟩ := cert.runs f hf
  rw [stopped_iff,eq]
  exact ⟨halt,xs,prefix_agreement pref
    (fun i hi => (trace_iff s f g).mp eq i (List.mem_toFinset.mpr hi))⟩

#print axioms trace_iff
#print axioms completions
#print axioms fiber_size
#print axioms mass
#print axioms full_iff
#print axioms all_tables
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge
end
