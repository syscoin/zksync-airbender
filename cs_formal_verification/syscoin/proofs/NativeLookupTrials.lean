import NativeReceiptBudget
import LookupIntegerTables

/-!
SYSCOIN. Open the lookup exception charged by an actual FF09 action.
The cleared identity is checked on the same signed list that was fixed
before the challenge. Zero denominators are charged even when the grouped
weights vanish. Tuple semantics are for the given padded representation.
Projection of the circuit, table tags, challenge schedule and prover work
into these objects are separate obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAttempts.Lookup
open NativeSampler (limit)
open NativeSampler.LookupWork NativeSampler.LookupWork.Component
open NativeSampler.LookupClearing FreshTrials Finset Polynomial
open Syscoin.BabyBear6.E39610A6 Syscoin.BabyBear6.E39610A6.Native
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] domain NativeSampler.support draws hits

variable {M : Type} {space : Finset M} {k : Kind} {xs : List (L × Tuple k)}
    {size : xs.length ≤ (lookupLayout k).fractions} {x : Reply M}

/-- The first raw word and two six-word samples belong to one reply. -/
def work (k : Kind) (x : Reply M) : Prop :=
  x.1.1 ≤ (limit - 1) / 2^(table .ff09 k).work

def cleared (xs : List (L × Tuple k)) (x : Reply M) : Prop :=
  eval (encoding.point x.1.2.1) (eval (C (encoding.point x.1.2.2))
    (numerator (projectTuples xs))) = 0

structure Balanced (xs : List (L × Tuple k)) (x : Reply M) : Prop where
  regular : ∀ t ∈ projectTuples xs, eval (encoding.point x.1.2.1) t.2 +
    encoding.point x.1.2.2 ≠ 0
  weights : ∀ v : Tuple k, tupleWeight xs v = 0

theorem hit_iff (draw : x ∈ draws space) :
    x ∈ hits (Action.lookup (space := space) k xs size).choice ↔
      work k x ∧ x.1.2 ∈ NativeSampler.LookupWork.exceptions xs := by
  simp only [draws,NativeSampler.LookupWork.all,mem_product] at draw
  obtain ⟨⟨bounded,_⟩,left,right⟩ := draw
  simp only [Action.choice,hits,mem_product,trials,accepted,mem_filter,work,
    left,right,bounded,true_and,and_true]

private theorem pair_domain (draw : x ∈ draws space) : x.1.2 ∈ domain := by
  simp only [draws,NativeSampler.LookupWork.all,mem_product] at draw
  exact draw.1.2

theorem paid_regular (draw : x ∈ draws space) (paid : work k x)
    (miss : x ∉ hits (Action.lookup (space := space) k xs size).choice) :
    ∀ t ∈ projectTuples xs, eval (encoding.point x.1.2.1) t.2 +
      encoding.point x.1.2.2 ≠ 0 := by
  intro t ht eq
  have ph : x.1.2 ∈ poles encoding (projectTuples xs) :=
    mem_filter.mpr ⟨pair_domain draw,t,ht,eq⟩
  apply miss
  rw [hit_iff draw]
  refine ⟨paid, ?_⟩
  unfold NativeSampler.LookupWork.exceptions
  split
  · exact mem_union_right _ ph
  · exact ph

/-- Passing the work threshold and the cleared identity suffices on a
nonexceptional trial. Neither regularity nor separation is a hypothesis. -/
theorem paid_clean (draw : x ∈ draws space) (paid : work k x)
    (miss : x ∉ hits (Action.lookup (space := space) k xs size).choice)
    (check : cleared xs x) : Balanced xs x := by
  have regular := paid_regular draw paid miss
  refine ⟨regular, ?_⟩
  intro v
  apply Classical.byContradiction
  intro ne
  apply miss
  rw [hit_iff draw]
  refine ⟨paid, ?_⟩
  rw [NativeSampler.LookupWork.exceptions, ite_eq_left (show ∃ u, tupleWeight xs u ≠ 0 from ⟨v,ne⟩)]
  exact mem_union_left _ (mem_filter.mpr ⟨pair_domain draw,regular,
    (numerator_zero_iff _ _ _ regular).mp check⟩)

variable {rows : List (List (Tuple k))} {tabs : List (L × Tuple k)} {u : L}
    {ms : List (Nat × Tuple k)}

/-- Even with arbitrary table coefficients, each active tuple has support. -/
theorem supported (h : Component rows tabs xs u) (b : Balanced xs x)
    (v : Tuple k) (found : v ∈ rows.flatten) : ∃ t ∈ tabs, t.2 = v := by
  apply Classical.byContradiction
  intro absent
  exact h.outside_support v found (fun t ht eq => absent ⟨t,ht,eq⟩) (b.weights v)

theorem residues (h : Component rows (tableTerms ms u) xs u) (b : Balanced xs x)
    (v : Tuple k) : occurrences rows v = tableCount ms v % p :=
  Classical.byContradiction fun ne => (h.exact_residue v).mpr ne (b.weights v)

/-- Duplicate table rows are allowed if their combined count lies below p. -/
theorem exact_counts (h : Component rows (tableTerms ms u) xs u) (b : Balanced xs x)
    (v : Tuple k) (below : tableCount ms v < p) :
    occurrences rows v = tableCount ms v := by
  rw [residues h b v, Nat.mod_eq_of_lt below]

theorem unique_counts (h : Component rows (tableTerms ms u) xs u) (b : Balanced xs x)
    (v : Tuple k) (canonical : ∀ t ∈ ms, t.1 < p)
    (unique : (ms.filter fun t => decide (t.2 = v)).length ≤ 1) :
    occurrences rows v = tableCount ms v :=
  Classical.byContradiction fun ne => (h.canonical_unique v canonical unique).mpr ne (b.weights v)

/-- The concrete wrong-count event is contained in the already charged
event. No new lookup charge is added. Include zero denominators explicitly
because a cleared equation on its own may hold at a pole. -/
def fault (rows : List (List (Tuple k))) (ms : List (Nat × Tuple k))
    (xs : List (L × Tuple k)) (x : Reply M) : Prop :=
  work k x ∧
    (pole (projectTuples xs) (encoding.point x.1.2.1) (encoding.point x.1.2.2) ∨
     (cleared xs x ∧ ∃ v, occurrences rows v ≠ tableCount ms v))

theorem fault_hit (h : Component rows (tableTerms ms u) xs u)
    (bound : ∀ v, tableCount ms v < p) (draw : x ∈ draws space)
    (bad : fault rows ms xs x) :
    x ∈ hits (Action.lookup (space := space) k xs h.size).choice := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨paid, ⟨t,ht,eq⟩ | ⟨check,v,wrong⟩⟩ := bad
  · exact paid_regular draw paid miss t ht eq
  · exact wrong (exact_counts h (paid_clean draw paid miss check) v (bound v))

theorem fault_bound (space : Finset M) (h : Component rows (tableTerms ms u) xs u)
    (bound : ∀ v, tableCount ms v < p) :
    ((draws space).filter (fault rows ms xs)).card * 2^209 ≤
      NativeSampler.LookupWork.charge k * (draws space).card := by
  let a := Action.lookup (space := space) k xs h.size
  have sub : (draws space).filter (fault rows ms xs) ⊆ hits a.choice := by
    intro y hy
    exact fault_hit h bound (mem_filter.mp hy).1 (mem_filter.mp hy).2
  apply (Nat.mul_le_mul_right (2^209) (card_le_card sub)).trans
  exact priced a.choice

open NativeReceiptBudget

/-- Histories are newest first. A draw can be followed by unrelated trials
without losing its original action or work word. -/
theorem from_history {plan : Plan space} {newer past : List (Reply M)}
    (cleanTape : clean plan (newer ++ x :: past)) (draw : x ∈ draws space)
    (chosen : plan past = Action.lookup k xs size)
    (paid : work k x) (check : cleared xs x) : Balanced xs x := by
  refine paid_clean (size := size) draw paid ?_ check
  rw [← chosen]
  induction newer with
  | nil => exact cleanTape.2
  | cons _ _ ih => exact ih cleanTape.1

/-- No postselection on successful work. Every occurrence is matched to
its own prefix, including repeated uses of an identical table. -/
theorem no_fault {plan : Plan space} {newer past : List (Reply M)}
    (h : Component rows (tableTerms ms u) xs u) (bound : ∀ v, tableCount ms v < p)
    (cleanTape : clean plan (newer ++ x :: past)) (draw : x ∈ draws space)
    (chosen : plan past = Action.lookup k xs h.size) :
    ¬ fault rows ms xs x := by
  intro bad
  have hit := fault_hit h bound draw bad
  rw [← chosen] at hit
  induction newer with
  | nil => exact cleanTape.2 hit
  | cons _ _ ih => exact ih cleanTape.1

#print axioms hit_iff
#print axioms paid_regular
#print axioms paid_clean
#print axioms supported
#print axioms residues
#print axioms exact_counts
#print axioms unique_counts
#print axioms fault_hit
#print axioms fault_bound
#print axioms from_history
#print axioms no_fault
end Ledger.NativeAttempts.Lookup
end
