import LookupFamily

/-!
SYSCOIN. Integer occurrence bounds within *one* FF09 component.
All active queries contribute the same nonzero unit, up to overall sign.
A queried tuple outside the support of the padded table rows necessarily
gives a nonzero field residue, even for arbitrary table coefficients.
For an integer count comparison we bound the *aggregate* at that tuple.
-/
set_option autoImplicit false
noncomputable section
namespace Ledger.LookupLayout

def rowSlots (s : LookupLayout) := s.genericLookups + s.range16 + s.timestamp
def querySlots (s : LookupLayout) := s.rowSlots * s.traceLen
def tableSlots (s : LookupLayout) := s.tables +
  (if s.range16 = 0 then 0 else 2^16) + (if s.timestamp = 0 then 0 else 2^19)

theorem slots (s : LookupLayout) : s.querySlots + s.tableSlots = s.fractions := by
  simp only [querySlots, rowSlots, tableSlots, fractions, Nat.add_assoc]

theorem limits (k : Kind) :
    let s := lookupLayout k
    s.querySlots ≤ 562036736 ∧
    s.genericLookups * s.traceLen ≤ 436207616 ∧
    s.range16 * s.traceLen ≤ 218103808 ∧
    s.timestamp * s.traceLen ≤ 171966464 := by
  cases k <;> decide

theorem attained :
    (lookupLayout .bigint_with_extended_control).querySlots = 562036736 ∧
    (lookupLayout .sha256_group4).querySlots = 531628032 ∧
    (lookupLayout .sha256_group4).genericLookups *
      (lookupLayout .sha256_group4).traceLen = 436207616 ∧
    (lookupLayout .unified_reduced_machine).range16 *
      (lookupLayout .unified_reduced_machine).traceLen = 218103808 ∧
    (lookupLayout .bigint_with_extended_control).timestamp *
      (lookupLayout .bigint_with_extended_control).traceLen = 171966464 := by decide

end Ledger.LookupLayout

namespace NativeSampler.LookupWork
open Ledger Syscoin.BabyBear6.E39610A6
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact

/-- A component is a list of active query rows, plus arbitrary signed table
terms. Preprocessing must bind these conditions to the verifier's fractions.
Nothing here asserts injectivity of the caller's table tags or zero padding. -/
structure Component {k : Kind} (rows : List (List (Tuple k)))
    (tabs xs : List (L × Tuple k)) (u : L) : Prop where
  height : rows.length ≤ (lookupLayout k).traceLen
  width : ∀ row ∈ rows, row.length ≤ (lookupLayout k).rowSlots
  tables : tabs.length ≤ (lookupLayout k).tableSlots
  order : xs.Perm (rows.flatten.map (fun v => (u, v)) ++ tabs)
  unit_ne : u ≠ 0

namespace Component

variable {k : Kind} {rows : List (List (Tuple k))} {tabs xs : List (L × Tuple k)} {u : L}

def occurrences (rs : List (List (Tuple k))) (v : Tuple k) :=
  (rs.flatten.filter fun x => decide (x = v)).length

theorem total (h : Component rows tabs xs u) :
    rows.flatten.length ≤ (lookupLayout k).querySlots := by
  rw [List.length_flatten]
  have le := List.sum_le_length_nsmul (rows.map List.length) (lookupLayout k).rowSlots
    (by
      intro n hn
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
      exact h.width r hr)
  rw [List.length_map, smul_eq_mul, Nat.mul_comm] at le
  exact le.trans (Nat.mul_le_mul_left _ h.height)

theorem size (h : Component rows tabs xs u) :
    xs.length ≤ (lookupLayout k).fractions := by
  rw [h.order.length_eq, List.length_append, List.length_map, ← LookupLayout.slots]
  exact Nat.add_le_add h.total h.tables

theorem multiplicity_lt (h : Component rows tabs xs u) (v : Tuple k) :
    occurrences rows v < p := by
  apply lt_of_le_of_lt (List.length_filter_le _ _)
  exact lt_of_le_of_lt (h.total.trans (LookupLayout.limits k).1) (by decide)

theorem grouped (h : Component rows tabs xs u) (v : Tuple k) :
    tupleWeight xs v = (occurrences rows v : L) * u + tupleWeight tabs v := by
  have perm := (h.order.filter (fun x => decide (x.2 = v))).map Prod.fst
  unfold tupleWeight
  rw [perm.sum_eq]
  simp only [List.filter_append, List.filter_map, List.map_append, List.map_map,
    Function.comp_def, List.map_const', List.sum_append, List.sum_replicate,
    nsmul_eq_mul, occurrences]

/-- Reduction is exact on the query side. On the table side the relevant
integer is the sum at the padded tuple, reduced modulo p. -/
theorem mismatch_iff (h : Component rows tabs xs u) (v : Tuple k) {m : ℕ}
    (weight : tupleWeight tabs v = -((m : L) * u)) :
    tupleWeight xs v ≠ 0 ↔ occurrences rows v ≠ m % p := by
  let _ : CharP K p := charP_of_injective_ringHom (algebraMap F K).injective p
  let _ : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  rw [h.grouped v, weight, ← sub_eq_add_neg, ← sub_mul]
  simp only [ne_eq, mul_eq_zero, h.unit_ne, or_false, sub_eq_zero,
    CharP.cast_eq_iff_mod_eq L p, Nat.mod_eq_of_lt (h.multiplicity_lt v)]

theorem mismatch (h : Component rows tabs xs u) (v : Tuple k) {m : ℕ}
    (below : m < p) (weight : tupleWeight tabs v = -((m : L) * u))
    (diff : occurrences rows v ≠ m) : tupleWeight xs v ≠ 0 :=
  (h.mismatch_iff v weight).mpr (by rwa [Nat.mod_eq_of_lt below])

theorem outside_support (h : Component rows tabs xs u) (v : Tuple k)
    (found : v ∈ rows.flatten) (absent : ∀ r ∈ tabs, r.2 ≠ v) :
    tupleWeight xs v ≠ 0 := by
  apply h.mismatch v (m := 0) (by decide)
  · have hn : (tabs.filter fun r => decide (r.2 = v)) = [] :=
      List.filter_eq_nil_iff.mpr (by simpa using absent)
    simp [tupleWeight, hn]
  · exact Nat.ne_of_gt (List.length_filter_pos_iff.mpr ⟨v, found, decide_eq_true rfl⟩)

theorem fixed_of_missing (h : Component rows tabs xs u) (v : Tuple k)
    (found : v ∈ rows.flatten) (absent : ∀ r ∈ tabs, r.2 ≠ v) :
    Fixed k (projectTuples xs) :=
  layout_fixed h.size (h.outside_support v found absent)

#print axioms Ledger.LookupLayout.limits
#print axioms Ledger.LookupLayout.attained
#print axioms multiplicity_lt
#print axioms mismatch_iff
#print axioms mismatch
#print axioms fixed_of_missing
end Component
end NativeSampler.LookupWork
