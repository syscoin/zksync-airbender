import NativeWorkGkrLocal
import NativeWorkWhirLocal
import NativeWorkComposition

/-!
FF09 local composition on one stopped vector-table experiment. Fix the
scenario, occurrence maps and indices before sampling. GKR gets the
Unified main case first. Only its complement within pending is eligible
for the indexed first WHIR shift. All other pending tables are residual.
The sampling premises still range over all tables, including rejections.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.LocalComposition
open QueryOracle FreshTrials WorkStops.CPU Finset
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition
open NativeMemoryTrials (space)
open NativeChain NativeReceiptBudget Adapter
open RetainedEpilogue.Unified
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J K ι : Type} {n : Nat}
variable (t : Scenario J K) (v : Release)
  (view : Gkr.Local.MainIndex n → Gkr.Local.View J)
  (ids : Finset ι) (tr : ι → VectorTable J → WhirLocal.Trial)

abbrev main := Gkr.Local.piece (ask t) t.fuel t.test (t.finish ∘ visible t) v t.extra view

abbrev afterMain :=
  Gkr.Local.remainder (ask t) t.fuel t.test (t.finish ∘ visible t) v t.extra view

/-- The union charges a table at most once in the exact partition.
Different occurrence indices may have the same values or overlap. -/
def shifts (f : VectorTable J) : Prop :=
  ∃ i ∈ ids, WhirLocal.indexed (afterMain t v view) tr i f

/-- This includes every local fault left without either witness. In
particular nothing assigns an unproved round to a covered occurrence. -/
abbrev residual := WhirLocal.unhandled (afterMain t v view) ids tr

theorem split_remainder (f : VectorTable J) (h : afterMain t v view f) :
    shifts t v view ids tr f ∨ residual t v view ids tr f := by
  by_cases hit : ∃ i ∈ ids, WhirLocal.checkedShift (tr i f)
  · obtain ⟨i,hi,yes⟩ := hit
    exact .inl ⟨i,hi,h,yes⟩
  · exact .inr ⟨h,fun i hi yes => hit ⟨i,hi,yes⟩⟩

private theorem split_card {Ω : Type} (T : Finset Ω) (P A B : Ω → Prop)
    (cover : ∀ x, P x → A x ∨ B x)
    (left : ∀ x, A x → P x) (right : ∀ x, B x → P x)
    (apart : ∀ x, A x → B x → False) :
    (T.filter P).card = (T.filter A).card + (T.filter B).card := by
  have eq : T.filter P = T.filter A ∪ T.filter B := by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨m,h⟩
      exact (cover x h).imp (fun a => ⟨m,a⟩) (fun b => ⟨m,b⟩)
    · rintro (⟨m,h⟩ | ⟨m,h⟩)
      · exact ⟨m,left x h⟩
      · exact ⟨m,right x h⟩
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun x ha hb => apart x (mem_filter.mp ha).2 (mem_filter.mp hb).2

variable [Fintype J]

/-- Equality of counts before any probability bound is applied. -/
theorem partition :
    let T := tables J space
    (T.filter (Audit.pending (ask t) t.fuel t.test (t.finish ∘ visible t) v t.extra)).card =
      (T.filter (main t v view)).card + ((T.filter (shifts t v view ids tr)).card +
        (T.filter (residual t v view ids tr)).card) := by
  intro T
  have first := split_card T
    (Audit.pending (ask t) t.fuel t.test (t.finish ∘ visible t) v t.extra)
    (main t v view) (afterMain t v view)
    (fun f h => (Gkr.Local.coverage (ask t) t.fuel t.test (t.finish ∘ visible t) v
      t.extra view f h).imp_left And.left)
    (fun _ h => h.1) (fun _ h => h.1) (fun _ a b => b.2 a.2)
  refine first.trans (congrArg (fun x => (T.filter (main t v view)).card + x) ?_)
  refine split_card T _ _ _ (split_remainder t v view ids tr) ?_ (fun _ h => h.1) ?_
  · rintro f ⟨i,_,h,_⟩
    exact h
  · rintro f ⟨i,hi,_,yes⟩ no
    exact no.2 i hi yes

/-- Use the unconditional trial laws. Intersecting a checked shift
with the GKR remainder only decreases its numerator. -/
theorem shift_count (laws : ∀ i ∈ ids, WhirLocal.Laws (tables J space) (tr i)) :
    Bound (tables J space) (shifts t v view ids tr) (ids.card * 2^54) := by
  have cost : (∑ _i ∈ ids, (2:Nat)^54) = ids.card * 2^54 := by
    rw [sum_const,smul_eq_mul]
  rw [← cost]
  refine count_cover ids (WhirLocal.indexed (afterMain t v view) tr) (fun _ => 2^54)
    (fun _ _ h => h) ?_
  intro i hi
  refine Nat.le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (WhirLocal.shift_bound (tables J space) (tr i) (laws i hi))
  intro f hf
  obtain ⟨mem,_,yes⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨mem,yes⟩

/-- The residual charge u is a local charge, separate from outside
errors and adapter transport. Every summand is in units of 2⁻²⁰⁹. -/
def charge (components opportunities u : Nat) :=
  components * 96 * Gkr.Local.units + (opportunities * 2^54 + u)

theorem pending_cost {u : Nat} (fresh : ∀ i, Gkr.Local.Fresh (view i))
    (laws : ∀ i ∈ ids, WhirLocal.Laws (tables J space) (tr i))
    (rest : Bound (tables J space) (residual t v view ids tr) u) :
    Bound (tables J space)
      (Audit.pending (ask t) t.fuel t.test (t.finish ∘ visible t) v t.extra)
      (charge n ids.card u) := by
  have rem : Bound (tables J space) (afterMain t v view) (ids.card * 2^54 + u) :=
    count_pair (fun f _ => split_remainder t v view ids tr f)
      (shift_count t v view ids tr laws) rest
  exact Gkr.Local.compose (ask t) t.fuel t.test (t.finish ∘ visible t) v t.extra view fresh
    (b := ids.card * 2^54 + u) rem

/-- Remove exactly zero-based position 5 from the Unified floor list.
The other occurrences stay in order, even when their floors coincide. -/
def otherFloors : List Nat :=
  let fs := (table .ff09 .unified_reduced_machine).floors
  fs.take 5 ++ fs.drop 6

def otherUnified := Ledger.whir otherFloors + 729 * (270 * 4 + 574) * 2^17

/-- Exact ledger identity for one Unified component. The first shift
uses the 155-bit term. It is absent from the remaining WHIR subtotal. -/
theorem unified_row :
    96 * Gkr.Local.units + (2^54 + otherUnified) =
      NativeAttempts.other .unified_reduced_machine := by
  decide +kernel

/-- Sufficient arithmetic for k first-shift opportunities allocated to
distinct slots among n Unified components. Unused first-shift terms
remain available to the residual. Every other component is priced once.
The more general pending_bound permits other allocations at full cost. -/
theorem row_room {k u : Nat} (slots : n ≤ 54) (paired : k ≤ n)
    (rest : u ≤ n * otherUnified + (n - k) * 2^54 + (54 - n) * localPrice) :
    charge n k u ≤ 54 * localPrice := by
  have price : 96 * Gkr.Local.units + (2^54 + otherUnified) ≤ localPrice :=
    unified_row.le.trans (serial_lookups .unified_reduced_machine).2.2
  have shift : k * 2^54 + (n - k) * 2^54 = n * 2^54 := by
    rw [← Nat.add_mul,Nat.add_sub_of_le paired]
  calc
    charge n k u ≤ charge n k (n * otherUnified + (n - k) * 2^54 + (54 - n) * localPrice) :=
      Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (Nat.le_refl _) rest)
    _ = n * (96 * Gkr.Local.units + (2^54 + otherUnified)) + (54 - n) * localPrice := by
      rw [charge,Nat.mul_add n,Nat.mul_add n,← Nat.mul_assoc n 96]
      omega
    _ ≤ n * localPrice + (54 - n) * localPrice :=
      Nat.add_le_add (Nat.mul_le_mul_left n price) (Nat.le_refl _)
    _ = 54 * localPrice := by rw [← Nat.add_mul,Nat.add_sub_of_le slots]

/-- The remaining provider can split the residual among separately
counted events. No GKR main or shift credit is added by this step. -/
theorem residual_bound (F : Family J)
    (cover : ∀ f, residual t v view ids tr f → F.occurs f) (counts : F.Counted) :
    Bound (tables J space) (residual t v view ids tr) F.total :=
  count_cover F.indices F.event F.cost (fun f _ => cover f) counts

/-- Exactly the localBound field at the 54-component allowance. -/
theorem pending_bound {u : Nat} (fresh : ∀ i, Gkr.Local.Fresh (view i))
    (laws : ∀ i ∈ ids, WhirLocal.Laws (tables J space) (tr i))
    (rest : Bound (tables J space) (residual t v view ids tr) u)
    (room : charge n ids.card u ≤ 54 * localPrice) :
    ((tables J space).filter
      (Audit.pending (ask t) t.fuel t.test (t.finish ∘ visible t) v t.extra)).card * 2^209 ≤
      (54 * localPrice) * (tables J space).card :=
  Nat.le_trans (pending_cost t v view ids tr fresh laws rest) (Nat.mul_le_mul_right _ room)

/-- Supply Runs using issued_execution on each stopped table. The
successful-return evidence and the hash comparison belong downstream. -/
theorem paid (plan : Plan J) (s : Scenario J K)
    {key : Boundary.Hash} {bits u r d : Nat} {fallback : Adapter.Reader}
    (unique : Function.Injective s.req)
    (runs : Runs ⟨54,54,5⟩ plan s workers)
    (fresh : ∀ i, Gkr.Local.Fresh (view i))
    (laws : ∀ i ∈ ids, WhirLocal.Laws (tables J space) (tr i))
    (rest : Bound (tables J space) (residual (gated ⟨54,54,5⟩ plan s) v view ids tr) u)
    (room : charge n ids.card u ≤ 54 * localPrice)
    (outside : let t := gated ⟨54,54,5⟩ plan s
      Bound (tables J space) (Audit.rest (ask t) t.fuel (t.finish ∘ visible t) v t.extra) r)
    (transport : let t := gated ⟨54,54,5⟩ plan s
      Bound (tables J space) (fun f =>
        discrepancy v key bits fallback (actual (ask t) t.fuel (t.finish ∘ visible t) f)
          (t.executes (visible t (Audit.calls (ask t) t.fuel f)))) d) :
    Paid (gated ⟨54,54,5⟩ plan s) v key bits fallback workers 54 54 5
      (54 * localPrice) r d :=
  ⟨unique,gated_histories ⟨54,54,5⟩ plan s workers runs,
    pending_bound _ v view ids tr fresh laws rest room,outside,transport⟩

#print axioms split_remainder
#print axioms partition
#print axioms shift_count
#print axioms pending_cost
#print axioms unified_row
#print axioms row_room
#print axioms residual_bound
#print axioms pending_bound
#print axioms paid
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.LocalComposition
end
