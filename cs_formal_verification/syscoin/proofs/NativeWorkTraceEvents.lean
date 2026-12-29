import NativeWorkTraceCover
import NativeWorkIntegrationChecks
import NativeWorkWhirTable

/-!
Count events on representatives of the actual stopped transcript.
A test determined by this transcript has exact multiplicity. A local
witness may also depend on unseen table values. Its residual must be
bounded on every completion of the representative.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.TraceEvents
open QueryOracle FreshTrials WorkStops.CPU Finset
open NativeMemoryTrials (space)
open NativeChain NativeReceiptBudget NativeReceiptBudget.Machine Adapter
open RetainedEpilogue RetainedEpilogue.Unified
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open Bridge (trace fiber weight)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J K U B ι : Type} [Fintype J] {plan : Plan J} {width : Nat}
  {t : Scenario J K} {rs : Finset (VectorTable J)} {v : Release} {bits r₁ r₂ d : Nat}
  {it : Counted.Iterations U B} {key : Boundary.Hash} {fallback : Adapter.Reader}

theorem split_count (cert : Bridge.Cover t rs width plan) (P : VectorTable J → Prop) :
    ((tables J space).filter P).card = ∑ f ∈ rs, ((fiber t f).filter P).card := by
  have all := (Bridge.full_iff t rs cert.distinct).mp cert.full
  have eq : (tables J space).filter P = rs.biUnion fun f => (fiber t f).filter P := by
    ext g
    constructor
    · intro h
      obtain ⟨f,hf,same⟩ := all g
      obtain ⟨mem,event⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨mem_filter.mpr ⟨mem,same⟩,event⟩⟩
    · intro h
      obtain ⟨_,_,mem⟩ := mem_biUnion.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2⟩
  rw [eq]
  apply card_biUnion
  intro f hf g hg ne
  apply disjoint_left.mpr
  intro x hx hx'
  have left := (mem_filter.mp (mem_filter.mp hx).1).2
  have right := (mem_filter.mp (mem_filter.mp hx').1).2
  exact ne (cert.distinct hf hg (left.symm.trans right))

def tally (s : Scenario J K) (reps : Finset (VectorTable J)) (P : Log J → Prop) :=
  ∑ f ∈ reps, if P (trace s f) then weight s f else 0

theorem observed_count (cert : Bridge.Cover t rs width plan) (P : Log J → Prop) :
    ((tables J space).filter fun f => P (trace t f)).card = tally t rs P := by
  rw [split_count cert,tally]
  apply sum_congr rfl
  intro f _
  by_cases ok : P (trace t f)
  · rw [ite_eq_left ok,filter_eq_self.mpr,Bridge.fiber_size]
    intro g hg
    rw [(mem_filter.mp hg).2]
    exact ok
  · rw [ite_eq_right ok,card_eq_zero,filter_eq_empty_iff]
    intro g hg
    rw [(mem_filter.mp hg).2]
    exact ok

def Priced (s : Scenario J K) (reps : Finset (VectorTable J)) (P : Log J → Prop)
    (cost : Nat) : Prop :=
  tally s reps P * 2^209 ≤ cost * (tables J space).card

theorem counted (cert : Bridge.Cover t rs width plan) (P : Log J → Prop) (u : Nat)
    (bound : Priced t rs P u) :
    Composition.Bound (tables J space) (fun f => P (trace t f)) u := by
  unfold Composition.Bound
  rw [observed_count cert]
  exact bound

structure Schedule (J ι : Type) (n : Nat) where
  pick : Gkr.Local.MainIndex n → FirstVisit.Pick J
  ids : Finset ι
  slots : ι → WhirLocal.Packing.Slots J
  lists : ∀ i, WhirLocal.Packing.Lists (WhirLocal.Packing.Context (slots i))

variable {n : Nat}

def frames (s : Scenario J K) (p : Schedule J ι n) (i : Gkr.Local.MainIndex n) :=
  FirstVisit.view (ask s) (p.pick i) s.fuel

def shifts (p : Schedule J ι n) (i : ι) :=
  WhirLocal.Packing.sample (p.slots i) (p.lists i)

def room (p : Schedule J ι n) :=
  n * LocalComposition.otherUnified + (n - p.ids.card) * 2^54 + (54 - n) * localPrice

/-- The schedule is chosen before drawing the table. No cross-slot
independence is assumed. The sum of uncovered counts is rounded only
after all disjoint transcript fibers have been included. -/
structure Rows (t : Scenario J K) (v : Release) (rs : Finset (VectorTable J))
    (p : Schedule J ι n) (cap : VectorTable J → Nat) : Prop where
  slots : n ≤ 54
  paired : p.ids.card ≤ n
  sizes : ∀ i ∈ p.ids, WhirLocal.Packing.Sizes (p.slots i) (p.lists i)
  residual : ∀ f ∈ rs, ((fiber t f).filter
    (LocalComposition.residual t v (frames t p) p.ids (shifts p))).card ≤ cap f
  fits : (∑ f ∈ rs, cap f) * 2^209 ≤ room p * (tables J space).card

theorem local_evidence (cert : Bridge.Cover t rs width plan)
    {p : Schedule J ι n} {cap : VectorTable J → Nat} (rows : Rows t v rs p cap) :
    Integrated.LocalEvidence t v := by
  let rest := LocalComposition.residual t v (frames t p) p.ids (shifts p)
  let F : Composition.Family J := ⟨Unit,{()},fun _ => rest,fun _ => room p⟩
  apply IntegrationChecks.local_from_rows t v (frames t p) p.ids (shifts p)
    (fun i => FirstVisit.fresh _ _ _) (fun i hi => WhirLocal.Packing.table_laws _ _ (rows.sizes i hi))
    F (fun _ hit => ⟨(),mem_singleton_self _,hit⟩) _ rows.slots rows.paired
  · simp only [F,Composition.Family.total,sum_singleton,room,le_refl]
  · intro _ _
    change ((tables J space).filter rest).card * 2^209 ≤ room p * (tables J space).card
    rw [split_count cert]
    exact (Nat.mul_le_mul_right _ (sum_le_sum rows.residual)).trans rows.fits

structure Charges (it : Counted.Iterations U B) (t : Scenario J K) (v : Release)
    (key : Boundary.Hash) (bits : Nat) (fallback : Adapter.Reader)
    (rs : Finset (VectorTable J)) (r₁ r₂ d : Nat) : Prop where
  extra : Priced t rs (fun h => t.extra h = true) r₁
  boundary : Priced t rs (fun h =>
    let x := t.finish (visible t h)
    t.extra h = false ∧ accepted v (trial v x) ∧ boundaryFault v (trial v x)) r₂
  transfer : Priced t rs (fun h =>
    let x := t.finish (visible t h)
    hit v key x ∧ (¬ ReturnBridge.passes it v key bits fallback x ∨
      (v.valid (trial v x).claim ∧ ¬ t.executes (visible t h) (trial v x).claim))) d

theorem ideal (cert : Bridge.Cover t rs width plan)
    {p : Schedule J ι n} {cap : VectorTable J → Nat} (rows : Rows t v rs p cap)
    (price : Charges it t v key bits fallback rs r₁ r₂ d) :
    Integrated.Ideal it t v key bits fallback r₁ r₂ d := by
  have a := counted cert _ _ price.extra
  have b := counted cert _ _ price.boundary
  have c := counted cert _ _ price.transfer
  refine ⟨local_evidence cert rows,a,b,?_⟩
  unfold Composition.Bound at c
  refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans c
  intro f hf
  simp only [mem_filter] at hf ⊢
  exact hf

#print axioms split_count
#print axioms observed_count
#print axioms counted
#print axioms local_evidence
#print axioms ideal
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.TraceEvents
end
