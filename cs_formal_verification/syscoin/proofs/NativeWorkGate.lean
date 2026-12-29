import NativeWorkAdmission
import NativeWorkConcrete

/-!
Use a stopped caller in the ideal comparison. The next reservation is
determined by the history *before* reading the next reply. This gives
a uniform inventory bound even when the uncapped caller can restart on
some tables. On the implementation side, only return results of complete
captures that fit. The stopped caller reproduces each such transcript.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete
open QueryOracle FreshTrials WorkView WorkStops.CPU
open NativeMemoryTrials (Draw space)
open NativeChain NativeReceiptBudget NativeReceiptBudget.Machine Adapter Finset
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J K : Type} (b : Quota)

/-- Fix all external inputs and scheduling choices first. Include even
starts abandoned before their first probe in the next reservation. -/
abbrev Plan (J : Type) := Seen J → List Start

variable (plan : Plan J) (s : Scenario J K)

def issued : Seen J → List Start
  | [] => []
  | _ :: h => plan h ++ issued h

def gated : Scenario J K :=
  { s with next := fun h =>
      if check b (plan h ++ issued plan h) then s.next h else none }

theorem issued_tail (p : J × Visible) (h : Seen J)
    (ok : check b (issued plan (p :: h)) = true) :
    check b (issued plan h) = true := by
  rw [issued,check_spec,Quota.fits] at ok
  simp only [List.map_append,List.sum_append] at ok
  rw [check_spec,Quota.fits]
  omega

theorem every_table (f : J → Answer space) :
    let t := gated b plan s
    check b (issued plan (visible t (Audit.calls (ask t) t.fuel f))) = true := by
  let t := gated b plan s
  have go (n : Nat) (h : Log J) (ok : check b (issued plan (visible t h)) = true) :
      check b (issued plan (visible t
        (Procedure.terminal (ask t) (fun i => (f i).val) n h))) = true := by
    induction n generalizing h with
    | zero => exact ok
    | succ n ih =>
      rw [Procedure.terminal]
      cases step : ask t h with
      | none => exact ok
      | some j =>
        apply ih
        change check b (plan (visible t h) ++ issued plan (visible t h)) = true
        by_contra no
        have stop : t.next (visible t h) = none := ite_eq_right no
        change (t.next (visible t h)).map Prod.fst = some j at step
        simp [stop] at step
  exact go t.fuel [] rfl

/-- Local job correspondence is still needed at every stopped prefix,
but no aggregate attempt bound is required of the original strategy. -/
theorem gated_histories (width : Nat)
    (runs : ∀ f, let t := gated b plan s
      Execution t.test t.trace t.req (ask t) f t.fuel width
        (issued plan (visible t (Audit.calls (ask t) t.fuel f)))) :
    let t := gated b plan s
    Histories t.test t.trace t.req (ask t) t.fuel width b.lookups b.components b.programs := by
  intro t f
  exact checked_history t.test t.trace t.req (ask t) (runs f) (every_table b plan s f)

/-- A successful end-of-run inventory check suffices to replay all
its prefixes, including the requests made by discarded workers. -/
theorem gated_authentic (h : Seen J) (ok : authentic s h)
    (paid : check b (issued plan h) = true) : authentic (gated b plan s) h := by
  induction h with
  | nil => trivial
  | cons p h ih =>
    obtain ⟨j,x⟩ := p
    obtain ⟨earlier,k,next,read⟩ := ok
    refine ⟨ih earlier (issued_tail b plan (j,x) h paid),k,?_,read⟩
    rw [issued] at paid
    simp only [gated,paid,ite_true,next]

theorem gated_complete (h : Seen J) (ok : complete s h)
    (paid : check b (issued plan h) = true) : complete (gated b plan s) h := by
  refine ⟨gated_authentic b plan s h ok.1 paid,ok.2.1,?_⟩
  simp [gated,ok.2.2]

theorem gated_replay (h : Seen J) (ok : complete s h)
    (paid : check b (issued plan h) = true) :
    fixed (gated b plan s) = fixed s :=
  (full_play _ _ (gated_complete b plan s h ok paid)).symm.trans (full_play s h ok)

/-- The result comparison only concerns returned claims. Rejections
remain in the sample space and make no contribution to wrong outcomes. -/
def certified (v : Release) (key : Boundary.Hash) (h : Seen J) (out : Outcome) : Prop :=
  out.result ≠ none → check b (issued plan h) = true ∧ conforms s v key h out

theorem gated_transfer {v : Release} {key : Boundary.Hash} {bits : Nat}
    (p : Profile v key bits) (h : Seen J) (out : Outcome)
    (ok : certified b plan s v key h out) (bad : wrong v out) :
    decision (gated b plan s) v key (fixed (gated b plan s)) := by
  have returned : out.result ≠ none := by
    obtain ⟨_,_,yes,_⟩ := bad
    rw [yes]
    simp
  obtain ⟨paid,covered⟩ := ok returned
  exact transfer _ v key p h out ⟨gated_complete b plan s h covered.1 paid,covered.2⟩ bad

/-- Derive the replay premise from the grouped output check. The two
lists identify occurrences, so repeated launches cannot disappear. -/
theorem checked_replay (h : Seen J) (ok : complete s h) (lookups : Nat) (sizes : List Nat)
    (matched : (issued plan h).Perm (grouped lookups sizes))
    (passed : outputCheck b lookups sizes = true) :
    fixed (gated b plan s) = fixed s :=
  gated_replay b plan s h ok ((output_spec b _ _ _ matched).mp passed)

/-- The table obligations are on the stopped comparison. The concrete
decision and correspondence estimates have the same unconditional
sample space, including every output rejected by the gate. -/
theorem gated_140 [Fintype J] {C : Type} (coins : Finset C) (live : coins.Nonempty)
    (plans : C → Plan J) (game : C → Scenario J K) (logbook : C → Seen J) (impl : C → Outcome)
    {v : Release} {key : Boundary.Hash} {bits width a r d e delta m : Nat}
    {fallback : Adapter.Reader} (p : Profile v key bits)
    (paid : ∀ c ∈ coins, Paid (gated b (plans c) (game c)) v key bits fallback
      width b.lookups b.components b.programs a r d)
    (advantage : excess v key coins (fun c => gated b (plans c) (game c)) e * 2^256 ≤
      delta * (coins.card * Fintype.card (Table e)))
    (correspondence : (coins.filter fun c =>
      ¬ certified b (plans c) (game c) v key (logbook c) (impl c)).card *
        2^209 ≤ m * coins.card)
    (room : price width b.lookups b.components b.programs a r d + units delta + m ≤ target) :
    0 < coins.card ∧ (coins.filter fun c => wrong v (impl c)).card * 2^140 ≤ coins.card := by
  let compare := fun c => gated b (plans c) (game c)
  have split : (coins.filter fun c => wrong v (impl c)).card ≤
      (fixedLoss v key coins compare).card + (coins.filter fun c =>
        ¬ certified b (plans c) (game c) v key (logbook c) (impl c)).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro c hc
    obtain ⟨mem,bad⟩ := mem_filter.mp hc
    by_cases ok : certified b (plans c) (game c) v key (logbook c) (impl c)
    · exact mem_union.mpr (.inl (mem_filter.mpr
        ⟨mem,gated_transfer b (plans c) (game c) p _ _ ok bad⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem,ok⟩))
  refine ⟨card_pos.mpr live,to_140 ?_ room⟩
  refine (Nat.mul_le_mul_right _ split).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (blake_units v key coins compare e p paid advantage) correspondence

#print axioms issued_tail
#print axioms every_table
#print axioms gated_histories
#print axioms gated_authentic
#print axioms gated_complete
#print axioms gated_replay
#print axioms gated_transfer
#print axioms checked_replay
#print axioms gated_140
end Ledger.NativeAdaptiveOracle.Blocks.Concrete
end
