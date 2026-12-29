import NativeWorkSlots

/-!
Inspect chronological starts within each CPU program before projecting
them to the lookup and memory inventory. WHIR can follow its own lookup
and has a separate soundness charge. This projection assumes valid job
scopes, complete capture boundaries and faithful decoding of the reported
winners and proof outputs. It does not establish those Rust properties.
-/
set_option autoImplicit false
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Matches
open NativeChain

abbrev Key := Kind × Nat
abbrev Winner := Key × UInt64

inductive Event where
  | memory (components : Nat) (nonce : UInt64)
  | lookup (slot : Key) (nonce : UInt64)
  | whir (slot : Key)

def charge : Event → Option Start
  | .memory n _ => some (.memory n)
  | .lookup _ _ => some .lookup
  | .whir _ => none

def winner : Event → Option Winner
  | .lookup k n => some (k,n)
  | _ => none

/-- After the initial memory search, consume each proof slot and its
nonce once. A WHIR call must name an already consumed slot. -/
def consume (seen : Slots) (left : List Winner) : List Event → Bool
  | [] => left.isEmpty
  | .memory _ _ :: _ => false
  | .lookup k n :: es =>
    left.contains (k,n) && consume (k :: seen) (left.erase (k,n)) es
  | .whir k :: es => seen.contains k && consume seen left es

theorem consumed {es : List Event} {seen : Slots} {left : List Winner}
    (ok : consume seen left es = true) :
    (es.filterMap winner).Perm left ∧
    (es.filterMap charge).Perm (left.map fun _ => Start.lookup) := by
  induction es generalizing seen left with
  | nil =>
    cases left
    · exact ⟨.nil,.nil⟩
    · contradiction
  | cons e es ih =>
    cases e with
    | memory => contradiction
    | whir k => exact ih (Bool.and_eq_true_iff.mp ok).2
    | lookup k n =>
      obtain ⟨mem,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨hits,paid⟩ := ih rest
      have p := (List.perm_cons_erase (List.contains_iff_mem.mp mem)).symm
      have q := p.map fun _ => Start.lookup
      rw [List.map_cons] at q
      exact ⟨(hits.cons (k,n)).trans p,(paid.cons Start.lookup).trans q⟩

structure Capture (α : Type) where
  dispatch : Dispatch α
  events : List Event
  memory : UInt64
  lookups : List Winner
  prior : Option Totals

variable {α : Type}

def results (r : Capture α) : Slots := r.lookups.map Prod.fst

def stageOK (r : Capture α) : Bool :=
  match r.events with
  | .memory n u :: es =>
    decide (n = r.dispatch.caps.count ∧ u = r.memory) && consume [] r.lookups es
  | _ => false

theorem stage_matches {r : Capture α} {l : Layer}
    (ok : stageOK r = true) (jobs : dispatchOK r.dispatch (results r) l = true) :
    (∃ es, r.events = .memory r.dispatch.caps.count r.memory :: es) ∧
      (r.events.filterMap winner).Perm r.lookups ∧
      (r.events.filterMap charge).Perm r.dispatch.starts := by
  unfold stageOK at ok
  split at ok
  · rename_i n u es eq
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨count,nonce⟩ := of_decide_eq_true first
    obtain ⟨hits,paid⟩ := consumed rest
    have slots := ((dispatch_spec _ _ _).mp jobs).1.symm.map (fun _ => Start.lookup)
    rw [results,List.map_map] at slots
    rw [eq,count,nonce]
    exact ⟨⟨es,rfl⟩,hits,(paid.trans slots).cons _⟩
  · contradiction

def actual (rs : List (Capture α)) := rs.flatMap fun r => r.events.filterMap charge

/-- Reverse program order for the layer traversal only. Within each
program the checks use the original chronological event order. -/
theorem reversed {rs : List (Capture α)} {ls : List Layer}
    (stages : rs.all stageOK = true)
    (jobs : chainOK (rs.map Capture.dispatch) (rs.map results) ls = true) :
    (actual rs.reverse).Perm (pipeline (rs.map Capture.dispatch)) := by
  induction rs generalizing ls with
  | nil => exact .nil
  | cons r rs ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp stages
      obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp jobs
      have here := (stage_matches first one).2.2
      have tail := ih rest more
      rw [actual,List.reverse_cons,List.flatMap_append,List.flatMap_singleton]
      exact List.perm_append_comm.trans (here.append tail)

def matchesRun (rs : List (Capture α)) (ls : List Layer) (final : Totals) :=
  rs.all stageOK && runOK (rs.map Capture.dispatch) (rs.map results)
    (rs.map Capture.prior) ls final

theorem projection {rs : List (Capture α)} {ls : List Layer} {final : Totals}
    (ok : matchesRun rs ls final = true) :
    (actual rs).Perm (pipeline (rs.map Capture.dispatch).reverse) := by
  obtain ⟨stages,run⟩ := Bool.and_eq_true_iff.mp ok
  have jobs := ((run_spec _ _ _ _ _).mp run).1
  rw [← List.map_reverse,← List.map_reverse] at jobs
  have h := reversed (by simpa using stages) jobs
  simpa only [List.reverse_reverse,List.map_reverse] using h

/-- Quota is determined by the verified total for a matched capture.
The projection permutation follows from the checks on the events. -/
theorem quota {rs : List (Capture α)} {ls : List Layer} {final : Totals}
    (ok : matchesRun rs ls final = true) (b : Quota) :
    check b (actual rs) = true ↔
      final.2 ≤ b.lookups ∧ final.2 ≤ b.components ∧ final.1 ≤ b.programs := by
  obtain ⟨jobs,_,same⟩ := (run_spec _ _ _ _ _).mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨x,y,z⟩ := pipeline_count (chain_coverage jobs).1
  rw [check_perm b (projection ok),check_spec,Quota.fits,x,y,z,same,totals]

theorem fixture {c : Checks} {ls : List Layer} {out : Receipt} {seen : List Image}
    {rs : List (Capture α)} (a : Accepted c (.loop 1) ls out seen)
    (decoded : NC1.decode out.wire = some ((Stage.loop 1).state,54))
    (ok : matchesRun rs ls (5,54) = true) (other : List Start) :
    check ⟨54,54,5⟩ (actual rs) = true ∧
      (check ⟨54,54,5⟩ (actual rs ++ other) = true ↔ other = []) := by
  have run := (Bool.and_eq_true_iff.mp ok).2
  have links := (accepted_run a decoded run).1
  exact ⟨(quota ok _).mpr (by decide),
    fixture_exact a decoded links ((projection ok).append (List.Perm.refl other))⟩

theorem winner_examples :
    let a : Key := (.unified_reduced_machine,0)
    let b : Key := (.unified_reduced_machine,1)
    let xs : List Winner := [(a,1),(b,2)]
    consume [] xs [.lookup b 2,.whir b,.lookup a 1] = true ∧
    consume [] xs [.lookup a 2,.lookup b 1] = false ∧
    consume [] xs [.lookup a 1,.lookup a 1,.lookup b 2] = false ∧
    consume [] xs [.lookup a 1,.whir b,.lookup b 2] = false ∧
    consume [] xs [.lookup a 1,.memory 2 3,.lookup b 2] = false := by decide +kernel

#print axioms consumed
#print axioms stage_matches
#print axioms reversed
#print axioms projection
#print axioms quota
#print axioms fixture
#print axioms winner_examples
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Matches
