import NativeWorkParallel

/-!
Full-round CPU audit counters in transcript/src/pow.rs. Numbers are lifted
to Nat. Correspondence assumes faithful worker reports, complete events and
nonwrapping snapshots. Reconciliation by itself cannot certify provenance.
-/
set_option autoImplicit false
namespace Ledger.NativeWorkSchedule.Counters

abbrev Width := Fin 33
abbrev Seed := Fin 8 → UInt32
abbrev Predicate := Seed → Width → Nat → Bool

structure Report where
  seed : Seed
  bits : Width
  prefixes : List Nat
  passes : List (Option Nat)
  winner : Nat

inductive Event where
  | search (r : Report)
  | verification (seed : Seed) (bits : Width) (nonce : Nat)

def finalize (r : Report) := Event.verification r.seed r.bits r.winner

@[ext] structure Counts where
  tested : Nat
  passing : Nat
  checks : Nat
  deriving DecidableEq

def zero : Counts := ⟨0, 0, 0⟩
def add (a b : Counts) : Counts :=
  ⟨a.tested + b.tested, a.passing + b.passing, a.checks + b.checks⟩

def delta (w : Width) : Event → Counts
  | .search r => if r.bits = w then ⟨r.prefixes.sum, (r.passes.filterMap id).length, 0⟩ else zero
  | .verification _ b _ => if b = w then ⟨0, 0, 1⟩ else zero

def tally (cost : Event → Counts) : List Event → Counts
  | [] => zero
  | e :: es => add (cost e) (tally cost es)

theorem tally_append (cost : Event → Counts) (xs ys : List Event) :
    tally cost (xs ++ ys) = add (tally cost xs) (tally cost ys) := by
  induction xs with
  | nil => simp [tally, add, zero]
  | cons e es ih => simp [tally, ih, add, Nat.add_assoc]

def aligned : Event → Bool
  | .search r => r.prefixes.length == r.passes.length
  | .verification .. => true

def reconcile (before after : Width → Counts) (es : List Event) : Bool :=
  es.all aligned && (List.finRange 33).all fun w =>
    decide (after w = add (before w) (tally (delta w) es))

theorem reconcile_iff (before after : Width → Counts) (es : List Event) :
    reconcile before after es = true ↔
    (∀ e ∈ es, aligned e = true) ∧ ∀ w, after w = add (before w) (tally (delta w) es) := by
  simp [reconcile, List.all_eq_true]

/-- The selected nonce is charged once among passes. Every other passing
worker is still charged, even when publication suppressed its answer. -/
def otherPasses (wins : Predicate) (r : Report) :=
  ((candidates r.prefixes).filter (wins r.seed r.bits)).erase r.winner

theorem selected {wins : Predicate} {r : Report}
    (ok : Recorded (wins r.seed r.bits) r.prefixes r.passes)
    (won : r.winner ∈ r.passes.filterMap id) :
    (candidates r.prefixes).length = r.prefixes.sum ∧
    (otherPasses wins r).length + 1 = (r.passes.filterMap id).length ∧
    r.winner ∉ otherPasses wins r ∧ (r.passes.filterMap id).length ≤ r.prefixes.length := by
  rw [(recorded_exact ok).2] at won ⊢
  have distinct : ((candidates r.prefixes).filter (wins r.seed r.bits)).Nodup :=
    (candidates_nodup r.prefixes).filter (wins r.seed r.bits)
  have pos := List.length_pos_of_mem won
  unfold otherPasses
  rw [List.length_erase_of_mem won]
  exact ⟨length_candidates _, by omega, distinct.not_mem_erase, recorded_limit ok⟩

/-- Reconstruct work directly from the predicate and schedule. A completed
search incurs one finalization. Independent rechecks are counted separately. -/
def work (wins : Predicate) (w : Width) : Event → Counts
  | .search r => if r.bits = w then
      ⟨(candidates r.prefixes).length, (otherPasses wins r).length + 1, 1⟩ else zero
  | .verification .. => zero

/-- Each report consumes its own earlier finalization. Splitting the earlier
log at any position permits interleaving. Other checks must follow a report
covering their nonce, including repeated and rejected checks. The second
index lists the widths of these additional checks in order. -/
inductive Linked (wins : Predicate) : List Event → List Width → Prop where
  | nil : Linked wins [] []
  | replay {es : List Event} {extras : List Width} {r : Report} {n : Nat}
      (prior : Linked wins es extras) (seen : .search r ∈ es)
      (issued : n ∈ candidates r.prefixes) :
      Linked wins (es ++ [.verification r.seed r.bits n])
        (extras ++ [r.bits])
  | finish {xs ys : List Event} {extras : List Width} {r : Report}
      (prior : Linked wins (xs ++ ys) extras)
      (ok : Recorded (wins r.seed r.bits) r.prefixes r.passes)
      (won : r.winner ∈ r.passes.filterMap id) :
      Linked wins (xs ++ finalize r :: ys ++ [.search r]) extras

theorem linked_counts {wins : Predicate} {es : List Event} {extras : List Width}
    (linked : Linked wins es extras) (w : Width) :
    tally (delta w) es = add (tally (work wins w) es) ⟨0, 0, extras.count w⟩ := by
  induction linked with
  | nil => rfl
  | @replay es extras r n _ _ _ ih =>
    rw [tally_append, tally_append, ih]
    by_cases bits : r.bits = w <;>
      simp [tally, work, delta, bits, add, zero, Nat.add_assoc, List.count_append]
  | @finish xs ys extras r _ ok won ih =>
    obtain ⟨len, passed, _⟩ := selected ok won
    rw [tally_append, tally_append] at ih
    have h₁ := congrArg Counts.tested ih
    have h₂ := congrArg Counts.passing ih
    have h₃ := congrArg Counts.checks ih
    by_cases bits : r.bits = w <;>
      simp only [tally_append, tally, finalize, delta, work, bits, ↓reduceIte,
        len, passed, zero, add, Counts.mk.injEq] at h₁ h₂ h₃ ⊢ <;> omega

theorem checked_counts {wins : Predicate} {es : List Event} {extras : List Width}
    {before after : Width → Counts} (linked : Linked wins es extras) :
    reconcile before after es = true ↔ ∀ w, after w =
      add (before w) (add (tally (work wins w) es) ⟨0, 0, extras.count w⟩) := by
  have shapes : es.all aligned = true := by
    induction linked with
    | nil => rfl
    | replay _ _ _ ih => simp [ih, aligned]
    | finish _ ok _ ih =>
      rw [List.all_append, Bool.and_eq_true] at ih
      simp [ih.1, ih.2, finalize, aligned, (recorded_exact ok).1]
  rw [reconcile_iff, and_iff_right (List.all_eq_true.mp shapes)]
  simp only [linked_counts linked]

/-- Repeat the two-worker test twice and recheck one of its discarded
matches. A serial search at width zero is charged separately. Dropping
the losing passes or the recheck fails reconciliation. -/
theorem repeated :
    let r : Report := ⟨fun _ => 0, 19, [325057, 291296], [some 587200, some 618975], 587200⟩
    let s : Report := ⟨fun _ => 1, 0, [1], [some 0], 0⟩
    let es := [finalize r, .search r, finalize s, finalize r, .search r,
      .verification r.seed 19 618975, .search s]
    let check := fun p v => reconcile (fun _ => zero) (fun w =>
      if w = 19 then ⟨1232706, p, v⟩ else if w = 0 then ⟨1, 1, 1⟩ else zero) es
    check 4 3 = true ∧ check 2 3 = false ∧ check 4 2 = false := by
  decide +kernel

#print axioms tally_append
#print axioms reconcile_iff
#print axioms selected
#print axioms linked_counts
#print axioms checked_counts
#print axioms repeated
end Ledger.NativeWorkSchedule.Counters
