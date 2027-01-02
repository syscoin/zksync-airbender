import NativeWorkCPU

/-!
Reserve work when a search starts. A report, rejection or cancellation
never returns the reservation. WHIR uses its own local bound and does
not contribute a lookup or a memory start in this projection.
-/
set_option autoImplicit false
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU

inductive Start where
  | lookup
  | memory (components : Nat)
  deriving DecidableEq

structure Quota where
  lookups : Nat
  components : Nat
  programs : Nat
  deriving DecidableEq

def Start.lookupCount : Start → Nat
  | .lookup => 1
  | .memory _ => 0

def Start.size : Start → Nat
  | .lookup => 0
  | .memory n => n

def Start.memoryCount : Start → Nat
  | .lookup => 0
  | .memory _ => 1

def Quota.fits (b : Quota) (xs : List Start) : Prop :=
  (xs.map Start.lookupCount).sum ≤ b.lookups ∧
  (xs.map Start.size).sum ≤ b.components ∧
  (xs.map Start.memoryCount).sum ≤ b.programs

/-- A failed reservation issues no request. Subtract only after both
memory checks succeed, so a large input cannot wrap an addition. -/
def reserve (b : Quota) : Start → Option Quota
  | .lookup =>
      if 0 < b.lookups then some { b with lookups := b.lookups - 1 } else none
  | .memory n =>
      if 0 < b.programs ∧ n ≤ b.components then
        some { b with programs := b.programs - 1, components := b.components - n }
      else none

def check : Quota → List Start → Bool
  | _, [] => true
  | b, x :: xs =>
      match reserve b x with
      | none => false
      | some c => check c xs

theorem check_spec (b : Quota) (xs : List Start) : check b xs = true ↔ b.fits xs := by
  induction xs generalizing b with
  | nil => simp [check,Quota.fits]
  | cons x xs ih =>
    cases x with
    | lookup =>
      by_cases h : 0 < b.lookups <;>
        simp [check,reserve,h,ih,Quota.fits,Start.lookupCount,Start.size,Start.memoryCount] <;> omega
    | memory n =>
      by_cases h : 0 < b.programs ∧ n ≤ b.components <;>
        simp [check,reserve,h,ih,Quota.fits,Start.lookupCount,Start.size,Start.memoryCount] <;> omega

theorem check_perm {xs ys : List Start} (b : Quota) (p : xs.Perm ys) :
    check b xs = true ↔ check b ys = true := by
  rw [check_spec,check_spec,Quota.fits,Quota.fits,(p.map Start.lookupCount).sum_eq,
    (p.map Start.size).sum_eq,(p.map Start.memoryCount).sum_eq]

/-- The Rust output gate groups lookup starts and keeps the memory
sizes in start order. Checked subtraction avoids machine-word wrap. -/
def subtractSizes : Nat → List Nat → Bool
  | _, [] => true
  | left, n :: ns => if n ≤ left then subtractSizes (left - n) ns else false

theorem subtract_spec (left : Nat) (ns : List Nat) :
    subtractSizes left ns = true ↔ ns.sum ≤ left := by
  induction ns generalizing left with
  | nil => simp [subtractSizes]
  | cons n ns ih =>
    by_cases h : n ≤ left <;> simp [subtractSizes,h,ih] <;> omega

def grouped (lookups : Nat) (sizes : List Nat) : List Start :=
  List.replicate lookups .lookup ++ sizes.map Start.memory

def outputCheck (b : Quota) (lookups : Nat) (sizes : List Nat) : Bool :=
  decide (lookups ≤ b.lookups ∧ sizes.length ≤ b.programs) && subtractSizes b.components sizes

theorem output_spec (b : Quota) (xs : List Start) (lookups : Nat) (sizes : List Nat)
    (same : xs.Perm (grouped lookups sizes)) :
    outputCheck b lookups sizes = true ↔ check b xs = true := by
  rw [check_perm b same,check_spec,Quota.fits,grouped]
  have costs (ns : List Nat) :
      ((ns.map Start.memory).map Start.lookupCount).sum = 0 ∧
      ((ns.map Start.memory).map Start.size).sum = ns.sum ∧
      ((ns.map Start.memory).map Start.memoryCount).sum = ns.length := by
    induction ns with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons n ns ih =>
      simp only [List.map_cons,List.sum_cons,Start.lookupCount,Start.size,Start.memoryCount,
        ih.1,ih.2.1,ih.2.2,List.length_cons]
      simp [Nat.add_comm]
  obtain ⟨a,c,d⟩ := costs sizes
  simp only [List.map_append,List.sum_append,a,c,d,List.map_replicate,Start.lookupCount,
    Start.size,Start.memoryCount,outputCheck,Bool.and_eq_true,decide_eq_true_eq,subtract_spec]
  simp [List.sum_replicate,and_comm,and_assoc]

variable {J : Type}

def Launch.start (l : Launch J) : Start :=
  match l.job.slot with
  | .lookup _ => .lookup
  | .memory => .memory l.components

theorem projected (ls : List (Launch J)) (b : Quota) :
    check b (ls.map Launch.start) = true ↔
      (ls.map Launch.lookup).sum ≤ b.lookups ∧ (ls.map Launch.size).sum ≤ b.components ∧
      (ls.map Launch.memory).sum ≤ b.programs := by
  have lookup : Start.lookupCount ∘ Launch.start (J := J) = Launch.lookup := by
    funext l
    simp only [Function.comp_apply,Launch.start,Launch.lookup]
    cases l.job.slot <;> rfl
  have size : Start.size ∘ Launch.start (J := J) = Launch.size := by
    funext l
    simp only [Function.comp_apply,Launch.start,Launch.size,Launch.memory]
    cases l.job.slot <;> simp [Start.size]
  have memory : Start.memoryCount ∘ Launch.start (J := J) = Launch.memory := by
    funext l
    simp only [Function.comp_apply,Launch.start,Launch.memory]
    cases l.job.slot <;> rfl
  simp only [check_spec,Quota.fits,List.map_map,lookup,size,memory]

open QueryOracle NativeAttempts FreshTrials
open NativeMemoryTrials (Draw space)
variable (test : J → Action space) (trace : J → NativeSampler.Memory.Trace)
  (req : J → Blocks.Request) (ask : Strategy J (Reply Draw))

/-- Local correspondence at every issued job. Include all probes from
partially completed searches in the permutation, even without a receipt. -/
def Execution (f : J → Answer space) (fuel width : Nat) (starts : List Start) : Prop :=
  ∃ ls : List (Launch J),
    let h := Audit.calls ask fuel f
    ask h = none ∧ (h.map Prod.fst).Perm (ls.flatMap fun l => l.job.keys) ∧
    (∀ l ∈ ls, l.Realizes test trace f width) ∧ (∀ l ∈ ls, l.Encoded req) ∧
    (ls.map Launch.start).Perm starts

theorem checked_history {f : J → Answer space} {fuel width : Nat} {starts : List Start}
    {b : Quota} (run : Execution test trace req ask f fuel width starts)
    (ok : check b starts = true) :
    History test trace f req ask fuel width b.lookups b.components b.programs := by
  obtain ⟨ls,stop,order,jobs,keys,launches⟩ := run
  exact ⟨ls,stop,order,jobs,keys,(projected ls b).mp ((check_perm b launches).mpr ok)⟩

#print axioms check_spec
#print axioms check_perm
#print axioms subtract_spec
#print axioms output_spec
#print axioms projected
#print axioms checked_history
end Ledger.NativeAdaptiveOracle.WorkStops.CPU
