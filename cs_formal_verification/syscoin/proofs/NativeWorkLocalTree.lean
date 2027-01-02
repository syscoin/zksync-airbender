import NativeWorkAdaptiveCover
import NativeWorkCertificateChecks

/-!
A caller invariant at a reached cut can supply the adaptive certificate
without enumerating terminal transcripts. The invariant sees the current
log and cursors. It has no argument for any unseen table entry.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Adaptive
open QueryOracle FreshTrials Finset
open NativeMemoryTrials (space)
open Blocks (Log)
open Blocks.Concrete (Scenario Plan visible ask)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J K : Type} {s : Scenario J K} {width : Nat} {plan : Plan J}
    {tail : Log J → List Start} {f : J → Answer space} {h : Log J}
    {xs : List (Cursor J)}

structure Invariant (s : Scenario J K) (width : Nat) (plan : Plan J)
    (tail : Log J → List Start) where
  holds : Log J → List (Cursor J) → Prop
  init : holds [] []
  stop : ∀ {g log cs}, Prefix s width g plan log cs → holds log cs → ask s log = none →
    ∃ ds, Batch s width g cs (tail log) [] ds
  progress : ∀ {g log cs j}, Prefix s width g plan log cs → holds log cs →
    ask s log = some j → log.length < s.fuel ∧
      ∃ ds, Batch s width g cs (plan (visible s log)) [j] ds ∧
        ∀ a : Answer space, (j ∈ keys log → a = g j) → holds ((j,a.val) :: log) ds

/-- One step is selected before the answer. A reread propagates only the
cached answer. Every fresh answer inherits the same cursor update. -/
theorem Invariant.extend (inv : Invariant s width plan tail) (fuel : Nat)
    (left : s.fuel ≤ fuel + h.length) (run : Prefix s width f plan h xs)
    (ok : inv.holds h xs) : Nonempty (Tree s width plan tail f h xs) := by
  induction fuel generalizing f h xs with
  | zero =>
    cases read : ask s h with
    | none =>
      obtain ⟨_,last⟩ := inv.stop run ok read
      exact ⟨.halt read last⟩
    | some j =>
      have small := (inv.progress run ok read).1
      omega
  | succ n ih =>
    cases read : ask s h with
    | none =>
      obtain ⟨_,last⟩ := inv.stop run ok read
      exact ⟨.halt read last⟩
    | some j =>
      obtain ⟨short,ys,step,next⟩ := inv.progress run ok read
      by_cases old : j ∈ keys h
      · have child := ih (f := f) (h := (j,(f j).val) :: h)
          (by rw [List.length_cons]; omega) (.reply run read step) (next _ (fun _ => rfl))
        exact ⟨.reread read short old step (Classical.choice child)⟩
      · refine ⟨.fresh read short old step (fun a => Classical.choice ?_)⟩
        exact ih (by rw [List.length_cons]; omega) (fresh_prefix run read old step a)
          (next a (fun mem => (old mem).elim))

def Invariant.tree (inv : Invariant s width plan tail) (g : J → Answer space) :
    Tree s width plan tail g [] [] :=
  Classical.choice (inv.extend s.fuel (by simp) .nil inv.init)

theorem Invariant.simulates (inv : Invariant s width plan (fun _ => []))
    (g : J → Answer space) : Simulates s width g plan :=
  (inv.tree g).simulates g

theorem Invariant.cover [Fintype J] (inv : Invariant s width plan (fun _ => []))
    (g : J → Answer space) : Cover s (inv.tree g).leaves width plan :=
  (inv.tree g).cover

#print axioms Invariant.extend
#print axioms Invariant.simulates
#print axioms Invariant.cover
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Adaptive
end

/-! Check the construction against an independently enumerated example.
The read after the probe is a reread. The failure path is terminal. -/
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.CertificateChecks.Example
open QueryOracle FreshTrials WorkStops.CPU Bridge Bridge.Adaptive WorkView
open NativeMemoryTrials (space)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

inductive Cut : Log Bool → List (Cursor Bool) → Prop where
  | start : Cut [] []
  | probed (a : Answer space) : Cut (first a) [cursor]
  | done (a b : Answer space) :
      Cut ((false,b.val) :: first a) [{cursor with checks := [0]}]

def localRule : Invariant demo workers plan (fun _ => []) where
  holds := Cut
  init := .start
  stop := fun _ _ _ => ⟨_,.idle⟩
  progress := by
    intro g log cs j _ ok read
    cases ok with
    | start =>
      change some false = some j at read
      cases Option.some.inj read
      refine ⟨by change 0 < 3; decide,[cursor],?_,fun a _ => .probed a⟩
      apply Batch.openJob (d := header) (seed := seed) (p := 1) (ss := []) rfl
      apply Batch.use (pre := []) (post := []) (c := Cursor.fresh header seed 1) (c' := cursor)
      exact Step.probe (d := header) (seed := seed) (a := []) (b := []) (checks := [])
        (n := 0) rfl rfl ⟨rfl,rfl⟩
    | probed a =>
      change (if word a < 2^27 then some (false,Read.full) else none).map Prod.fst = some j at read
      split at read
      · cases Option.some.inj read
        refine ⟨by change 1 < 3; decide,[{cursor with checks := [0]}],?_,fun b _ => .done a b⟩
        exact Batch.use (pre := []) (post := [])
          (Step.recheck (c := cursor) (i := 0) (by decide +kernel))
      · contradiction
    | done =>
      change none = some j at read
      contradiction

theorem caller (g : Bool → Answer space) : Simulates demo workers g plan :=
  localRule.simulates g

theorem matches_enumeration (g : Bool → Answer space) (P : Log Bool → Prop) :
    (localRule.tree g).tally P = TraceEvents.tally demo reps P :=
  ((localRule.tree g).observed_count P).symm.trans (TraceEvents.observed_count cover P)

#print axioms caller
#print axioms matches_enumeration
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.CertificateChecks.Example
end
