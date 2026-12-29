import NativeWorkBalance
import NativeSearchProjection

/-!
FF09. Connect the work meter to the active results in the projected
search log. Idle entries have zero cost and never reveal a challenge.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops
open Finset QueryOracle FreshTrials NativeAttempts
open NativeMemoryTrials (Draw space)
open NativeSampler.LookupWork (accepted)
open scoped Classical
attribute [local irreducible] draws space NativeSampler.limit

theorem passing_iff_reveal (a : Action space) (x : Answer space) (active : a.slot ≠ none) :
    x ∈ passing a.slot ↔ Blocks.Probe.reveal a x.val ≠ none := by
  have live (y : Reply Draw) (h : y ∈ draws space) :
      y.1.1 ∈ range NativeSampler.limit ∧ y.1.2 ∈ NativeSampler.LookupWork.domain ∧
      y.2.1 ∈ range NativeSampler.limit ∧ y.2.2 ∈ space := by
    rw [draws,NativeSampler.LookupWork.all,mem_product,mem_product,mem_product] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  obtain ⟨lookup,domain,memory,draw⟩ := live _ x.property
  rw [mem_range] at lookup memory
  cases a with
  | idle => exact (active rfl).elim
  | lookup k _ _ =>
    simp [Action.slot,passing,QueryOracle.restrict,accepted,Blocks.Probe.reveal,
      Nat.shiftRight_eq_div_pow,lookup,domain,memory,draw]
  | memory =>
    simp [Action.slot,passing,QueryOracle.restrict,NativeSampler.LookupWork.all,
      accepted,Blocks.Probe.reveal,Nat.shiftRight_eq_div_pow,lookup,domain,memory,draw]

open Blocks NativeSampler.DrawLayout in
theorem passing_iff_probe {e : Nat} (a : Action space) (active : a.slot ≠ none)
    (r : Request) (f : Table e) (z : Raw) :
    reply (modeOf a) (observe (modeOf a) r f z) ∈ passing a.slot ↔
      Probe.probe a (stream (Paired.tableHash f) r.1 r.2) ≠ none := by
  rw [passing_iff_reveal _ _ active,Probe.reveal_eq]

variable {J : Type} (ask : Strategy J (Reply Draw)) (q : Nat) (test : J → Action space)
    (f : J → Answer space) (i : J)

theorem passes_iff_reveal (active : (test i).slot ≠ none) :
    i ∈ passes ask q test f ↔
      i ∈ visits ask q f ∧ Blocks.Probe.reveal (test i) (f i).val ≠ none := by
  simp only [passes,mem_filter,passing_iff_reveal _ _ active]

/-- Each active key counts once, even if a successful probe was repeated
or its result was never used to construct a receipt. -/
theorem passes_iff_visible (active : (test i).slot ≠ none) :
    i ∈ passes ask q test f ↔
      ∃ d, (i,some d) ∈ Blocks.Probe.visible test (Audit.calls ask q f) := by
  rw [passes_iff_reveal _ _ _ _ _ active,visits,List.mem_toFinset,List.mem_map]
  have log := Procedure.recorded ask (fun j => (f j).val) q [] (by simp [Procedure.records])
  constructor
  · rintro ⟨⟨p,mem,rfl⟩,ok⟩
    cases h : Blocks.Probe.reveal (test p.1) (f p.1).val with
    | none => exact (ok h).elim
    | some d =>
      refine ⟨d,List.mem_map.mpr ⟨p,mem,?_⟩⟩
      rw [← log p mem,h]
  · rintro ⟨d,mem⟩
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,ok⟩ := Prod.mk.inj eq
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rw [← log p hp] at ok
    rw [ok]
    exact nofun

#print axioms passing_iff_reveal
#print axioms passing_iff_probe
#print axioms passes_iff_reveal
#print axioms passes_iff_visible
end Ledger.NativeAdaptiveOracle.WorkStops
end
