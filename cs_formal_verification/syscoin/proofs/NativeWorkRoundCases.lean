import NativeWorkGkrVisit
import NativeWorkWhirTranscript
import NativeWorkResidualRows

/-!
Transfer the observations at a stopped representative to the event
classification. A recorded WHIR word binds its key, including the last
delta. Lists can depend on additional keys only with local evidence.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.RoundCases
open Finset WorkStops.CPU NativeReceiptBudget
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open RetainedEpilogue.Unified
open WhirLocal.Transcript WhirLocal.Packing
open TraceEvents (Schedule shifts)
open scoped Classical
attribute [local irreducible] Fintype.card NativeMemoryTrials.space NativeSampler.limit

variable {J K ι I : Type} {n : Nat} {v : Release} {t : Scenario J K}
  {p : Schedule J ι n} {i : ι} {f : VectorTable J} {s : Slots J}
  {o : Gkr.Output} {x : Whir.Input}

theorem used_port (seen : Recorded s (Bridge.trace t f) o x) (k : Nat) (limit : k < 166)
    (d : Port J) (atK : WhirLocal.Transcript.route s k = some d) : d.key ∈ Bridge.used t f := by
  let j : Fin 8 := ⟨k % 8,by omega⟩
  have whereAt : 8 * (k / 8) + j.val = k := by dsimp [j]; omega
  obtain ⟨a,mem,_⟩ := seen (k / 8) (by omega) j d (by rw [whereAt]; exact atK)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(d.key,a),mem,rfl⟩)

theorem used_slots (seen : Recorded s (Bridge.trace t f) o x) :
    (∀ k, s.key k ∈ Bridge.used t f) ∧ s.delta ∈ Bridge.used t f := by
  constructor
  · intro k
    cases k with
    | none => exact used_port seen 0 (by decide) (.word (s.key none)) rfl
    | some j =>
      apply used_port seen (j.val + 1) (by omega) (.word (s.key (some j)))
      simp only [WhirLocal.Transcript.route,Nat.succ_ne_zero,↓reduceIte,↓reduceDIte,show j.val + 1 < 160 by omega,
        Nat.add_sub_cancel,Fin.eta]
  · exact used_port seen 160 (by decide) (.limb s.delta 0) rfl

/-- Factor list generation through a subset of the keys already read.
No agreement outside this subset is needed. The schedule itself fixes
when the agreement and vector lists are formed. -/
def LocalLists (t : Scenario J K) (p : Schedule J ι n) (i : ι) (f : VectorTable J) : Prop :=
  ∃ (keys : Finset J), keys ⊆ Bridge.used t f ∧
    ∃ build : (↥keys → QueryOracle.Answer NativeMemoryTrials.space) →
      Finset Nat × Finset (Nat → Syscoin.BabyBear6.E39610A6.L),
    ∀ g : VectorTable J, ((shifts p i g).agree,(shifts p i g).vectors) =
      build (fun j => g j.val)

theorem local_lists (lists : LocalLists t p i f) (g : VectorTable J)
    (agree : ∀ j ∈ Bridge.used t f, g j = f j) :
    (shifts p i f).agree ⊆ (shifts p i g).agree ∧
    (shifts p i f).vectors ⊆ (shifts p i g).vectors := by
  obtain ⟨keys,subset,build,eq⟩ := lists
  have reads : (fun j : ↥keys => g j.val) = fun j => f j.val :=
    funext fun j => agree _ (subset j.property)
  have same := (eq g).trans ((congrArg build reads).trans (eq f).symm)
  exact ⟨(Prod.mk.inj same).1.symm.subset,(Prod.mk.inj same).2.symm.subset⟩

def FirstShift (t : Scenario J K) (p : Schedule J ι n) (i : ι)
    (link : Log J → Link) (f : VectorTable J) : Prop :=
  LocalLists t p i f ∧
    ∃ c u o es r x xs b, link (Bridge.trace t f) c u o es r ∧
      Whir.Evidence c u o es r x xs b ∧ Recorded (p.slots i) (Bridge.trace t f) o x ∧
      Discrepancy (p.lists i) (productTable (p.slots i) f).1 o x

theorem shift {link : Log J → Link} (h : FirstShift t p i link f) :
    ResidualRows.Shift t p i f := by
  obtain ⟨lists,_,_,_,_,_,_,_,_,_,ev,seen,d⟩ := h
  have obs := used_slots seen
  exact ⟨WhirLocal.Transcript.checked (p.lists i) ev seen.emission d,obs.1,obs.2,
    local_lists lists⟩

/-- A repeated GKR key cannot discharge a row by itself. The classifier
must supply either a supported first shift or a charged residual label
whenever no eligible GKR stage exists. -/
theorem classified {src : GkrVisit.Sources J n} {ids : Finset I} {event : I → Log J → Prop}
    (schedule : p.pick = GkrVisit.picks src) (link : ι → Log J → Link)
    (rest : ResidualRows.pending t v f → GkrVisit.Outstanding t v src (Bridge.trace t f) →
      (∃ i ∈ p.ids, FirstShift t p i (link i) f) ∨ ∃ a ∈ ids, event a (Bridge.trace t f)) :
    ResidualRows.Classified t v p ids event f := by
  intro bad
  by_cases eligible : GkrVisit.Eligible t v src (Bridge.trace t f)
  · exact .inl (GkrVisit.main schedule bad eligible).1
  refine .inr ?_
  rcases rest bad ((GkrVisit.outstanding_iff _).mpr eligible) with ⟨j,hj,w⟩ | charged
  · exact .inl ⟨j,hj,shift w⟩
  · exact .inr charged

#print axioms used_port
#print axioms used_slots
#print axioms local_lists
#print axioms shift
#print axioms classified
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.RoundCases
end
