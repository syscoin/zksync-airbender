import NativeWorkReleaseCertificate
import NativeWorkRoundCases
import NativeWorkLocalTree

/-!
Compute the maximum admissible marked mass of a given comparison after
paying for the exceptional returns. This test is equivalent to the joint
inequality for that comparison. It does not supply the comparison itself.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.JointBound
open Finset WorkView WorkStops.CPU NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open RetainedEpilogue.Unified.Statement (iterations)
open V33.Guest (key)
open Integrated (quota)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open GuestInput (Data gatedGame)
open ReleaseReadback (model)
open ReleaseCertificate (Prepared Capture observation cost_iff)
open CertificateChecks (Fits)
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit NativeMemoryTrials.space model

def limit (N E base D : Nat) :=
  (30084127145704030207 - (base + ReleaseCertificate.cost E N)) * D / 2^209

/-- Keep the base test even at T = 0. A subtraction truncated at zero
cannot distinguish exact exhaustion from excessive charges. -/
theorem fits_iff (N E base T D : Nat) (live : 0 < N) (pos : 0 < D) :
    Fits N E (base + ReleaseCertificate.cost T D) ↔
      base + ReleaseCertificate.cost E N ≤ 30084127145704030207 ∧ T ≤ limit N E base D := by
  unfold limit
  rw [CertificateChecks.exception_limit _ _ _ live,
    Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209),← cost_iff E N _ live,
    Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209),← cost_iff T D _ pos]
  omega

theorem sharp {N E base D : Nat} (live : 0 < N) (pos : 0 < D)
    (under : base + ReleaseCertificate.cost E N ≤ 30084127145704030207) :
    Fits N E (base + ReleaseCertificate.cost (limit N E base D) D) ∧
    ¬ Fits N E (base + ReleaseCertificate.cost (limit N E base D + 1) D) := by
  rw [fits_iff _ _ _ _ _ live pos, fits_iff _ _ _ _ _ live pos]
  exact ⟨⟨under,le_rfl⟩,fun h => Nat.not_succ_le_self _ h.2⟩

theorem edges :
    limit (2^145) 1 0 (2^209) = 11637383071994478591 ∧
    limit (2^145) 1 11637383071994478591 (2^209) = 0 ∧
    ¬ Fits (2^144) 1 (0 + ReleaseCertificate.cost 0 (2^209)) ∧
    Fits (2^145) 1 (11637383071994478590 + ReleaseCertificate.cost 2 (2^210)) ∧
    ¬ Fits (2^145) 1 (11637383071994478590 + ReleaseCertificate.cost 3 (2^210)) := by
  unfold limit ReleaseCertificate.cost Fits
  decide +kernel

variable {J K C L I ι : Type} [Fintype J] {bits r₁ r₂ d n : Nat}
    {fallback : Adapter.Reader} {s : Scenario J K} {plan : Plan J} {valid : Digest → Prop}

/-- Produce the ideal premise from a local caller invariant, round
occurrences, supported lists and prices for the remaining events. -/
theorem prepare (inv : Bridge.Adaptive.Invariant s workers plan (fun _ => []))
    (f : VectorTable J) (p : TraceEvents.Schedule J ι n)
    (src : GkrVisit.Sources J n) (schedule : p.pick = GkrVisit.picks src)
    (slots : n ≤ 54) (paired : p.ids.card ≤ n)
    (sizes : ∀ i ∈ p.ids, WhirLocal.Packing.Sizes (p.slots i) (p.lists i))
    (link : ι → Log J → WhirLocal.Transcript.Link)
    (ids : Finset I) (event : I → Log J → Prop)
    (rest : ∀ r ∈ (inv.tree f).leaves, ResidualRows.pending s (model valid) r →
      GkrVisit.Outstanding s (model valid) src (Bridge.trace s r) →
      (∃ i ∈ p.ids, RoundCases.FirstShift s p i (link i) r) ∨
        ∃ a ∈ ids, event a (Bridge.trace s r))
    (union : TreeReceipt.fits (inv.tree f) (fun h => ∃ i ∈ ids, event i h) (TraceEvents.room p))
    (est : TreeReceipt.Estimates iterations (inv.tree f) (model valid) key bits fallback r₁ r₂ d) :
    Prepared s plan valid bits fallback r₁ r₂ d :=
  ⟨f,inv.tree f,ι,I,n,p,ids,event,est,slots,paired,sizes,
    fun r hr => RoundCases.classified schedule link (rest r hr),union⟩

variable [DecidableEq J]

theorem receipt_140 (valid : Digest → Prop) (width : 32 ≤ bits)
    (coins : Finset C) (live : coins.Nonempty) (game : C → Scenario J K)
    (plans : C → Plan J) (logs : C → List (Chronology.Record J))
    (result : C → Option (Digest × Digest)) (exception : C → Prop)
    (e : Nat) (tag : C → L) (input : L → Data)
    (unique : ∀ c ∈ coins, Function.Injective (game c).req)
    (ideal : ∀ c ∈ coins, Prepared (gatedGame game tag input quota plans c)
      (plans c) valid bits fallback r₁ r₂ d)
    (walk : SwitchCoupling.Walk
      (SwitchCoupling.fixedTicket coins e (model valid) key game plans tag)
      (SwitchCoupling.tableTicket coins e (model valid) key game plans tag))
    (covered : ∀ c ∈ coins, ¬ exception c → result c ≠ none →
      Capture (game c) (plans c) bits fallback (logs c) (result c))
    (base : r₁ + r₂ + d +
      ReleaseCertificate.cost (coins.filter fun c => result c ≠ none ∧ exception c).card coins.card ≤
        30084127145704030207)
    (count : walk.total ≤ limit coins.card
      (coins.filter fun c => result c ≠ none ∧ exception c).card (r₁ + r₂ + d)
        (coins.card * Fintype.card (Table e) * walk.common)) :
    0 < coins.card ∧ (coins.filter fun c => wrong (model valid)
      (observation (input (tag c)) (result c))).card * 2^140 ≤ coins.card := by
  have : Nonempty NativeSampler.DrawLayout.Word := ⟨⟨0,by unfold NativeSampler.limit; decide⟩⟩
  have pos : 0 < Fintype.card (Table e) := Fintype.card_pos
  have den := Nat.mul_pos (Nat.mul_pos (Finset.card_pos.mpr live) pos) walk.positive
  exact ReleaseCertificate.receipt_140 valid width coins live game plans logs result
    exception e tag input unique ideal walk covered
    ((fits_iff _ _ _ _ _ (Finset.card_pos.mpr live) den).mpr ⟨base,count⟩)

#print axioms fits_iff
#print axioms sharp
#print axioms edges
#print axioms prepare
#print axioms receipt_140
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.JointBound
end
