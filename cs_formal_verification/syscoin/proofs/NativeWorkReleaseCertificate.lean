import NativeWorkTreeReceipt
import NativeWorkSwitchCoupling
import NativeWorkReleaseReadback
import NativeWorkReadCheck

/-!
Specialize the receipt statement to the pinned reader and the bounded
guest semantics at a preselected input. A checked log is evidence about
its records only. Extraction, coverage of exceptional returns and the
coupling for the actual fixed hash are external obligations.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCertificate
open Finset WorkView WorkStops.CPU NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open RetainedEpilogue.Unified.Statement (iterations)
open V33.Guest (key)
open V33.NativeRoute (prior)
open Integrated (quota)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open GuestInput (Data gatedGame)
open ReleaseReadback (inspect sameStream project model)
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit NativeMemoryTrials.space model

/-- Round the joint walk once after converting to the ledger scale. -/
def cost (T N : Nat) := (T * 2^209 + (N - 1)) / N

theorem cost_iff (T N u : Nat) (live : 0 < N) :
    cost T N ≤ u ↔ T * 2^209 ≤ u * N := by
  unfold cost
  rw [Nat.div_le_iff_le_mul live]
  omega

theorem public_fit (T N : Nat) (live : 0 < N) :
    T * 2^256 ≤ (cost T N * 2^47) * N := by
  have small := (cost_iff T N (cost T N) live).mp (Nat.le_refl _)
  calc
    T * 2^256 = T * 2^209 * 2^47 := by
      rw [show 256 = 209 + 47 by rfl, Nat.pow_add, Nat.mul_assoc]
    _ ≤ cost T N * N * 2^47 := Nat.mul_le_mul_right _ small
    _ = _ := Nat.mul_right_comm _ _ _

theorem units_cost (u : Nat) : units (u * 2^47) = u := by
  unfold units
  omega

theorem minimal (T N pub : Nat) (live : 0 < N) (bound : T * 2^256 ≤ pub * N) :
    cost T N ≤ units pub := (cost_iff _ _ _ live).mpr (round_up bound)

variable {J K C L : Type} {bits r₁ r₂ d : Nat} {fallback : Adapter.Reader}
  {s : Scenario J K} {plan : Plan J} {p : Data} {rs : List (Chronology.Record J)}
  {result : Option (Digest × Digest)}

def observation (p : Data) (result : Option (Digest × Digest)) : Outcome :=
  ⟨result, GuestInput.runs p⟩

variable [DecidableEq J]

structure Capture (s : Scenario J K) (plan : Plan J) (bits : Nat)
    (fallback : Adapter.Reader) (rs : List (Chronology.Record J))
    (result : Option (Digest × Digest)) : Prop where
  audit : ReadCheck.audit s plan rs = true
  reserved : ∃ (α : Type) (used : Bool) (xs : List (Reservation.Attempt α))
      (ticket : Reservation.Output α),
    Chronology.events rs = Reservation.observed xs ∧
    Reservation.replay quota used xs = true ∧ ticket ∈ Reservation.returned xs
  capture :
    let x := s.finish (Chronology.seen rs)
    ∃ a dump carrier, inspect bits fallback x.wire x.batch a dump carrier = true ∧
      sameStream x.wire a = true ∧ x.ctx.active = true ∧
      V33.NativeRoute.readAt x.db (prior x.ctx) carrier = some true ∧ result = project dump

theorem evidence (cap : Capture s plan bits fallback rs result) :
    ReleaseReadback.Evidence s plan bits fallback p rs (observation p result) := by
  have ok := cap.audit
  rw [← ReadCheck.audit_fixed s plan p rs, ReadCheck.audit_iff] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2,cap.reserved,cap.capture,
    (GuestInput.input_iff p (s.finish (Chronology.seen rs)).batch).mpr⟩

variable [Fintype J] {valid : Digest → Prop}

def Prepared (s : Scenario J K) (plan : Plan J) (valid : Digest → Prop) (bits : Nat)
    (fallback : Adapter.Reader) (r₁ r₂ d : Nat) : Prop :=
  ∃ (f : VectorTable J) (t : TreeReceipt.Full s plan f) (ι I : Type) (n : Nat)
    (a : TraceEvents.Schedule J ι n) (ids : Finset I) (event : I → Log J → Prop),
    TreeReceipt.Estimates iterations t (model valid) key bits fallback r₁ r₂ d ∧
    n ≤ 54 ∧ a.ids.card ≤ n ∧
    (∀ i ∈ a.ids, WhirLocal.Packing.Sizes (a.slots i) (a.lists i)) ∧
    (∀ r ∈ t.leaves, ResidualRows.Classified s (model valid) a ids event r) ∧
    TreeReceipt.fits t (fun h => ∃ i ∈ ids, event i h) (TraceEvents.room a)

omit [DecidableEq J] in
theorem audited (ok : Prepared s plan valid bits fallback r₁ r₂ d) :
    Certificates.Audited iterations s plan (model valid) key bits fallback r₁ r₂ d := by
  obtain ⟨_,t,_,_,_,a,ids,event,est,slots,paired,sizes,casesAt,bill⟩ := ok
  exact TreeReceipt.audited t est a slots paired sizes ids event casesAt bill

/-- Public tags fix the input before the table is sampled. Count every
exceptional return, including those outside the capture relation. -/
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
    (joint : (coins.filter fun c => result c ≠ none ∧ exception c).card * 2^209 +
      (r₁ + r₂ + d + cost walk.total (coins.card * Fintype.card (Table e) * walk.common)) *
        coins.card ≤ 30084127145704030207 * coins.card) :
    0 < coins.card ∧ (coins.filter fun c => wrong (model valid)
      (observation (input (tag c)) (result c))).card * 2^140 ≤ coins.card := by
  have : Nonempty NativeSampler.DrawLayout.Word := ⟨⟨0,by unfold NativeSampler.limit; decide⟩⟩
  have pos : 0 < Fintype.card (Table e) := Fintype.card_pos
  have den := Nat.mul_pos (Nat.mul_pos (Finset.card_pos.mpr live) pos) walk.positive
  have fit := public_fit walk.total _ den
  rw [← Nat.mul_assoc _ (coins.card * Fintype.card (Table e)) walk.common] at fit
  have sw := SwitchCoupling.toSwitch coins e (model valid) key game plans tag walk fit
  let impl := fun c => observation (input (tag c)) (result c)
  apply Certificates.receipt_140 (ReleaseReadback.deployment valid width) coins live game
    plans logs impl exception e tag input unique (fun c hc => audited (ideal c hc)) sw
    (ReleaseReadback.returns valid width coins game plans logs impl exception tag input
      (fun c hc good hit => evidence (covered c hc good hit)))
  rw [units_cost]
  exact joint

#print axioms cost_iff
#print axioms public_fit
#print axioms units_cost
#print axioms minimal
#print axioms evidence
#print axioms audited
#print axioms receipt_140
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseCertificate
end
