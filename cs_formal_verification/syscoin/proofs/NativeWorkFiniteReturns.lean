import NativeWorkCertificateChecks
import NativeWorkReleaseCertificate

/-!
All rates here refer to one fixed, nonempty, uniformly weighted finite
space of external coins. Bound the number of wrong returns only after
comparison with the fixed hash. There is no rounding of ideal-table
probabilities or of exceptions, and no conditioning on a return.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.FiniteReturns
open Finset WorkView WorkStops.CPU NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open RetainedEpilogue GuestInput
open Integrated (quota)
open scoped Classical
attribute [local irreducible] NativeMemoryTrials.space Fintype.card NativeSampler.limit

def base : Nat := 560211683213001621505

theorem ledger (r d pub : Nat) :
    price workers 54 54 5 (54 * localPrice) r d + units pub = base + (r + d + units pub) := by
  obtain ⟨_,_,_,_,_,_,_,h,_⟩ := IntegrationChecks.cpu_ledger
  change price workers 54 54 5 (54 * localPrice) 0 0 = base at h
  rw [← h]
  unfold price
  omega

/-- The floor applies only to the fixed decision on the external coins.
Add all exceptional returns, even if they overlap the fixed decision. -/
def limit (N E spent : Nat) := (base + spent) * N / 2^209 + E

def fits (N E spent : Nat) := limit N E spent * 2^140 ≤ N

theorem limit_iff (N E spent W : Nat) :
    W ≤ limit N E spent ↔ (W - E) * 2^209 ≤ (base + spent) * N := by
  rw [limit,← Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209)]
  omega

theorem fits_iff (N E spent : Nat) :
    fits N E spent ↔ ∀ W, (W - E) * 2^209 ≤ (base + spent) * N → W * 2^140 ≤ N := by
  constructor
  · intro ok W h
    exact Nat.le_trans (Nat.mul_le_mul_right _ ((limit_iff N E spent W).mpr h)) ok
  · exact fun ok => ok _ ((limit_iff N E spent _).mp (Nat.le_refl _))

/-- Test against the first forbidden integer count. Equality at the
right endpoint is excluded. No division of the exceptional mass. -/
theorem first_forbidden (N E spent : Nat) :
    fits N E spent ↔
      (base + spent) * N + E * 2^209 < (N / 2^140 + 1) * 2^209 := by
  rw [fits,limit,← Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^140),
    ← Nat.div_lt_iff_lt_mul (by decide : 0 < (2:Nat)^209),
    Nat.add_mul_div_right _ _ (by decide : 0 < (2:Nat)^209),Nat.lt_succ_iff]

/-- Every passing original ledger test also suffices for this consequence.
The original comparison and its regression tests are unchanged. -/
theorem of_fits {N E spent : Nat} (ok : CertificateChecks.Fits N E spent) :
    fits N E spent := by
  unfold CertificateChecks.Fits at ok
  unfold fits limit
  have h := Nat.div_mul_le_self ((base + spent) * N) (2^209)
  have cap : base * N + 30084127145704030207 * N = 2^69 * N := by
    rw [← Nat.add_mul,show base + 30084127145704030207 = 2^69 by decide +kernel]
  refine Nat.le_of_mul_le_mul_right ?_ (by decide : 0 < (2:Nat)^69)
  rw [Nat.mul_assoc,← Nat.pow_add,show 140 + 69 = 209 by rfl,Nat.add_mul,
    Nat.mul_comm N (2^69),← cap]
  refine Nat.le_trans (Nat.add_le_add_right h _) ?_
  rw [Nat.add_mul,Nat.add_assoc,Nat.add_comm (spent*N)]
  exact Nat.add_le_add_left ok _

/-- Same rate, different ensemble sizes. No example below asserts the
existence of a production ensemble or assigns a rate to a primitive. -/
theorem boundaries :
    ¬ CertificateChecks.Fits (2^144) 1 0 ∧ ¬ CertificateChecks.Fits (2^145) 2 0 ∧
    limit (2^144) 1 0 = 16 ∧ limit (2^145) 2 0 = 32 ∧
    fits (2^144) 1 0 ∧ fits (2^145) 2 0 ∧ fits (2^145) 1 11637383071994478592 ∧
    fits (2^144) 1 30084127145704030206 ∧ ¬ fits (2^144) 1 30084127145704030207 ∧
    fits (2^145) 2 11637383071994478590 ∧ ¬ fits (2^145) 2 11637383071994478591 ∧
    fits (2^146) 4 0 ∧ fits (2^147) 7 0 ∧
    limit (2^147) 8 0 = 129 ∧ ¬ fits (2^147) 8 0 := by
  simp only [fits,CertificateChecks.Fits,limit,base]
  decide +kernel

/-- Before exploiting integrality the example charge is
(base + 2^65) / 2^209. These integer comparisons place the negative
binary logarithm strictly between 139.98 and 139.99. -/
theorem fractional :
    (base + 2^65)^50 < 2^3451 ∧ 2^6901 < (base + 2^65)^100 := by
  decide +kernel

/-- Exact remaining charge for the unrounded 139.98-bit diagnostic
when the exceptional fraction is bounded by 2^(-144). This tests
the envelope at that rate. It does not set the release target. -/
theorem fractional_room (spent : Nat) :
    (base + spent + 2^65)^50 ≤ 2^3451 ↔ spent ≤ 1430861433126151617 := by
  constructor
  · intro h
    by_contra above
    have step : base + 1430861433126151618 + 2^65 ≤ base + spent + 2^65 := by omega
    have edge : 2^3451 < (base + 1430861433126151618 + 2^65)^50 := by decide +kernel
    exact (Nat.not_lt_of_ge h) (edge.trans_le (Nat.pow_le_pow_left step _))
  · intro h
    have step : base + spent + 2^65 ≤ base + 1430861433126151617 + 2^65 := by omega
    exact (Nat.pow_le_pow_left step 50).trans (by decide +kernel)

set_option exponentiation.threshold 10450 in
/-- Apply to the conclusion of wrong_count on the original uniform
population. The conclusion is exactly W/N ≤ 2^(-6999/50), expressed
using integers. The two additional rate premises require evidence. -/
theorem fractional_returns {N E spent W : Nat} (live : 0 < N)
    (bound : W ≤ limit N E spent) (exceptions : E * 2^144 ≤ N)
    (room : spent ≤ 1430861433126151617) :
    0 < N ∧ W^50 * 2^6999 ≤ N^50 := by
  have charge : W * 2^209 ≤ (base + spent + 2^65) * N := by
    refine (Nat.mul_le_mul_right _ bound).trans ?_
    rw [limit,Nat.add_mul,Nat.add_mul (base + spent) (2^65)]
    refine Nat.add_le_add (Nat.div_mul_le_self _ _) ?_
    rw [show 209 = 144 + 65 by rfl,Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm (2^65) N]
    exact Nat.mul_le_mul_right _ exceptions
  have powered := Nat.pow_le_pow_left charge 50
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_pow] at powered
  have final := powered.trans (Nat.mul_le_mul_right _ ((fractional_room spent).mpr room))
  rw [show 209 * 50 = 6999 + 3451 by rfl,Nat.pow_add,← Nat.mul_assoc,
    Nat.mul_comm (2^3451) (N^50)] at final
  exact ⟨live,Nat.le_of_mul_le_mul_right final (Nat.pow_pos (by decide))⟩

section
variable {J K C L U B : Type} [Fintype J] [DecidableEq J] {it : Counted.Iterations U B}
  {v : Release} {key : Boundary.Hash} {bits r₁ r₂ d pub : Nat}
  {fallback : Adapter.Reader}

/-- A whole-count version of Certificates.receipt_140 with no budget
premise. Keep the exact price visible even if the original ledger fails. -/
theorem wrong_count (dep : ReturnBridge.Deployment v key bits it)
    (coins : Finset C) (game : C → Scenario J K)
    (plans : C → Plan J) (logs : C → List (Chronology.Record J)) (impl : C → Outcome)
    (exception : C → Prop) (e : Nat) (tag : C → L) (input : L → Data)
    (unique : ∀ c ∈ coins, Function.Injective (game c).req)
    (ideal : ∀ c ∈ coins, Certificates.Audited it (gatedGame game tag input quota plans c)
      (plans c) v key bits fallback r₁ r₂ d)
    (switch : Certificates.Switch coins e v key game plans tag pub)
    (returns : ∀ c ∈ coins, ¬ exception c → ∀ id claim, (impl c).result = some (id,claim) →
      Certificates.Returned it (game c) (plans c) v key bits fallback (input (tag c)) (logs c)
        (impl c) id claim) :
    (coins.filter fun c => wrong v (impl c)).card ≤ limit coins.card
      (coins.filter fun c => (impl c).result ≠ none ∧ exception c).card (r₁ + r₂ + d + units pub) := by
  let t := gatedGame game tag input quota plans
  let profile := ReturnBridge.profile dep
  have paid : ∀ c ∈ coins, Paid (t c) v key bits fallback workers 54 54 5
      (54 * localPrice) (r₁ + r₂) d := by
    intro c hc
    obtain ⟨sim,est⟩ := Certificates.audit (ideal c hc)
    exact Integrated.paid_of_simulation dep (classified game tag input c) (plans c)
      (unique c hc) sim est
  have dist := Certificates.compare coins e v key game plans tag input switch
  have adv := DecisionTransfer.gated_advantage coins e v key (classified game tag input)
    tag (runs ∘ input) quota plans profile dist (Nat.le_refl (pub + 0))
  have fixedBound := blake_units v key coins t e profile paid adv
  rw [Nat.add_zero,ledger] at fixedBound
  have split : (coins.filter fun c => wrong v (impl c)).card ≤
      (fixedLoss v key coins t).card +
      (coins.filter fun c => (impl c).result ≠ none ∧ exception c).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro c hc
    obtain ⟨mem,bad⟩ := mem_filter.mp hc
    have copy := bad
    obtain ⟨id,claim,ret,_⟩ := copy
    by_cases ex : exception c
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem,by simp [ret],ex⟩))
    obtain ⟨ev,fuel,stop,a,lookups,sizes,link,matched,passed⟩ :=
      Certificates.records (returns c mem ex id claim ret)
    have comp := (ReturnBridge.covered_return dep ev fuel stop ret link).1
    have cert := ReturnBridge.certified_of_return dep comp matched passed
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem,gated_transfer quota (plans c)
      (classified game tag input c) profile _ _ cert bad⟩))
  exact split.trans (Nat.add_le_add_right ((Nat.le_div_iff_mul_le (by decide :
    0 < (2:Nat)^209)).mpr fixedBound) _)

end

open ReleaseReadback (model)
open ReleaseCertificate (observation Prepared Capture public_fit audited evidence units_cost)
open V33.Guest (key)
attribute [local irreducible] model

variable {J K C L : Type} [Fintype J] [DecidableEq J] {bits r₁ r₂ d : Nat}
  {fallback : Adapter.Reader}

/-- Keep the release, return, all-table and comparison obligations.
A numerical example cannot supply those obligations. -/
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
    (room : fits coins.card (coins.filter fun c => result c ≠ none ∧ exception c).card
      (r₁ + r₂ + d + ReleaseCertificate.cost walk.total (coins.card * Fintype.card (Table e) * walk.common))) :
    0 < coins.card ∧ (coins.filter fun c => wrong (model valid)
      (observation (input (tag c)) (result c))).card * 2^140 ≤ coins.card := by
  have : Nonempty NativeSampler.DrawLayout.Word := ⟨⟨0,by unfold NativeSampler.limit; decide⟩⟩
  have pos : 0 < Fintype.card (Table e) := Fintype.card_pos
  have den := Nat.mul_pos (Nat.mul_pos (Finset.card_pos.mpr live) pos) walk.positive
  have fit := public_fit walk.total _ den
  rw [← Nat.mul_assoc _ (coins.card * Fintype.card (Table e)) walk.common] at fit
  have sw := SwitchCoupling.toSwitch coins e (model valid) key game plans tag walk fit
  let impl := fun c => observation (input (tag c)) (result c)
  have bound := wrong_count (ReleaseReadback.deployment valid width) coins game
    plans logs impl exception e tag input unique (fun c hc => audited (ideal c hc)) sw
    (ReleaseReadback.returns valid width coins game plans logs impl exception tag input
      (fun c hc good hit => evidence (covered c hc good hit)))
  rw [units_cost] at bound
  unfold fits at room
  exact ⟨card_pos.mpr live,Nat.le_trans (Nat.mul_le_mul_right (2^140) bound) room⟩

#print axioms ledger
#print axioms limit_iff
#print axioms fits_iff
#print axioms first_forbidden
#print axioms of_fits
#print axioms boundaries
#print axioms fractional
#print axioms fractional_room
#print axioms fractional_returns
#print axioms wrong_count
#print axioms receipt_140
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.FiniteReturns
end
