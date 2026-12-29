import NativeStreamOverlap

/-!
SYSCOIN. Single-batch receipt experiment on a uniform word-list table.
The terminal claim and execution predicate see the same adaptive history.
An injective request map identifies roots by seed and nonce. The tag comes
from the charged test. The transcript must access the table only through
the modeled two- and six-digest reads. Other calls need separate analysis.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks
open NativeChain NativeAttempts NativeReceiptBudget NativeReceiptBudget.Machine
open QueryOracle FreshTrials Finset Adapter Audit
open NativeMemoryTrials (Draw space)
open scoped Classical
attribute [local irreducible] draws hits space Fintype.card NativeSampler.limit

def modeOf : Action space → Bool
  | .memory _ _ => true
  | _ => false

/-- Round up once per experiment from a denominator of 2^256 to 2^209. -/
def overlapUnits (q : Nat) := (allowance q + (2^47 - 1)) / 2^47

theorem rounding (q : Nat) : allowance q ≤ overlapUnits q * 2^47 := by
  unfold overlapUnits
  omega

theorem examples : overlapUnits 0 = 0 ∧ overlapUnits 4105 = 1 ∧
    overlapUnits (2^32) = 3276801 := by decide +kernel

variable {J K : Type} [Fintype J]
    (req : J → Request) (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space)
    (finish : Log J → Input K) (executes : Log J → Digest → Prop)
    (v : Release) (extra : Log J → Bool)

theorem rounded (mode : J → Bool) (e : Nat) (unique : Function.Injective req) :
    (overlap req mode ask q e).card * 2^209 ≤ overlapUnits q * Fintype.card (J → Raw) := by
  have h := (overlap_bound req mode ask q e unique).trans (Nat.mul_le_mul_right _ (rounding q))
  rw [show 256 = 209 + 47 by rfl, Nat.pow_add,← Nat.mul_assoc,
    Nat.mul_right_comm (overlapUnits q)] at h
  exact Nat.le_of_mul_le_mul_right h (by decide)

/-- Price one unrestricted shared-stream experiment before choosing a
target. This leaves the local event allowance explicit. -/
theorem shared_cost {a b r d : Nat}
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) (live : (draws space).Nonempty)
    (fits : Fits (fun h => (billed ask test h).choice) q [] b)
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      a * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))).card *
        2^209 ≤ d * (tables J space).card)
    (e : Nat) (unique : Function.Injective req) :
    0 < Fintype.card (Joint J e) ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^209 ≤
        (b + a + r + d + overlapUnits q) * Fintype.card (Joint J e) := by
  let j := pairing (route ask) q live
  let runs := fun f => executes (calls ask q f)
  let impl := fun f => outcome v key (actual ask q finish f) (runs f)
  let o := fun h => trial v (ideal ask finish h)
  let more := fun h => extra (transcript ask h)
  have loss : (gaps j v impl o).card * 2^209 ≤ d * j.pool.card := by
    have eq : (gaps j v impl o).card * (tables J space).card =
        ((tables J space).filter fun f =>
          discrepancy v key bits fallback (actual ask q finish f) (runs f)).card * j.pool.card :=
      exact_loss ask q finish runs fallback p live
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr (have_table J live))
    rw [Nat.mul_right_comm,eq,Nat.mul_right_comm _ j.pool.card,Nat.mul_right_comm d]
    exact Nat.mul_le_mul_right _ transport
  have bound := coupled_units j v impl o more (billed ask test) live fits
    (pullback ask q live _ _ _ localBound (pending_of_algebra ask q test finish v extra live))
    (pullback ask q live _ _ _ outside (fun z => (remaining_iff ask q finish v extra live z).mp))
    loss
  let t := b + a + r + d
  let fail := fun h => hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim
  have fee := rounded req ask q (modeOf ∘ test) e unique
  have priced : (sharedBad req (modeOf ∘ test) ask q e fail).card * 2^209 ≤
      (t + overlapUnits q) * Fintype.card (Joint J e) := by
    refine switch_units req (modeOf ∘ test) ask q e fail ?_ fee
    apply Nat.le_trans _ bound
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro f hf
    obtain ⟨m,yes⟩ := (@mem_filter _ _ (fun f =>
      Classical.propDecidable (fail (calls ask q f))) _ _).mp hf
    exact mem_filter.mpr ⟨m,(wrong_iff p _ _).mpr yes⟩
  have : Nonempty NativeSampler.DrawLayout.Word := ⟨⟨0,by unfold NativeSampler.limit; decide⟩⟩
  exact ⟨Fintype.card_pos,priced⟩

/-- The deployment must supply one covered strategy and the three
event bounds from the vector audit. No additional independence of the
chained outputs is assumed in the shared uniform table experiment. -/
theorem shared_units {c : Checks} {s : Stage} {ls : List Layer}
    {out : Receipt} {seen : List Image} (witness : Accepted c s ls out seen)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) (live : (draws space).Nonempty) {l m r d reserve : Nat}
    (covered : Covered (billed ask test) q [] (slots (components ls) ls.length) l m)
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      ((components ls).map other).sum * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))).card *
        2^209 ≤ d * (tables J space).card)
    (e : Nat) (unique : Function.Injective req)
    (room : extraCost l m + r + d + overlapUnits q + reserve ≤ remaining) :
    0 < Fintype.card (Joint J e) ∧
    ∃ cost, cost + reserve ≤ target ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^209 ≤
        cost * Fintype.card (Joint J e) := by
  rw [Nat.add_assoc _ (overlapUnits q),Nat.add_assoc _ d] at room
  obtain ⟨b,fits,paid⟩ := fund witness (billed ask test) covered room
  rw [← Nat.add_assoc _ d,← Nat.add_assoc _ (overlapUnits q)] at paid
  obtain ⟨pos,bound⟩ := shared_cost req ask q test finish executes v extra fallback p live
    fits localBound outside transport e unique
  exact ⟨pos,_,paid,bound⟩

/-- The deployment must supply one covered strategy and the three
event bounds from the vector audit. No additional independence of the
chained outputs is assumed in the shared uniform table experiment. -/
theorem shared_140 {c : Checks} {s : Stage} {ls : List Layer}
    {out : Receipt} {seen : List Image} (witness : Accepted c s ls out seen)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) (live : (draws space).Nonempty) {l m r d : Nat}
    (covered : Covered (billed ask test) q [] (slots (components ls) ls.length) l m)
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      ((components ls).map other).sum * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))).card *
        2^209 ≤ d * (tables J space).card)
    (e : Nat) (unique : Function.Injective req)
    (room : extraCost l m + r + d + overlapUnits q ≤ remaining) :
    0 < Fintype.card (Joint J e) ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^140 ≤
        Fintype.card (Joint J e) := by
  obtain ⟨pos,_,fit,priced⟩ := shared_units req ask q test finish executes v extra witness
    fallback p live covered localBound outside transport e unique (reserve := 0)
      (by rw [Nat.add_zero]; exact room)
  exact ⟨pos,to_140 priced (by rw [Nat.add_zero] at fit; exact fit)⟩

#print axioms rounding
#print axioms examples
#print axioms rounded
#print axioms shared_cost
#print axioms shared_units
#print axioms shared_140
end Ledger.NativeAdaptiveOracle.Blocks
end
