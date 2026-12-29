import NativeStreamAudit

/-!
SYSCOIN. A query-dependent bound for the original adaptive strategy. The
number of calls includes discarded candidates. No first-success convention,
honest search schedule or bound on retries per accepted proof is used here.
One request exposes a modeled lookup or memory reply. This is not a claim
about the number of compression function calls or physical operations.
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

/-- A single fresh candidate allowance is large enough for every billed
test. Carry the WHIR and layer terms separately, even with adaptive stops. -/
def residualPerCall := remaining - FreshTrials.peak

theorem residual_value : residualPerCall = 143990128242792617030 ∧
    FreshTrials.peak + subtotal + residualPerCall = target := by decide +kernel

theorem linear_budget {c : Checks} {s : Stage} {ls : List Layer}
    {out : Receipt} {seen : List Image} (witness : Accepted c s ls out seen)
    {q r d : Nat} (room : r + d + overlapUnits q ≤ q * residualPerCall) :
    q * FreshTrials.peak + q * ((components ls).map other).sum + r + d + overlapUnits q ≤
      q * target := by
  have cap := metered_run witness.run (coverage ls)
  simp only [counts,List.length_map] at cap
  rw [← exact_split] at cap
  have le : ((components ls).map other).sum ≤ subtotal := (Nat.le_add_right _ _).trans cap
  rw [Nat.add_assoc _ d, Nat.add_assoc _ r, ← Nat.add_assoc r,
    ← residual_value.2, Nat.mul_add, Nat.mul_add q FreshTrials.peak]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left q le) _) room

theorem scaled {n q m cost : Nat}
    (paid : n * 2^209 ≤ cost * m) (fit : cost ≤ q * target) :
    n * 2^140 ≤ q * m := by
  apply to_140 (cost := target) _ (Nat.le_refl target)
  rw [← Nat.mul_assoc, Nat.mul_comm target q]
  exact paid.trans (Nat.mul_le_mul_right _ fit)

variable {J K : Type} [Fintype J]
    (req : J → Request) (ask : Strategy J (Reply Draw)) (q : Nat)
    (test : J → Action space)
    (finish : Log J → Input K) (executes : Log J → Digest → Prop)
    (v : Release) (extra : Log J → Bool)

/-- For a strategy with at most q modeled requests, the conclusion is
Pr[wrong hit] ≤ q / 2^140. Local, residual and transport bounds must be
justified for this same q-call strategy. The result alone establishes no
concrete BLAKE2s reduction, WHIR soundness, or security level in bits. -/
theorem work_140 {c : Checks} {s : Stage} {ls : List Layer}
    {out : Receipt} {seen : List Image} (witness : Accepted c s ls out seen)
    {bits : Nat} {key : Boundary.Hash} (fallback : Adapter.Reader)
    (p : Profile v key bits) (live : (draws space).Nonempty) {r d : Nat}
    (localBound : ((tables J space).filter (pending ask q test finish v extra)).card * 2^209 ≤
      (q * ((components ls).map other).sum) * (tables J space).card)
    (outside : ((tables J space).filter (rest ask q finish v extra)).card * 2^209 ≤
      r * (tables J space).card)
    (transport : ((tables J space).filter fun f =>
      discrepancy v key bits fallback (actual ask q finish f) (executes (calls ask q f))).card *
        2^209 ≤ d * (tables J space).card)
    (e : Nat) (unique : Function.Injective req)
    (room : r + d + overlapUnits q ≤ q * residualPerCall) :
    0 < Fintype.card (Joint J e) ∧
    (sharedBad req (modeOf ∘ test) ask q e fun h =>
      hit v key (finish h) ∧ ¬ executes h (trial v (finish h)).claim).card * 2^140 ≤
        q * Fintype.card (Joint J e) := by
  obtain ⟨pos,priced⟩ := shared_cost req ask q test finish executes v extra fallback p live
    (fits_peak _ q [] _ (Nat.le_refl _)) localBound outside transport e unique
  exact ⟨pos,scaled priced (linear_budget witness room)⟩

#print axioms residual_value
#print axioms linear_budget
#print axioms scaled
#print axioms work_140
end Ledger.NativeAdaptiveOracle.Blocks
end
