import NativeWorkFiniteReturns

/-!
FF09. Prices for three different *classical* comparisons in Luykx,
Mennink and Neves (ToSC 2016, pp. 167–168, doi:10.13154/tosc.v2016.i1.158-176).
The mode with an ideal compression function (Lemma 2) and the whole
hash with a weakly ideal cipher (Corollary 1) have different premises.
The conditional flag refinement uses the exponent printed in Remark 1.
No indifferentiability theorem or implementation rate is assumed here.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ModePrice
open WorkView Finset NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open RetainedEpilogue.Unified NativeSampler.DrawLayout
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit Statement.hash

/-- Numerators over 2^512. Count induced primitive evaluations, including
internal blocks. The resource at the interface differs between games. -/
def pairs (q : Nat) := q * (q - 1) / 2
def idealCompression (q : Nat) := pairs q * 2^256
def quadratic (q : Nat) := pairs q + 2 * idealCompression q
def corollary (q : Nat) := quadratic q + q * 2^(512 - 128)
def flags (q : Nat) := quadratic q + q * 2^(512 - (128 + 32 - 2))

def ceil256 (x : Nat) := (x + (2^256 - 1)) / 2^256

/-- Two successive upward conversions lose no extra unit. -/
theorem rounds (x b : Nat) : units (ceil256 x) ≤ b ↔ x ≤ b * 2^303 := by
  unfold units ceil256
  omega

/-- The original 192-worker, 54-component, five-program example. -/
def fits (x : Nat) := FiniteReturns.base + units (ceil256 x) ≤ target

theorem available (x : Nat) : fits x ↔ x ≤ 30084127145704030207 * 2^303 := by
  rw [← rounds]
  unfold fits FiniteReturns.base target
  omega

theorem pairs_mono {a b : Nat} (h : a ≤ b) : pairs a ≤ pairs b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem ideal_mono {a b : Nat} (h : a ≤ b) : idealCompression a ≤ idealCompression b :=
  Nat.mul_le_mul_right _ (pairs_mono h)

theorem flags_mono {a b : Nat} (h : a ≤ b) : flags a ≤ flags b :=
  Nat.add_le_add (Nat.add_le_add (pairs_mono h) (Nat.mul_le_mul_left _ (ideal_mono h)))
    (Nat.mul_le_mul_right _ h)

/-- The linear term alone in the printed corollary exceeds the
entire absolute error target at one evaluation. This rules out a
particular sufficient estimate, never the security property itself. -/
theorem corollary_cost {q : Nat} (hq : 0 < q) :
    target < units (ceil256 (corollary q)) := by
  apply Nat.lt_of_not_ge
  change ¬ units (ceil256 (corollary q)) ≤ target
  rw [rounds]
  have lower := Nat.mul_le_mul_right (2^(512 - 128)) (show 1 ≤ q from hq)
  unfold corollary target
  omega

/-- Best case for the refined expression, with zero other charges in
the remaining room. Retain the two quadratic terms at the boundary. -/
theorem flag_limit (q : Nat) : fits (flags q) ↔ q ≤ 13360 := by
  rw [available]
  constructor
  · intro h
    by_contra high
    have lo := flags_mono (a := 13361) (b := q) (by omega)
    exact (by decide +kernel : ¬ flags 13361 ≤ 30084127145704030207 * 2^303) (lo.trans h)
  · intro h
    exact (flags_mono h).trans (by decide +kernel)

/-- This alternative starts from a random compression function. -/
theorem ideal_limit (q : Nat) :
    fits (idealCompression q) ↔ q ≤ 92021350716545429 := by
  rw [available]
  constructor
  · intro h
    by_contra high
    have lo := ideal_mono (a := 92021350716545430) (b := q) (by omega)
    exact (by decide +kernel :
      ¬ idealCompression 92021350716545430 ≤ 30084127145704030207 * 2^303) (lo.trans h)
  · intro h
    exact (ideal_mono h).trans (by decide +kernel)

/-- Use a common replication factor for two intermediate experiments.
The first and last counts are exactly the fixed decision and the
existing table decision. The three separate inequalities charge the
code-to-model transfer, the mode simulation, and the translation from
the simulator's interface to the table caller. No independence needed. -/
theorem compare_counts (x y real simulated n k code mode caller : Nat)
    (positive : 0 < k)
    (fixed : (x * k) * 2^512 ≤ real * 2^512 + code * (n * k))
    (modeled : real * 2^512 ≤ simulated * 2^512 + mode * (n * k))
    (translated : simulated * 2^512 ≤ (y * k) * 2^512 + caller * (n * k)) :
    (x - y) * 2^256 ≤ ceil256 (code + mode + caller) * n := by
  have up : code + mode + caller ≤ ceil256 (code + mode + caller) * 2^256 := by
    unfold ceil256
    omega
  have pay := Nat.mul_le_mul_right (n * k) up
  rw [Nat.add_mul, Nat.add_mul] at pay
  have combined : (x * k - y * k) * 2^512 ≤
      (ceil256 (code + mode + caller) * 2^256) * (n * k) := by
    rw [Nat.sub_mul]
    omega
  rw [← Nat.sub_mul, show (2:Nat)^512 = 2^256 * 2^256 by decide +kernel] at combined
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k * 2^256 by positivity)
  convert combined using 1 <;> ac_rfl

variable {C J K : Type} (v : Release) (key : Boundary.Hash)
    (coins : Finset C) (game : C → Scenario J K) (e : Nat)

/-- All counts must concern the *same* wrong-receipt predicate.
A mode estimate alone supplies neither of the other two comparisons. -/
theorem for_receipt (real simulated k code mode caller : Nat)
    (positive : 0 < k)
    (fixed : ((fixedLoss v key coins game).card * Fintype.card (Table e) * k) * 2^512 ≤
      real * 2^512 + code * (coins.card * Fintype.card (Table e) * k))
    (modeled : real * 2^512 ≤ simulated * 2^512 +
      mode * (coins.card * Fintype.card (Table e) * k))
    (translated : simulated * 2^512 ≤
      ((∑ c ∈ coins, idealCount (game c) v key e) * k) * 2^512 +
        caller * (coins.card * Fintype.card (Table e) * k)) :
    excess v key coins game e * 2^256 ≤
      ceil256 (code + mode + caller) * (coins.card * Fintype.card (Table e)) :=
  compare_counts _ _ real simulated _ k code mode caller positive fixed modeled translated

#print axioms rounds
#print axioms available
#print axioms pairs_mono
#print axioms ideal_mono
#print axioms flags_mono
#print axioms corollary_cost
#print axioms flag_limit
#print axioms ideal_limit
#print axioms compare_counts
#print axioms for_receipt

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ModePrice
end
