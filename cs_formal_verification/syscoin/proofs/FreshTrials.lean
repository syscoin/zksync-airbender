import SharedCharge

/-!
SYSCOIN. Count ideal fresh trials, including discarded work candidates.
The next choice must be fixed from the prefix. Unused coordinates allow
different reply types on a single uniform tape. No component count, hash
implementation or Fiat–Shamir reduction is assumed to supply this tape.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace Ledger.FreshTrials
open Finset NativeSampler NativeSampler.LookupWork

variable {M : Type} {space : Finset M}
open scoped Classical

abbrev Reply (M : Type) := (Nat × Pair) × (Nat × M)
def draws (space : Finset M) : Finset (Reply M) :=
  LookupWork.all ×ˢ ((range limit) ×ˢ space)

/-- A paused or finished strategy may pad with idle steps. An event must
already have its uncredited bound before we sample this trial. -/
inductive Choice (space : Finset M) where
  | idle
  | lookup (k : Kind) (event : Finset Pair)
      (small : event.card ≤ (table .ff09 k).lookup * 729 * 2^192)
  | memory (event : Finset M)
      (small : event.card * 2^192 ≤ 729 * SharedCharge.degree * space.card)

def price : Choice space → Nat
  | .idle => 0
  | .lookup k _ _ => LookupWork.charge k
  | .memory _ _ => program

def hits : Choice space → Finset (Reply M)
  | .idle => ∅
  | .lookup k event _ =>
      trials (table .ff09 k).work event ×ˢ ((range limit) ×ˢ space)
  | .memory event _ => LookupWork.all ×ˢ (accepted 19 ×ˢ event)

attribute [local irreducible] LookupWork.all LookupWork.trials accepted

theorem priced (c : Choice space) :
    (hits c).card * 2^209 ≤ price c * (draws space).card := by
  cases c with
  | idle => simp [hits, price]
  | lookup k event small =>
    simp only [hits, price, draws, card_product]
    rw [Nat.mul_right_comm, ← Nat.mul_assoc (LookupWork.charge k)]
    exact Nat.mul_le_mul_right _ (per_trial (work_limit k) event small)
  | memory event small =>
    simp only [hits, price, draws, card_product, card_range]
    rw [Nat.mul_assoc, Nat.mul_left_comm program]
    exact Nat.mul_le_mul_left _ (SharedCharge.fresh_attempt _ _ small)

def Fits (strategy : List (Reply M) → Choice space) : Nat → List (Reply M) → Nat → Prop
  | 0, _, _ => True
  | n+1, h, budget =>
      price (strategy h) ≤ budget ∧
      ∀ x ∈ draws space, x ∉ hits (strategy h) →
        Fits strategy n (x :: h) (budget - price (strategy h))

/-- Count each exceptional tape once. The budget must cover every still
possible path up to its first hit, including failed nonce trials. -/
theorem path_budget (strategy : List (Reply M) → Choice space)
    (n : Nat) (h : List (Reply M)) (budget : Nat)
    (fits : Fits strategy n h budget) :
    affected (draws space) (fun past => hits (strategy past)) n h * 2^209 ≤
      budget * (draws space).card ^ n := by
  induction n generalizing h budget with
  | zero => simp [affected]
  | succ n ih =>
    obtain ⟨canPay, rest⟩ := fits
    let D := draws space
    let S := hits (strategy h)
    let p := price (strategy h)
    have sub : (D.filter fun x => x ∈ S) ⊆ S := fun x hx => (mem_filter.mp hx).2
    have pay : (D.filter fun x => x ∈ S).card * 2^209 ≤ p * D.card :=
      (Nat.mul_le_mul_right _ (card_le_card sub)).trans (priced (strategy h))
    rw [affected, sum_mul]
    calc
      _ ≤ ∑ x ∈ D, ((if x ∈ S then D.card ^ n * 2^209 else 0) +
                    (budget - p) * D.card ^ n) := by
          refine sum_le_sum fun x hx => ?_
          by_cases hit : x ∈ S
          · simp only [show hits (strategy h) = S from rfl, ite_eq_left hit]
            exact Nat.le_add_right _ _
          · simp only [show hits (strategy h) = S from rfl, ite_eq_right hit, zero_add]
            exact ih (x :: h) _ (rest x hx hit)
      _ = (D.filter fun x => x ∈ S).card * 2^209 * D.card ^ n +
            D.card * ((budget - p) * D.card ^ n) := by
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const]
          simp only [smul_eq_mul]
          ac_rfl
      _ ≤ p * D.card * D.card ^ n + D.card * ((budget - p) * D.card ^ n) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ pay) (Nat.le_refl _)
      _ = (p + (budget - p)) * D.card ^ (n+1) := by rw [pow_succ]; ring
      _ = budget * D.card ^ (n+1) := by rw [Nat.add_sub_of_le canPay]

def peak : Nat := LookupWork.charge .sha256_group4

theorem ceiling (c : Choice space) : price c ≤ peak := by
  cases c with
  | idle => exact Nat.zero_le _
  | lookup k _ _ =>
    change LookupWork.charge k ≤ peak
    cases k <;> decide +kernel
  | memory _ _ =>
    change program ≤ peak
    decide +kernel

theorem fits_peak (strategy : List (Reply M) → Choice space)
    (n : Nat) (h : List (Reply M)) (budget : Nat)
    (enough : n * peak ≤ budget) : Fits strategy n h budget := by
  induction n generalizing h budget with
  | zero => trivial
  | succ n ih =>
    rw [Nat.succ_mul] at enough
    have hp := ceiling (strategy h)
    exact ⟨by omega, fun x _ _ => ih (x :: h) _ (by omega)⟩

theorem query_bound (strategy : List (Reply M) → Choice space)
    (q : Nat) (h : List (Reply M)) :
    affected (draws space) (fun past => hits (strategy past)) q h * 2^209 ≤
      q * peak * (draws space).card ^ q :=
  path_budget strategy q h _ (fits_peak strategy q h _ (Nat.le_refl _))

theorem prices :
    peak = 25433366102802432 ∧ program = 802326734462457 ∧
    23209 * peak ≤ target ∧ target < 23210 * peak := by decide +kernel

#print axioms priced
#print axioms path_budget
#print axioms ceiling
#print axioms fits_peak
#print axioms query_bound
#print axioms prices

end Ledger.FreshTrials
end
