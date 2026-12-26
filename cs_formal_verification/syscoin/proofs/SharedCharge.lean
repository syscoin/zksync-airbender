import Sensitivity

/-!
Price the shared memory term separately from FF09 component work.
Units are 2⁻²⁰⁹. The count is conditional on a supplied uncredited
event bound. A fresh trial includes an independent work word.
-/
set_option autoImplicit false
namespace Ledger.SharedCharge
open NativeSampler NativeSampler.LookupWork Sensitivity

def degree : Nat := 4 * (2^40 + 2^30 + 33)
def raw : Nat := 729 * degree * 2^17

theorem scale : program * 2^19 = raw := shared_scale.trans (by decide +kernel)

theorem prices :
    program = 802326734462457 ∧ raw = 420650278957852655616 ∧
    raw = program + 420649476631118193159 := by decide +kernel

attribute [local irreducible] accepted

theorem word_price : (accepted 19).card * raw = program * limit := by
  rw [← scale,← accepted_count (w := 19) (by decide)]
  ac_rfl

/-- The degree and margin enter as a premise, separate from work. -/
theorem base_price (bad total : Nat) (h : bad * 2^192 ≤ 729 * degree * total) :
    bad * 2^209 ≤ raw * total := by
  rw [show (2:Nat)^209 = 2^192 * 2^17 from Nat.pow_add 2 192 17,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ h).trans_eq (by unfold raw; ac_rfl)

/-- All work words are in the denominator. The numerator counts a Cartesian
product, so this does not grant a discount conditional on accepted work. -/
theorem fresh_attempt (bad total : Nat) (h : bad * 2^192 ≤ 729 * degree * total) :
    (accepted 19).card * bad * 2^209 ≤ program * (limit * total) := by
  rw [Nat.mul_assoc,← Nat.mul_assoc program,← word_price,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (base_price bad total h)

inductive Memory where
  | fresh19
  | full

def shared : Memory → Nat
  | .fresh19 => program
  | .full => raw

def bill (s : Credit) (m : Memory) (ks : List Kind) (p : Nat) :=
  (ks.map (component s)).sum + p * shared m

def total (s : Credit) (m : Memory) (n p : Nat) :=
  n * component s (maximum s) + p * shared m

theorem bounded (s : Credit) (m : Memory) (ks : List Kind) {p n q : Nat}
    (hn : ks.length ≤ n) (hp : p ≤ q) : bill s m ks p ≤ total s m n q := by
  have h := upper_bound s ks hn (Nat.le_refl 0)
  simp only [cap,Nat.zero_mul,Nat.add_zero] at h
  exact Nat.add_le_add h (Nat.mul_le_mul_right _ hp)

theorem credited (s : Credit) (n p : Nat) : total s .fresh19 n p = cap s n p := rfl

theorem unchanged (n p : Nat) : total .scheduled .fresh19 n p = envelope .ff09 n p :=
  matched n p

theorem increment (s : Credit) (n p : Nat) :
    total s .full n p = cap s n p + p * 420649476631118193159 := by
  rw [total,shared,prices.2.2,Nat.mul_add,← Nat.add_assoc,cap]

theorem scheduled_bill (ks : List Kind) (p : Nat) :
    bill .scheduled .fresh19 ks p = charge .ff09 ks p := by
  rw [bill,show component .scheduled = cost .ff09 from funext scheduled]
  rfl

theorem increment_bill (s : Credit) (ks : List Kind) (p : Nat) :
    bill s .full ks p = bill s .fresh19 ks p + p * 420649476631118193159 := by
  simp only [bill,shared,prices.2.2,Nat.mul_add,Nat.add_assoc]

theorem scheduled_sums :
    total .scheduled .fresh19 4095 10 = 446272225482465607680 + 8023267344624570 ∧
    total .scheduled .full 4095 10 = 446272225482465607680 + 4206502789578526556160 ∧
    total .scheduled .fresh19 4095 10 = 446280248749810232250 ∧
    total .scheduled .full 4095 10 = 4652775015060992163840 := by decide +kernel

theorem no_lookup_credit_sums :
    total .none .fresh19 4095 10 = 2136287001175161569280 + 8023267344624570 ∧
    total .none .full 4095 10 = 2136287001175161569280 + 4206502789578526556160 ∧
    total .none .fresh19 4095 10 = 2136295024442506193850 ∧
    total .none .full 4095 10 = 6342789790753688125440 := by decide +kernel

theorem comparison :
    total .scheduled .fresh19 4095 10 < target ∧
    7 * target < total .scheduled .full 4095 10 ∧
    3 * target < total .none .fresh19 4095 10 ∧
    10 * target < total .none .full 4095 10 := by decide +kernel

#print axioms scale
#print axioms prices
#print axioms word_price
#print axioms base_price
#print axioms fresh_attempt
#print axioms bounded
#print axioms credited
#print axioms unchanged
#print axioms increment
#print axioms scheduled_bill
#print axioms increment_bill
#print axioms scheduled_sums
#print axioms no_lookup_credit_sums
#print axioms comparison
end Ledger.SharedCharge
