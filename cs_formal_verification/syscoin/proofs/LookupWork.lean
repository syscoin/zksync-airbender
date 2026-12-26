import Adaptive
import Budget
/-!
SYSCOIN. Count work and lookup draws in a single ideal trial. The first
word is checked for work, then words 1 through 12 supply two field samples.
Remaining words are immaterial to this event. A success probability per
fresh trial does not give the same discount after conditioning on valid work.
-/
set_option autoImplicit false
namespace NativeSampler.LookupWork
open Finset
noncomputable section

def accepted (w : Nat) := (range limit).filter fun v => v ≤ (limit - 1) / 2^w

theorem threshold {w : Nat} (hw : w ≤ 32) (v : Nat) :
    v ≤ (limit - 1) / 2^w ↔ v < 2^(32-w) := by
  have hd : 0 < 2^w := Nat.pow_pos (by decide)
  rw [Nat.le_div_iff_mul_le hd, Nat.le_sub_one_iff_lt (by decide : 0 < limit),
    show limit = 2^(32-w) * 2^w from by rw [← Nat.pow_add, Nat.sub_add_cancel hw]; rfl,
    Nat.mul_lt_mul_right hd]

theorem accepted_eq {w : Nat} (hw : w ≤ 32) : accepted w = range (2^(32-w)) := by
  ext v
  simp only [accepted, mem_filter, mem_range, threshold hw]
  exact and_iff_right_of_imp (fun h => lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le 32 w)))

theorem accepted_count {w : Nat} (hw : w ≤ 32) :
    (accepted w).card * 2^w = limit := by
  rw [accepted_eq hw,card_range,← Nat.pow_add,Nat.sub_add_cancel hw]
  rfl

abbrev Pair := List Nat × List Nat
def domain := (support limit) ×ˢ (support limit)

attribute [local irreducible] support

theorem pairs : domain.card = 2^192 * 2^192 := by
  rw [domain,card_product,size,ext6_scale]

def all := (range limit) ×ˢ domain
def trials (w : Nat) (event : Finset Pair) := (accepted w) ×ˢ event

theorem domain_count : all.card = 2^32 * (2^192 * 2^192) := by
  rw [all,card_product,card_range,pairs]
  rfl

attribute [local irreducible] domain accepted

/-- The conditional fraction is unchanged by the work threshold. -/

theorem conditional (w : Nat) (event : Finset Pair) :
    (trials w event).card * domain.card = event.card * (trials w domain).card := by
  simp only [trials,card_product]
  ac_rfl

def weight (degree work : Nat) := 729 * degree * 2^(17 - work)

theorem price {w : Nat} (hw : w ≤ 17) (d : Nat) :
    (accepted w).card * (d * 729 * 2^192) * 2^209 ≤ weight d w * all.card := by
  have hw32 : w ≤ 32 := hw.trans (by decide)
  have scale : 2^209 = (2:Nat)^192 * (2^(17-w) * 2^w) := by
    rw [← Nat.pow_add,Nat.sub_add_cancel hw,← Nat.pow_add]
  rw [scale, domain_count]
  have bound : (accepted w).card * 2^w = 2^32 := accepted_count hw32
  rw [← bound, weight]
  exact le_of_eq (by ac_rfl)

theorem per_trial {w d : Nat} (hw : w ≤ 17) (event : Finset Pair)
    (small : event.card ≤ d * 729 * 2^192) :
    (trials w event).card * 2^209 ≤ weight d w * all.card := by
  rw [trials,card_product]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)).trans (price hw d)

attribute [local irreducible] all weight trials

/-- The event can depend on all previous trials. The trial count includes
discarded work candidates. -/
theorem attempts {w d : Nat} (hw : w ≤ 17)
    (events : List (Nat × Pair) → Finset Pair)
    (small : ∀ past, (events past).card ≤ d * 729 * 2^192)
    (n : Nat) (h : List (Nat × Pair)) :
    affected all (fun past => trials w (events past)) n h * 2^209 ≤
      n * weight d w * all.card ^ n := by
  let b := (accepted w).card * (d * 729 * 2^192)
  have a := adaptive all (fun past => trials w (events past)) b (by
    intro past
    rw [trials,card_product]
    exact Nat.mul_le_mul_left _ (small past)) n h
  have pos : 0 < all.card := by rw [domain_count]; positivity
  apply (Nat.mul_le_mul_left_iff pos).mp
  calc
    _ = (affected all (fun past => trials w (events past)) n h * all.card) * 2^209 := by ac_rfl
    _ ≤ (n * b * all.card ^ n) * 2^209 := Nat.mul_le_mul_right _ a
    _ = n * (b * 2^209) * all.card ^ n := by ac_rfl
    _ ≤ n * (weight d w * all.card) * all.card ^ n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n (price hw d))
    _ = _ := by ac_rfl

#print axioms threshold
#print axioms accepted_eq
#print axioms accepted_count
#print axioms pairs
#print axioms domain_count
#print axioms conditional
#print axioms price
#print axioms per_trial
#print axioms attempts

end
end NativeSampler.LookupWork
