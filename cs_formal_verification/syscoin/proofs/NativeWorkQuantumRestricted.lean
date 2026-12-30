import NativeWorkQuantum
import NativeWorkReceiptPort
import Mathlib.Tactic.Linarith

/-!
One fixed classical table can implement a coherent quantum oracle.
Compare the explicitly defined restricted tape distribution with an
ideal work oracle. No other output or primitive access is supplied.
The weakly ideal cipher marginal must still be identified with this
finite law if that model is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.Restricted
open Finset ReceiptPort
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem conditioning {A : Type} [Fintype A] [DecidableEq A] (bad : Finset A) (f : A → R)
    (pos : 0 < (univ \ bad).card) (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |(∑ x ∈ univ \ bad, f x) / ((univ \ bad).card : R) -
        (∑ x : A, f x) / (Fintype.card A : R)| ≤
      (bad.card : R) / (Fintype.card A : R) := by
  let good := univ \ bad
  let a := ∑ x ∈ good, f x
  let b := ∑ x ∈ bad, f x
  let g : R := good.card
  let d : R := bad.card
  have gp : 0 < g := Nat.cast_pos.mpr pos
  have dp : 0 ≤ d := Nat.cast_nonneg _
  have total : (Fintype.card A : R) = g + d := by
    unfold g d good
    rw [← Nat.cast_add,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  have both : (∑ x : A, f x) = a + b :=
    (sum_sdiff (subset_univ bad)).symm
  have range (s : Finset A) : 0 ≤ ∑ x ∈ s, f x ∧ (∑ x ∈ s, f x) ≤ (s.card : R) := by
    refine ⟨sum_nonneg fun i _ => (bounds i).1,?_⟩
    simpa using (sum_le_sum (s := s) fun i _ => (bounds i).2)
  obtain ⟨ap,ag⟩ : 0 ≤ a ∧ a ≤ g := range good
  obtain ⟨bp,bd⟩ : 0 ≤ b ∧ b ≤ d := range bad
  have small : 0 ≤ a / g := div_nonneg ap gp.le
  have big : a / g ≤ 1 := (div_le_one gp).mpr ag
  have tp : 0 < g+d := add_pos_of_pos_of_nonneg gp dp
  rw [total,both]
  change |a / g - (a + b)/(g + d)| ≤ d/(g + d)
  rw [sub_div' tp.ne',abs_div,abs_of_pos tp,div_le_div_iff_of_pos_right tp,
    mul_add,div_mul_cancel₀ _ gp.ne']
  have lo := mul_nonneg small dp
  have hi := mul_le_mul_of_nonneg_right big dp
  rw [abs_le]
  constructor <;> linarith

/-- One coherent gate, available on the entire 0..10-word work domain.
The second tape is hidden at this interface. -/
abbrev Register (W : Type) := Work × Output × W
def gate {W S : Type} (t : Table 0) (ψ : Register W → S) (b : Register W) : S :=
  ψ (b.1, fun i => b.2.1 i ^^^ RetainedEpilogue.Unified.Statement.asWord (t b.1 i), b.2.2)

theorem experiment {W S : Type}
    (score : ((Register W → S) → (Register W → S)) → R)
    (prob : ∀ t, 0 ≤ score (gate t) ∧ score (gate t) ≤ 1) :
    |(∑ w ∈ allowed 0, score (gate w.1)) / ((allowed 0).card : R) -
        (∑ t : Table 0, score (gate t)) / (Fintype.card (Table 0) : R)| ≤
      2 / (2 : R)^256 := by
  let f : Tape 0 → R := fun w => score (gate w.1)
  have good : 0 < (univ \ excluded 0).card := allowed_pos 0
  have bound := conditioning (excluded 0) f good (fun w => prob w.1)
  have nt : (Fintype.card (Table 0) : R) ≠ 0 := by
    let _ : Nonempty (Table 0) := ⟨fun _ => zd⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have prod : (∑ w, f w) / (Fintype.card (Tape 0) : R) =
      (∑ t : Table 0, score (gate t)) / (Fintype.card (Table 0) : R) := by
    rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
    simp only [f,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    rw [mul_div_mul_left _ _ nt]
  rw [prod] at bound
  refine bound.trans ?_
  have tp : 0 < (Fintype.card (Tape 0) : R) := Nat.cast_pos.mpr (tape_pos 0)
  rw [div_le_div_iff₀ tp (by positivity)]
  exact_mod_cast excluded_units 0

#print axioms conditioning
#print axioms experiment

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.Restricted
end
