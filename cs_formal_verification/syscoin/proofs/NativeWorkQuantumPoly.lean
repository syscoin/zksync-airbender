import NativeWorkQuantumBounded
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.Finite.GaloisField

/-!
A bounded source of randomness for the outside addresses. Given q
calls, sample 2q coefficients and evaluate at the encoded address.
The seed length below is an existence bound. Field representation,
reversible gate costs and the independent work oracle are separate.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.Bounded.Poly
open Finset NativeSampler.DrawLayout
open scoped Classical
attribute [local irreducible] Fintype.card
local instance outFinite : Fintype {a : Address // decode a = none} := outsideFinite
local instance spFinite : Fintype Spare := inferInstance

variable {R : Type} [Field R] [CharZero R]

def avg {A : Type} [Fintype A] (f : A → R) := (∑ a, f a) / (Fintype.card A : R)

theorem onto {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (g : A → B) (add : ∀ x y, g (x + y) = g x + g y)
    (surj : Function.Surjective g) (f : B → R) :
    avg (fun a => f (g a)) = avg f := by
  have shift (b : B) : (∑ a, f (g a + b)) = ∑ a, f (g a) := by
    obtain ⟨x,rfl⟩ := surj b
    simp_rw [← add]
    exact Equiv.sum_comp (Equiv.addRight x) (fun a => f (g a))
  have left (a : A) : (∑ b, f (g a + b)) = ∑ b, f b :=
    Equiv.sum_comp (Equiv.addLeft (g a)) f
  have both : (∑ b : B, ∑ a : A, f (g a)) = ∑ _ : A, ∑ b : B, f b := by
    calc
      _ = ∑ b : B, ∑ a : A, f (g a + b) := sum_congr rfl fun b _ => (shift b).symm
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun a _ => left a
  simp only [sum_const,card_univ,nsmul_eq_mul] at both
  unfold avg
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),mul_comm,mul_comm _ (Fintype.card A : R)]
  exact both

variable {F : Type} [Field F] {k n : Nat}

def sample (u : Fin k → F) (x : F) := ∑ j, x ^ j.val * u j

theorem sum_samples (u v : Fin k → F) (x : F) :
    sample (u+v) x = sample u x + sample v x := by
  simp only [sample,Pi.add_apply,mul_add,sum_add_distrib]

theorem all_samples (points : Fin n → F) (inj : Function.Injective points) (le : n ≤ k) :
    Function.Surjective (fun u : Fin k → F => fun j => sample u (points j)) := by
  intro y
  induction k, le using Nat.le_induction with
  | base =>
    have unit : IsUnit (Matrix.vandermonde points) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr inj))
    obtain ⟨u,eq⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr unit) y
    exact ⟨u,eq⟩
  | succ k _ ih =>
    obtain ⟨u,eq⟩ := ih
    refine ⟨Fin.snoc u 0,?_⟩
    funext i
    change sample _ (points i) = y i
    rw [sample,Fin.sum_univ_castSucc]
    simpa only [Fin.val_castSucc,Fin.snoc_castSucc,Fin.snoc_last,mul_zero,add_zero] using
      (show (∑ j : Fin k, points i ^ j.val * u j) = y i from congrFun eq i)

variable [Fintype F]

def generated (tag : Outside ↪ F) (out : F → Digest) (u : Fin k → F) : Spare :=
  fun a => out (sample u (tag a))

theorem selected (tag : Outside ↪ F) (out : F → Digest) (f : Spare → R)
    (h : Local k f) :
    avg (fun u : Fin k → F => f (generated tag out u)) =
      avg (fun w : Outside → F => f (out ∘ w)) := by
  obtain ⟨s,le,loc⟩ := h
  let idx := s.equivFin.symm
  let pt : Fin s.card → F := fun j => tag (idx j).val
  have inj : Function.Injective pt := tag.injective.comp (Subtype.val_injective.comp idx.injective)
  let take : (Outside → F) → Fin s.card → F := fun w j => w (idx j).val
  let fill : (Fin s.card → F) → Outside → F :=
    fun w a => if ha : a ∈ s then w (s.equivFin ⟨a,ha⟩) else 0
  have left (w : Fin s.card → F) : take (fill w) = w := by
    funext j
    simp [take,fill,idx]
  let probe := fun w => f (out ∘ fill w)
  have same (w : Outside → F) : f (out ∘ w) = probe (take w) := by
    apply loc
    intro a ha
    simp [take,fill,idx,ha]
  have evalEq : avg (fun u : Fin k → F => probe (fun j => sample u (pt j))) = avg probe :=
    onto _ (fun x y => funext fun j => sum_samples x y (pt j)) (all_samples pt inj le) probe
  have tableEq : avg (fun w : Outside → F => probe (take w)) = avg probe :=
    onto take (fun _ _ => rfl) (fun w => ⟨fill w,left w⟩) probe
  have l : (fun u : Fin k → F => f (generated tag out u)) =
      fun u => probe (fun j => sample u (pt j)) :=
    funext fun u => same (fun a => sample u (tag a))
  rw [l,evalEq,← tableEq]
  exact congrArg avg (funext same).symm

omit [Field F] in
theorem projection {T : Type} [Fintype T] [Nonempty T] (split : F ≃ Digest × T)
    (f : Spare → R) : avg (fun w : Outside → F => f ((fun x => (split x).1) ∘ w)) = avg f := by
  let iso : (Outside → F) ≃ Spare × (Outside → T) :=
    (Equiv.piCongrRight fun _ => split).trans
      (Equiv.arrowProdEquivProdArrow Outside (fun _ => Digest) (fun _ => T))
  have eq : (∑ w : Outside → F, f ((fun x => (split x).1) ∘ w)) =
      ∑ z : Spare × (Outside → T), f z.1 :=
    Fintype.sum_equiv iso _ _ (fun _ => rfl)
  have ne : (Fintype.card (Outside → T) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold avg
  rw [eq,Fintype.card_congr iso,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [mul_comm _ (Fintype.card (Outside → T) : R),mul_div_mul_left _ _ ne]

theorem exact_marginals {T : Type} [Fintype T] [Nonempty T] (tag : Outside ↪ F)
    (split : F ≃ Digest × T) (k : Nat) :
    Matches R k (generated (k := k) tag (fun x => (split x).1)) := by
  intro f h
  let _ : Nonempty Word := ⟨⟨0,by decide⟩⟩
  have eq := (selected tag (fun x => (split x).1) f h).trans (projection split f)
  exact (div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp eq

/-- 256 chaining bits, 512 message bits, a 32-bit counter and one flag. -/
abbrev K := GaloisField 2 801
local instance fieldFinite : Fintype K := Fintype.ofFinite _

theorem field_card : Fintype.card K = 2^801 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 801 (by decide)

private theorem sizeOfAddress (n : Nat) :
    Fintype.card (Digest × (Fin 16 → Fin n) × Fin n × Bool) =
      2^256 * (n^16 * (n*2)) := by
  rw [Fintype.card_prod,Paired.digest_size,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]

theorem address_card : Fintype.card Address = 2^801 := by
  rw [sizeOfAddress]
  decide +kernel

def labels : Address ≃ K := Fintype.equivOfCardEq (address_card.trans field_card.symm)
def tagOf : Outside ↪ K := ⟨fun x => labels x.val,labels.injective.comp Subtype.val_injective⟩
def output : K ≃ Digest × Fin (2^545) :=
  Fintype.equivOfCardEq (by rw [field_card,Fintype.card_prod,Paired.digest_size,Fintype.card_fin,← pow_add])

def seedTable (q : Nat) (u : Fin (2*q) → K) : Spare :=
  generated tagOf (fun x => (output x).1) u

theorem seed_card (q : Nat) : Fintype.card (Fin (2*q) → K) = 2^(1602*q) := by
  rw [Fintype.card_fun,field_card,Fintype.card_fin,← pow_mul]
  congr 1
  omega

theorem marginals (q : Nat) : Matches R (2*q) (seedTable q) :=
  exact_marginals tagOf output (2*q)

/-- Equality of every final density matrix entry after averaging
over the same work oracle and an independent seed of 1602q bits.
Only the ideal compression function is replaced in this experiment. -/
theorem simulation {W : Type} [Fintype W] (init : Cell W → R)
    (ops : List (Cell W → Cell W → R)) (i : Cell W) :
    (∑ t : Table 0, ∑ s : Fin (2 * ops.length) → K,
      run (ideal (t,seedTable ops.length s)) init ops i) /
        ((Fintype.card (Table 0) : R) * (2 : R)^(1602 * ops.length)) =
    (∑ f : Primitive, run (real f) init ops i) / (Fintype.card Primitive : R) := by
  have eq := normalized init ops i (seedTable ops.length) (marginals _)
  rw [seed_card,Nat.cast_pow,Nat.cast_ofNat] at eq
  exact eq

#print axioms onto
#print axioms sum_samples
#print axioms all_samples
#print axioms selected
#print axioms projection
#print axioms exact_marginals
#print axioms field_card
#print axioms address_card
#print axioms seed_card
#print axioms marginals
#print axioms simulation

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.Bounded.Poly
end
