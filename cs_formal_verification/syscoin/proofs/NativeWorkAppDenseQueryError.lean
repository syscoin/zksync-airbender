import NativeWorkAppDenseTapeCut

/-!
Coefficients of the received correction. Polynomial degree counts
input slots, even when multiple slots select the same address. Recover
each individual error from its coefficient without division.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseQueryError
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Query Round Fold)
open DenseQuadratic (Table)
open DenseTapeCut (Items)
open Polynomial
attribute [local irreducible] Host.Tower.decode DenseShift.opened DenseWhir.ordered
local notation "dec6" => Host.Tower.decode
noncomputable section
abbrev Item := Query × Words

def index (x : Item) := x.1.input

def terms (err : Item → L) (xs : Items) : L[X] :=
  (xs.map fun x => C (err x) * X^(index x + 2)).sum

def poly (a b : L) (err : Item → L) (xs : Items) :=
  C a + C b * X + terms err xs

variable {xs : Items} {x : Item} {n : Nat}

theorem absent (err : Item → L) (h : ∀ z ∈ xs, index z + 2 ≠ n) :
    (terms err xs).coeff n = 0 := by
  induction xs with
  | nil => simp [terms]
  | cons y ys ih =>
    have ne := h y List.mem_cons_self
    change (C (err y)*X^(index y+2) + terms err ys).coeff n = 0
    rw [coeff_add,coeff_C_mul_X_pow,ih (fun z hz => h z (List.mem_cons_of_mem y hz))]
    simp [Ne.symm ne]

theorem recover (err : Item → L) (distinct : (xs.map index).Nodup) (hit : x ∈ xs) :
    (terms err xs).coeff (index x+2) = err x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨no,unique⟩ := List.nodup_cons.mp distinct
    change (C (err y)*X^(index y+2) + terms err ys).coeff _ = _
    rw [coeff_add,coeff_C_mul_X_pow]
    rcases List.mem_cons.mp hit with rfl | mem
    · rw [absent err]
      · simp
      · intro z hz eq
        exact no (List.mem_map.mpr ⟨z,hz,Nat.add_right_cancel eq⟩)
    · have ne : index x ≠ index y :=
        fun same => no (List.mem_map.mpr ⟨x,mem,same⟩)
      rw [ih unique mem]
      simp [ne]

theorem slot (a b : L) (err : Item → L) (distinct : (xs.map index).Nodup) (hit : x ∈ xs) :
    (poly a b err xs).coeff (index x+2) = err x := by
  rw [poly,coeff_add,recover err distinct hit]
  simp [coeff_add]

theorem affine_iff (a b : L) (err : Item → L) (distinct : (xs.map index).Nodup) :
    (poly a b err xs).natDegree ≤ 1 ↔ ∀ x ∈ xs, err x = 0 := by
  constructor
  · intro deg x hx
    rw [← slot a b err distinct hx]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro zero
    have eq : terms err xs = 0 := by
      unfold terms
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      rw [zero _ hy,map_zero,zero_mul]
    rw [poly,eq,add_zero]
    exact natDegree_add_le_of_degree_le (by simp)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le)

theorem short (err : Item → L) (small : ∀ z ∈ xs, index z < n) :
    (terms err xs).natDegree ≤ n+1 := by
  induction xs with
  | nil => simp [terms]
  | cons y ys ih =>
    change (C (err y)*X^(index y+2) + terms err ys).natDegree ≤ _
    refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans ?_)
      (ih (fun z hz => small _ (List.mem_cons_of_mem y hz)))
    rw [natDegree_X_pow]
    have h := small y List.mem_cons_self
    omega

theorem endpoints (a b : L) (err : Item → L) (ys : Items) :
    (poly a b err ys).eval 0 = a ∧ (poly a b err ys).coeff 1 = b := by
  have vanish : (terms err ys).eval 0 = 0 := by
    induction ys with
    | nil => simp [terms]
    | cons y tail ih =>
      change (C (err y)*X^(index y+2) + terms err tail).eval 0 = 0
      simp [ih]
  rw [poly,coeff_add,absent err (fun _ _ => by omega)]
  simp [vanish]

theorem fixed (a b : L) (err : Item → L) (nonzero : a ≠ 0)
    (small : ∀ z ∈ xs, index z < n) :
    poly a b err xs ≠ 0 ∧ (poly a b err xs).natDegree ≤ n+1 := by
  refine ⟨fun eq => nonzero ?_,natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans
      (natDegree_X_le.trans (by omega)))) (short err small)⟩
  rw [← (endpoints a b err xs).1,eq,eval_zero]

#print axioms absent
#print axioms recover
#print axioms slot
#print axioms affine_iff
#print axioms short
#print axioms endpoints
#print axioms fixed

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseQueryError
