import MemoryGroup

/-!
SYSCOIN. Directly compare the read and write products. Singular values
are included even if both sides vanish. Both
sides are multisets, so repeated entries keep their multiplicity.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace NativeSampler.Memory
open Finset Polynomial
open scoped Classical

attribute [local irreducible] limit support
variable {K : Type} [Field K] {A : Type} [Fintype A] (v₀ : A → K)

abbrev Challenges (A : Type) := Linear A × A

def product (t : Linear A) (xs : Rows K) : K[X] :=
  ((packed v₀ t xs).map fun b => X - C b).prod

def accumulated (d : Challenges A) (xs : Rows K) :=
  (xs.map fun x => mix v₀ d.1 x + v₀ d.2).prod

omit [Fintype A] in
theorem product_eq (d : Challenges A) (xs : Rows K) :
    (product v₀ d.1 xs).eval (v₀ d.2) = accumulated v₀ d xs := by
  unfold accumulated product packed
  rw [eval_multiset_prod,Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,eval_sub,eval_X,eval_C,sub_neg_eq_add,add_comm]

omit [Fintype A] in
theorem product_degree (t : Linear A) (xs : Rows K) :
    (product v₀ t xs).natDegree = xs.card := by
  rw [product,natDegree_multiset_prod_X_sub_C_eq_card,packed,Multiset.card_map]

theorem separated (t : Linear A) (xs ys : Rows K) (h : t ∉ merges v₀ xs ys) :
    product v₀ t xs - product v₀ t ys ≠ 0 := by
  apply sub_ne_zero.mpr
  intro eq
  have same := congrArg Polynomial.roots eq
  rw [product,product,roots_multiset_prod_X_sub_C,roots_multiset_prod_X_sub_C] at same
  exact h (mem_filter.mpr ⟨mem_univ _,same⟩)

def badProduct (xs ys : Rows K) : Finset (Challenges A) :=
  univ.filter fun d => accumulated v₀ d xs = accumulated v₀ d ys

theorem product_price (hp : Bounded v₀) (hn : ∀ p : K[X], p ≠ 0 →
    (univ.filter fun x : A => p.eval (v₀ x) = 0).card ≤ 729 * p.natDegree) {xs ys : Rows K} (neq : xs ≠ ys) :
    (badProduct v₀ xs ys).card ≤ 2 * max xs.card ys.card * (729 * Fintype.card (Linear A)) := by
  let n := max xs.card ys.card
  have slice (t : Linear A) :
      (univ.filter fun a : A => accumulated v₀ (t,a) xs = accumulated v₀ (t,a) ys).card ≤
      (if t ∈ merges v₀ xs ys then Fintype.card A else 0) + 729 * n := by
    by_cases h : t ∈ merges v₀ xs ys
    · rw [ite_eq_left h]
      exact (card_filter_le _ _).trans ((le_of_eq card_univ).trans (Nat.le_add_right _ _))
    rw [ite_eq_right h,zero_add]
    let p := product v₀ t xs - product v₀ t ys
    have degree : p.natDegree ≤ n := by
      unfold p n
      apply (natDegree_sub_le _ _).trans
      rw [product_degree,product_degree]
    apply le_trans _ ((hn p (separated v₀ t xs ys h)).trans (Nat.mul_le_mul_left _ degree))
    refine card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [show p = product v₀ t xs - product v₀ t ys from rfl,eval_sub,sub_eq_zero]
    have hit := (mem_filter.mp ha).2
    rw [← product_eq,← product_eq] at hit
    exact hit
  rw [badProduct,← univ_product_univ,card_filter,sum_product]
  calc
    _ ≤ ∑ t : (Linear A), ((if t ∈ merges v₀ xs ys then Fintype.card A else 0) + 729 * n) := by
      refine sum_le_sum fun t _ => ?_
      rw [← card_filter]
      exact slice t
    _ = (merges v₀ xs ys).card * Fintype.card A + Fintype.card (Linear A) * (729 * n) := by
      rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const]
      simp only [smul_eq_mul,card_univ]
    _ ≤ n * (729 * Fintype.card (Linear A)) + Fintype.card (Linear A) * (729 * n) :=
      Nat.add_le_add_right (merge_price v₀ hp neq) _
    _ = _ := by unfold n; ring

#print axioms product_eq
#print axioms product_degree
#print axioms separated
#print axioms product_price
end NativeSampler.Memory
end
