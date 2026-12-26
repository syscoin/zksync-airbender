import DrawLayout
import QueryOracle

/-!
SYSCOIN. Memory rows carry an address-space tag and six field limbs.
Two distinct rows colliding under the random linear coefficients cost
at most 729 raw six-word samples for each fixing of the other lanes.
No uniformity of the reduced field values is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace NativeSampler.Memory
open Finset Polynomial
open scoped Classical

abbrev Lane := Draw limit
abbrev Linear (A : Type) := Fin 6 → A
abbrev Row (K : Type) := K × (Fin 6 → K)

private theorem count_slots (n : Nat) : Fintype.card (Fin 6 → Fin n) = n^6 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem lane_size : Fintype.card Lane = 2^192 :=
  (count_slots limit).trans ext6_scale

attribute [local irreducible] limit support

variable {K : Type} [Field K] (e : Encoding K)

def value (a : Lane) : K := e.point (words a)

theorem vanishing (p : K[X]) (nz : p ≠ 0) :
    (univ.filter fun x : Lane => p.eval (value e x) = 0).card ≤ 729 * p.natDegree := by
  apply le_trans _ (vanishing_words e p nz)
  apply card_le_card_of_injOn words _ (words_injective limit).injOn
  intro x hx
  have inside : words x ∈ support limit := by
    rw [support]
    exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
  exact mem_filter.mpr ⟨inside,(mem_filter.mp hx).2⟩

theorem one_value (a : K) : (univ.filter fun x : Lane => value e x = a).card ≤ 729 := by
  have h := vanishing e (X - C a) (X_sub_C_ne_zero a)
  simpa only [eval_sub,eval_X,eval_C,sub_eq_zero,natDegree_X_sub_C,Nat.mul_one] using h

variable {A : Type} [Fintype A] (v₀ : A → K)

def Bounded (v₀ : A → K) : Prop := ∀ a : K, (univ.filter fun x => v₀ x = a).card ≤ 729

def mix (t : Linear A) (v : Row K) := v.1 + ∑ j, v.2 j * v₀ (t j)

def rest (t : Linear A) (i : Fin 6) (v : Row K) :=
  v.1 + ∑ j ∈ univ.erase i, v.2 j * v₀ (t j)

omit [Fintype A] in
theorem split (t : Linear A) (i : Fin 6) (x : A) (v : Row K) :
    mix v₀ (Function.update t i x) v = rest v₀ t i v + v.2 i * v₀ x := by
  unfold mix rest
  rw [← sum_erase_add _ _ (mem_univ i),Function.update_self,add_assoc]
  congr 2
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem lane_price (hp : Bounded v₀) (u v : Row K) (i : Fin 6) (ne : u.2 i ≠ v.2 i) (t : Linear A) :
    (univ.filter fun x : A =>
      mix v₀ (Function.update t i x) u = mix v₀ (Function.update t i x) v).card ≤ 729 := by
  apply le_trans _ (hp ((rest v₀ t i v - rest v₀ t i u) / (u.2 i - v.2 i)))
  apply card_le_card
  intro x hx
  obtain ⟨inside,eq⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨inside,(eq_div_iff (sub_ne_zero.mpr ne)).mpr ?_⟩
  rw [split,split] at eq
  rw [mul_comm,sub_mul,sub_eq_sub_iff_add_eq_add,add_comm _ (rest v₀ t i u)]
  exact eq

def coincide (u v : Row K) : Finset (Linear A) :=
  univ.filter fun t => mix v₀ t u = mix v₀ t v

/-- The comparison uses one unequal coefficient if available.
A difference in the tag alone never collides. -/
theorem linear_price (hp : Bounded v₀) (u v : Row K) (ne : u ≠ v) :
    (coincide v₀ u v).card * Fintype.card A ≤ 729 * Fintype.card (Linear A) := by
  by_cases same : u.2 = v.2
  · have tags : u.1 ≠ v.1 := fun h => ne (Prod.ext h same)
    have miss : coincide v₀ u v = ∅ := by
      ext t
      simp [coincide,mix,same,tags]
    simp [miss]
  obtain ⟨i,ne⟩ := Function.ne_iff.mp same
  let pool : Finset ((Linear A) × A) := univ ×ˢ univ
  let hits := pool.filter fun p =>
    mix v₀ (Function.update p.1 i p.2) u = mix v₀ (Function.update p.1 i p.2) v
  rw [← card_univ, ← card_product]
  calc
    _ = hits.card := by
      apply card_equiv (Ledger.QueryOracle.exchange i)
      rintro ⟨t,x⟩
      simp [hits,pool,Ledger.QueryOracle.exchange,coincide]
    _ ≤ ∑ _t : (Linear A), 729 := by
      unfold hits pool
      rw [card_filter,sum_product]
      refine sum_le_sum fun t _ => ?_
      rw [← card_filter]
      exact lane_price v₀ hp u v i ne t
    _ = _ := by rw [sum_const,smul_eq_mul,card_univ,Nat.mul_comm]

#print axioms lane_size
#print axioms vanishing
#print axioms one_value
#print axioms split
#print axioms lane_price
#print axioms linear_price
end NativeSampler.Memory
end
