import FirstOrder

/-!
SYSCOIN. Count answer collisions on any chosen subset of a tagged
classical digest oracle. A tag can identify a primitive. Keeping every
tag in scope also covers cross-primitive output equalities.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Ledger.QueryOracle.Joint
open Finset History Block
open scoped Classical
variable {K A : Type} [DecidableEq K]

def duplicate (scope : Finset K) : Test K A :=
  fun h k f => k ∈ scope ∧ ∃ i ∈ prior h ∩ scope, f i = f k

variable [Fintype A]

theorem equal_price {pool : Finset (K → A)} {known : Finset K} {k i : K}
    (free : Free pool known) (fresh : k ∉ known) (ne : i ≠ k) :
    (capture pool (fun f => f i = f k)).card * Fintype.card A ≤ pool.card := by
  rw [← card_univ,← card_product]
  refine card_le_card_of_injOn (fun z : (K → A) × A => Function.update z.1 k z.2) ?_ ?_
  · intro z hz
    exact (free z.1 k z.2 fresh).mpr (captured.mp (mem_product.mp hz).1).1
  · intro z hz w hw eq
    have e : Function.update z.1 k z.2 = Function.update w.1 k w.2 := eq
    have same (x : K) (hx : x ≠ k) : z.1 x = w.1 x := by
      simpa only [Function.update_of_ne hx] using congrFun e x
    apply Prod.ext
    · funext x
      by_cases h : x = k
      · subst x
        exact (captured.mp (mem_product.mp hz).1).2.symm.trans
          ((same i ne).trans (captured.mp (mem_product.mp hw).1).2)
      · exact same x h
    · simpa only [Function.update_self] using congrFun e k

theorem duplicate_price (scope : Finset K) :
    Priced (duplicate (A := A) scope) (countPairs scope) := by
  intro h k pool free fresh
  let tied := fun i : K => capture pool (fun f => f i = f k)
  unfold countPairs
  by_cases here : k ∈ scope
  · rw [ite_eq_left here]
    have sub : capture pool (duplicate scope h k) ⊆ (prior h ∩ scope).biUnion tied := by
      intro f hf
      obtain ⟨mem,_,i,hi,eq⟩ := captured.mp hf
      exact mem_biUnion.mpr ⟨i,hi,captured.mpr ⟨mem,eq⟩⟩
    apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans
    rw [sum_mul,Nat.mul_comm pool.card,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => equal_price free fresh ?_
    exact fun e => fresh (e ▸ (mem_inter.mp hi).1)
  · have nil : capture pool (duplicate scope h k) = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun f hf => here (captured.mp hf).2.1
    rw [ite_eq_right here,nil,card_empty,Nat.zero_mul,Nat.mul_zero]

variable [Fintype K] [DecidableEq A]

def collides (s : Finset K) (f : K → A) :=
  ∃ i ∈ s, ∃ k ∈ s, i ≠ k ∧ f i = f k

theorem collision_event (ask : Strategy K A) (q : Nat) (scope : Finset K) (f : K → A) :
    f ∈ firstHits ask q (duplicate scope) ↔ collides (seen ask f q [] ∩ scope) f := by
  rw [membership]
  constructor
  · rintro ⟨k,ks,ok,i,hi,eq⟩
    obtain ⟨h,si⟩ := mem_inter.mp hi
    have old := List.mem_toFinset.mp h
    have seenI : i ∈ seen ask f q [] := by simpa using Chain.prior_seen ask f k q [] old
    refine ⟨i,mem_inter.mpr ⟨seenI,si⟩,k,mem_inter.mpr ⟨ks,ok⟩,?_,eq⟩
    exact fun e => fresh_prefix ask f k q [] (by simp) (e ▸ old)
  · rintro ⟨i,hi,k,hk,ne,eq⟩
    obtain ⟨ki,si⟩ := mem_inter.mp hi
    obtain ⟨kk,sk⟩ := mem_inter.mp hk
    by_cases first : k ∈ prior (before ask f i q [])
    · exact ⟨i,ki,si,k,mem_inter.mpr ⟨first,sk⟩,eq.symm⟩
    · have prev := (earlier ask f k i q [] kk ki (by simp [prior]) (by simp [prior]) ne.symm).mpr first
      exact ⟨k,kk,sk,i,mem_inter.mpr ⟨prev,si⟩,eq⟩

theorem collision_bound (ask : Strategy K A) (q : Nat) (scope : Finset K) (r : Nat)
    (budget : ∀ f, (seen ask f q [] ∩ scope).card ≤ r) :
    (firstHits ask q (duplicate scope)).card * Fintype.card A ≤
      Fintype.card (K → A) * r.choose 2 := by
  apply bounded ask q _ (duplicate_price scope)
  intro f
  rw [pair_bill]
  exact Nat.choose_le_choose _ (budget f)

#print axioms equal_price
#print axioms duplicate_price
#print axioms collision_event
#print axioms collision_bound
end Ledger.QueryOracle.Joint
end
