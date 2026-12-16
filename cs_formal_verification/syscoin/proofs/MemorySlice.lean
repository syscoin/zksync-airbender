import QueryOracle

/-!
SYSCOIN. Finite conditional counting in one random function table.
A pool of tables can be constrained by earlier observations. Updating
any unobserved coordinate must leave membership unchanged.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Ledger.QueryOracle.Block
open Finset
open scoped Classical
variable {K A : Type} [DecidableEq K] [DecidableEq A]

def Free (pool : Finset (K → A)) (known : Finset K) : Prop :=
  ∀ f k a, k ∉ known → (Function.update f k a ∈ pool ↔ f ∈ pool)

def select (pool : Finset (K → A)) (k : K) (a : A) :=
  pool.filter fun f => f k = a

theorem free_select {pool : Finset (K → A)} {known : Finset K} (openAt : Free pool known)
    (k : K) (a : A) : Free (select pool k a) (insert k known) := by
  intro f i b fresh
  obtain ⟨ne,old⟩ := not_or.mp (mt mem_insert.mpr fresh)
  rw [select,mem_filter,mem_filter,openAt f i b old,Function.update_of_ne (Ne.symm ne)]

variable [Fintype A]
theorem selected {pool : Finset (K → A)} {known : Finset K} (openAt : Free pool known)
    {k : K} (fresh : k ∉ known) (a : A) :
    (select pool k a).card * Fintype.card A = pool.card := by
  rw [← card_univ,← card_product]
  calc
    _ = (pool ×ˢ ({a} : Finset A)).card := by
      apply card_equiv (exchange k)
      rintro ⟨f,b⟩
      simp [select,exchange,openAt f k b fresh,eq_comm]
    _ = _ := by rw [card_product,card_singleton,Nat.mul_one]

def front {n : Nat} (a : A) (tail : Fin n → A) : Fin (n+1) → A :=
  Fin.cons (α := fun _ => A) a tail

def restrict {n : Nat} (bad : Finset (Fin (n+1) → A)) (a : A) :=
  univ.filter fun p : Fin n → A => front a p ∈ bad

theorem sum_restrict {n : Nat} (bad : Finset (Fin (n+1) → A)) :
    (∑ a : A, (restrict bad a).card) = bad.card := by
  let pairs := ((univ : Finset A) ×ˢ (univ : Finset (Fin n → A))).filter
    fun p => front p.1 p.2 ∈ bad
  calc
    _ = pairs.card := by
      unfold pairs restrict
      rw [card_filter,sum_product]
      exact sum_congr rfl fun _ _ => card_filter _ _
    _ = _ := by
      apply card_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A))
      rintro ⟨a,r⟩
      simp only [pairs,mem_filter,mem_product,mem_univ,true_and]
      rfl

def run (f : K → A) (step : A → K) : (n : Nat) → K → Fin n → A
  | 0, _ => Fin.elim0
  | n+1, k => front (f k) (run f step n (step (f k)))

def hits {n : Nat} (pool : Finset (K → A)) (step : A → K) (k : K)
    (bad : Finset (Fin n → A)) := pool.filter fun f => run f step n k ∈ bad

omit [DecidableEq K] in
theorem sum_hits {n : Nat} (pool : Finset (K → A)) (step : A → K) (k : K)
    (bad : Finset (Fin (n+1) → A)) :
    (hits pool step k bad).card =
      ∑ a : A, (hits (select pool k a) step (step a) (restrict bad a)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun f => f k) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun a _ => ?_
  apply congrArg Finset.card
  apply Finset.ext
  intro f
  constructor
  · intro h
    obtain ⟨hit,eq⟩ := mem_filter.mp h
    obtain ⟨used,b⟩ := mem_filter.mp hit
    rw [run,eq] at b
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨used,eq⟩,mem_filter.mpr ⟨mem_univ _,b⟩⟩
  · intro h
    obtain ⟨sel,sub⟩ := mem_filter.mp h
    obtain ⟨used,eq⟩ := mem_filter.mp sel
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨used,?_⟩,eq⟩
    change f k = a at eq
    rw [run,eq]
    exact (mem_filter.mp sub).2

#print axioms free_select
#print axioms selected
#print axioms sum_restrict
#print axioms sum_hits
end Ledger.QueryOracle.Block
end
