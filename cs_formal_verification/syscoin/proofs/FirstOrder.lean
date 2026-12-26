import JointPrice

/-!
SYSCOIN. The first visits impose a strict order on the actual distinct
keys. In any scope chosen before the run, exactly one direction of each
pair is prior. Repeated queries incur no extra comparison.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Ledger.QueryOracle.Joint
open Finset History
open scoped Classical
variable {K A : Type} [DecidableEq K]

theorem earlier (ask : Strategy K A) (f : K → A) (k i : K) (q : Nat) (h : Past K A)
    (ks : k ∈ seen ask f q h) (is : i ∈ seen ask f q h)
    (kn : k ∉ prior h) (inn : i ∉ prior h) (ne : k ≠ i) :
    i ∈ prior (before ask f k q h) ↔ k ∉ prior (before ask f i q h) := by
  induction q generalizing h with
  | zero => simp [seen] at ks
  | succ n ih =>
    cases e : ask h with
    | none => simp [seen,e] at ks
    | some j =>
      have present (a : K) : j ∈ prior (before ask f a n ((j,f j)::h)) :=
        List.mem_toFinset.mpr (Chain.stays ask f a n ((j,f j)::h) (by simp))
      by_cases firstK : j = k
      · subst j
        simp only [before,e,ne,↓reduceIte,inn,present,not_true_eq_false]
      by_cases firstI : j = i
      · subst j
        simp only [before,e,Ne.symm ne,↓reduceIte,kn,present,not_false_eq_true]
      simp only [before,e,firstK,firstI,↓reduceIte]
      exact ih _ (by simpa only [seen,e,mem_insert,Ne.symm firstK,false_or] using ks)
        (by simpa only [seen,e,mem_insert,Ne.symm firstI,false_or] using is)
        (by simp [prior,Ne.symm firstK] at kn ⊢; exact kn)
        (by simp [prior,Ne.symm firstI] at inn ⊢; exact inn)

def countPairs (scope : Finset K) : Rule K A Nat := fun h k =>
  if k ∈ scope then (prior h ∩ scope).card else 0

variable (ask : Strategy K A) (q : Nat) (f : K → A)

def mark (k i : K) := if i ∈ prior (before ask f k q []) then 1 else 0

theorem complementary {k i : K} (ks : k ∈ seen ask f q []) (is : i ∈ seen ask f q []) :
    mark ask q f k i + mark ask q f i k = if i ≠ k then 1 else 0 := by
  by_cases ne : k = i
  · subst i
    have miss : k ∉ prior (before ask f k q []) :=
      fun h => fresh_prefix ask f k q [] (by simp) (List.mem_toFinset.mp h)
    simp [mark,miss]
  · have pair := earlier ask f k i q [] ks is (by simp [prior]) (by simp [prior]) ne
    by_cases p : k ∈ prior (before ask f i q []) <;> simp [mark,pair,p,Ne.symm ne]

theorem mark_sum (scope : Finset K) :
    bill ask q (countPairs scope) f =
      ∑ k ∈ seen ask f q [] ∩ scope, ∑ i ∈ seen ask f q [] ∩ scope, mark ask q f k i := by
  unfold bill countPairs
  rw [← sum_filter,filter_mem_eq_inter]
  refine sum_congr rfl fun k _ => ?_
  unfold mark
  rw [sum_boole,Nat.cast_id]
  apply congrArg Finset.card
  ext i
  simp only [mem_inter,mem_filter]
  have old : i ∈ prior (before ask f k q []) → i ∈ seen ask f q [] := by
    intro h
    simpa using Chain.prior_seen ask f k q [] (List.mem_toFinset.mp h)
  tauto

theorem pair_bill (scope : Finset K) :
    bill ask q (countPairs scope) f = (seen ask f q [] ∩ scope).card.choose 2 := by
  rw [mark_sum,Nat.choose_two_right]
  let s := seen ask f q [] ∩ scope
  let cost := ∑ k ∈ s, ∑ i ∈ s, mark ask q f k i
  have total : cost + cost = s.card * (s.card-1) := by
    unfold cost
    conv => lhs; rhs; rw [sum_comm]
    rw [← sum_add_distrib,← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun k hk => ?_
    rw [← sum_add_distrib]
    have old : ∑ i ∈ s, (if i ≠ k then 1 else 0 : Nat) = s.card-1 := by
      have drop : s.filter (fun i => i ≠ k) = s.erase k := by ext; simp [and_comm]
      rw [sum_boole,drop,Nat.cast_id,card_erase_of_mem hk]
    exact (sum_congr rfl fun i hi => complementary ask q f (mem_inter.mp hk).1
      (mem_inter.mp hi).1).trans old
  change cost = s.card * (s.card-1) / 2
  omega

#print axioms earlier
#print axioms complementary
#print axioms mark_sum
#print axioms pair_bill
end Ledger.QueryOracle.Joint
end
