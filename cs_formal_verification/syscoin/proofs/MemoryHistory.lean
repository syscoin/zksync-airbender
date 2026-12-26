import MemoryWalk
import OracleChain

/-!
SYSCOIN. Aggregate the finite-chain estimate over first histories
selected adaptively by the strategy. Discarded calls count. A distinct
test chosen after seeing its root needs separate treatment.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Ledger.QueryOracle.Block
open Finset History
open scoped Classical
variable {K A : Type} [DecidableEq K]

theorem prefix_length (ask : Strategy K A) (f : K → A) (k : K) (q : Nat) (h : Past K A) :
    (before ask f k q h).length ≤ q + h.length := by
  induction q generalizing h with
  | zero => simp [before]
  | succ n ih =>
    rw [before]
    split
    · simp
    split
    · simp
    rename_i i x y
    apply (ih _).trans
    simp only [List.length_cons]
    omega

variable [DecidableEq A] [Fintype K] [Fintype A]
def bucket (ask : Strategy K A) (q : Nat) (k : K) (h : Past K A) :=
  (asked ask q k).filter fun f => before ask f k q [] = h

theorem free_bucket (ask : Strategy K A) (q : Nat) (k : K) (h : Past K A) :
    Free (bucket ask q k h) (h.map Prod.fst).toFinset := by
  intro f i a fresh
  have put (g : K → A) (b : A) (ok : g ∈ bucket ask q k h) :
      Function.update g i b ∈ bucket ask q k h := by
    obtain ⟨mem,hist⟩ := mem_filter.mp ok
    have agree (j : K) (hj : j ∈ (before ask g k q []).map Prod.fst) :
        Function.update g i b j = g j := by
      apply Function.update_of_ne
      rintro rfl
      rw [hist] at hj
      exact fresh (List.mem_toFinset.mpr hj)
    obtain ⟨used,same⟩ := Chain.follows ask g _ k q [] (mem_filter.mp mem).2 agree
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,used⟩,same.trans hist⟩
  exact ⟨fun h => by simpa using put _ (f i) h, put f a⟩

variable {step : A → K} {n : Nat}
abbrev Event (K A : Type) (n : Nat) := Rule K A (Finset (Fin (n+1) → A))

def trial (ask : Strategy K A) (q : Nat) (step : A → K) (k : K) (bad : Event K A n) :=
  (asked ask q k).filter fun f => run f step (n+1) k ∈ bad (before ask f k q []) k

theorem trial_price (ask : Strategy K A) (q : Nat) (inject : Function.Injective step)
    (k : K) (bad : Event K A n) (b : Nat) (small : ∀ h, (bad h k).card ≤ b) :
    (trial ask q step k bad).card * Fintype.card A ^ (n+1) ≤
      (asked ask q k).card * (b + slack n q * Fintype.card A ^ n) := by
  let prior := fun f => before ask f k q []
  let past := (asked ask q k).image prior
  have hp : Set.MapsTo prior ↑(asked ask q k) ↑past := fun _ hf => mem_image_of_mem _ hf
  have ht : Set.MapsTo prior ↑(trial ask q step k bad) ↑past := fun _ hf => hp (mem_filter.mp hf).1
  rw [card_eq_sum_card_fiberwise ht,card_eq_sum_card_fiberwise hp,sum_mul,sum_mul]
  refine sum_le_sum fun h hh => ?_
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hh
  have fresh := fresh_prefix ask f k q [] (by simp)
  have len : ((prior f).map Prod.fst).toFinset.card ≤ q := by
    apply (List.toFinset_card_le _).trans
    rw [List.length_map]
    simpa using prefix_length ask f k q []
  have cost := price inject n (bad (prior f) k) (free_bucket ask q k (prior f))
    (show k ∉ ((prior f).map Prod.fst).toFinset from fun e => fresh (List.mem_toFinset.mp e)) q len
  apply le_trans _ (cost.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (small _) _)))
  apply Nat.mul_le_mul_right
  refine card_le_card fun g hg => ?_
  obtain ⟨t,eq⟩ := mem_filter.mp hg
  obtain ⟨used,hit⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨used,eq⟩,eq ▸ hit⟩

def exposure (ask : Strategy K A) (q : Nat) (step : A → K) (keys : Finset K)
    (bad : Event K A n) := keys.biUnion fun k => trial ask q step k bad

theorem aggregate (ask : Strategy K A) (q : Nat) (inject : Function.Injective step)
    (keys : Finset K) (bad : Event K A n) (b : Nat)
    (small : ∀ h k, k ∈ keys → (bad h k).card ≤ b) :
    (exposure ask q step keys bad).card * Fintype.card A ^ (n+1) ≤
      Fintype.card (K → A) * q * (b + slack n q * Fintype.card A ^ n) := by
  have countVisits : (∑ k ∈ keys, (asked ask q k).card) ≤ Fintype.card (K → A) * q := by
    simp only [asked,card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _f : K → A, q := by
        refine sum_le_sum fun f _ => ?_
        rw [← card_filter]
        exact (card_le_card fun _ h => (mem_filter.mp h).2).trans (count ask f q [])
      _ = _ := by rw [sum_const,smul_eq_mul,card_univ]
  unfold exposure
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  apply le_trans _ (Nat.mul_le_mul_right _ countVisits)
  rw [sum_mul,sum_mul]
  exact sum_le_sum fun k hk => trial_price ask q inject k bad b fun h => small h k hk

#print axioms aggregate
#print axioms prefix_length
#print axioms free_bucket
#print axioms trial_price
end Ledger.QueryOracle.Block
end
