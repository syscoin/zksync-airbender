import NativeWorkCoverage

/-! Work-priced first visits on the same finite tables as average_140. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops
open Finset QueryOracle QueryOracle.History NativeAttempts FreshTrials
open NativeMemoryTrials (Draw space)
open Blocks (supportedAsk supported_keys)
open NativeSampler (limit)
open scoped Classical
attribute [local irreducible] draws hits space limit Fintype.card

/-- A strategy's decision to visit a given key is independent of its answer.
Every table, including rejected tables, appears once on each side. -/
theorem weighted {J A : Type} [DecidableEq J] [Fintype J] [Fintype A]
    (ask : Strategy J A) (q : Nat) (pass : J → Finset A) (rate scaled : J → Nat)
    (live : 0 < Fintype.card A)
    (mass : ∀ i, (pass i).card * scaled i = Fintype.card A * rate i) :
    (∑ f : J → A, ∑ i ∈ seen ask f q [], rate i) =
    ∑ f : J → A, ∑ i ∈ seen ask f q [], if f i ∈ pass i then scaled i else 0 := by
  have one (i : J) :
      (asked ask q i).card * rate i = (caught ask q i (pass i)).card * scaled i := by
    apply Nat.eq_of_mul_eq_mul_right live
    calc
      _ = (asked ask q i).card * (Fintype.card A * rate i) := by ac_rfl
      _ = (asked ask q i).card * ((pass i).card * scaled i) := by rw [mass]
      _ = _ := by rw [← Nat.mul_assoc, ← factor]; ac_rfl
  have expand (f : J → A) (g : J → Nat) :
      (∑ i ∈ seen ask f q [], g i) =
      ∑ i, if i ∈ seen ask f q [] then g i else 0 := by
    rw [← sum_filter]
    congr 1
    ext i
    simp
  calc
    _ = ∑ f : J → A, ∑ i, if i ∈ seen ask f q [] then rate i else 0 :=
      sum_congr rfl fun f _ => expand f rate
    _ = ∑ i, (asked ask q i).card * rate i := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul]
      rfl
    _ = ∑ i, (caught ask q i (pass i)).card * scaled i :=
      sum_congr rfl fun i _ => one i
    _ = ∑ i, ∑ f : J → A, if i ∈ seen ask f q [] then
        (if f i ∈ pass i then scaled i else 0) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, ← sum_filter, sum_const, smul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun f _ => (expand f (fun i => if f i ∈ pass i then scaled i else 0)).symm

private theorem restricted {A : Type} (pool event : Finset A) (sub : event ⊆ pool) :
    (QueryOracle.restrict pool event).card = event.card := by
  refine card_bij' (fun x _ => x.val) (fun x hx => ⟨x,sub hx⟩)
    (fun _ h => (mem_filter.mp h).2) ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  exact fun x hx => mem_filter.mpr ⟨mem_attach pool _,hx⟩

open NativeSampler.LookupWork (accepted accepted_count domain)

/-- Idle keys always pass and are priced at zero by the meter. -/
def passing : Option Slot → Finset (Answer space)
  | none => univ
  | some .memory =>
    QueryOracle.restrict (draws space) (NativeSampler.LookupWork.all ×ˢ (accepted 19 ×ˢ space))
  | some (.lookup k) =>
    QueryOracle.restrict (draws space)
      ((accepted (table .ff09 k).work ×ˢ domain) ×ˢ (range limit ×ˢ space))

def multiplier : Option Slot → Nat
  | none => 1
  | some .memory => 2^19
  | some (.lookup k) => 2^(table .ff09 k).work

theorem passing_mass (s : Option Slot) (r : Nat) :
    (passing s).card * (r * multiplier s) = Fintype.card (Answer space) * r := by
  rw [Fintype.card_coe]
  rcases s with _|(k|_)
  · rw [passing,card_univ,multiplier,Nat.mul_one,Fintype.card_coe]
  · have sub : ((accepted (table .ff09 k).work ×ˢ domain) ×ˢ (range limit ×ˢ space)) ⊆
        draws space := by
      rw [draws]
      intro x hx
      obtain ⟨h,a⟩ := mem_product.mp hx
      obtain ⟨b,c⟩ := mem_product.mp h
      exact mem_product.mpr ⟨mem_product.mpr ⟨(mem_filter.mp b).1,c⟩,a⟩
    rw [passing,restricted _ _ sub,draws,multiplier,NativeSampler.LookupWork.all]
    simp only [card_product,card_range]
    have eq := accepted_count ((NativeSampler.LookupWork.work_limit k).trans (by decide : 17 ≤ 32))
    rw [← eq]
    ac_rfl
  · have sub : (NativeSampler.LookupWork.all ×ˢ (accepted 19 ×ˢ space)) ⊆ draws space := by
      rw [draws]
      intro x hx
      obtain ⟨h,a⟩ := mem_product.mp hx
      obtain ⟨b,c⟩ := mem_product.mp a
      exact mem_product.mpr ⟨h,mem_product.mpr ⟨(mem_filter.mp b).1,c⟩⟩
    rw [passing,restricted _ _ sub,draws,multiplier]
    simp only [card_product,card_range]
    rw [← accepted_count (w:=19) (by decide)]
    ac_rfl

variable {J : Type} [Fintype J] (ask : Strategy J (Reply Draw)) (q : Nat) (test : J → Action space)

def visits (f : J → Answer space) := ((Audit.calls ask q f).map Prod.fst).toFinset

/-- Includes passing keys that were abandoned or never used for a receipt. -/
def passes (f : J → Answer space) :=
  letI : DecidableEq (Answer space) := fun a b => Classical.propDecidable (a = b)
  (visits ask q f).filter fun i => f i ∈ passing (test i).slot

def passingCost (rate : J → Nat) (f : J → Answer space) :=
  ∑ i ∈ passes ask q test f, rate i * multiplier (test i).slot

theorem expected (live : (draws space).Nonempty) (rate : J → Nat) :
    (∑ f ∈ tables J space, ∑ i ∈ visits ask q f, rate i) =
    ∑ f ∈ tables J space, passingCost ask q test rate f := by
  have pos : 0 < Fintype.card (Answer space) := by
    rw [Fintype.card_coe]
    exact card_pos.mpr live
  simp only [tables,passingCost,passes,sum_filter,visits,supported_keys]
  exact weighted (supportedAsk ask) q (fun i => passing (test i).slot)
    rate (fun i => rate i * multiplier (test i).slot)
    pos (fun i => passing_mass (test i).slot (rate i))

theorem meter_identity (live : (draws space).Nonempty) :
    (∑ f ∈ tables J space, Meter.cost test (Audit.calls ask q f)) =
    ∑ f ∈ tables J space, passingCost ask q test (fun i => price (test i).choice) f :=
  expected ask q test live _

theorem budget (live : (draws space).Nonempty) (rate : J → Nat) (b : Nat)
    (cap : ∀ f : J → Answer space, passingCost ask q test rate f ≤ b) :
    (∑ f ∈ tables J space, ∑ i ∈ visits ask q f, rate i) ≤ b * (tables J space).card := by
  rw [expected ask q test live rate]
  refine (sum_le_sum (g := fun _ => b) (fun f _ => cap f)).trans_eq ?_
  rw [sum_const,smul_eq_mul,Nat.mul_comm]

#print axioms weighted
#print axioms passing_mass
#print axioms expected
#print axioms meter_identity
#print axioms budget
end Ledger.NativeAdaptiveOracle.WorkStops
end
