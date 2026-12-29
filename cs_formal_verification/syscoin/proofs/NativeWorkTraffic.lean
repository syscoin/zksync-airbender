import NativeWorkCPU

/-!
The 64-bit range applies once per launched search. Count distinct keys
even when a job discards every answer. For the mean, each first visit
is priced at one, and no CPU worker can contribute two passing keys.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU
open Finset QueryOracle NativeAttempts FreshTrials
open NativeMemoryTrials (Draw space)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J : Type} (test : J → Action space) (trace : J → NativeSampler.Memory.Trace)
  (f : J → Answer space) (req : J → Blocks.Request)
  {width lookups components programs : Nat}

def distinctLimit (lookups programs : Nat) := (lookups + programs) * 2^64
def meanLimit (width lookups programs : Nat) := (lookups + programs * width) * 2^19

theorem launch_keys (l : Launch J) (enc : l.Encoded req) :
    l.job.keys.toFinset.card ≤ 2^64 := by
  obtain ⟨seed,base,_,encoded⟩ := enc
  have sub : l.job.keys.toFinset ⊆ (range (2^64)).image l.job.key := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    have candidate := (List.mem_append.mp hn).elim id (l.job.repeated n)
    refine mem_image.mpr ⟨n,mem_range.mpr ?_,rfl⟩
    have bound : (req (l.job.key n)).2.val < 2^64 :=
      (req (l.job.key n)).2.isLt.trans_eq (by unfold NativeSampler.limit; decide)
    rw [(encoded n candidate).2] at bound
    exact lt_of_le_of_lt (Nat.le_add_left n base) bound
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))

theorem launch_passes (l : Launch J) (ok : l.Realizes test trace f width) :
    (passKeys test f l.job.keys).card ≤ l.lookup + l.memory * width := by
  change (passKeys test f l.run.job.keys).card ≤ _
  rw [reported_keys test trace f l.run (valid test trace f l ok)]
  have le := (List.toFinset_card_le _).trans_eq
    (List.length_map (as := l.run.found.filterMap id) (f := l.run.job.key))
  refine le.trans ((List.length_filterMap_le id l.found).trans ?_)
  rw [(NativeWorkSchedule.recorded_exact ok.1).1]
  have emitted := ok.2
  unfold Launch.lookup Launch.memory
  cases h : l.job.slot <;> rw [h] at emitted
  · simpa only [Nat.zero_mul,Nat.add_zero] using emitted.1.le
  · simpa only [Nat.one_mul,Nat.zero_add] using emitted.1

private theorem count_list (ls : List (Launch J))
    (runs : ∀ l ∈ ls, l.Realizes test trace f width) (enc : ∀ l ∈ ls, l.Encoded req) :
    let keys := ls.flatMap fun l => l.job.keys
    keys.toFinset.card ≤ distinctLimit (ls.map Launch.lookup).sum (ls.map Launch.memory).sum ∧
    (passKeys test f keys).card ≤ (ls.map Launch.lookup).sum + (ls.map Launch.memory).sum * width := by
  induction ls with
  | nil => simp [passKeys,distinctLimit]
  | cons l ls ih =>
    obtain ⟨distinct,passing⟩ := ih (fun k h => runs _ (List.mem_cons_of_mem _ h))
      (fun k h => enc _ (List.mem_cons_of_mem _ h))
    have one := launch_keys req l (enc _ (List.mem_cons_self ..))
    have found := launch_passes test trace f l (runs _ (List.mem_cons_self ..))
    have eq : l.lookup + l.memory = 1 := by
      unfold Launch.lookup Launch.memory
      cases l.job.slot <;> rfl
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,distinctLimit,List.toFinset_append]
    constructor
    · apply (card_union_le _ _).trans
      unfold distinctLimit at distinct
      omega
    · unfold passKeys at *
      rw [List.toFinset_append,filter_union]
      apply (card_union_le _ _).trans
      rw [Nat.add_mul]
      omega

variable (ask : Strategy J (Reply Draw)) (q : Nat)

theorem history_counts (h : History test trace f req ask q width lookups components programs) :
    (visits ask q f).card ≤ distinctLimit lookups programs ∧
    (passes ask q test f).card ≤ lookups + programs * width := by
  obtain ⟨ls,_,order,runs,enc,a,_,c⟩ := h
  obtain ⟨distinct,passing⟩ := count_list test trace f req ls runs enc
  have eq : visits ask q f = (ls.flatMap fun l => l.job.keys).toFinset := by
    ext i
    simp only [visits,List.mem_toFinset,order.mem_iff]
  have win : passes ask q test f = passKeys test f (ls.flatMap fun l => l.job.keys) := by
    ext i
    simp only [passes,passKeys,mem_filter,eq]
  rw [eq,win]
  exact ⟨distinct.trans (Nat.mul_le_mul_right _ (Nat.add_le_add a c)),
    passing.trans (Nat.add_le_add a (Nat.mul_le_mul_right _ c))⟩

theorem mean_keys [Fintype J]
    (hist : Histories test trace req ask q width lookups components programs) :
    (∑ g ∈ tables J space, (visits ask q g).card) ≤
      meanLimit width lookups programs * (tables J space).card := by
  have mult (s : Option Slot) : multiplier s ≤ 2^19 := by
    rcases s with _|(_|_)
    · decide
    · exact Nat.pow_le_pow_right (by decide) ((serial_lookups _).1.trans (by decide))
    · exact Nat.le_refl _
  have one (g : J → Answer space) :
      passingCost ask q test (fun _ => 1) g ≤ meanLimit width lookups programs := by
    apply (sum_le_sum (g := fun _ => 2^19) (fun i _ => (Nat.one_mul _).le.trans
      (mult (test i).slot))).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (history_counts test trace g req ask q (hist g)).2
  have count := budget ask q test live (fun _ => 1) _ one
  simpa only [sum_const,smul_eq_mul,Nat.mul_one] using count

#print axioms launch_keys
#print axioms launch_passes
#print axioms history_counts
#print axioms mean_keys
end Ledger.NativeAdaptiveOracle.WorkStops.CPU
end
