import NativeWorkFirstCached
import NativeWorkAppDenseWorkGate

/-!
Charge compatible first corrections on a single shared experiment.
Choose the list of possible controller inputs before sampling. The
selection, submitted proof and stopping decision can depend on the
entire sampled pair. The direct work comparison is paid once across
the union. This uses an independent uniform table outside the two
work domains. It is a classical score for the restricted model only.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstJoint
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Words)
open Blocks.WorkQuantum.Bounded.Poly (avg)
open DenseFirstPopulation (Receipt event bucket label)
open Finset
open scoped Classical
attribute [local irreducible] Fintype.card Blake.hashes Statement.hash DenseWhir.replay
attribute [local irreducible] DenseFirstCached.offer DenseWorkerCharge.losses

variable {m : Nat}

structure Source where
  jobs : Masks.Jobs
  policy : DenseContest.Policy
  view : View
  external : Words
  top : view.tops.length = 8
  width : external.length = 42

def Source.caller (a : Source) :=
  DenseFirstCached.offer (DenseAffineBase.leaves a.jobs) a.jobs
    (DenseBaseComplete.view (DenseSerialFFT.columns a.jobs) a.view) a.external a.policy

def risk (m : Nat) (a : Source) := DenseWorkerCharge.losses m a.caller

theorem each (a : Source) (room : 192 ≤ m+10) :
    (risk m a).card * 2^256 ≤ (729 * 2^64 + 1485) * Fintype.card (Blocks.Table m) := by
  have space :
      (DenseBaseComplete.view (DenseSerialFFT.columns a.jobs) a.view).tops.length +
        a.external.length + 128 ≤ m+10 := by
    change a.view.tops.length + a.external.length + 128 ≤ _
    rw [a.top,a.width]
    omega
  obtain ⟨ok,cuts,b⟩ := DenseFirstCached.offerSpec (f := DenseAffineBase.leaves a.jobs)
    a.jobs a.policy (DenseGather.width _) a.width space room
  exact DenseFirstCached.price ok cuts b

def combined (m : Nat) (as : List Source) : Finset (Blocks.Table m) :=
  as.foldr (fun a acc => risk m a ∪ acc) ∅

theorem covers (as : List Source) {a : Source} (mem : a ∈ as) :
    risk m a ⊆ combined m as := by
  induction as with
  | nil => contradiction
  | cons h t ih =>
    rw [combined,List.foldr_cons]
    rcases List.mem_cons.mp mem with eq|later
    · subst h
      exact subset_union_left
    · exact (ih later).trans subset_union_right

theorem combined_bound (as : List Source) (room : 192 ≤ m+10) :
    (combined m as).card * 2^256 ≤
      as.length * (729 * 2^64 + 1485) * Fintype.card (Blocks.Table m) := by
  induction as with
  | nil => simp [combined]
  | cons a t ih =>
    change (risk m a ∪ combined m t).card * 2^256 ≤ _
    refine (Nat.mul_le_mul_right _ (card_union_le ..)).trans ?_
    rw [Nat.add_mul,List.length_cons,Nat.succ_mul,Nat.add_mul,Nat.add_comm]
    exact Nat.add_le_add ih (each a room)

attribute [local instance 2000] instFintypeProd
open Blocks.WorkQuantum.BlockStar (Family AtKey Message)
local instance atKeyFinite (m : Message) : Fintype (AtKey m) :=
  @Subtype.fintype (Blocks.ReceiptPort.Cell → Blocks.ReceiptPort.Cell)
    (fun p => Function.Bijective p ∧ (Blocks.WorkQuantum.BlockStar.Repeated m →
      ∀ x, Blocks.WorkQuantum.BlockStar.InRows (p x) ↔ Blocks.WorkQuantum.BlockStar.InRows x))
    (fun _ => Classical.propDecidable _) inferInstance

local instance familyFinite : Fintype Family := @Pi.instFintype Message AtKey _ _ atKeyFinite


abbrev Population (m : Nat) := Family × Blocks.Table m

def sample (x : Population m) : Blocks.Table m :=
  DenseWorkGate.replace x.2 (Blocks.WorkQuantum.BlockStar.answer x.1)

def chance (P : Population m → Prop) : ℚ :=
  avg (fun x => if P x then (1 : ℚ) else 0)

/-- Only the dominating event needs to be a function of the table.
The observed event can use the whole pair of underlying objects. -/
theorem transfer (b : Finset (Blocks.Table m)) (P : Population m → Prop)
    (covered : ∀ x, P x → sample x ∈ b) (c : Nat)
    (paid : b.card * 2^256 ≤ c * Fintype.card (Blocks.Table m)) :
    chance P ≤ ((c : ℚ) + 2) / 2^256 := by
  let f : Blocks.Table m → ℚ := fun t => if t ∈ b then 1 else 0
  have price := DenseWorkGate.experiment f (by intro t; unfold f; split <;> norm_num)
  have pos : (0 : ℚ) < Fintype.card (Blocks.Table m) := by
    let _ : Nonempty (Blocks.Table m) := ⟨Blocks.pin m Statement.hash⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have avg_eq : avg f = (b.card : ℚ) / Fintype.card (Blocks.Table m) := by
    simp [avg,f]
  have direct : avg f ≤ (c : ℚ) / 2^256 := by
    rw [avg_eq,div_le_div_iff₀ pos (by positivity)]
    exact_mod_cast paid
  have mono : chance P ≤ avg (fun x => f (sample x)) := by
    unfold chance avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro x _
    by_cases h : P x
    · simp [f,h,covered x h]
    · simp [f,h]
      split <;> norm_num
  rw [add_div]
  have le : avg (fun x => f (sample x)) - avg f ≤ 2 / (2:ℚ)^256 :=
    (abs_le.mp price).2
  exact mono.trans (by linarith)

abbrev Selection (m : Nat) := Population m → Option (Source × Receipt)

def clearing (pick : Selection m) (x : Population m) :=
  ∃ a r, pick x = some (a,r) ∧ DenseKeptTransfer.clears r.session a.jobs

def priced (as : List Source) (pick : Selection m) (x : Population m) :=
  ∃ a r, pick x = some (a,r) ∧ DenseKeptTransfer.clears r.session a.jobs ∧
    a ∈ as ∧ label a.jobs a.caller (sample x) r = .sample

def exceptional (as : List Source) (pick : Selection m) (x : Population m) :=
  ∃ a r, pick x = some (a,r) ∧ DenseKeptTransfer.clears r.session a.jobs ∧
    (a ∉ as ∨ label a.jobs a.caller (sample x) r ≠ .sample)

theorem split (as : List Source) (pick : Selection m) :
    chance (clearing pick) =
      chance (exceptional as pick) + chance (priced as pick) := by
  unfold chance avg
  rw [← add_div,← sum_add_distrib]
  refine congrArg (fun q : ℚ => q / (Fintype.card (Population m) : ℚ)) ?_
  apply sum_congr rfl
  intro x _
  by_cases a : clearing pick x
  · obtain ⟨s,r,e,h⟩ := a
    simp only [clearing,exceptional,priced,e,Option.some.injEq,Prod.mk.injEq]
    simp only [and_assoc]
    by_cases l : s ∈ as <;> by_cases k : label s.jobs s.caller (sample x) r = .sample <;>
      simp [l,k]
  · have off : ¬ exceptional as pick x :=
      fun ⟨s,r,e,h,_⟩ => a ⟨s,r,e,h⟩
    have miss : ¬ priced as pick x :=
      fun ⟨s,r,e,h,_⟩ => a ⟨s,r,e,h⟩
    simp [a,off,miss]

theorem in_union (as : List Source) (pick : Selection m) (x : Population m)
    (yes : priced as pick x) : sample x ∈ combined m as := by
  obtain ⟨a,r,_,clear,mem,tag⟩ := yes
  apply covers as mem
  apply DenseFirstPopulation.sample_sub a.jobs a.caller (fun _ => some r)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,r,rfl,clear⟩,congrArg some tag⟩

theorem one_experiment (as : List Source) (pick : Selection m) (room : 192 ≤ m+10) :
    chance (priced as pick) ≤ ((as.length : ℚ) * (729 * 2^64 + 1485) + 2) / 2^256 := by
  have h := transfer _ _ (in_union as pick) _ (combined_bound as room)
  norm_num at h ⊢
  exact h

/-- For up to 4095 predeclared sources, one unit suffices for all
repeat charges and the single work-family comparison combined.
The main sampler cost remains separate from other protocol terms. -/
def units (n : Nat) := n * 729 * 2^17 + 1

theorem rounds_up (n : Nat) (small : n ≤ 4095) :
    ((n : ℚ) * (729 * 2^64 + 1485) + 2) / 2^256 ≤ (units n : ℚ) / 2^209 := by
  have count : n * (729 * 2^64 + 1485) + 2 ≤ units n * 2^47 := by
    unfold units
    omega
  have h : (n : ℚ) * (729 * 2^64 + 1485) + 2 ≤ (units n : ℚ) * 2^47 := by
    exact_mod_cast count
  rw [show (256 : Nat) = 47 + 209 by rfl, pow_add,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr h) (by positivity)

theorem with_remainder (as : List Source) (pick : Selection m)
    (room : 192 ≤ m+10) (small : as.length ≤ 4095) :
    chance (clearing pick) ≤ chance (exceptional as pick) + (units as.length : ℚ) / 2^209 := by
  rw [split as pick]
  exact add_le_add_right ((one_experiment as pick room).trans (rounds_up _ small)) _

theorem one_source (a : Source) (pick : Selection m) (room : 192 ≤ m+10) :
    chance (priced [a] pick) ≤ 95551489 / 2^209 := by
  have h := (one_experiment [a] pick room).trans (rounds_up _ (by simp))
  norm_num [units] at h ⊢
  exact h

theorem full_list (as : List Source) (pick : Selection m) (room : 192 ≤ m+10)
    (small : as.length ≤ 4095) :
    chance (priced as pick) ≤ 391283343361 / 2^209 := by
  refine ((one_experiment as pick room).trans (rounds_up _ small)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have le : units as.length ≤ 391283343361 := by unfold units; omega
  exact_mod_cast le

#print axioms each
#print axioms covers
#print axioms combined_bound
#print axioms transfer
#print axioms split
#print axioms in_union
#print axioms one_experiment
#print axioms rounds_up
#print axioms with_remainder
#print axioms one_source
#print axioms full_list

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstJoint
end
