import NativeWorkFixed

/-!
A finite first-pass search tests how much room the old flat ledger
needs. Its average can be bracketed without a geometric series. These
inequalities describe the meter, never a lower bound on error.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops
open Finset QueryOracle QueryOracle.History FreshTrials NativeAttempts
open NativeMemoryTrials (Draw space)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J : Type} [Fintype J] (test : J → Action space) (q : Nat)

/-- A finite enumeration of distinct candidates. Its order is immaterial. -/
def fresh : Strategy J (Reply Draw) := fun h =>
  if a : ∃ i, i ∉ h.map Prod.fst then some a.choose else none

private def done (h : Past J (Reply Draw)) :=
  ∃ p ∈ h, Blocks.Probe.reveal (test p.1) p.2 ≠ none

private def size (h : Past J (Reply Draw)) := (h.map Prod.fst).toFinset.card

private theorem stopped (enough : 2^19 ≤ Fintype.card J) (f : J → Answer space)
    (h : Past J (Reply Draw)) (fuel : 2^19 ≤ size h + q) :
    let last := Procedure.terminal (untilPass fresh test) (fun i => (f i).val) q h
    done test last ∨ 2^19 ≤ size last := by
  induction q generalizing h with
  | zero =>
    exact .inr (by simpa only [Procedure.terminal,Nat.add_zero] using fuel)
  | succ q ih =>
    by_cases ok : done test h
    · have halt : untilPass fresh test h = none := ite_eq_left ok
      simpa only [Procedure.terminal,halt] using Or.inl (b := 2^19 ≤ size h) ok
    have step : untilPass fresh test h = fresh h := ite_eq_right ok
    dsimp only
    rw [Procedure.terminal,step,fresh]
    by_cases a : ∃ i, i ∉ h.map Prod.fst
    · rw [dite_eq_left a]
      apply ih
      have ne : a.choose ∉ (h.map Prod.fst).toFinset :=
        fun m => a.choose_spec (List.mem_toFinset.mp m)
      unfold size at *
      rw [List.map_cons,List.toFinset_cons,card_insert_of_notMem ne]
      omega
    · rw [dite_eq_right a]
      have all : (h.map Prod.fst).toFinset = univ := by
        ext i
        exact iff_of_true (List.mem_toFinset.mpr (Classical.byContradiction fun no => a ⟨i,no⟩))
          (mem_univ i)
      right
      simpa only [size,all,card_univ] using enough

theorem service (mem : ∀ i, (test i).slot = some .memory)
    (enough : 2^19 ≤ Fintype.card J) (fuel : 2^19 ≤ q) (f : J → Answer space) :
    2^19 ≤ attempts (untilPass fresh test) q test f +
      successes (untilPass fresh test) q test f * 2^19 := by
  let ask := untilPass fresh test
  have h : done test (Audit.calls ask q f) ∨ 2^19 ≤ size (Audit.calls ask q f) :=
    stopped test q enough f [] (by simpa [size] using fuel)
  rcases h with ⟨⟨i,x⟩,inLog,revealed⟩ | many
  · have actual := Procedure.recorded ask (fun i => (f i).val) q [] (by simp [Procedure.records])
    have eq : (f i).val = x := actual _ inLog
    have win : i ∈ passes ask q test f := by
      apply (passes_iff_reveal _ _ _ _ _ (by rw [mem]; exact nofun)).mpr
      refine ⟨List.mem_toFinset.mpr (List.mem_map_of_mem inLog),?_⟩
      rw [eq]
      exact revealed
    have pos : 0 < successes ask q test f :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨win,mem i⟩⟩
    exact (Nat.le_mul_of_pos_left _ pos).trans (Nat.le_add_left _ _)
  · apply le_trans _ (Nat.le_add_right _ _)
    simpa only [attempts,memoryKeys,mem,filter_true,visits,size,ask] using many

/-- Even one first-pass memory job cannot be substituted for a single
credited memory slot in the maximum scheduled subtotal. The search
can always issue at least 2^19 distinct probes unless work passes first.
The upper bound uses the original meter on exactly the same search. -/
theorem single_bracket (mem : ∀ i, (test i).slot = some .memory)
    (enough : 2^19 ≤ Fintype.card J) (fuel : 2^19 ≤ q) :
    let T := tables J space
    let bill := ∑ f ∈ T, Meter.cost test (Audit.calls (untilPass fresh test) q f)
    SharedCharge.raw * T.card ≤ 2 * bill ∧ bill ≤ SharedCharge.raw * T.card ∧
      target * T.card < (subtotal - program) * T.card + bill := by
  let ask := untilPass fresh test
  let T := tables J space
  let bill := ∑ f ∈ T, Meter.cost test (Audit.calls ask q f)
  have per (f : J → Answer space) : SharedCharge.raw ≤
      attempts ask q test f * program + successes ask q test f * SharedCharge.raw := by
    have h := Nat.mul_le_mul_right program (service test q mem enough fuel f)
    rw [Nat.add_mul,Nat.mul_assoc (successes _ _ _ _),Nat.mul_comm (2^19) program,
      SharedCharge.scale] at h
    exact h
  have lower : SharedCharge.raw * T.card ≤ 2 * bill := by
    have h := sum_le_sum (s := T) (fun f _ => per f)
    rw [sum_const,smul_eq_mul,Nat.mul_comm T.card,sum_add_distrib,← memory_balance,← two_mul] at h
    exact h.trans (Nat.mul_le_mul_left 2 (sum_le_sum fun f _ => memory_le ask q test f))
  refine ⟨lower,single_memory fresh q test mem,?_⟩
  have slack : 2 * target < 2 * (subtotal - program) + SharedCharge.raw := by decide +kernel
  have strict := Nat.mul_lt_mul_of_pos_right slack (card_pos.mpr (have_table J live))
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at strict
  change target * T.card < (subtotal - program) * T.card + bill
  change 2 * (target * T.card) < 2 * ((subtotal - program) * T.card) + SharedCharge.raw * T.card at strict
  omega

#print axioms service
#print axioms single_bracket
end Ledger.NativeAdaptiveOracle.WorkStops
end
