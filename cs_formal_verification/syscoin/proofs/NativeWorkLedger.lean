import NativeWorkParallel
import NativeWorkPlan

/-!
A separate job may have started on each history. Sum the actual worker
reports on that history, retaining unsuccessful probes in the full log.
No fixed assignment of keys to workers across different tables is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops
open Finset QueryOracle NativeAttempts FreshTrials NativeSampler NativeWorkSchedule
open NativeMemoryTrials (Draw space)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

/-- Rechecks are restricted to the same keys by Meter.Job.repeated.
A verification of a previously unseen key needs its own job. -/
structure Run (J : Type) where
  job : Meter.Job J
  found : List (Option Nat)
  place : Place

def Run.total {J : Type} (r : Run J) := (r.found.filterMap id).length * r.place.work

variable {J : Type} (test : J → Action space) (trace : J → Memory.Trace) (f : J → Answer space)

def okAt (i : J) : Bool := decide (f i ∈ passing (test i).slot)

def Run.Valid (r : Run J) : Prop :=
  Recorded (okAt test f ∘ r.job.key) r.job.prefixes r.found ∧
    ∀ n ∈ NativeWorkSchedule.candidates r.job.prefixes, r.place.covers (test (r.job.key n)) (trace (r.job.key n))

def passKeys (xs : List J) := xs.toFinset.filter fun i => f i ∈ passing (test i).slot

/-- Exact as a set even when several visits or workers name the same key. -/
theorem reported_keys (r : Run J) (ok : r.Valid test trace f) :
    passKeys test f r.job.keys = ((r.found.filterMap id).map r.job.key).toFinset := by
  rw [(recorded_exact ok.1).2]
  ext i
  simp only [passKeys,mem_filter,List.mem_toFinset,Meter.Job.keys,requests,List.mem_map,
    List.mem_append,List.mem_filter,Function.comp_apply,okAt,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨n,hn,rfl⟩,yes⟩
    exact ⟨n,⟨hn.elim id (r.job.repeated n),yes⟩,rfl⟩
  · rintro ⟨n,⟨hn,yes⟩,rfl⟩
    exact ⟨⟨n,.inl hn,rfl⟩,yes⟩

def fullPrice (i : J) := rate (test i) (trace i) * multiplier (test i).slot

theorem run_le (r : Run J) (ok : r.Valid test trace f) :
    (∑ i ∈ passKeys test f r.job.keys, fullPrice test trace i) ≤ r.total := by
  have bound (i) (h : i ∈ passKeys test f r.job.keys) :
      fullPrice test trace i ≤ r.place.work := by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp h).1)
    exact fits (ok.2 _ ((List.mem_append.mp hn).elim id (r.job.repeated n)))
  apply (sum_le_sum bound).trans
  rw [sum_const,smul_eq_mul,reported_keys test trace f r ok,Run.total]
  apply Nat.mul_le_mul_right
  exact (List.toFinset_card_le _).trans_eq (List.length_map ..)

theorem runs_le (rs : List (Run J)) (ok : ∀ r ∈ rs, r.Valid test trace f) :
    (∑ i ∈ passKeys test f (rs.flatMap fun r => r.job.keys), fullPrice test trace i) ≤
      (rs.map Run.total).sum := by
  induction rs with
  | nil => simp [passKeys]
  | cons r rs ih =>
    have tail := ih (fun s h => ok _ (List.mem_cons_of_mem r h))
    have head := run_le test trace f r (ok _ (List.mem_cons_self ..))
    rw [List.flatMap_cons,List.map_cons,List.sum_cons]
    have union (xs ys : List J) :
        passKeys test f (xs ++ ys) = passKeys test f xs ∪ passKeys test f ys := by
      ext i
      simp only [passKeys,mem_filter,List.mem_toFinset,List.mem_append,mem_union,or_and_right]
    rw [union]
    exact (Nat.le_add_right _ _).trans (sum_union_inter.le.trans (Nat.add_le_add head tail))

variable (ask : Strategy J (Reply Draw)) (q : Nat)

/-- Explicit stop and exact permutation preclude dropping an unfinished
suffix or substituting the retained worker's probes for all CPU probes. -/
def Complete (rs : List (Run J)) : Prop :=
  ask (Audit.calls ask q f) = none ∧
    ((Audit.calls ask q f).map Prod.fst).Perm (rs.flatMap fun r => r.job.keys) ∧
    ∀ r ∈ rs, r.Valid test trace f

theorem complete_bill (rs : List (Run J)) (ok : Complete test trace f ask q rs) :
    passingCost ask q test (fun i => rate (test i) (trace i)) f ≤ (rs.map Run.total).sum := by
  have eq : ((Audit.calls ask q f).map Prod.fst).toFinset =
      (rs.flatMap fun r => r.job.keys).toFinset := by
    ext i
    simp only [List.mem_toFinset,ok.2.1.mem_iff]
  have same : passes ask q test f = passKeys test f (rs.flatMap fun r => r.job.keys) := by
    unfold passes visits passKeys
    ext i
    simp only [mem_filter,eq]
  rw [passingCost,same]
  exact runs_le test trace f rs ok.2.2

/-- A complete ledger on every table discharges the average work term. -/
theorem ledger_unchecked [Fintype J] (b : Nat)
    (logs : ∀ g : J → Answer space, ∃ rs, Complete test trace g ask q rs ∧
      (rs.map Run.total).sum ≤ b) :
    ((tables J space).filter fun g => ¬ Audit.checkedRows test (Audit.calls ask q g)).card *
      2^209 ≤ b * (tables J space).card := by
  apply (Blocks.units_by ask q test live (fun i => rate (test i) (trace i))
    (fun i => priced (test i) (trace i))).trans
  apply budget ask q test live
  intro g
  obtain ⟨rs,ok,le⟩ := logs g
  exact (complete_bill test trace g ask q rs ok).trans le

#print axioms reported_keys
#print axioms run_le
#print axioms runs_le
#print axioms complete_bill
#print axioms ledger_unchecked
end Ledger.NativeAdaptiveOracle.WorkStops
end
