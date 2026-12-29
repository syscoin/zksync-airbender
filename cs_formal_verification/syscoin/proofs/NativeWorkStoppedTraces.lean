import NativeWorkExecutionBridge

/-!
All table completions of a stopped cursor trace. Replaying the same
prefix needs equality only on the distinct keys already read. In
particular a probe consults an earlier reply for worker liveness and
cannot branch on an unseen coordinate. The reverse simulation argument
uses the stopped prefix itself, with a strict fuel check at each call.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge
open QueryOracle NativeAttempts FreshTrials NativeWorkSchedule Finset
open NativeMemoryTrials (space)
open Blocks (Log)
open Blocks.Concrete (Scenario Plan visible ask)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J K : Type} {s : Scenario J K} {width : Nat} {f g : J → Answer space}
  {plan : Plan J} {h : Log J} {xs : List (Cursor J)}

theorem previous_lane (a b : List Nat) (n : Nat) :
    ∀ i ∈ lane (a ++ n :: b).length a.length n, i ∈ candidates (a ++ n :: b) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  have lt : a.length < (a ++ n :: b).length := by simp
  refine mem_candidates.mpr ⟨a.length,lt,j,?_,rfl⟩
  simpa only [List.getElem_append_right (Nat.le_refl a.length),Nat.sub_self,List.getElem_cons_zero]
    using (List.mem_range.mp hj)

theorem step_agreement {c c' : Cursor J} {j : J} (step : Step s f c j c')
    (agree : ∀ i ∈ c.keys, g i = f i) : Step s g c j c' := by
  cases step with
  | recheck issued => exact .recheck issued
  | @probe d seed a b checks n live bind enc =>
    refine .probe ?_ bind enc
    unfold lastPass at live ⊢
    cases last : (lane (a ++ n :: b).length a.length n).getLast? with
    | none => rfl
    | some i =>
      obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp last
      have mem := previous_lane a b n i (by rw [eq]; simp)
      have same : g (d.key i) = f (d.key i) :=
        agree _ (List.mem_map.mpr ⟨i,List.mem_append_left checks mem,rfl⟩)
      rw [last] at live
      have hit : okAt s.test g (d.key i) = okAt s.test f (d.key i) := by
        simp only [okAt,same]
      simpa only [Option.filter,Function.comp_apply,hit] using live

theorem batch_agreement {ys : List (Cursor J)} {starts : List Start} {keys : List J}
    (run : Batch s width f xs starts keys ys)
    (agree : ∀ i ∈ xs.flatMap Cursor.keys, g i = f i) :
    Batch s width g xs starts keys ys := by
  induction run with
  | idle => exact .idle
  | @openJob xs ys ss ks d seed p shape _ ih =>
    have empty : candidates (List.replicate p 0) = [] := by
      rw [← List.length_eq_zero_iff,length_candidates,List.sum_replicate]
      simp
    apply Batch.openJob shape
    apply ih
    simpa only [List.flatMap_cons,Cursor.keys,Cursor.fresh,requests,empty,List.append_nil,
      List.map_nil,List.nil_append] using agree
  | @use pre post c c' j go =>
    apply Batch.use
    apply step_agreement go
    intro i hi
    exact agree i (List.mem_flatMap.mpr ⟨c,List.mem_append_right _ (List.mem_cons_self ..),hi⟩)
  | verify shape bind => exact .verify shape bind

theorem prefix_agreement (run : Prefix s width f plan h xs)
    (agree : ∀ i ∈ h.map Prod.fst, g i = f i) : Prefix s width g plan h xs := by
  induction run with
  | nil => exact .nil
  | @reply h xs ys j prior read batch ih =>
    have old : ∀ i ∈ h.map Prod.fst, g i = f i :=
      fun _ hi => agree _ (List.mem_cons_of_mem _ hi)
    have same := agree j (List.mem_cons_self ..)
    have keys := (prefix_exact s width f plan prior).2.1
    rw [← same]
    exact .reply (ih old) read (batch_agreement batch fun i hi => old i (keys.mem_iff.mpr hi))

private inductive ToStop (s : Scenario J K) (width : Nat) (f : J → Answer space)
    (plan : Plan J) : Log J → List (Cursor J) → Prop where
  | halt {h : Log J} {xs : List (Cursor J)} (endOfRun : ask s h = none) : ToStop s width f plan h xs
  | more {h : Log J} {xs : List (Cursor J)} {j : J} {ys : List (Cursor J)} (read : ask s h = some j) (fuel : h.length < s.fuel)
      (run : Batch s width f xs (plan (visible s h)) [j] ys)
      (rest : ToStop s width f plan ((j,(f j).val) :: h) ys) : ToStop s width f plan h xs

theorem of_stopped (run : Prefix s width f plan h xs)
    (short : h.length ≤ s.fuel) (halt : ask s h = none) : Simulates s width f plan := by
  have back : ToStop s width f plan h xs → ToStop s width f plan [] [] := by
    clear halt
    induction run with
    | nil => exact id
    | reply _ read batch ih =>
      intro rest
      rw [List.length_cons] at short
      exact ih (Nat.le_of_succ_le short) (.more read short batch rest)
  refine ⟨ToStop s width f plan,back (.halt halt),?_⟩
  intro k cs i _ inv askNow
  cases inv with
  | halt no => rw [no] at askNow; contradiction
  | more yes fuel run rest =>
    rw [yes,Option.some.injEq] at askNow
    subst i
    exact ⟨fuel,_,run,rest⟩

def trace (s : Scenario J K) (f : J → Answer space) := Audit.calls (ask s) s.fuel f

theorem stopped_iff : Simulates s width f plan ↔
    ask s (trace s f) = none ∧ ∃ xs, Prefix s width f plan (trace s f) xs := by
  constructor
  · intro sim
    obtain ⟨h,xs,run,le,halt⟩ := stopped s width f plan sim
    have same : trace s f = h := replay_stop s width f plan run le halt
    rw [same]
    exact ⟨halt,xs,run⟩
  · rintro ⟨halt,xs,run⟩
    exact of_stopped run (by
      simpa only [trace,Audit.calls,List.length_nil,Nat.add_zero] using
        Procedure.length_bound (ask s) (fun i => (f i).val) s.fuel []) halt

#print axioms previous_lane
#print axioms step_agreement
#print axioms batch_agreement
#print axioms prefix_agreement
#print axioms of_stopped
#print axioms stopped_iff
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge
end
