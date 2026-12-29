import NativeAdaptiveOracle

/-!
SYSCOIN. Recover the fresh trial budget from complete table histories.
The terminal log includes every request, even when the strategy later
abandons a candidate. Charge the exact layout price on the first visit
to each key. Repeated calls still take steps. No event, success or final
selection is inspected in deciding whether to pay for the next request.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Meter
open Finset QueryOracle QueryOracle.History NativeAttempts FreshTrials
open scoped Classical
attribute [local irreducible] draws hits

variable {J M : Type} [DecidableEq J] {D : Finset M}
    (ask : Strategy J (Reply M)) (test : J → Action D)

/-- A sum over distinct keys, not just the keys retained in the proof. -/
def cost (h : Past J (Reply M)) : Nat :=
  ∑ i ∈ (h.map Prod.fst).toFinset, price (test i).choice

def debit (h : Past J (Reply M)) (i : J) : Nat :=
  if i ∈ h.map Prod.fst then 0 else price (test i).choice

theorem cons (h : Past J (Reply M)) (i : J) (x : Reply M) :
    cost test ((i,x) :: h) = cost test h + debit test h i := by
  unfold cost debit
  rw [List.map_cons,List.toFinset_cons]
  by_cases seen : i ∈ h.map Prod.fst
  · rw [ite_eq_left seen,Nat.add_zero,insert_eq_of_mem (List.mem_toFinset.mpr seen)]
  · rw [ite_eq_right seen,sum_insert (by simpa only [List.mem_toFinset] using seen),Nat.add_comm]

private theorem unseen {A : Type} (i : J) (h : Past J A) :
    answerAt i h = none ↔ i ∉ h.map Prod.fst := by
  induction h with
  | nil => simp [answerAt]
  | cons y h ih =>
    obtain ⟨j,x⟩ := y
    by_cases hi : i = j <;> simp [answerAt,hi,ih]

/-- The increment is determined before the next answer, even on a hit. -/
theorem step_cost (h : List (Reply M)) (x : Reply M) :
    cost test (transcript ask (x :: h)) =
      cost test (transcript ask h) + price (billed ask test h).choice := by
  cases a : ask (transcript ask h) with
  | none => simp [transcript,billed,route,a,Action.choice,price]
  | some i =>
    simp only [transcript,billed,route,a,cons,debit,unseen]
    by_cases hi : i ∈ (transcript ask h).map Prod.fst <;>
      simp [hi,Action.choice,price]

/-- A single cap on all complete logs implies the online budget on
every clean prefix. Inverting the adaptive permutation realizes every
valid tape, including a tape whose next answer is the first hit. -/
theorem fits {q cap : Nat} (live : (draws D).Nonempty)
    (bounded : ∀ f : J → Answer D,
      cost test (Procedure.terminal ask (fun i => (f i).val) q []) ≤ cap) :
    Fits (fun h => (billed ask test h).choice) q [] cap := by
  obtain ⟨x,hx⟩ := live
  have go (n : Nat) (h : List (Reply M))
      (all : ∀ t : Pads (Answer D) n,
        cost test (transcript ask (emit D n t h)) ≤ cap) :
      cost test (transcript ask h) ≤ cap ∧
        Fits (fun p => (billed ask test p).choice) n h (cap - cost test (transcript ask h)) := by
    induction n generalizing h with
    | zero => exact ⟨all (),trivial⟩
    | succ n ih =>
      have next (y : Reply M) (hy : y ∈ draws D) :=
        ih (y :: h) (fun t => all (⟨y,hy⟩,t))
      have paid := (next x hx).1
      rw [step_cost] at paid
      rw [Fits]
      refine ⟨by omega,by omega,?_⟩
      intro y hy _
      have ok := (next y hy).2
      rw [step_cost,← Nat.sub_sub] at ok
      exact ok
  have start (t : Pads (Answer D) q) :
      cost test (transcript ask (emit D q t [])) ≤ cap := by
    let e := rotate D (route ask) q []
    let w := e.symm (fun _ => ⟨x,hx⟩,t)
    have back : rotate D (route ask) q [] (w.1,w.2) = (fun _ => ⟨x,hx⟩,t) :=
      e.apply_symm_apply _
    have actual := exact_run ask q w.1 w.1 w.2 [] (fun _ => rfl)
    rw [back] at actual
    rw [actual]
    exact bounded w.1
  simpa only [transcript,cost,List.map_nil,List.toFinset_nil,sum_empty,Nat.sub_zero] using
    (go q [] start).2

/-- A reference strategy which stops before an unfunded first visit.
It never consults the reply to decide whether to stop. -/
def guard (cap : Nat) : Strategy J (Reply M) := fun h =>
  match ask h with
  | none => none
  | some i => if cost test h + debit test h i ≤ cap then some i else none

variable (f : J → Reply M)

theorem monotone (n : Nat) (h : Past J (Reply M)) :
    cost test h ≤ cost test (Procedure.terminal ask f n h) := by
  induction n generalizing h with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases a : ask h with
    | none => rw [Procedure.terminal,a]
    | some i =>
      rw [Procedure.terminal,a]
      apply Nat.le_trans _ (ih ((i,f i) :: h))
      rw [cons]
      exact Nat.le_add_right _ _

theorem guarded {cap : Nat} (n : Nat) (h : Past J (Reply M)) (start : cost test h ≤ cap) :
    cost test (Procedure.terminal (guard ask test cap) f n h) ≤ cap := by
  induction n generalizing h with
  | zero => exact start
  | succ n ih =>
    cases a : ask h with
    | none => simpa only [Procedure.terminal,guard,a] using start
    | some i =>
      by_cases ok : cost test h + debit test h i ≤ cap
      · simp only [Procedure.terminal,guard,a,ite_eq_left ok]
        exact ih _ (by rw [cons]; exact ok)
      · simpa only [Procedure.terminal,guard,a,ite_eq_right ok] using start

/-- No change to a funded history. In particular, the reference guard
does not select a successful subtrace of an over-budget run. -/
theorem unchanged {cap : Nat} (n : Nat) (h : Past J (Reply M))
    (ok : cost test (Procedure.terminal ask f n h) ≤ cap) :
    Procedure.terminal (guard ask test cap) f n h = Procedure.terminal ask f n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    cases a : ask h with
    | none => simp only [Procedure.terminal,guard,a]
    | some i =>
      simp only [Procedure.terminal,a] at ok
      have pay := (monotone ask test f n ((i,f i) :: h)).trans ok
      rw [cons] at pay
      simp only [Procedure.terminal,guard,a,ite_eq_left pay]
      exact ih _ ok

#print axioms cons
#print axioms step_cost
#print axioms fits
#print axioms monotone
#print axioms guarded
#print axioms unchanged
end Ledger.NativeAdaptiveOracle.Meter
end
