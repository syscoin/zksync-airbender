import NativeStreamAudit

/-!
SYSCOIN. Any passing memory candidate in an adaptive search may be used,
including one chosen after the last call. The trace for each new key may
depend on all earlier replies. Revisiting a key preserves its first test.
The theorem bounds this event alone in the shared uniform table model.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Selection
open QueryOracle FreshTrials NativeReceiptBudget NativeAttempts Finset
open NativeMemoryTrials (Draw space action agrees)
open NativeSampler.Memory (Trace)
open scoped Classical
attribute [local irreducible] draws hits space NativeSampler.limit Fintype.card

variable {J : Type} (mode : J → Bool) (trace : Log J → J → Trace)
    (ask : Strategy J (Reply Draw))

def wrongProduct (t : Trace) (x : Reply Draw) : Prop :=
  x.2.1 ≤ (NativeSampler.limit - 1) >>> 19 ∧ t.reads ≠ t.writes ∧ agrees t x.2.2

/-- Existential over all fresh memory trials. No first-success restriction. -/
def anyMatch : Log J → Prop
  | [] => False
  | (j,x)::h => anyMatch h ∨
      (answerAt j h = none ∧ mode j = true ∧ wrongProduct (trace h j) x)

/-- Recover the trace at the first use of a recorded key, ignoring repeats. -/
def firstTrace (j : J) : Log J → Trace
  | [] => trace [] j
  | (i,_)::h =>
    if j = i ∧ answerAt j h = none then trace h j else firstTrace j h

/-- The selected occurrence can be a reread. Table consistency ensures
the earlier trial had the same reply. Selection is otherwise unrestricted. -/
theorem selected {h : Log J} {j : J} {x : Reply Draw} {f : J → Reply Draw}
    (records : Procedure.records f h) (picked : (j,x) ∈ h) (mem : mode j = true)
    (win : wrongProduct (firstTrace trace j h) x) : anyMatch mode trace h := by
  induction h with
  | nil => contradiction
  | cons pair h ih =>
    obtain ⟨i,y⟩ := pair
    have valid : Procedure.records f h := fun p hp => records p (List.mem_cons_of_mem _ hp)
    rw [anyMatch]
    rw [firstTrace] at win
    split at win
    · next fresh =>
      obtain ⟨rfl,first⟩ := fresh
      have same : x = y := (records _ picked).symm.trans (records _ (List.mem_cons_self ..))
      exact .inr ⟨first,mem,same ▸ win⟩
    · next repeatKey =>
      left
      apply ih valid _ win
      rcases List.mem_cons.mp picked with id|prior
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj id
        cases seen : answerAt j h with
        | none => exact (repeatKey ⟨rfl,seen⟩).elim
        | some a =>
          have earlier := was_recorded seen
          have same : x = a := (records _ picked).symm.trans (valid _ earlier)
          exact same.symm ▸ earlier
      · exact prior

def plan (past : List (Reply Draw)) : Action space :=
  match route ask past with
  | none => .idle
  | some j => if mode j then action (trace (transcript ask past) j) else .idle

theorem step {past : List (Reply Draw)} {x : Reply Draw}
    (prior : ¬ anyMatch mode trace (transcript ask past)) (live : x ∈ draws space)
    (miss : x ∉ hits (plan mode trace ask past).choice) :
    ¬ anyMatch mode trace (transcript ask (x::past)) := by
  rw [transcript]
  cases eq : ask (transcript ask past) with
  | none => exact prior
  | some j =>
    intro found
    simp only [anyMatch] at found
    obtain ⟨fresh,mem,wrong⟩ := found.resolve_left prior
    rw [fresh,Option.getD_none] at wrong
    have which : plan mode trace ask past = action (trace (transcript ask past) j) := by
      simp only [plan,route,eq,fresh,mem,↓reduceIte]
    rw [which,NativeMemoryTrials.hit_iff _ _ live] at miss
    exact miss wrong

theorem fits (q b : Nat) (past : List (Reply Draw)) (room : q * program ≤ b) :
    Fits (fun h => (plan mode trace ask h).choice) q past b := by
  induction q generalizing b past with
  | zero => trivial
  | succ n ih =>
    have cost : price (plan mode trace ask past).choice ≤ program := by
      unfold plan
      split
      · exact Nat.zero_le _
      · split
        · exact (NativeMemoryTrials.charge _).2.le
        · exact Nat.zero_le _
    rw [Nat.succ_mul] at room
    rw [Fits]
    exact ⟨by omega,fun x _ _ => ih _ (x :: past) (by omega)⟩

def event (past : List (Reply Draw)) : Bool :=
  decide (anyMatch mode trace (transcript ask past))

theorem first_hit (q : Nat) (past : List (Reply Draw))
    (prior : ¬ anyMatch mode trace (transcript ask past)) :
    NativeAttempts.count (draws space) (event mode trace ask) q past ≤
      NativeSampler.affected (draws space) (fun h => hits (plan mode trace ask h).choice)
        q past := by
  induction q generalizing past with
  | zero => simp [NativeAttempts.count,NativeSampler.affected,event,prior]
  | succ n ih =>
    rw [NativeAttempts.count,NativeSampler.affected]
    apply sum_le_sum
    intro x hx
    split
    · exact count_le _ _ _ _
    · next miss => exact ih _ (step mode trace ask prior hx miss)

theorem tape (q : Nat) :
    NativeAttempts.count (draws space) (event mode trace ask) q [] * 2^209 ≤
      q * program * (draws space).card ^ q := by
  have bound := path_budget _ _ _ _ (fits mode trace ask q _ [] (Nat.le_refl _))
  refine le_trans ?_ bound
  apply Nat.mul_le_mul_right
  refine (first_hit mode trace ask q [] (by
    simp only [transcript,anyMatch,not_false_eq_true])).trans_eq ?_
  congr 1

variable [Fintype J]

theorem table_bound (q : Nat) (live : (draws space).Nonempty) :
    ((tables J space).filter fun f => anyMatch mode trace (Audit.calls ask q f)).card * 2^209 ≤
      q * program * (tables J space).card := by
  let j := pairing (route ask) q live
  let bad := fun f => anyMatch mode trace (Audit.calls ask q f)
  have eq : (j.pool.filter fun w => bad (j.implementation w)).card =
      (j.pool.filter fun w => event mode trace ask (j.tape w) = true).card := by
    apply congrArg Finset.card
    apply filter_congr
    intro w _
    simp only [event,bad,Audit.calls,decide_eq_true_eq]
    rw [show transcript ask (j.tape w) =
        Procedure.terminal ask (fun i => (w.1 i).val) q [] from from_table ask q live w]
    rfl
  have amount : (j.pool.filter fun w => bad (j.implementation w)).card * 2^209 ≤
      q * program * j.pool.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (card_pos.mpr live) (n := q))
    rw [eq,Nat.mul_right_comm, j.right, Nat.mul_right_comm, Nat.mul_right_comm _ j.pool.card]
    exact Nat.mul_le_mul_right _ (tape mode trace ask q)
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr j.live)
  rw [Nat.mul_right_comm,← j.left bad,Nat.mul_right_comm,Nat.mul_right_comm _ (tables J space).card]
  exact Nat.mul_le_mul_right _ amount

/-- Any adaptive selection from the logged trials is covered by the union.
This charges every step at the memory rate for this event only. Lookup
replies can inform later choices. Their own faults are outside this event. -/
theorem shared (req : J → Request) (unique : Function.Injective req) (q e : Nat) :
    (sharedBad req mode ask q e (anyMatch mode trace)).card * 2^209 ≤
      (q * program + overlapUnits q) * Fintype.card (Joint J e) := by
  let z : NativeSampler.DrawLayout.Digest := fun _ => ⟨0,by unfold NativeSampler.limit; decide⟩
  have live : (draws space).Nonempty := ⟨_,(reply true (fun _ => z,z,z)).property⟩
  exact switch_units req mode ask q e _ (table_bound mode trace ask q live)
    (rounded req ask q mode e unique)

/-- A deterministic budget of 2^19 total requests. This is an example,
not a bound on the work required to find a passing nonce. The one extra
unit pays for shared-stream overlap. -/
theorem example_cost :
    2^19 * program + overlapUnits (2^19) = SharedCharge.raw + 1 ∧
    SharedCharge.raw + 1 ≤ target := by decide +kernel

theorem example_bound (req : J → Request) (unique : Function.Injective req) (e : Nat) :
    (sharedBad req mode ask (2^19) e (anyMatch mode trace)).card * 2^140 ≤
      Fintype.card (Joint J e) :=
  to_140 (shared mode trace ask req unique (2^19) e)
    (example_cost.1.trans_le example_cost.2)

def chosen (pick : Log J → Option J) (h : Log J) : Prop :=
  ∃ j x, pick h = some j ∧ (j,x) ∈ h ∧ mode j = true ∧ wrongProduct (firstTrace trace j h) x

/-- The per-request rate below includes address overlap over this range of
total queries. A 64-bit nonce does not cap the number of seeds. -/
theorem per_request {q : Nat} (cap : q ≤ 2^64) :
    q * program + overlapUnits q ≤ q * 2^50 := by
  have rate : 5 * (5*q + 4) ≤ 3276801 * 2^47 := by omega
  have raw := Nat.mul_le_mul_left q rate
  rw [← Nat.mul_assoc q 3276801] at raw
  have roundedFee : overlapUnits q ≤ q * 3276801 := by
    unfold overlapUnits allowance
    omega
  have cost : program + 3276801 ≤ 2^50 := by decide +kernel
  exact (Nat.add_le_add_left roundedFee _).trans
    ((Nat.mul_add q program 3276801).symm.le.trans (Nat.mul_le_mul_left q cost))

/-- The final selection function sees the complete history and can pick
any recorded key. Charge a wrong match against its first, pre-answer trace.
This rate applies solely to the memory event in the uniform model. -/
theorem selected_bound (req : J → Request) (unique : Function.Injective req)
    (q e : Nat) (cap : q ≤ 2^64) (pick : Log J → Option J) :
    (sharedBad req mode ask q e (chosen mode trace pick)).card * 2^159 ≤
      q * Fintype.card (Joint J e) := by
  have incl : sharedBad req mode ask q e (chosen mode trace pick) ⊆
      sharedBad req mode ask q e (anyMatch mode trace) := by
    intro w hw
    obtain ⟨m,j,x,_,seen,mem,win⟩ := mem_filter.mp hw
    let y := fun i => observe (mode i) (req i) w.1 (w.2 i)
    have records := Procedure.recorded ask (fun i => (answers mode y i).val) q []
      (by simp [Procedure.records])
    exact mem_filter.mpr ⟨m,selected mode trace records seen mem win⟩
  have bound := (Nat.mul_le_mul_right (2^209) (card_le_card incl)).trans
    ((shared mode trace ask req unique q e).trans (Nat.mul_le_mul_right _ (per_request cap)))
  rw [show 209 = 159 + 50 by rfl,Nat.pow_add,← Nat.mul_assoc,Nat.mul_right_comm q] at bound
  exact Nat.le_of_mul_le_mul_right bound (by decide)

#print axioms selected
#print axioms per_request
#print axioms selected_bound
#print axioms step
#print axioms fits
#print axioms first_hit
#print axioms tape
#print axioms table_bound
#print axioms shared
#print axioms example_cost
#print axioms example_bound
end Ledger.NativeAdaptiveOracle.Blocks.Selection
end
