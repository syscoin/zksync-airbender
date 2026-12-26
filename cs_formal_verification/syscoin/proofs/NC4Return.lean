import NC4Sticky
import NC4ManyWire

/-!
SYSCOIN. Relate an ordinary returned pair of values to one complete modeled
replay. No evidence trace is passed into the checker. Native counters may be
represented by a wrapping word. Keep that case distinct from exact arithmetic.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NC4.Sidecar.Cursor
open Setup

variable {R : Type}

def project (enc : Bool) (r : Receipt R) : R × Words :=
  (r.answer, if enc then r.retained else [])

def result (count : Nat → Nat) (t : Cache) (enc : Bool) (bad : Word → Word)
    (p : Plan R) (ws : Words) : Option (R × Words) := do
  let (answer,s) ← execute t enc bad p (init ws)
  if s.input.isEmpty && decide (count s.expanded ≤ maxWords) then
    some (answer,s.retained)
  else none

theorem result_run (count : Nat → Nat) (t : Cache) (enc : Bool)
    (bad : Word → Word) (p : Plan R) (ws : Words) :
    result count t enc bad p ws = (run t enc p ws).bind fun r =>
      if r.rest = [] ∧ count r.expanded ≤ maxWords then some (project enc r) else none := by
  rw [result,execute_exact,expected,init]
  simp only [↓reduceIte]
  cases e : run t enc p ws with
  | none => rfl
  | some r =>
    simp [appended,project, List.isEmpty_iff]

theorem exact_result (t : Cache) (enc : Bool) (bad : Word → Word) (p : Plan R) (ws : Words) :
    result id t enc bad p ws = (replay t enc p ws).map (project enc) := by
  rw [result_run,replay]
  cases e : run t enc p ws with
  | none => rfl
  | some r =>
    by_cases ok : r.rest = [] ∧ r.expanded ≤ maxWords <;> simp [ok]

/-- Size of a sequence of return values. The cost of misses is zero.
No inference about a bound on calls from a bound on retained data is used. -/
theorem event_bound (es : List Event) :
    (es.map Event.cost).sum ≤ 8 * es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have small : e.cost ≤ 8 := by
      cases e with
      | cached q d => cases d <;> simp [Event.cost]
      | _ => simp [Event.cost]
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

variable {t : Cache} {p : Plan R} {enc : Bool} {ws : Words}

theorem fits {bits : Nat} (platform : 32 ≤ bits) {r : Receipt R}
    (bound : r.events.length < 536870912) : r.expanded < 2^bits := by
  have ev := event_bound r.events
  have low : 2^32 ≤ 2^bits := Nat.pow_le_pow_right (by decide) platform
  unfold Receipt.expanded
  omega

/-- For a fixed interaction, the bound is needed only for returns with a
valid flag and empty input. It is automatic for a failed or truncated walk.
The production control flow still owes a bound on reachable operations. -/
theorem machine_result (bits : Nat) (platform : 32 ≤ bits) (bad : Word → Word)
    (steps : ∀ r, run t enc p ws = some r → r.rest = [] → r.events.length < 536870912) :
    result (· % (2^bits)) t enc bad p ws = (replay t enc p ws).map (project enc) := by
  rw [← exact_result _ _ bad, result_run, result_run]
  cases h : run t enc p ws with
  | none => rfl
  | some r =>
    by_cases last : r.rest = []
    · simp [Nat.mod_eq_of_lt (fits platform (steps r h last))]
    · simp [last]

theorem no_recovery (bad : Word → Word) (s : State) (flag : s.valid = false) :
    execute t enc bad p s = none := by
  simp [execute_exact,expected,flag]

def readWire (count : Nat → Nat) (t : Cache) (bad : Word → Word)
    (p : Plan R) (bs : Wire.Bytes) : Option R :=
  if bs.length < 9 ∨ Wire.limit < bs.length then none else
  if bs.take 4 ≠ Wire.header then none else do
    let ws ← Sparse.ManyPilot.decode (bs.drop 4)
    let pair ← result count t false bad p ws
    some pair.1

theorem wire_eq (t : Cache) (bad : Word → Word) (p : Plan R) (bs : Wire.Bytes) :
    readWire id t bad p bs = (Wire.verify t p bs).map Receipt.answer := by
  rw [readWire, ← Sparse.ManyPilot.verify_exact,Sparse.ManyPilot.verify]
  split
  · rfl
  split
  · rfl
  cases h : Sparse.ManyPilot.decode (bs.drop 4) with
  | none => rfl
  | some ws =>
    simp [exact_result]
    cases h : replay t false p ws <;> rfl

#print axioms result_run
#print axioms exact_result
#print axioms event_bound
#print axioms fits
#print axioms machine_result
#print axioms no_recovery
#print axioms wire_eq
end NC4.Sidecar.Cursor
