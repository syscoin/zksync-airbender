import NC4Stream

/-!
SYSCOIN. The native stream keeps a validity flag while a verifier can keep
reading after invalid input. This model checks the flag at return only.
Every proof is parametric in the caller. The arithmetic of the counter
is exact here. The final projection below treats machine width separately.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace NC4.Sidecar.Cursor
open Setup

structure State where
  input : Words
  retained : Words
  expanded : Nat
  valid : Bool

def init (ws : Words) : State := ⟨ws, [], 0, true⟩

/-- The exporter iterates over the *whole* implicit slice, even if an
earlier item failed to match or the input iterator is empty. -/
def compareAll : Words → Words → Bool → Bool × Words
  | [], xs, v => (v, xs)
  | _::ws, [], _ => compareAll ws [] false
  | w::ws, x::xs, v => compareAll ws xs (v && decide (x = w))

theorem compare_exact (ws xs : Words) (v : Bool) :
    (if (compareAll ws xs v).1 then some (compareAll ws xs v).2 else none) =
      if v then skip ws xs else none := by
  induction ws generalizing xs v with
  | nil => cases v <;> rfl
  | cons w ws ih =>
    cases xs with
    | nil => rw [compareAll,ih,skip]; cases v <;> rfl
    | cons x xs =>
      rw [compareAll,ih,skip]
      cases v <;> by_cases eq : x = w <;> simp [eq]

def ignored (enc : Bool) (ws : Words) (s : State) : State :=
  let out := if enc then compareAll ws s.input s.valid else (s.valid,s.input)
  ⟨out.2,s.retained,s.expanded + ws.length,out.1⟩

def get (enc : Bool) (valid : Word → Bool) (bad : Word → Word) (s : State) :
    Word × State :=
  match s.input with
  | [] => (0, ⟨[],s.retained,s.expanded+1,false⟩)
  | w::ws =>
    (if valid w then w else bad w,
      ⟨ws,if enc then s.retained ++ [w] else s.retained,
        s.expanded+1,s.valid && valid w⟩)

variable {R : Type}

/-- A failed field read may still produce a reduced word. No assumption on
that reduction, or on the next requests made with it, is needed to reject.
Reject also represents a caught unwind or an error from the verifier. -/
def execute (t : Cache) (enc : Bool) (bad : Word → Word) :
    Plan R → State → Option (R × State)
  | .done a, s => if s.valid then some (a,s) else none
  | .reject, _ => none
  | .read valid next, s =>
    let pair := get enc valid bad s
    execute t enc bad (next pair.1) pair.2
  | .infer tail next, s =>
    execute t enc bad next (ignored enc (List.ofFn tail) s)
  | .cache q next, s =>
    let d := sibling t q
    execute t enc bad (next d) (ignored enc (Event.cached q d).all s)

def appended (enc : Bool) (s : State) (r : Receipt R) : R × State :=
  (r.answer, ⟨r.rest,if enc then s.retained ++ r.retained else s.retained,
    s.expanded+r.expanded,true⟩)

def expected (t : Cache) (enc : Bool) (p : Plan R) (s : State) : Option (R × State) :=
  if s.valid then (run t enc p s.input).map (appended enc s) else none

theorem prepend (enc : Bool) (s : State) (e : Event) (r : Receipt R) :
    appended enc s (r.prepend e) =
    (r.answer, ⟨r.rest,if enc then s.retained ++ e.kept ++ r.retained else s.retained,
      s.expanded + e.all.length + r.expanded,true⟩) := by
  simp [appended,Receipt.prepend,Receipt.retained,Receipt.expanded,(event_lengths e).1,
    List.append_assoc,Nat.add_assoc]

theorem after_omit (t : Cache) (enc : Bool) (p : Plan R) (e : Event)
    (z : e.kept = []) (s : State) :
    expected t enc p (ignored enc e.all s) =
    if s.valid then (omission enc e (run t enc p) s.input).map (appended enc s) else none := by
  let f (xs : Words) := (run t enc p xs).map fun r =>
    (r.answer, State.mk r.rest (if enc then s.retained ++ r.retained else s.retained)
      (s.expanded + e.all.length + r.expanded) true)
  have h : expected t enc p (ignored enc e.all s) =
      (if s.valid then (if enc then skip e.all s.input else some s.input) else none).bind f := by
    cases enc with
    | false => cases v : s.valid <;> simp [expected, ignored, v, f] <;> rfl
    | true =>
      simp only [↓reduceIte]
      rw [← compare_exact]
      cases v : (compareAll e.all s.input s.valid).1 <;> simp [expected, ignored, v, f] <;> rfl
  rw [h]
  cases s.valid
  · rfl
  simp only [ite_true,omission]
  cases h : (if enc then skip e.all s.input else some s.input) with
  | none => rfl
  | some xs =>
    change f xs = ((run t enc p xs).map (Receipt.prepend e)).map (appended enc s)
    unfold f
    cases h : run t enc p xs with
    | none => rfl
    | some r => simp [prepend,z]

theorem execute_exact (t : Cache) (enc : Bool) (bad : Word → Word) (p : Plan R) (s : State) :
    execute t enc bad p s = expected t enc p s := by
  induction p generalizing s with
  | done a =>
    obtain ⟨xs,buf,n,v⟩ := s
    cases v <;> simp [execute,expected,run,appended,Receipt.retained,Receipt.expanded]
  | reject => simp [execute,expected,run]
  | read valid next ih =>
    obtain ⟨xs,buf,n,v⟩ := s
    simp only [execute,ih]
    cases xs with
    | nil => simp [get,expected,run]
    | cons w ws =>
      cases v <;> cases ok : valid w <;>
        simp [get,expected,ok,run]
      cases e : run t enc (next w) ws with
      | none => rfl
      | some r => cases enc <;> simp [appended,Receipt.prepend,Receipt.retained,
          Receipt.expanded,Event.cost,Event.kept,Nat.add_assoc]
  | infer tail next ih =>
    rw [execute,ih]
    exact after_omit t enc next (.inferred tail) rfl s
  | cache q next ih =>
    simp only [execute,ih]
    exact after_omit t enc _ (.cached q (sibling t q)) rfl s

#print axioms compare_exact
#print axioms prepend
#print axioms after_omit
#print axioms execute_exact
end NC4.Sidecar.Cursor
