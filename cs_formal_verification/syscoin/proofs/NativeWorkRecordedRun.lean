import NativeWorkWorkerEvents

/-! Executable replay of a single launch. The scheduler contains only the
ordered worker indices. In particular no future packet word appears in a
poll or an issue event. A run on another table may stop or diverge from
the recorded schedule. Its safety is covered by the caller invariant. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Worker.RecordedRun
open Events NativeWorkSchedule
open Blocks.WorkView (Seen Read)
variable {J : Type} (c : Config J)

/-- The word in a recorded issue is private until its matching completion. -/
inductive Input where
  | quiet (worker : Nat) (event : Event)
  | issue (worker nonce word : Nat)
  deriving Repr, DecidableEq

def Input.worker : Input → Nat
  | .quiet w _ | .issue w .. => w

def Input.event : Input → Event
  | .quiet _ e => e
  | .issue w n _ => .issue w n

def Input.feed (a : Input) (h : Seen J) : Seen J :=
  match a with
  | .quiet .. => h
  | .issue _ n word => (c.header.key n,.word word) :: h

def step (pos : Nat) (q : Machine) : Input → Option Machine
  | .quiet w e => do
    let r ← quiet c (fun _ => .run w) q
    if r.history.head? = some e then some r else none
  | .issue w n v => do
    let ⟨offset,.ready⟩ ← q.rows[w]? | none
    if n = nonce c.size w offset then
      some (q.put w (offset+1) (.busy pos v) q.winner (.issue w n))
    else none

def run : Nat → Machine → List Input → Option Machine
  | _, q, [] => some q
  | pos, q, a::xs => do
    let r ← step c pos q a
    run (pos+1) r xs

def feed : Seen J → List Input → Seen J
  | h, [] => h
  | h, a::xs => feed (a.feed c h) xs

def picks (xs : List Input) := xs.map Input.worker

def scheduler (xs : List Input) : Schedule := fun h =>
  match (picks xs)[h.length-1]? with
  | none => .join
  | some w => .run w

def Aligned (s : Schedule) (pos : Nat) (xs : List Input) : Prop :=
  ∀ h : List Event, pos ≤ h.length →
    s h = match (picks xs)[h.length-pos]? with
    | none => .join
    | some w => .run w

theorem aligned (xs : List Input) : Aligned (scheduler xs) 1 xs :=
  fun _ _ => rfl

theorem Aligned.tail {s : Schedule} {pos : Nat} {a : Input} {xs : List Input}
    (d : Aligned s pos (a::xs)) : Aligned s (pos+1) xs := by
  intro h hl
  rw [d h (by omega), show h.length - pos = h.length - (pos+1) + 1 by omega]
  simp only [picks,List.map_cons,List.getElem?_cons_succ]

theorem Aligned.first {s : Schedule} {a : Input} {xs : List Input} {q : Machine}
    (d : Aligned s q.history.length (a::xs)) : s q.history = .run a.worker := by
  rw [d _ le_rfl]
  simp [picks]

variable {q r : Machine} {a : Input} {s : Schedule} {h : Seen J}

theorem extends_history {pos : Nat} (ok : step c pos q a = some r) :
    r.history = a.event :: q.history := by
  cases a with
  | quiet w e =>
    simp only [step,quiet,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,⟨y,_,z,_,hx⟩,hr⟩ := ok
    simp only [pure,Option.some.injEq] at hx
    subst x
    split at hr
    · rename_i he
      cases Option.some.inj hr
      exact congrArg (fun f => f :: q.history) (Option.some.inj he)
    contradiction
  | issue w n v =>
    unfold step at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨m,p⟩,_,ok⟩ := ok
    cases p <;> simp only at ok
    all_goals try contradiction
    split at ok
    · cases Option.some.inj ok
      rfl
    contradiction

theorem quiet_step {w : Nat} {e : Event}
    (ok : step c q.history.length q (.quiet w e) = some r)
    (turn : s q.history = .run w) : quiet c s q = some r := by
  simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨z,hz,ok⟩ := ok
  split at ok
  · cases Option.some.inj ok
    unfold quiet at *
    rw [turn]
    exact hz
  contradiction

theorem issue_step {w n v : Nat}
    (ok : step c q.history.length q (.issue w n v) = some r)
    (turn : s q.history = .run w) :
    ∃ m, quiet c s q = none ∧ demand c s q = .issue w m ∧
      n = nonce c.size w m ∧ r = issue c q w m v := by
  simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨m,p⟩,row,ok⟩ := ok
  cases p <;> simp only at ok
  all_goals try contradiction
  split at ok
  · rename_i eq
    cases Option.some.inj ok
    subst n
    refine ⟨m,?_,?_,rfl,rfl⟩
    · simp [quiet,turn,row,localStep]
    · simp [demand,turn,row]
  contradiction

theorem advance (turn : s q.history = .run a.worker)
    (ok : step c q.history.length q a = some r)
    (past : boundary c s h = some (settle c s q)) :
    boundary c s (a.feed c h) = some (settle c s r) ∧
      (∀ w n v, a = .issue w n v → next c s h = some (c.header.key n,.probe)) := by
  cases a with
  | quiet w e =>
    have eq := quiet_step c (s := s) ok turn
    rw [settle,eq] at past
    exact ⟨past,by intro i j v no; contradiction⟩
  | issue w n v =>
    obtain ⟨m,silent,act,nval,rfl⟩ := issue_step c (s := s) ok turn
    rw [settle,silent] at past
    subst n
    constructor
    · simp only [Input.feed,boundary,past,Option.bind_eq_bind,Option.bind,act]
    · intro i j u aa
      cases aa
      simp only [next,past,act,request]

theorem result {xs : List Input}
    (d : Aligned s q.history.length xs)
    (ok : run c q.history.length q xs = some r)
    (past : boundary c s h = some (settle c s q)) :
    boundary c s (feed c h xs) = some r ∧
      r.history = (xs.map Input.event).reverse ++ q.history ∧
      Aligned s r.history.length [] := by
  induction xs generalizing q h with
  | nil =>
    cases Option.some.inj ok
    have turn : s r.history = .join := by simpa [picks] using d r.history le_rfl
    have no : quiet c s r = none := by simp only [quiet,turn]
    rw [settle,no] at past
    exact ⟨past,rfl,d⟩
  | cons a xs ih =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨q',st,sub⟩ := ok
    have e := extends_history c st
    have len : q'.history.length = q.history.length + 1 := by rw [e,List.length_cons]
    have stepPast := (advance c d.first st past).1
    obtain ⟨last,eq,align⟩ := ih (q := q') (by rw [len]; exact d.tail)
      (by rw [len]; exact sub) stepPast
    refine ⟨last,?_,align⟩
    rw [eq,e,List.map_cons,List.reverse_cons,List.append_assoc]
    rfl

def accept (xs : List Input) (winner : Nat) : Bool :=
  match run c 1 (initial c) xs with
  | none => false
  | some q => decide (demand c (fun _ => .join) q = .check winner)

theorem join {xs : List Input} {winner : Nat}
    (ok : accept c xs winner = true) :
    let s := scheduler xs
    let h := feed c [] xs
    ∃ z, boundary c s h = some z ∧
      z.history = (xs.map Input.event).reverse ++ [.start] ∧
      demand c s z = .check winner ∧ Aligned s z.history.length [] := by
  unfold accept at ok
  split at ok
  · contradiction
  next z eq =>
    have init : boundary c (scheduler xs) [] = some (settle c (scheduler xs) (initial c)) := rfl
    obtain ⟨h,eq,al⟩ := result c (q := initial c) (xs := xs) (aligned xs) eq init
    have turn : scheduler xs z.history = .join := by simpa [picks] using al z.history le_rfl
    refine ⟨z,h,eq,?_,al⟩
    have win := of_decide_eq_true ok
    unfold demand at win ⊢
    rw [turn]
    exact win

/-- Finalization is a check request. Only after its successful word is
observed does this caller advance to the full read at the same key. -/
theorem final_reads {xs : List Input} {winner : Nat}
    (ok : accept c xs winner = true) (word : Nat) :
    let caller := next c (scheduler xs)
    let hist := feed c [] xs
    let k := c.header.key winner
    caller hist = some (k,.probe) ∧
      caller ((k,.word word) :: hist) =
        if c.pass word then some (k,.full) else none := by
  obtain ⟨z,past,_,win,al⟩ := join c ok
  have turn (es : List Event) : scheduler xs (es ++ z.history) = .join := by
    simpa [picks] using al (es ++ z.history) (by simp)
  have one := turn [.verify winner]
  have two := turn [.digest word, .verify winner]
  simp only [List.cons_append,List.nil_append] at one two
  dsimp only
  constructor
  · simp only [next,past,win,request]
  · simp only [next,boundary,verified,past,Option.bind_eq_bind,Option.bind,win,
      Demand.finalNonce,pure,unlock,Final.requested,one,two,decide_true,Bool.true_and,Bool.and_true]

#print axioms aligned
#print axioms Aligned.tail
#print axioms Aligned.first
#print axioms extends_history
#print axioms quiet_step
#print axioms issue_step
#print axioms advance
#print axioms result
#print axioms join
#print axioms final_reads

end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Worker.RecordedRun
