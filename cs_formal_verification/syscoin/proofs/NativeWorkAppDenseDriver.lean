import NativeWorkAppDenseDispatch

/-!
Interpreter for a public control prefix. One oracle is shared by all
searches. A complete verification answer is observed before rejection.
The driver produces the winning nonce, counts, hits and verifier words.
They cannot be specified by the controller.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDriver
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Op Observation)
open CPU.Bridge.Worker.Events (Phase)
open DenseWorkers (Job Pool Lane)
open ProbePacket (Packet)
open NativeWorkSchedule (nonce limit rounds)
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDispatch (Oracle Command dispatch input concrete key)
open DenseWinners (winner)
abbrev Spec := DenseDispatch.Input

structure Report where
  cfg : Spec
  best : Nat
  counts : List Nat
  hits : List (Option Nat)

def summary (c : Spec) (s : Pool) : Report :=
  ⟨c,s.best,s.lanes.map Lane.count,s.lanes.map Lane.hit⟩

inductive Mode where
  | idle
  | live (c : Spec) (pool : Pool)
  | verify (r : Report)
  | publish (r : Report) (digest : Words)
  | rejected

structure Cursor where
  tick : Nat
  sid : Nat
  mode : Mode

inductive Choice where
  | launch (c : Spec)
  | worker (cmd : Command)
  | join
  | digest
  | report

inductive Signal where
  | launch (c : Spec)
  | worker (info : DenseDispatch.Public)
  | join (n : Nat)
  | digest (ws : Words)
  | report (r : Report)

structure Frame where
  state : Cursor
  notice : Signal
  recorded : Observation

inductive Node where
  | skip (frame : Frame)
  | probe (k : Words) (resume : Word → Frame)
  | verify (k : Words) (resume : (Fin 8 → Word) → Frame)

inductive Exposure where
  | partialWord (k : Words) (value : Word)
  | full (k : Words) (digest : Fin 8 → Word)

def Node.see (H : Oracle) : Node → List Exposure
  | .skip _ => []
  | .probe k _ => [.partialWord k (H k 0)]
  | .verify k _ => [.full k (H k)]

def Node.run (H : Oracle) : Node → Frame
  | .skip x => x
  | .probe k resume => resume (H k 0)
  | .verify k resume => resume (H k)

def change (s : Cursor) (c : Spec) (info : DenseDispatch.Public)
    (u : DenseDispatch.Update) : Frame :=
  ⟨⟨s.tick+1,s.sid,.live c u.pool⟩,.worker info,.work u.op⟩

def worker (s : Cursor) (c : Spec) (p : DenseDispatch.Plan) : Node :=
  match p.action with
  | .internal u => .skip (change s c p.visible u)
  | .ask k f => .probe k fun w => change s c p.visible (f w)

theorem worker_step (s : Cursor) (c : Spec) (p : DenseDispatch.Plan) (H : Oracle) :
    (worker s c p).run H = change s c p.visible (p.action.run H) := by
  cases p with
  | mk _ a => cases a <;> rfl

def close (c : Spec) (p : Pool) : Bool :=
  p.pending.isEmpty && p.lanes.all (fun x => decide (x.phase = .done)) &&
    (decide (16 < c.bits) || decide (p.best < limit))

def digest (s : Cursor) (r : Report) (d : Fin 8 → Word) : Frame :=
  let words := List.ofFn d
  let next := if HashRead.passes (d 0) r.cfg.bits then Mode.publish r words else .rejected
  ⟨⟨s.tick+1,s.sid,next⟩,.digest words,.digest (2*s.sid) words⟩

def next (s : Cursor) (cmd : Choice) : Option Node :=
  match s.mode,cmd with
  | .idle,.launch c => do
    guard (c.bits ≤ 32)
    return .skip ⟨⟨s.tick+1,s.sid,.live c c.initial⟩,.launch c,.start s.sid⟩
  | .live c p,.worker k => (DenseDispatch.dispatch c s.sid s.tick p k).map (worker s c)
  | .live c p,.join => do
    guard (close c p)
    return .skip ⟨⟨s.tick+1,s.sid,.verify (summary c p)⟩,.join p.best,.event (2*s.sid)⟩
  | .verify r,.digest => some (.verify (key r.cfg r.best) (digest s r))
  | .publish r _,.report =>
    some (.skip ⟨⟨s.tick+1,s.sid+1,.idle⟩,.report r,.event (2*s.sid+1)⟩)
  | _,_ => none

def Answers (H : Oracle) : Exposure → Prop
  | .partialWord k w => H k 0 = w
  | .full k d => H k = d

def Fits (H : Oracle) (es : List Exposure) := ∀ e ∈ es, Answers H e

theorem exact_read (H : Oracle) (n : Node) : Fits H (n.see H) := by
  cases n <;> simp [Fits,Node.see,Answers]

theorem agree (H G : Oracle) (n : Node) (fits : Fits G (n.see H)) :
    n.see H = n.see G ∧ n.run H = n.run G := by
  cases n with
  | skip x => exact ⟨rfl,rfl⟩
  | probe k f =>
    have h : G k 0 = H k 0 := fits _ List.mem_cons_self
    simp only [Node.see,Node.run,h,and_self]
  | verify k f =>
    have h : G k = H k := fits _ List.mem_cons_self
    simp only [Node.see,Node.run,h,and_self]

theorem repeats {H : Oracle} {es : List Exposure} {k : Words} {w : Word} {d : Fin 8 → Word}
    (fits : Fits H es) (part : Exposure.partialWord k w ∈ es) (full : Exposure.full k d ∈ es) :
    w = d 0 := by
  have a : H k 0 = w := fits _ part
  have b : H k = d := fits _ full
  rw [← a,b]

theorem rejected (s : Cursor) (r : Report) (H : Oracle)
    (bad : HashRead.passes (H (key r.cfg r.best) 0) r.cfg.bits = false) :
    let n := Node.verify (key r.cfg r.best) (digest s r)
    (n.run H).state.mode = .rejected ∧
    n.see H = [.full (key r.cfg r.best) (H (key r.cfg r.best))] ∧
    ∀ cmd, next (n.run H).state cmd = none := by
  simp only [Node.run,digest,bad,Bool.false_eq_true,↓reduceIte,Node.see,next]
  exact ⟨trivial,trivial,fun _ => trivial⟩


/-- The caller sees newest-first public notices, never the private pool
or the backfilled probe packet. The interpreter returns the entire prefix
even on an invalid turn, manual stop, rejected digest or fuel limit. -/
abbrev Controller := List Signal → Option Choice

inductive Reason where
  | fuel
  | stopped
  | invalid
  | rejected
  deriving DecidableEq

structure Result where
  state : Cursor
  reason : Reason
  signals : List Signal := []
  records : List Observation := []
  reads : List Exposure := []

def prepend (H : Oracle) (n : Node) (z : Result) : Result :=
  let f := n.run H
  {z with signals := f.notice :: z.signals, records := f.recorded :: z.records,
          reads := n.see H ++ z.reads}

def run (H : Oracle) (ctl : Controller) : Nat → Cursor → List Signal → Result
  | 0,s,_ => {state := s, reason := .fuel}
  | fuel+1,s,seen =>
    match s.mode with
    | .rejected => {state := s, reason := .rejected}
    | _ =>
      match ctl seen with
      | none => {state := s, reason := .stopped}
      | some cmd =>
        match next s cmd with
        | none => {state := s, reason := .invalid}
        | some n =>
          let f := n.run H
          prepend H n (run H ctl fuel f.state (f.notice::seen))

theorem appended (G : Oracle) (xs ys : List Exposure) :
    Fits G (xs ++ ys) ↔ Fits G xs ∧ Fits G ys := by
  simp only [Fits,List.mem_append]
  exact ⟨fun h => ⟨fun e hx => h e (.inl hx),fun e hy => h e (.inr hy)⟩,
    fun h e x => x.elim (h.1 e) (h.2 e)⟩

theorem faithful (H : Oracle) (ctl : Controller) (fuel : Nat) (s : Cursor) (seen : List Signal) :
    Fits H (run H ctl fuel s seen).reads := by
  induction fuel generalizing s seen with
  | zero => simp [run,Fits]
  | succ fuel ih =>
    rw [run]
    split
    · simp [Fits]
    split
    · simp [Fits]
    split
    · simp [Fits]
    · rename_i n _
      exact (appended _ _ _).mpr ⟨exact_read H n,ih _ _⟩

/-- Every table giving the observed projections has exactly the same
outcome. The converse uses equality of the charged trace itself. -/
theorem cylinder (H G : Oracle) (ctl : Controller) (fuel : Nat) (s : Cursor)
    (seen : List Signal) :
    run H ctl fuel s seen = run G ctl fuel s seen ↔
      Fits G (run H ctl fuel s seen).reads := by
  refine ⟨fun eq => by rw [eq]; exact faithful _ _ _ _ _,?_⟩
  induction fuel generalizing s seen with
  | zero => exact fun _ => rfl
  | succ fuel ih =>
    intro fits
    rw [run] at fits ⊢
    conv_rhs => rw [run]
    revert fits
    split <;> try exact fun _ => rfl
    split <;> try exact fun _ => rfl
    split <;> try exact fun _ => rfl
    rename_i n _
    intro fits
    change Fits G (n.see H ++ (run H ctl fuel (n.run H).state ((n.run H).notice::seen)).reads) at fits
    obtain ⟨head,tail⟩ := (appended _ _ _).mp fits
    obtain ⟨reads,result⟩ := agree H G n head
    dsimp only
    rw [ih _ _ tail]
    simp only [prepend,reads,result]

def boot : Cursor := ⟨0,0,.idle⟩

def drive (H : Oracle) (ctl : Controller) (fuel : Nat) := run H ctl fuel boot []

theorem cells (ctl : Controller) (fuel : Nat) (H G : Oracle) :
    Fits G (drive H ctl fuel).reads ↔ drive G ctl fuel = drive H ctl fuel :=
  (cylinder H G ctl fuel boot []).symm.trans eq_comm

def partialKey : Exposure → Words
  | .partialWord k _ | .full k _ => k

theorem unobserved (ctl : Controller) (fuel : Nat) (H G : Oracle)
    (same : ∀ k ∈ (drive H ctl fuel).reads.map partialKey, H k = G k) :
    drive H ctl fuel = drive G ctl fuel := by
  apply (cylinder _ _ _ _ _ _).mpr
  intro e mem
  have agree := same _ (List.mem_map_of_mem mem)
  have issued := faithful H ctl fuel boot [] e mem
  cases e <;> simp only [partialKey] at agree <;> simp only [Answers,← agree] <;> exact issued

/-- The first response is private for an issue. Only completion delivers
the probe word. No request is made at completion. -/
theorem private_issue {s : Cursor} {c : Spec} {p : Pool} {w : Word} {n : Node}
    (live : s.mode = .live c p) (ok : next s (.worker (.issue w)) = some n)
    (H G : Oracle) :
    (n.run H).notice = (n.run G).notice ∧
    ∃ k, n.see H = [.partialWord k (H k 0)] ∧ n.see G = [.partialWord k (G k 0)] ∧
      ∃ a b, (n.run H).state.mode = .live c a ∧ (n.run G).state.mode = .live c b ∧
        DenseDispatch.visible a = DenseDispatch.visible b := by
  simp only [next,live,Option.map_eq_some_iff] at ok
  obtain ⟨v,h,rfl⟩ := ok
  have masked := (DenseDispatch.masked h H G).1
  obtain ⟨_,_,_,_,rfl⟩ := DenseDispatch.issue h
  exact ⟨rfl,_,rfl,rfl,_,_,rfl,rfl,masked⟩

theorem complete {s : Cursor} {c : Spec} {p : Pool} {id : Nat} {n : Node}
    (live : s.mode = .live c p) (ok : next s (.worker (.complete id)) = some n) :
    ∃ packet rest, Observed.pop id p.pending = some (packet,rest) ∧ id < s.tick ∧
      ∀ H : Oracle, n.see H = [] ∧
        (n.run H).notice = .worker (.complete id packet.raw packet.passed) := by
  simp only [next,live,Option.map_eq_some_iff] at ok
  obtain ⟨v,h,rfl⟩ := ok
  obtain ⟨packet,rest,pop,lt,pub,_⟩ := DenseDispatch.delivered h
  refine ⟨packet,rest,pop,lt,fun H => ⟨?_,?_⟩⟩
  · simp only [DenseDispatch.dispatch,Bind.bind,pure,Option.bind_eq_some_iff] at h
    obtain ⟨⟨_,_⟩,_,_,_,_,_,eq⟩ := h
    cases eq
    rfl
  · rw [worker_step,change,pub]

#print axioms worker_step
#print axioms exact_read
#print axioms agree
#print axioms repeats
#print axioms rejected
#print axioms appended
#print axioms faithful
#print axioms cylinder
#print axioms cells
#print axioms unobserved
#print axioms private_issue
#print axioms complete

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDriver
