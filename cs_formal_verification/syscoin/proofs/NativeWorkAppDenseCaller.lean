import NativeWorkAppDenseNotices
import NativeWorkAppDenseRank
import NativeWorkAppDenseSerial

/-!
Run a parallel search on any one shared answer table. The policy
sees public notices and the reconstructed masked pool. It orders
legal choices, with no assumed winner, command list or replay length.
Both finalization outcomes include the full verification read.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCaller
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Op Observation)
open CPU.Bridge.Worker.Events (Phase)
open DenseWorkers (Pool Lane)
open ProbePacket (Packet)
open NativeWorkSchedule (nonce limit)
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDispatch (Oracle Input key low high)
open DenseDriver (Spec Cursor Choice Signal Controller Node Exposure Result Reason run prepend)
open DenseDispatch (Command Plan Public dispatch reservation visible mask clean)
open Observed (Pending pop idle)
open DenseLocks (Safe Valid)
variable {c : Input} {s : Pool} {t k i sid : Nat} {x : Lane} {p : Packet} {ps qs : Pending}
open DenseNotices (hide recover)
open DenseRank (rank)
open DenseEnabled (choices)
open DenseDriver (summary)

abbrev Policy := List Signal → Nat → Pool → Nat

def choose (n : Nat) : List Command → Choice
  | [] => .join
  | a::as => .worker ((a::as)[n]?.getD a)

theorem chooses (n : Nat) {xs : List Command} (ne : xs ≠ []) :
    ∃ cmd ∈ xs, choose n xs = .worker cmd := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases eq : (x::xs)[n]? with
    | some a => exact ⟨a,List.mem_of_getElem? eq,by simp [choose,eq]⟩
    | none => exact ⟨x,List.mem_cons_self,by simp [choose,eq]⟩

def control (c : Input) (start : Nat) (schedule : Policy) (pre : List Signal) : Option Choice :=
  match recover c start pre with
  | some (t,s) => some (choose (schedule pre t s) (choices s.lanes))
  | none =>
    match pre with
    | [] => some (.launch c)
    | .join _ :: _ => some .digest
    | .digest _ :: _ => some .report
    | _ => none

variable {pre : List Signal} {start : Nat}

theorem decision (schedule : Policy) (seen : recover c start pre = some (t,hide s)) :
    control c start schedule pre =
      some (choose (schedule pre t (hide s)) (choices s.lanes)) := by
  unfold control
  rw [seen]
  simp only [hide,DenseEnabled.masked]

theorem any_worker (seen : recover c start pre = some (t,hide s)) (ok : Safe c t s)
    (sid : Nat) (cmd : Command) :
    (∃ node, DenseDriver.next ⟨t,sid,.live c s⟩ (.worker cmd) = some node) ↔
      ∃ schedule, control c start schedule pre = some (.worker cmd) := by
  rw [DenseEnabled.legal_iff ok,DenseDispatch.visible,DenseEnabled.masked]
  constructor
  · intro h
    obtain ⟨j,lt,atPos⟩ := List.mem_iff_getElem.mp h
    refine ⟨fun _ _ _ => j,?_⟩
    rw [decision _ seen]
    have atCmd := List.getElem?_eq_some_iff.mpr ⟨lt,atPos⟩
    generalize choices s.lanes = xs at atCmd ⊢
    cases xs with
    | nil => simp at atCmd
    | cons => simp [choose,atCmd]
  · rintro ⟨policy,h⟩
    rw [decision policy seen] at h
    by_cases eq : choices s.lanes = []
    · simp [eq,choose] at h
    obtain ⟨other,member,selected⟩ := chooses (policy pre t (hide s)) eq
    rw [selected] at h
    cases h
    exact member

def terminal (H : Oracle) (c : Input) (sid t : Nat) (s : Pool) : Result :=
  let r := summary c s
  let k := key c s.best
  let ws := List.ofFn (H k)
  let yes := HashRead.passes (H k 0) c.bits
  { state := if yes then ⟨t+3,sid+1,.idle⟩ else ⟨t+2,sid,.rejected⟩
    reason := if yes then .stopped else .rejected
    signals := .join s.best :: .digest ws :: (if yes then [.report r] else [])
    records := .event (2*sid) :: .digest (2*sid) ws :: (if yes then [.event (2*sid+1)] else [])
    reads := [.full k (H k)] }

theorem close (H : Oracle) (policy : Policy) (done : DenseDriver.close c s = true)
    (go : control c start policy pre = some .join) (m : Nat) :
    run H (control c start policy) (m+4) ⟨t,sid,.live c s⟩ pre = terminal H c sid t s := by
  have next : DenseDriver.next ⟨t,sid,.live c s⟩ .join =
      some (.skip ⟨⟨t+1,sid,.verify (summary c s)⟩,.join s.best,.event (2*sid)⟩) := by
    simp only [DenseDriver.next,done,guard,Bind.bind,pure]
    rfl
  rw [DenseSerial.step H go next]
  cases hit : HashRead.passes (H (key c s.best) 0) c.bits <;>
    simp only [Node.run,run,control,recover,DenseDriver.next,DenseDriver.digest,summary,hit,
      Bool.false_eq_true,↓reduceIte,terminal] <;> rfl

/-- Keep the worker segment in chronological order. The terminal state
is part of the derivation, for both acceptance and rejection. -/
inductive Segment (H : Oracle) (c : Input) (sid : Nat) :
    Nat → Pool → List Signal → List Observation → List Exposure → Nat → Pool → Prop where
  | done {t : Nat} {s : Pool} (stop : DenseDriver.close c s = true) :
      Segment H c sid t s [] [] [] t s
  | more {t last : Nat} {s z : Pool} {cmd : Command} {v : Plan}
      {notices : List Signal} {records : List Observation} {reads : List Exposure}
      (step : DenseDispatch.dispatch c sid t s cmd = some v)
      (tail : Segment H c sid (t+1) (v.action.run H).pool notices records reads last z) :
      Segment H c sid t s (.worker v.visible :: notices)
        (.work (v.action.run H).op :: records)
        ((DenseDriver.worker ⟨t,sid,.live c s⟩ c v).see H ++ reads) last z

def before (ns : List Signal) (os : List Observation) (es : List Exposure) (z : Result) :
    Result :=
  {z with signals := ns ++ z.signals, records := os ++ z.records, reads := es ++ z.reads}

def Ends (H : Oracle) (c : Input) (sid t : Nat) (s : Pool) (z : Result) : Prop :=
  ∃ ns os es last u, Segment H c sid t s ns os es last u ∧
    z = before ns os es (terminal H c sid last u)

theorem terminate (H : Oracle) (policy : Policy) (multi : 16 < c.bits)
    (ok : Safe c t s) (seen : recover c start pre = some (t,hide s))
    {fuel : Nat} (enough : rank c s + 4 ≤ fuel) :
    Ends H c sid t s (run H (control c start policy) fuel ⟨t,sid,.live c s⟩ pre) := by
  induction fuel generalizing pre t s with
  | zero => omega
  | succ m ih =>
    by_cases empty : choices s.lanes = []
    · have stop := (DenseEnabled.join ok multi).mpr empty
      have go : control c start policy pre = some .join := by
        rw [decision _ seen,empty]; rfl
      obtain ⟨n,eq⟩ : ∃ n, m+1 = n+4 := ⟨m-3,by omega⟩
      exact ⟨[],[],[],t,s,.done stop,by rw [eq,close H policy stop go]; rfl⟩
    · obtain ⟨cmd,h,selected⟩ := chooses (policy pre t (hide s)) empty
      obtain ⟨v,step⟩ := DenseEnabled.legal ok sid h
      have go : control c start policy pre = some (.worker cmd) := by
        rw [decision _ seen,selected]
      have next : DenseDriver.next ⟨t,sid,.live c s⟩ (.worker cmd) =
          some (DenseDriver.worker ⟨t,sid,.live c s⟩ c v) := by
        simp only [DenseDriver.next,step,Option.map_some]
      have decrease := DenseRank.decreases H multi ok step
      obtain ⟨ns,os,es,last,u,segment,tail⟩ := ih (DenseLocks.advance H ok step)
        (DenseNotices.more H seen step) (by omega)
      refine ⟨_,_,_,last,u,.more step segment,?_⟩
      rw [DenseSerial.step H go next]
      simp only [DenseDriver.prepend,DenseDriver.worker_step,DenseDriver.change,tail,before,List.cons_append,
        List.append_assoc]

def fuelBound := DenseRank.cost + 5

def execute (H : Oracle) (c : Input) (start sid : Nat) (policy : Policy) :=
  run H (control c start policy) fuelBound ⟨start,sid,.idle⟩ []

theorem all_tables (H : Oracle) (policy : Policy) (multi : 16 < c.bits)
    (bits : c.bits ≤ 32) (start sid : Nat) :
    ∃ ns os es last u, Segment H c sid (start+1) c.initial ns os es last u ∧
      execute H c start sid policy =
        before (.launch c :: ns) (.start sid :: os) es (terminal H c sid last u) := by
  have first : control c start policy [] = some (.launch c) := rfl
  have next : DenseDriver.next ⟨start,sid,.idle⟩ (.launch c) =
      some (.skip ⟨⟨start+1,sid,.live c c.initial⟩,.launch c,.start sid⟩) := by
    simp only [DenseDriver.next,bits,guard,Bind.bind,pure]
    rfl
  have enough : rank c c.initial + 4 ≤ DenseRank.cost + 4 := by rw [DenseRank.initial multi]
  obtain ⟨ns,os,es,last,u,path,eq⟩ := terminate (sid := sid) H policy multi
    (DenseLocks.start c (start+1)) (DenseNotices.begin_search c start) enough
  refine ⟨ns,os,es,last,u,path,?_⟩
  unfold execute fuelBound
  rw [DenseSerial.step H first next]
  simp only [Node.run,eq]
  rfl

#print axioms chooses
#print axioms decision
#print axioms any_worker
#print axioms close
#print axioms terminate
#print axioms all_tables

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCaller
