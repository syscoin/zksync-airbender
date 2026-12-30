import NativeWorkAppDenseLookup

/-!
Recover serial minimality from worker transitions. A legal one-lane
search can only issue the next candidate or complete its own pending
ticket. A closing job must have passed and all lower candidates failed.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOrdered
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

open DenseSerial (waiting pending winner EndAt passes)
variable {H : Oracle} {c : Input} {i t sid tick : Nat} {cmd : Command} {v : Plan}

def Earlier (H : Oracle) (c : Input) (i : Nat) := ∀ j < i, DenseSerial.passes H c j = false

inductive State (H : Oracle) (c : Input) : Pool → Prop where
  | ready (i : Nat) (prior : Earlier H c i) : State H c (waiting c i)
  | busy (i t : Nat) (prior : Earlier H c i) (lt : i < limit) :
    State H c (pending c i t (H (key c i) 0))
  | endAt (i : Nat) (stop : EndAt H c i) (lt : i < limit) : State H c (winner i)

theorem start (H : Oracle) (bits : c.bits ≤ 16) : State H c c.initial := by
  rw [Input.initial,Input.width,ite_eq_left bits]
  exact State.ready 0 (by intro j h; omega)

theorem only {x : Lane} {best : Nat} {ps : Pending}
    (poll : x.phase ≠ .poll) (offer : x.phase ≠ .offer)
    (ok : DenseDispatch.dispatch c sid tick ⟨[x],best,ps⟩ cmd = some v) :
    (∃ w, cmd = .issue w) ∨ (∃ k, cmd = .complete k) := by
  cases cmd with
  | issue w => exact .inl ⟨w,rfl⟩
  | complete k => exact .inr ⟨k,rfl⟩
  | poll w => cases w <;> simp [DenseDispatch.dispatch,guard,poll,Bind.bind] at ok
  | publish w =>
    cases w <;> cases he : x.hit <;> simp [DenseDispatch.dispatch,guard,offer,he,Bind.bind] at ok

theorem next_probe (bits : c.bits ≤ 16)
    (ok : DenseDispatch.dispatch c sid tick (waiting c i) cmd = some v) :
    i < limit ∧ v = reservation c sid tick (waiting c i) 0 i := by
  have ready : c.resume i = .ready ∨ c.resume i = .done := by
    simp [Input.resume,bits]
    omega
  obtain ⟨w,rfl⟩|⟨k,rfl⟩ := only (x := ⟨c.resume i,i,none⟩)
    (by simp; grind) (by simp; grind) ok
  · obtain ⟨x,lane,_,room,value⟩ := DenseDispatch.issue ok
    have le := (List.getElem?_eq_some_iff.mp lane).choose
    simp [waiting] at le
    have wz : w = 0 := by rw [← BitVec.toNat_inj]; simpa using le
    subst w
    simp [waiting] at lane
    subst x
    simp [Input.width,bits,CPU.Bridge.Worker.serial_index] at room
    exact ⟨room,value⟩
  · simp [DenseDispatch.dispatch,waiting,pop,Bind.bind] at ok

theorem issued (bits : c.bits ≤ 16) (H : Oracle)
    (ok : DenseDispatch.dispatch c sid tick (waiting c i) cmd = some v) (prior : Earlier H c i) :
    State H c (v.action.run H).pool := by
  obtain ⟨lt,eq⟩ := next_probe bits ok
  rw [eq]
  simp only [reservation,Input.width,ite_eq_left bits,show (0 : Word).toNat = 0 by rfl,
    CPU.Bridge.Worker.serial_index,DenseDispatch.Request.run]
  exact State.busy i tick prior lt

theorem receive {w : Word} (bits : c.bits ≤ 16) (lt : i < limit)
    (ok : DenseDispatch.dispatch c sid tick (pending c i t w) cmd = some v) (H : Oracle) :
    (v.action.run H).pool =
      if HashRead.passes w c.bits then winner i else waiting c (i+1) := by
  obtain ⟨r,rfl⟩|⟨k,rfl⟩ := only (x := ⟨.busy t w.toNat,i+1,none⟩)
    (by simp) (by simp) ok
  · obtain ⟨x,lane,phase,_,_⟩ := DenseDispatch.issue ok
    have eq := (List.getElem?_eq_some_iff.mp lane).choose
    simp [pending] at eq
    simp [pending,eq] at lane
    subst x
    contradiction
  · by_cases m : t = k
    · subst k
      by_cases before : t < tick
      · cases hit : HashRead.passes w c.bits <;>
          simp [DenseDispatch.dispatch,pending,DenseSerial.packet,pop,Packet.index,Packet.value,
            DenseSerial.packed lt,bits,hit,before,guard,Bind.bind,pure] at ok <;>
          subst v <;> simp [DenseDispatch.Request.run,waiting,winner]
      · simp [DenseDispatch.dispatch,pending,pop,DenseSerial.packet,Packet.index,before,guard,Bind.bind] at ok
    · simp [DenseDispatch.dispatch,pending,pop,m,Bind.bind] at ok


theorem advance {s : Pool} (bits : c.bits ≤ 16) (state : State H c s)
    (ok : DenseDispatch.dispatch c sid tick s cmd = some v) :
    State H c (v.action.run H).pool := by
  cases state with
  | ready i prior => exact issued bits H ok prior
  | busy i t prior lt =>
    rw [receive bits lt ok]
    split
    · rename_i good
      exact State.endAt i ⟨lt.le,prior,fun _ => good⟩ lt
    · rename_i bad
      apply State.ready
      intro j hj
      by_cases eq : j = i
      · subst j
        exact Bool.eq_false_iff.mpr bad
      · exact prior _ (by omega)
  | endAt i stop lt =>
    obtain ⟨w,rfl⟩|⟨k,rfl⟩ := only (x := ⟨.done,i+1,some i⟩)
      (by simp) (by simp) ok
    · obtain ⟨x,lane,phase,_,_⟩ := DenseDispatch.issue ok
      have eq := (List.getElem?_eq_some_iff.mp lane).choose
      simp [winner] at eq
      simp [winner,eq] at lane
      subst x
      contradiction
    · simp [DenseDispatch.dispatch,winner,pop,Bind.bind] at ok

theorem closed {s : Pool} (bits : c.bits ≤ 16) (state : State H c s)
    (ok : DenseDriver.close c s = true) :
    EndAt H c s.best ∧ s.best < limit ∧ s = winner s.best := by
  cases state with
  | ready =>
    simp [DenseDriver.close,waiting,limit,Nat.not_lt.mpr bits] at ok
  | busy => simp [DenseDriver.close,pending] at ok
  | endAt i stop lt => exact ⟨stop,lt,rfl⟩

#print axioms start
#print axioms only
#print axioms next_probe
#print axioms issued
#print axioms receive
#print axioms advance
#print axioms closed

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOrdered
