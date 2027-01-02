import NativeWorkAppDenseWinners

/-!
Generative worker transitions for the deterministic two-core standalone
capture. Only the lane or the outstanding ticket is chosen. The command
contains no seed-specific answer, old atomic value, candidate, winner,
worker counts or pass flags. The visible issue omits the private result.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDispatch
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

structure Input where
  seed : Seed
  bits : Nat

def input (j : Job) : Input := ⟨j.seed,j.key.bits⟩

def Input.width (c : Input) := if c.bits ≤ 16 then 1 else 2
def Input.cap (c : Input) := if c.bits ≤ 16 then limit else rounds 2 * 65536

def Input.resume (c : Input) (n : Nat) :=
  if n < c.cap then
    if c.bits ≤ 16 || n % 65536 != 0 then Phase.ready else .poll
  else .done

def Input.initial (c : Input) : Pool :=
  ⟨List.replicate c.width {phase := c.resume 0},2^64-1,[]⟩

inductive Command where
  | poll (lane : Nat)
  | publish (lane : Nat)
  | issue (lane : Word)
  | complete (ticket : Nat)
  deriving DecidableEq

def forget : Op → Command
  | .poll _ lane _ _ => .poll lane
  | .publish _ lane _ _ => .publish lane
  | .probe _ p => .issue p.worker
  | .complete t => .complete t

inductive Public where
  | poll (lane base old : Nat)
  | publish (lane n old : Nat)
  | issue (lane n : Nat)
  | complete (ticket : Nat) (word : Word) (passed : Bool)
  deriving DecidableEq

def low (n : Nat) := BitVec.ofNat 32 n
def high (n : Nat) := BitVec.ofNat 32 (n / 2^32)

theorem split_nonce (x y : Word) :
    low (Statement.packedNonce x y) = x ∧ high (Statement.packedNonce x y) = y := by
  obtain ⟨_,lo,hi⟩ := Statement.limbs x y
  simp only [low,high,hi,← BitVec.toNat_inj,BitVec.toNat_ofNat,lo,Nat.mod_eq_of_lt y.isLt,
    and_self]

def key (c : Input) (n : Nat) : Words := List.ofFn c.seed ++ [low n,high n]

abbrev Oracle := Words → (Fin 8 → Word)
def concrete : Oracle := fun k => (Blake.hashes.hash k).get

theorem key_eq (c : Input) (x y : Word) :
    key c (Statement.packedNonce x y) = List.ofFn c.seed ++ [x,y] := by
  obtain ⟨lo,hi⟩ := split_nonce x y
  rw [key,lo,hi]

theorem raw (c : Input) (p : Packet) :
    concrete (key c p.value) = (Statement.workSeed c.seed p.lo p.hi).get := by
  rw [Packet.value,key_eq]
  rfl

theorem within {c : Input} {w i : Nat} (lane : w < c.width) (room : i < c.cap) :
    nonce c.width w i < limit := by
  unfold Input.cap at room
  unfold Input.width at lane ⊢
  split at room
  · rename_i h
    rw [ite_eq_left h] at lane ⊢
    unfold nonce
    omega
  · rename_i h
    rw [ite_eq_right h] at lane ⊢
    exact NativeWorkSchedule.nonce_bound lane room

structure Update where
  op : Op
  pool : Pool

inductive Request where
  | internal (next : Update)
  | ask (k : Words) (resume : Word → Update)

def Request.run (H : Oracle) : Request → Update
  | .internal next => next
  | .ask k resume => resume (H k 0)

structure Plan where
  visible : Public
  action : Request

def reservation (c : Input) (sid tick : Nat) (s : Pool) (w : Word) (i : Nat) : Plan :=
  let n := nonce c.width w.toNat i
  ⟨.issue w.toNat n,.ask (key c n) fun word =>
    let p : Packet := ⟨w,low n,high n,word,HashRead.passes word c.bits⟩
    let row := Lane.mk (.busy tick word.toNat) (i+1) none
    ⟨.probe sid p,{s with lanes := s.lanes.set w.toNat row,pending := (tick,p)::s.pending}⟩⟩

def dispatch (c : Input) (sid tick : Nat) (s : Pool) : Command → Option Plan
  | .poll w => do
    let x ← s.lanes[w]?
    guard (decide (x.phase = .poll))
    let base := nonce c.width w x.count
    let phase := if base < s.best then Phase.ready else .done
    return ⟨.poll w base s.best,.internal ⟨.poll sid w base s.best,
      {s with lanes := s.lanes.set w {x with phase}}⟩⟩
  | .publish w => do
    let x ← s.lanes[w]?
    let n ← x.hit
    guard (decide (x.phase = .offer))
    return ⟨.publish w n s.best,.internal ⟨.publish sid w n s.best,
      {s with lanes := s.lanes.set w {x with phase := .done},best := min s.best n}⟩⟩
  | .issue w => do
    let x ← s.lanes[w.toNat]?
    guard (decide (x.phase = .ready) && Observed.idle w.toNat s.pending &&
      w.toNat < c.width && x.count < c.cap)
    return reservation c sid tick s w x.count
  | .complete t => do
    let (p,live) ← Observed.pop t s.pending
    let x ← s.lanes[p.index]?
    guard (t < tick && decide (x.phase = .busy t p.raw.toNat))
    let serial := c.bits ≤ 16
    let phase := if p.passed then (if serial then Phase.done else .offer) else c.resume x.count
    let best := if p.passed && serial then p.value else s.best
    let row := Lane.mk phase x.count (if p.passed then some p.value else none)
    return ⟨.complete t p.raw p.passed,.internal ⟨.complete t,⟨s.lanes.set p.index row,best,live⟩⟩⟩

theorem issue {c : Input} {sid tick : Nat} {s : Pool} {w : Word} {p : Plan}
    (h : dispatch c sid tick s (.issue w) = some p) :
    ∃ x, s.lanes[w.toNat]? = some x ∧ x.phase = .ready ∧
      nonce c.width w.toNat x.count < limit ∧ p = reservation c sid tick s w x.count := by
  simp only [dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at h
  obtain ⟨x,lane,_,test,last⟩ := h
  split at test <;> try contradiction
  rename_i yes
  simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
  exact ⟨x,lane,yes.1.1.1,within yes.1.2 yes.2,(Option.some.inj last).symm⟩

theorem fill {j : Job} {p : Packet} {i : Nat}
    (valid : DenseWorkers.valid j p i = true) (s : Pool) (sid tick : Nat) :
    (reservation (input j) sid tick s p.worker i).action.run concrete =
      ⟨.probe sid p,{s with
        lanes := s.lanes.set p.index ⟨.busy tick p.raw.toNat,i+1,none⟩
        pending := (tick,p) :: s.pending}⟩ := by
  obtain ⟨_,_,n,word,pass⟩ := DenseWorkers.valid_iff.mp valid
  have eq : nonce (input j).width p.worker.toNat i = p.value := n.symm
  have ans : concrete (key (input j) p.value) 0 = p.raw := by rw [raw]; exact word.symm
  obtain ⟨lo,hi⟩ := split_nonce p.lo p.hi
  have same : (⟨p.worker,p.lo,p.hi,p.raw,HashRead.passes p.raw (input j).bits⟩ : Packet) = p := by
    rw [show (input j).bits = j.key.bits from rfl,← pass]
  simp only [reservation,Request.run,eq,ans]
  unfold Packet.value
  rw [lo,hi,same]
  rfl


variable {j : Job} {sid tick : Nat} {s t : Pool}

theorem reconstruct {o : Op} (ok : DenseWorkers.move j sid tick s o = some t) :
    ∃ plan, dispatch (input j) sid tick s (forget o) = some plan ∧
      plan.action.run concrete = ⟨o,t⟩ := by
  cases o with
  | poll k w base old =>
    simp only [DenseWorkers.move,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨x,lane,_,good,last⟩ := ok
    split at good <;> try contradiction
    rename_i test
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,phase⟩ := test
    cases last
    simp only [forget,dispatch,lane,phase,decide_true,guard,Bind.bind,pure,Option.bind_some]
    exact ⟨_,rfl,rfl⟩
  | publish k w n old =>
    simp only [DenseWorkers.move,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨x,lane,_,good,last⟩ := ok
    split at good <;> try contradiction
    rename_i test
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
    obtain ⟨⟨⟨rfl,rfl⟩,hit⟩,phase⟩ := test
    cases last
    simp only [forget,dispatch,lane,hit,phase,decide_true,guard,Bind.bind,pure,Option.bind_some]
    exact ⟨_,rfl,rfl⟩
  | complete id =>
    simp only [DenseWorkers.move,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨p,ps⟩,pop,x,lane,_,good,last⟩ := ok
    split at good <;> try contradiction
    rename_i test
    cases last
    simp only [forget,dispatch,pop,lane,test,guard,Bind.bind,pure,Option.bind_some]
    exact ⟨_,rfl,rfl⟩
  | probe k p =>
    simp only [DenseWorkers.move,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨x,lane,_,good,last⟩ := ok
    split at good <;> try contradiction
    rename_i test
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
    obtain ⟨⟨⟨rfl,phase⟩,idle⟩,valid⟩ := test
    cases last
    obtain ⟨lt,cap,_⟩ := DenseWorkers.valid_iff.mp valid
    refine ⟨_,?_,fill valid _ _ _⟩
    change s.lanes[p.worker.toNat]? = _ at lane
    change Observed.idle p.worker.toNat s.pending = true at idle
    change p.worker.toNat < (input j).width at lt
    change x.count < (input j).cap at cap
    simp only [forget,dispatch,lane,phase,lt,cap,idle,decide_true,Bool.true_and,guard,
      Bind.bind,pure,Option.bind_some]
    rfl

/-- Busy values and candidate flags are private until completion. Even a
different answer at this very ticket leaves the issued command unchanged. -/
def mask (p : Packet) : Packet := {p with raw := 0, passed := false}

def clean (x : Lane) : Lane :=
  match x.phase with
  | .busy t _ => {x with phase := .busy t 0}
  | _ => x

def visible (s : Pool) := (s.lanes.map clean,s.best,s.pending.map fun h => (h.1,mask h.2))

theorem masked {c : Input} {w : Word} {p : Plan}
    (ok : dispatch c sid tick s (.issue w) = some p) (H G : Oracle) :
    visible (p.action.run H).pool = visible (p.action.run G).pool ∧
    ∃ n, p.visible = .issue w.toNat n ∧
      ∀ F : Oracle, ∃ packet : Packet, (p.action.run F).op = .probe sid packet ∧
        packet.raw = F (key c n) 0 ∧ packet.passed = HashRead.passes packet.raw c.bits := by
  obtain ⟨x,_,_,_,rfl⟩ := issue ok
  constructor
  · simp only [reservation,Request.run,visible,List.map_set,List.map_cons]
    rfl
  · exact ⟨_,rfl,fun _ => ⟨_,rfl,rfl,rfl⟩⟩

theorem delivered {c : Input} {ticket : Nat} {p : Plan}
    (ok : dispatch c sid tick s (.complete ticket) = some p) :
    ∃ packet live, Observed.pop ticket s.pending = some (packet,live) ∧
      ticket < tick ∧ p.visible = .complete ticket packet.raw packet.passed ∧
      ∀ H : Oracle, (p.action.run H).pool.pending = live ∧
        (p.action.run H).op = .complete ticket := by
  simp only [dispatch,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨v,vs⟩,pop,_,_,_,ok,last⟩ := ok
  split at ok <;> try contradiction
  rename_i test
  cases last
  exact ⟨v,vs,pop,of_decide_eq_true (Bool.and_eq_true_iff.mp test).1,rfl,fun _ => ⟨rfl,rfl⟩⟩

#print axioms split_nonce
#print axioms key_eq
#print axioms raw
#print axioms within
#print axioms issue
#print axioms fill
#print axioms reconstruct
#print axioms masked
#print axioms delivered

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDispatch
