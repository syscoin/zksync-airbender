import NativeWorkAppDenseDriver

/-!
The single-worker branch of the standalone CPU work loop. The driver
has an absolute tick, so an issue at nonce i owns ticket start+2*i+1.
A completion discloses the pass flag. Stop on the last miss without
trying to finalize a sentinel. No work counters are controller inputs.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSerial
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

def ticket (start i : Nat) : Nat := start + 2*i + 1

def pick (c : Spec) (start : Nat) : Controller
  | [] => some (.launch c)
  | .launch _ :: _ => some (.worker (.issue 0))
  | .worker (.issue _ n) :: _ => some (.worker (.complete (ticket start n)))
  | .worker (.complete _ _ true) :: _ => some .join
  | .worker (.complete t _ false) :: _ =>
    if t + 2 < ticket start limit then some (.worker (.issue 0)) else none
  | .join _ :: _ => some .digest
  | .digest _ :: _ => some .report
  | _ => none

def waiting (c : Spec) (i : Nat) : Pool :=
  ⟨[⟨c.resume i,i,none⟩],2^64 - 1,[]⟩

def packet (c : Spec) (i : Nat) (w : Word) : Packet :=
  ⟨0,low i,high i,w,HashRead.passes w c.bits⟩

def pending (c : Spec) (i t : Nat) (w : Word) : Pool :=
  ⟨[⟨.busy t w.toNat,i+1,none⟩],2^64 - 1,[(t,packet c i w)]⟩

def winner (i : Nat) : Pool := ⟨[⟨.done,i+1,some i⟩],i,[]⟩

def issue (c : Spec) (sid i t : Nat) : Node :=
  .probe (key c i) fun w =>
    ⟨⟨t+1,sid,.live c (pending c i t w)⟩,.worker (.issue 0 i),.work (.probe sid (packet c i w))⟩

def finish (c : Spec) (sid t : Nat) (w : Word) (hit : Bool) (p : Pool) : Node :=
  .skip ⟨⟨t+2,sid,.live c p⟩,.worker (.complete t w hit),.work (.complete t)⟩

theorem packed {i : Nat} (lt : i < limit) :
    Statement.packedNonce (low i) (high i) = i := by
  unfold limit at lt
  simp only [Statement.packedNonce,low,high,BitVec.toNat_ofNat]
  omega

variable {c : Spec} {i : Nat}

theorem launch (bits : c.bits ≤ 16) (start sid : Nat) :
    DenseDriver.next ⟨start,sid,.idle⟩ (.launch c) =
      some (.skip ⟨⟨ticket start 0,sid,.live c (waiting c 0)⟩,.launch c,.start sid⟩) := by
  have le : c.bits ≤ 32 := by omega
  simp only [DenseDriver.next,le,guard,Bind.bind,pure,Option.bind_some,Input.initial,
    Input.width,bits,↓reduceIte]
  rfl

theorem reserve (bits : c.bits ≤ 16) (lt : i < limit) (sid t : Nat) :
    DenseDriver.next ⟨t,sid,.live c (waiting c i)⟩ (.worker (.issue 0)) =
      some (issue c sid i t) := by
  have phase : c.resume i = .ready := by simp [Input.resume,Input.cap,bits,lt]
  have work : c.width = 1 := ite_eq_left bits
  have room : i < c.cap := by simpa [Input.cap,bits] using lt
  simp [DenseDriver.next,DenseDispatch.dispatch,waiting,phase,room,work,Observed.idle,
    guard,Bind.bind,pure,DenseDispatch.reservation,CPU.Bridge.Worker.serial_index]
  rfl

theorem deliver (bits : c.bits ≤ 16) (lt : i < limit) (sid t : Nat) (w : Word) :
    DenseDriver.next ⟨t+1,sid,.live c (pending c i t w)⟩ (.worker (.complete t)) =
      some (finish c sid t w (HashRead.passes w c.bits)
        (if HashRead.passes w c.bits then winner i else waiting c (i+1))) := by
  cases h : HashRead.passes w c.bits <;>
    simp [DenseDriver.next,DenseDispatch.dispatch,pending,packet,Observed.pop,Packet.index,
      Packet.value,packed lt,bits,h,guard,Bind.bind,pure] <;> rfl

theorem join (lt : i < limit) (c : Spec) (sid t : Nat) :
    DenseDriver.next ⟨t,sid,.live c (winner i)⟩ .join =
      some (.skip ⟨⟨t+1,sid,.verify (DenseDriver.summary c (winner i))⟩,
        .join i,.event (2*sid)⟩) := by
  have close : DenseDriver.close c (winner i) = true := by
    simp [DenseDriver.close,winner,lt]
  simp only [DenseDriver.next,close,guard,Bind.bind,pure]
  rfl

theorem step (H : Oracle) {ctl : Controller} {pre : List Signal} {s : Cursor}
    {cmd : Choice} {n : Node} (atCmd : ctl pre = some cmd)
    (st : DenseDriver.next s cmd = some n) (m : Nat) :
    run H ctl (m+1) s pre =
      prepend H n (run H ctl m (n.run H).state ((n.run H).notice::pre)) := by
  rw [DenseDriver.run]
  split
  · rename_i stop
    simp only [DenseDriver.next,stop] at st
    contradiction
  · simp only [atCmd,st]

def passes (H : Oracle) (c : Spec) (i : Nat) := HashRead.passes (H (key c i) 0) c.bits

/-- The endpoint is exclusive on exhaustion. In particular a last-eligible
hit has one more issued query than its zero-based index. -/
structure EndAt (H : Oracle) (c : Spec) (n : Nat) : Prop where
  bounded : n ≤ limit
  missed : ∀ i < n, passes H c i = false
  hit : n < limit → passes H c n = true

theorem endpoint (H : Oracle) (c : Spec) : ∃! n, EndAt H c n := by
  classical
  let P := fun n => n < limit ∧ passes H c n = true
  have ex : ∃ n, EndAt H c n := by
    by_cases e : ∃ n, P n
    · exact ⟨Nat.find e,(Nat.find_spec e).1.le,fun i lt =>
        Bool.eq_false_iff.mpr fun h => Nat.find_min e lt ⟨lt.trans (Nat.find_spec e).1,h⟩,
        fun _ => (Nat.find_spec e).2⟩
    · exact ⟨limit,le_rfl,fun i lt => Bool.eq_false_iff.mpr fun h => e ⟨i,lt,h⟩,
        fun h => False.elim (Nat.lt_irrefl _ h)⟩
  obtain ⟨n,a⟩ := ex
  refine ⟨n,a,fun i b => ?_⟩
  rcases lt_trichotomy i n with lt|eq|gt
  · have hit := b.hit (lt.trans_le a.bounded)
    rw [a.missed i lt] at hit
    contradiction
  · exact eq
  · have hit := a.hit (gt.trans_le b.bounded)
    rw [b.missed n gt] at hit
    contradiction

#print axioms packed
#print axioms launch
#print axioms reserve
#print axioms deliver
#print axioms join
#print axioms step
#print axioms endpoint

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSerial
