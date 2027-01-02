import NativeWorkAppDenseLocks

/-!
A decreasing bound for the two-worker caller. Polls cost one step
per entered block, including a possible stop before issuing. The last
hit in each lane can still incur a publication. The other lane's
potential does not depend on the current published minimum.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRank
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

def body (n : Nat) := 2*n + n/65536

def value (c : Input) (x : Lane) : Nat :=
  let left := c.cap - x.count
  match x.phase with
  | .done => 0
  | .offer => 1
  | .busy _ _ => body left + 2
  | .ready => body (left-1) + 3
  | .poll => body left + 1

def rank (c : Input) (s : Pool) := (s.lanes.map (value c)).sum

def cap := NativeWorkSchedule.rounds 2 * 65536
def cost := 2 * (body cap + 1)

theorem initial (multi : 16 < c.bits) : rank c c.initial = cost := by
  have size : c.width = 2 := ite_eq_right (by omega)
  have maxCount : c.cap = cap := ite_eq_right (by omega)
  have initial : c.resume 0 = .poll := by
    have pos : 0 < cap := by decide +kernel
    simp [Input.resume,maxCount,pos,show ¬c.bits ≤ 16 by omega]
  rw [rank,Input.initial,size]
  change value c ⟨c.resume 0,0,none⟩ + (value c ⟨c.resume 0,0,none⟩ + 0) = _
  simp [value,initial,maxCount,cost,two_mul]

theorem constants :
    cap = 9223372036854710272 ∧ 2*cap + 131070 = limit ∧
      cost+5 = 36893769622395551749 := by decide +kernel

theorem change_one {xs : List Lane} {y : Lane} (atPos : xs[i]? = some x)
    (less : value c y < value c x) :
    ((xs.set i y).map (value c)).sum < (xs.map (value c)).sum := by
  induction xs generalizing i with
  | nil => simp at atPos
  | cons z zs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atPos
      subst z
      simpa using Nat.add_lt_add_right less (zs.map (value c)).sum
    | succ j =>
      simp only [List.getElem?_cons_succ] at atPos
      simpa using Nat.add_lt_add_left (ih atPos) (value c z)

theorem block (multi : 16 < c.bits) (lt : i < c.cap) (eq : i % 65536 = 0) :
    body (c.cap-i-1) + 3 < body (c.cap-i) + 1 := by
  have maxCount : c.cap = NativeWorkSchedule.rounds 2 * 65536 := ite_eq_right (by omega)
  unfold body
  omega

theorem resumed (c : Input) (n : Nat) :
    value c ⟨c.resume n,n,none⟩ < body (c.cap-n) + 2 := by
  unfold Input.resume
  split
  · split <;> simp only [value,body] <;> omega
  · simp only [value]
    omega

theorem decreases (H : Oracle) {cmd : Command} {v : Plan} (multi : 16 < c.bits)
    (ok : Safe c t s) (step : DenseDispatch.dispatch c sid t s cmd = some v) :
    rank c (v.action.run H).pool < rank c s := by
  unfold rank
  cases cmd with
  | issue w =>
    obtain ⟨x,lane,ready,_,rfl⟩ := DenseDispatch.issue step
    simp only [reservation,DenseDispatch.Request.run]
    apply change_one lane
    simp [value,ready,Nat.sub_sub]
  | poll i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,lane,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have poll := of_decide_eq_true h
    cases out
    have room := ok.lanes _ _ lane
    simp only [Valid,poll] at room
    apply change_one lane
    split
    · simp only [value,poll]
      exact block multi room.1 room.2
    · simp [value,poll]
  | publish i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,lane,_,_,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have offer := of_decide_eq_true h
    cases out
    apply change_one lane
    simp [value,offer]
  | complete k =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at step
    obtain ⟨⟨q,ys⟩,found,x,lane,_,_,out⟩ := step
    obtain ⟨_,⟨y,other,busy⟩,_⟩ := DenseLocks.popped ok found
    rw [lane] at other
    cases other
    cases out
    apply change_one lane
    cases q.passed
    · simpa only [value,busy,Bool.false_eq_true,↓reduceIte] using resumed c x.count
    · simp [value,busy,show ¬c.bits ≤ 16 by omega]

#print axioms initial
#print axioms constants
#print axioms change_one
#print axioms block
#print axioms resumed
#print axioms decreases

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRank
