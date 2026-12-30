import NativeWorkAppDenseSerialMass
import NativeWorkParallel

/-!
Relate the driver to the range scan and the schedule's recorded
attempts. On exhaustion the recorded prefix describes the charged
queries only. There is no driver report or winning digest.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSerial.Scan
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
open NativeWorkSchedule (scan lastPass Recorded serial_report)
open DenseCharges (shortKey longKey)
attribute [local irreducible] limit

variable {H : Oracle} {c : Spec} {n i : Nat}

def path (H : Oracle) (c : Spec) :=
  scan (fun _ => false) (passes H c) (List.range limit)

theorem loop (endAt : EndAt H c n) (r : Nat) (atEnd : i+r = n) :
    scan (fun _ => false) (passes H c) (List.range' i (limit-i)) =
      List.range' i (Mass.count n-i) := by
  induction r generalizing i with
  | zero =>
    simp only [Nat.add_zero] at atEnd
    subst i
    by_cases room : n < limit
    · rw [show limit-n = (limit-(n+1))+1 by omega,List.range'_succ,scan]
      simp [endAt.hit room,Mass.count,room]
    · have eq : limit = n := by have := endAt.bounded; omega
      simp [eq,Mass.count,scan]
  | succ r ih =>
    have bound := endAt.bounded
    have lt : i < n := by omega
    have le : n ≤ Mass.count n := by unfold Mass.count; split <;> omega
    rw [show limit-i = (limit-(i+1))+1 by omega,List.range'_succ,scan,
      show Mass.count n-i = (Mass.count n-(i+1))+1 by omega,List.range'_succ]
    simp [endAt.missed i lt,ih (by omega : i+1+r = n)]

theorem path_eq (endAt : EndAt H c n) :
    path H c = List.range (Mass.count n) := by
  simpa only [path,List.range_eq_range',Nat.sub_zero] using loop endAt n (Nat.zero_add n)

def hit (n : Nat) := if n < limit then some n else none

theorem last (endAt : EndAt H c n) :
    lastPass (passes H c) (path H c) = hit n := by
  rw [lastPass,path_eq endAt]
  by_cases room : n < limit
  · simp [Mass.count,room,List.range_succ,Option.filter,endAt.hit room,hit]
  · rw [Mass.count,ite_eq_right room,hit,ite_eq_right room]
    cases h : (List.range n).getLast? with
    | none => rfl
    | some u =>
      have lt := List.mem_range.mp (List.mem_of_getLast? h)
      simp [Option.filter,endAt.missed u lt]

theorem recorded (endAt : EndAt H c n) :
    Recorded (passes H c) [Mass.count n] [hit n] := by
  have eq := serial_report (passes H c) limit
  change Recorded _ [(path H c).length] [lastPass _ (path H c)] at eq
  rwa [last endAt,path_eq endAt,List.length_range] at eq

theorem charged (bits : c.bits ≤ 16) (endAt : EndAt H c n) (start sid : Nat) :
    let z := run H (pick c start) Run.fuelBound ⟨start,sid,.idle⟩ []
    z.reads.filterMap shortKey = (path H c).map (key c) ∧
    z.reads.filterMap longKey = (hit n).toList.map (key c) ∧
    path H c = NativeWorkSchedule.candidates [Mass.count n] ∧ Recorded (passes H c) [Mass.count n] [hit n] := by
  obtain ⟨a,b⟩ := Mass.ordered H c start sid n
  simp only [Run.search bits endAt (Run.sufficient endAt.bounded),a,b,path_eq endAt,
    NativeWorkSchedule.serial]
  exact ⟨trivial,by unfold hit; split <;> rfl,trivial,recorded endAt⟩

#print axioms loop
#print axioms path_eq
#print axioms last
#print axioms recorded
#print axioms charged

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSerial.Scan
