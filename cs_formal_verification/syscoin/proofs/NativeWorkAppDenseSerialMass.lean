import NativeWorkAppDenseSerialRun
import NativeWorkAppDenseDomain

/-!
Ordered charges for the autonomous serial search. Account on the
original finite block table. A verification rereads the winning probe
and exposes seven additional words in this one-search experiment.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSerial.Mass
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
open DenseSerial.Run
open DenseCharges (shortKey longKey partialKeys fullKeys)
open DenseExposure (seen)
open scoped Classical
noncomputable section
attribute [local irreducible] Fintype.card

variable {c d : Spec} {H : Oracle} {i j n : Nat}

/-- The raw key includes just the eight seed words and the physical
nonce, independent of threshold, width and job index. -/
theorem key_iff (li : i < limit) (lj : j < limit) :
    key c i = key d j ↔ List.ofFn c.seed = List.ofFn d.seed ∧ i = j := by
  unfold key
  constructor
  · intro eq
    have front := congrArg (List.take 8) eq
    have back := congrArg (List.drop 8) eq
    have len (s : Spec) : (List.ofFn s.seed).length = 8 := List.length_ofFn
    rw [List.take_append_of_le_length (le_of_eq (len c).symm),
      List.take_append_of_le_length (le_of_eq (len d).symm),
      List.take_of_length_le (len c).le,List.take_of_length_le (len d).le] at front
    rw [List.drop_append_of_le_length (le_of_eq (len c).symm),
      List.drop_append_of_le_length (le_of_eq (len d).symm),
      List.drop_eq_nil_of_le (len c).le,List.drop_eq_nil_of_le (len d).le] at back
    simp only [List.nil_append,List.cons.injEq,and_true] at back
    exact ⟨front,by rw [← packed li,back.1,back.2,packed lj]⟩
  · rintro ⟨eq,rfl⟩
    rw [eq]

theorem worker_key {u v : Nat} (a : u < c.width) (b : v < d.width)
    (li : i < c.cap) (lj : j < d.cap) :
    key c (nonce c.width u i) = key d (nonce d.width v j) ↔
      List.ofFn c.seed = List.ofFn d.seed ∧ nonce c.width u i = nonce d.width v j :=
  key_iff (DenseDispatch.within a li) (DenseDispatch.within b lj)

theorem prefix_keys (H : Oracle) (c : Spec) (start sid i r : Nat) (z : Result) :
    let es := (prefixOf H c start sid z i r).reads
    es.filterMap shortKey = (List.range' i r).map (key c) ++ z.reads.filterMap shortKey ∧
    es.filterMap longKey = z.reads.filterMap longKey := by
  induction r generalizing i with
  | zero => simp [prefixOf]
  | succ r ih =>
    obtain ⟨a,b⟩ := ih (i+1)
    simp only [prefixOf,addPair,List.filterMap_cons,shortKey,longKey,List.range'_succ,
      List.map_cons,List.cons_append,a,b,and_self]

def count (n : Nat) := if n < limit then n+1 else n

theorem ordered (H : Oracle) (c : Spec) (start sid n : Nat) :
    let es := (Run.expected H c start sid n).reads
    es.filterMap shortKey = (List.range (count n)).map (key c) ∧
    es.filterMap longKey = if n < limit then [key c n] else [] := by
  obtain ⟨a,b⟩ := prefix_keys H c start sid 0 n (ending H c start sid n)
  simp only [Run.expected,a,b,← List.range_eq_range']
  by_cases lt : n < limit <;>
    simp [count,lt,ending,addPair,success,List.range_succ,List.filterMap_cons,shortKey,longKey]

theorem count_le (le : n ≤ limit) : count n ≤ limit := by
  unfold count
  split <;> omega

theorem distinct (c : Spec) (le : n ≤ limit) :
    ((List.range (count n)).map (key c)).Nodup := by
  have bound := count_le le
  apply List.Nodup.map_on _ List.nodup_range
  intro u hu v hv eq
  exact ((key_iff ((List.mem_range.mp hu).trans_le bound)
    ((List.mem_range.mp hv).trans_le bound)).mp eq).2

def words (n : Nat) := if n < limit then n+8 else n

theorem support (H : Oracle) (c : Spec) (start sid : Nat) (le : n ≤ limit) :
    (seen (Run.expected H c start sid n).reads).card = words n := by
  obtain ⟨small,big⟩ := ordered H c start sid n
  have sub : fullKeys (Run.expected H c start sid n).reads ⊆
      partialKeys (Run.expected H c start sid n).reads := by
    rw [fullKeys,partialKeys,small,big]
    by_cases lt : n < limit
    · rw [ite_eq_left lt]
      intro k hk
      rw [List.mem_toFinset,List.mem_singleton] at hk
      rw [hk,List.mem_toFinset]
      exact List.mem_map.mpr ⟨n,List.mem_range.mpr (by simp [count,lt]),rfl⟩
    · simp [lt]
  rw [DenseCharges.card_cells _ sub,partialKeys,fullKeys,small,big,
    List.toFinset_card_of_nodup (distinct c le),List.length_map,List.length_range]
  by_cases lt : n < limit <;> simp [lt,count,words]

theorem mass (e : Nat) (bits : c.bits ≤ 16) (endAt : EndAt H c n) :
    (DenseDomain.matching e H (pick c 0) fuelBound).card * (2^32)^(words n) =
      Fintype.card (Blocks.Table e) := by
  have eq := DenseDomain.exact_count e H (pick c 0) fuelBound
  rw [DenseDriver.drive,DenseDriver.boot,search bits endAt (sufficient endAt.bounded),
    support H c 0 0 endAt.bounded] at eq
  exact eq

#print axioms key_iff
#print axioms worker_key
#print axioms prefix_keys
#print axioms ordered
#print axioms count_le
#print axioms distinct
#print axioms support
#print axioms mass

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSerial.Mass
