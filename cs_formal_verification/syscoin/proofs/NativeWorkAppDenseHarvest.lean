import NativeWorkAppDenseInsertion

/-!
Read the result from the serial worker's public signals, without
asking the oracle for a second, independent answer. A miss at the
limit gives no seed. The journal still includes every tested word.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHarvest
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open Blocks.Concrete
open DenseDispatch (Oracle concrete key low high)
open DenseDriver (Spec Signal Result)
open DenseJournal (search)
open DenseSerial (EndAt passes)
open DenseSerial.Run (expected ending prefixOf addPair success)
open NativeWorkSchedule (limit)
local notation "dec6" => Host.Tower.decode

def finish : List Signal → Option (Nat × Seed)
  | .launch _ :: ss | .worker _ :: ss => finish ss
  | [.join n,.digest ws,.report _] => some (n,⟨ws.toArray⟩)
  | _ => none

def answer (r : Result) := finish r.signals

variable {H : Oracle} {c : Spec} {n : Nat}

theorem prior (H : Oracle) (c : Spec) (z : Result) (i k : Nat) :
    answer (prefixOf H c 0 0 z i k) = answer z := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [prefixOf,answer,addPair,finish]
    exact ih (i+1)

theorem seed (H : Oracle) (k : Words) :
    Seed.mk (List.ofFn (H k)).toArray = (DenseCascade.hashes H).hash k := by
  change Seed.mk _ = Seed.mk (Array.ofFn (H k))
  congr 1

theorem result (H : Oracle) (c : Spec) (n : Nat) :
    answer (DenseSerial.Run.expected H c 0 0 n) =
      if n < limit then some (n,(DenseCascade.hashes H).hash (key c n)) else none := by
  change answer (prefixOf H c 0 0 (ending H c 0 0 n) 0 n) = _
  rw [prior,ending]
  split
  · simp only [answer,addPair,success,finish,seed]
  · rfl

theorem computed (bits : c.bits ≤ 16) (atEnd : EndAt H c n) :
    (search c H).value = DenseSerial.Run.expected H c 0 0 n :=
  DenseSerial.Run.search bits atEnd (DenseSerial.Run.sufficient atEnd.bounded) 0 0

theorem outcome (bits : c.bits ≤ 16) (atEnd : EndAt H c n) :
    answer (search c H).value =
      if n < limit then some (n,(DenseCascade.hashes H).hash (key c n)) else none := by
  rw [computed bits atEnd,result]

theorem count (bits : c.bits ≤ 16) (atEnd : EndAt H c n) :
    (search c H).log.length = if n < limit then n+2 else n := by
  change (search c H).value.reads.length = _
  rw [computed bits atEnd]
  have h := (DenseSerial.Run.stopped H c 0 0 n).2
  split <;> rename_i a <;> simp only [a,↓reduceIte] at h
  · exact h.2.2
  · exact h.2.2


variable {d : Seed}

theorem returned (bits : c.bits ≤ 16)
    (someAns : answer (search c H).value = some (n,d)) :
    EndAt H c n ∧ n < limit ∧ (search c H).log.length = n+2 ∧
      d = (DenseCascade.hashes H).hash (key c n) ∧ HashRead.passes (d 0) c.bits = true := by
  obtain ⟨i,e,_⟩ := DenseSerial.endpoint H c
  rw [outcome bits e] at someAns
  split at someAns
  · rename_i lt
    cases someAns
    refine ⟨e,lt,by rw [count bits e,ite_eq_left lt],rfl,?_⟩
    rw [DenseCascade.lanes]
    exact e.hit lt
  · contradiction

theorem exhausted (bits : c.bits ≤ 16)
    (noAns : answer (search c H).value = none) :
    (∀ i < limit, DenseSerial.passes H c i = false) ∧ (search c H).log.length = limit := by
  obtain ⟨i,e,_⟩ := DenseSerial.endpoint H c
  rw [outcome bits e] at noAns
  split at noAns
  · contradiction
  · rename_i over
    have eq := Nat.le_antisymm e.bounded (Nat.le_of_not_lt over)
    subst i
    exact ⟨e.missed,by rw [count bits e,ite_eq_right over]⟩

theorem concrete_return (bits : c.bits ≤ 16)
    (someAns : answer (search c concrete).value = some (n,d)) :
    d = Statement.workSeed c.seed (low n) (high n) ∧ HashRead.passes (d 0) c.bits = true := by
  obtain ⟨_,_,_,eq,p⟩ := returned bits someAns
  rw [DenseCascade.honest] at eq
  exact ⟨eq,p⟩

#print axioms prior
#print axioms seed
#print axioms result
#print axioms computed
#print axioms outcome
#print axioms count
#print axioms returned
#print axioms exhausted
#print axioms concrete_return

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHarvest
