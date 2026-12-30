import NativeWorkAppDenseWireReport

/-!
Associate prior full hash answers to the message already in their
journal entry. A partial word never supplies an eight-word answer.
This is a projection of the ordered journal, with the original
entries and their multiplicities preserved.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrior
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDriver (Exposure Fits)
open DenseDispatch (Oracle concrete)
open DenseWhir (digest)
attribute [local irreducible] DenseWhir.digest
local notation "dec6" => Host.Tower.decode
abbrev Log := List Exposure

def full (log : Log) (m d : Words) :=
  ∃ v, Exposure.full m v ∈ log ∧ List.ofFn v = d

def recorded (d : Words) : Log → Option Words
  | [] => none
  | .partialWord _ _ :: tail => recorded d tail
  | .full k v :: tail => if List.ofFn v == d then some k else recorded d tail

variable {log : Log} {d k : Words} {H : Oracle}

theorem source (h : recorded d log = some k) : full log k d := by
  induction log with
  | nil => cases h
  | cons e tail ih =>
    cases e with
    | partialWord _ _ =>
      obtain ⟨v,m,key⟩ := ih h
      exact ⟨v,List.mem_cons_of_mem _ m,key⟩
    | full key v =>
      rw [recorded] at h
      split at h
      · rename_i eq
        cases h
        exact ⟨v,List.mem_cons_self,beq_iff_eq.mp eq⟩
      · obtain ⟨w,m,eq⟩ := ih h
        exact ⟨w,List.mem_cons_of_mem _ m,eq⟩

theorem exists_record (h : full log k d) : ∃ w, recorded d log = some w := by
  obtain ⟨v,mem,rfl⟩ := h
  induction log with
  | nil => contradiction
  | cons e tail ih =>
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact ⟨k,by simp [recorded]⟩
    obtain ⟨w,found⟩ := ih inTail
    cases e with
    | partialWord _ _ => exact ⟨w,found⟩
    | full k' _ =>
      rw [recorded]
      split
      · exact ⟨k',rfl⟩
      · exact ⟨w,found⟩

theorem same_answer (h : full log k d) (fits : Fits H log) : List.ofFn (H k) = d := by
  obtain ⟨v,mem,eq⟩ := h
  have actual : H k = v := fits _ mem
  rw [actual,eq]

theorem visible (h : full log k d) (fits : Fits H log) :
    Exposure.full k (H k) ∈ log := by
  obtain ⟨v,mem,_⟩ := h
  have actual : H k = v := fits _ mem
  rw [actual]
  exact mem

theorem append (a b : Log) (d : Words) :
    recorded d (a ++ b) = (recorded d a).or (recorded d b) := by
  induction a with
  | nil => rfl
  | cons e a ih =>
    cases e with
    | partialWord _ _ => exact ih
    | full k v =>
      rw [List.cons_append,recorded,recorded]
      split
      · rfl
      · exact ih

def Exception (log : Log) (k : Words) :=
  Exposure.full k (concrete k) ∉ log ∨
    (Exposure.full k (concrete k) ∈ log ∧
      ∃ other, Exposure.full other (concrete other) ∈ log ∧
        other ≠ k ∧ DenseWhir.digest other = DenseWhir.digest k)

theorem explain (fits : Fits concrete log)
    (different : recorded (DenseWhir.digest k) log ≠ some k) : Exception log k := by
  by_cases mem : Exposure.full k (concrete k) ∈ log
  · have fullKey : full log k (DenseWhir.digest k) := by
      exact ⟨concrete k,mem,by unfold DenseWhir.digest; rfl⟩
    obtain ⟨w,found⟩ := exists_record fullKey
    have earlier := source found
    refine .inr ⟨mem,w,visible earlier fits,fun eq => different (eq ▸ found),?_⟩
    rw [DenseWhir.digest]
    exact same_answer earlier fits
  · exact .inl mem

#print axioms source
#print axioms exists_record
#print axioms same_answer
#print axioms visible
#print axioms append
#print axioms explain

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrior
