import NativeWorkAppDenseEightBudget

/-!
For this key width no partial exposure is possible. The relevant
projection retains order and duplicates. Recover any earlier full
answer, or keep all six active reply cells unobserved.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEightKeys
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
open DenseDispatch (Oracle concrete)
open DenseJournal (search nextCall)
open DenseContest (Policy)
open DenseHarvest (answer)
open DenseBeforeFresh (Stage pause)
open DenseProposal (produce blank packet)
open DenseOpening (resume)
open DenseWhir (Fold)
open DenseBatch (gamma)
open DenseHandoff (task dest out)
open DenseBoundary (base)
open DenseAffineBase (leaves)
open DenseSerialFFT (columns)
open DenseBaseComplete (view)
open DenseJobCut (prior bytes)
open DenseVectors (Col)
open scoped Classical
attribute [local irreducible] DenseLaunch.gkr DenseConnection.next
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseOutside.value
attribute [local irreducible] DenseWhir.update DenseWhir.ordered DenseBaseCall.run
attribute [local irreducible] DenseContest.search Gkr.draw
attribute [local irreducible] DenseSerialFFT.columns DenseOpening.resume DenseMixing.mix
attribute [local irreducible] DenseWireShift.fromWire DenseWhir.gate DenseWhir.commit DenseWhir.fresh
open DenseEightLog (Bound)
open DensePaths (Leaves)
open DenseBranches (node forest)
attribute [local irreducible] DenseStages.stage
open DenseDriver (Exposure partialKey)
open DensePrior (Log)
open DenseExposure (seen)
open DenseSixCells (cells extra)
open Finset
local notation "dec6" => Host.Tower.decode
def keys (xs : Log) := (DenseEightLog.keep xs).map partialKey

variable {xs : Log} {n : Nat} {k : Words}

theorem length (ok : DenseEightLog.Valid n xs) : (keys xs).length ≤ n := by
  rw [keys,List.length_map]
  exact ok.2

theorem recorded (ok : DenseEightLog.Valid n xs) (mem : k ∈ keys xs) :
    ∃ d, Exposure.full k d ∈ xs := by
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨hit,len⟩ := List.mem_filter.mp h
  cases x with
  | partialWord key w =>
    have eq := ok.1 _ _ hit
    simp [partialKey,eq] at len
  | full key d => exact ⟨d,hit⟩

theorem used (len : k.length = 8) (i : Fin 8) (mem : (k,i) ∈ seen xs) :
    k ∈ keys xs := by
  obtain ⟨x,h,slot⟩ := mem_biUnion.mp mem
  have eq : partialKey x = k := by
    cases x with
    | partialWord a w =>
      rw [DenseExposure.slots,mem_singleton] at slot
      exact (Prod.mk.inj slot).1.symm
    | full a d =>
      obtain ⟨_,_,eq⟩ := mem_image.mp slot
      exact (Prod.mk.inj eq).1
  exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨List.mem_toFinset.mp h,
    by simp [eq,len]⟩,eq⟩

theorem all (ok : DenseEightLog.Valid n xs) (hit : k ∈ keys xs) (i : Fin 8) :
    (k,i) ∈ seen xs := by
  obtain ⟨d,mem⟩ := recorded ok hit
  exact mem_biUnion.mpr ⟨.full k d,List.mem_toFinset.mpr mem,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

theorem repeated (ok : DenseEightLog.Valid n xs) (hit : k ∈ keys xs) :
    extra k (seen xs) = 0 := by
  have sub : cells k ⊆ seen xs := by
    intro c mem
    obtain ⟨_,_,rfl⟩ := mem_image.mp mem
    exact all ok hit _
  rw [extra,sdiff_eq_empty_iff_subset.mpr sub,card_empty]

theorem new_key (len : k.length = 8) (miss : k ∉ keys xs) :
    extra k (seen xs) = 6 := by
  apply DenseSixCells.new_count
  apply disjoint_left.mpr
  intro c mem h
  obtain ⟨i,_,rfl⟩ := mem_image.mp mem
  exact miss (used len _ h)

theorem exact_count (ok : DenseEightLog.Valid n xs) (len : k.length = 8) :
    extra k (seen xs) = if k ∈ keys xs then 0 else 6 := by
  split
  · exact repeated ok ‹_›
  · exact new_key len ‹_›

theorem job (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) (length : e.length = 42)
    (H : Oracle) (s : Seed) :
    let xs := (prior jobs a v e H).log
    (keys xs).length ≤ 54 ∧
      extra (List.ofFn s) (seen xs) = if List.ofFn s ∈ keys xs then 0 else 6 := by
  have h := DenseEightBudget.job length jobs v a H
  exact ⟨DenseEightKeys.length h,exact_count h (by simp)⟩
#print axioms length
#print axioms recorded
#print axioms used
#print axioms all
#print axioms repeated
#print axioms new_key
#print axioms exact_count
#print axioms job

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEightKeys
