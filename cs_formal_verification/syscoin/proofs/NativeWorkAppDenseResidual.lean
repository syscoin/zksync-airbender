import NativeWorkAppDenseOldBudget

/-!
The remaining event is a repeated actual winner with a full reply
before the contest whose output was itself an eight-word query.
Retain the two different occurrences. Cardinality four applies to
the earlier candidate list and is not a probability bound.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseResidual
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
open DenseJournal (Call Checked nextCall)
open DenseEightKeys (keys)
open DenseDomain (oracle)
open DenseEightLog (Bound)
open Finset
open scoped Classical
attribute [local irreducible] Fintype.card DenseDomain.domain
open DenseContest (Policy)
open DensePaths (Leaves)
open DenseHarvest (answer)
open DenseBeforeFresh (pause)
open DenseChainPrice (extend)
open DenseAffineBase (leaves)
open DenseBaseComplete (view)
open DenseSerialFFT (columns)
attribute [local irreducible] DenseOutside.run DenseContest.search DenseDepot.build
attribute [local irreducible] DenseSerialFFT.columns DenseWhir.update Gkr.draw
open DenseExposure (seen)
open DenseCountReply (visit)
open DenseDriver (partialKey)
attribute [local irreducible] DenseJournal.tables
open DenseDriver (Exposure)
open DenseStarter (priorHit)
open DenseDispatch (key)
local notation "dec6" => Host.Tower.decode
noncomputable section

def recorded (p : DenseHop.Path) (a : Policy) (H : Oracle) :=
  ∃ s i d, (p H).value = some s ∧
    answer (DenseContest.search (DenseRace.spec s) a H).value = some (i,d) ∧
    let k := key (DenseRace.spec s) i
    Exposure.full k (H k) ∈ (p H).log ∧ List.ofFn (H k) ∈ keys (p H).log

variable {k : Words} {p : DenseHop.Path} {a : Policy} {H : Oracle}
    {xs : DensePrior.Log} {e : Words}

theorem earlier (reuse : ¬ Disjoint (seen xs) (visit k)) :
    k ∈ xs.map partialKey := by
  obtain ⟨c,prior,hit⟩ := not_disjoint_iff.mp reuse
  obtain ⟨i,_,rfl⟩ := mem_image.mp hit
  obtain ⟨x,h,mem⟩ := mem_biUnion.mp prior
  refine List.mem_map.mpr ⟨x,List.mem_toFinset.mp h,?_⟩
  cases x with
  | partialWord b w =>
    rw [DenseExposure.slots,mem_singleton] at mem
    exact (Prod.mk.inj mem).1.symm
  | full b d =>
    obtain ⟨_,_,eq⟩ := mem_image.mp mem
    exact (Prod.mk.inj eq).1

theorem sufficient (h : recorded p a H) : priorHit p a H := by
  obtain ⟨s,i,d,ready,win,mem,found⟩ := h
  refine ⟨s,i,d,ready,win,?_,found⟩
  apply not_disjoint_iff.mpr
  refine ⟨(key (DenseRace.spec s) i,0),?_,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  exact mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr mem,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩

theorem cover (jobs : Masks.Jobs) (v : View) (length : e.length = 42) (H : Oracle) :
    let q := DensePreRace.run jobs v e H
    ∃ ks : List Words, ks.length ≤ 4 ∧
      ∀ s i d (a : Policy), q.value = some s →
        answer (DenseContest.search (DenseRace.spec s) a H).value = some (i,d) →
        let k := key (DenseRace.spec s) i
        ¬ Disjoint (seen q.log) (visit k) → k ∈ ks ∧ Exposure.full k (H k) ∈ q.log := by
  obtain ⟨ks,len,all⟩ := DenseOldBudget.job jobs v length H
  refine ⟨ks,len,?_⟩
  intro s i d a _ win k hit
  obtain ⟨eq,pass,_⟩ := DenseContest.returned (show 21 ≤ 32 by decide) win
  rw [eq,DenseCascade.lanes] at pass
  exact all _ (earlier hit) (by simp [k,DenseDispatch.key]) pass

theorem exact_event (jobs : Masks.Jobs) (v : View) (length : e.length = 42)
    (a : Policy) (H : Oracle) :
    let p := DensePreRace.run jobs v e
    priorHit p a H ↔ recorded p a H := by
  refine ⟨?_,sufficient⟩
  rintro ⟨s,i,d,ready,win,old,found⟩
  obtain ⟨_,_,holds⟩ := cover jobs v length H
  exact ⟨s,i,d,ready,win,(holds s i d a ready win old).2,found⟩
#print axioms earlier
#print axioms sufficient
#print axioms cover
#print axioms exact_event

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseResidual
