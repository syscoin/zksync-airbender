import NativeWorkAppDenseEightKeys

/-!
Characterize the charged repeated-key term by the actual earlier
eight-word requests. Its full mass remains in the inequality. An
upper bound on list length alone does not price a repeated key.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseReplaySet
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
attribute [local irreducible] DenseLaunch.gkr DenseConnection.next DenseDepot.build
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseOutside.value
attribute [local irreducible] DenseWhir.update DenseWhir.ordered DenseBaseCall.run
attribute [local irreducible] DenseContest.search DenseBranches.make Gkr.draw
attribute [local irreducible] DenseSerialFFT.columns DenseOpening.resume DenseMixing.mix
attribute [local irreducible] DenseWireShift.fromWire DenseWhir.gate DenseWhir.commit DenseWhir.fresh
open DenseSavedCall (Success mix start spec)
open DenseJobCut (Comparison)
open DenseFreshMass (Selector)
open DenseBaseError (Recorded Receipt)
open DenseReadGate (entry)
open Polynomial
attribute [local irreducible] Host.Tower.decode DenseSignal.get DenseBeforeFresh.pause
attribute [local irreducible] DenseBeforeFresh.before
attribute [local irreducible] DenseSqueeze.packet DenseBaseEval.table
open DenseEarlyPoly (old)
open DenseSavedCall (work)
open DenseIssuedRun (run)
open DenseDomain (oracle)
open DenseEightKeys (keys)
open DenseExposure (seen)
open DenseSixCells (extra)
open Finset
attribute [local irreducible] DenseEarlyPoly.select
local notation "dec6" => Host.Tower.decode
noncomputable section

def again (select : Selector) (q : DenseJournal.Entry Stage) :=
  select q ≠ 0 ∧
    ∃ o x w raw last, q.value.query = .ready o x w raw last ∧ List.ofFn last ∈ keys q.log

def repeats (m : Nat) (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) :=
  univ.filter fun t : Blocks.Table m =>
    again (DenseEarlyPoly.select jobs v e) (prior jobs a v e (oracle t))

variable {m : Nat}

theorem iff_again (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words)
    (length : e.length = 42) (H : Oracle) :
    let q := prior jobs a v e H
    let p := DenseEarlyPoly.select jobs v e
    DenseStrata.stale 329 6 p q ↔ again p q := by
  constructor
  · rintro ⟨nz,_,o,x,w,raw,last,ready,lt⟩
    refine ⟨nz,o,x,w,raw,last,ready,?_⟩
    rw [(DenseEightKeys.job jobs a v e length H last).2] at lt
    split at lt
    · assumption
    · omega
  · rintro ⟨nz,o,x,w,raw,last,ready,hit⟩
    refine ⟨nz,DenseAllSlots.degree ..,o,x,w,raw,last,ready,?_⟩
    rw [DenseEightKeys.repeated (DenseEightBudget.job length jobs v a H) hit]
    decide

theorem equal (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words)
    (length : e.length = 42) :
    DenseStrata.repeats m (prior jobs a v e) 329 6 (DenseEarlyPoly.select jobs v e) =
      repeats m jobs a v e := by
  ext t
  simp only [DenseStrata.repeats,repeats,mem_filter,iff_again jobs a v e length]

theorem total (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words)
    (eight : v.tops.length = 8) (length : e.length = 42) (room : 192 ≤ m+10) :
    let q := prior jobs a v e
    let p := DenseEarlyPoly.select jobs v e
    (DenseOrdinaryEvent.events m jobs a v e).card * (2^32)^6 ≤
      729 * 329 * (DenseAcrossTables.reached m q 329 6 p).card +
        (repeats m jobs a v e).card * (2^32)^6 := by
  rw [← equal jobs a v e length]
  exact DenseOrdinaryEvent.total jobs a v e eight length room
#print axioms iff_again
#print axioms equal
#print axioms total

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseReplaySet
