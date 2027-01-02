import NativeWorkAppDensePathCut

/-!
Retain the entire mass of initial reuses. Bound the added mass from
all thirty continuation reads directly over the finite table set.
This does not convert a table count to a concrete hash probability.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseReturnRate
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
attribute [local irreducible] Fintype.card DenseDomain.domain DenseExposure.seen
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
open DenseJobCut (prior)
attribute [local irreducible] DenseChainPrice.extend DenseEarlyPoly.select DenseHop.cost
local notation "dec6" => Host.Tower.decode
noncomputable section

variable {m : Nat}

theorem starts (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) (H : Oracle)
    (charged : DenseReplaySet.again (DenseEarlyPoly.select jobs v e)
      (prior jobs a v e H)) :
    DenseHop.repeatAt (extend (DenseBeforeChain.start jobs v e a) 30) H := by
  obtain ⟨_,o,x,w,raw,last,step,mem⟩ := charged
  unfold prior at step mem
  unfold DenseHop.repeatAt DenseBeforeChain.start
  rw [DensePathCut.journal]
  exact ⟨last,by rw [DensePathCut.project,step]; rfl,mem⟩

theorem price (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy)
    (eight : v.tops.length = 8) (length : e.length = 42) (room : 192 ≤ m+10) :
    (DenseReplaySet.repeats m jobs a v e).card * (2^32)^8 ≤
      DenseHop.cost m (DenseBeforeChain.start jobs v e a) * (2^32)^8 +
      1185 * Fintype.card (Blocks.Table m) := by
  apply le_trans _ (DenseBeforeChain.price jobs v e a eight length room)
  apply Nat.mul_le_mul_right
  unfold DenseHop.cost
  apply card_le_card
  intro t h
  exact mem_filter.mpr ⟨mem_univ _,starts jobs a v e (oracle t) (mem_filter.mp h).2⟩

theorem total (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words)
    (eight : v.tops.length = 8) (length : e.length = 42) (room : 192 ≤ m+10) :
    let q := prior jobs a v e
    let p := DenseEarlyPoly.select jobs v e
    (DenseOrdinaryEvent.events m jobs a v e).card * (2^32)^6 * (2^32)^8 ≤
      729 * 329 * (DenseAcrossTables.reached m q 329 6 p).card * (2^32)^8 +
        (DenseHop.cost m (DenseBeforeChain.start jobs v e a) * (2^32)^8 +
          1185 * Fintype.card (Blocks.Table m)) * (2^32)^6 := by
  have h := DenseReplaySet.total jobs a v e eight length room
  apply (Nat.mul_le_mul_right ((2^32)^8) h).trans
  rw [Nat.add_mul,Nat.mul_right_comm (DenseReplaySet.repeats m jobs a v e).card]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (price jobs v e a eight length room)) _
#print axioms starts
#print axioms price
#print axioms total

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseReturnRate
