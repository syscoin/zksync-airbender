import NativeWorkAppDenseResidual

/-!
Collect the three finite-table charges for the first generated
correction and retain the exact old-winner event separately.
No part of this statement estimates a fixed-hash comparison rate
or a security bound for the entire prover.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRateEnd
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
open DenseExposure (seen)
open DenseCountReply (visit)
open DenseDriver (partialKey)
attribute [local irreducible] DenseJournal.tables
open DenseJobCut (prior)
attribute [local irreducible] DenseHop.cost DenseEarlyPoly.select DenseStarter.previous
local notation "dec6" => Host.Tower.decode
noncomputable section

def old (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy) :=
  univ.filter fun t : Blocks.Table m =>
    DenseResidual.recorded (DensePreRace.run jobs v e) a (oracle t)

variable {m : Nat}

theorem previous (jobs : Masks.Jobs) (v : View) {e : Words} (length : e.length = 42)
    (a : Policy) :
    DenseStarter.previous m (DensePreRace.run jobs v e) a = old m jobs v e a := by
  ext t
  simp only [DenseStarter.previous,old,mem_filter,DenseResidual.exact_event jobs v length]

theorem repeat_count (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy)
    (eight : v.tops.length = 8) (length : e.length = 42) (room : 192 ≤ m+10) :
    (DenseReplaySet.repeats m jobs a v e).card * (2^32)^8 ≤
      (old m jobs v e a).card * (2^32)^8 +
      (2^64 * 24 + 1185) * Fintype.card (Blocks.Table m) := by
  have h := DenseStarter.job jobs v e a eight length room
  rw [previous jobs v length] at h
  apply (DenseReturnRate.price jobs v e a eight length room).trans
  rw [Nat.add_mul,Nat.mul_assoc (2^64),← Nat.add_assoc]
  exact Nat.add_le_add_right h _

theorem scale {z r t a b : Nat} (le : a ≤ t)
    (poly : z * (2^32)^6 ≤ 729 * 329 * a + r * (2^32)^6)
    (chain : r * (2^32)^8 ≤ b * (2^32)^8 + (2^64 * 24 + 1185) * t) :
    z * 2^174 ≤ b * 2^174 + t := by
  have h := Nat.mul_le_mul_right (2^64) poly
  have expand : (2^32 : Nat)^6 * 2^64 = (2^32)^8 := by decide
  rw [Nat.add_mul,Nat.mul_assoc z,Nat.mul_assoc r,expand] at h
  have small : (729 * 329 * 2^64 + (2^64 * 24 + 1185) : Nat) ≤ 2^82 := by decide
  have cost := Nat.mul_le_mul_right t small
  have fresh := Nat.mul_le_mul_right (2^64) (Nat.mul_le_mul_left (729*329) le)
  rw [Nat.mul_right_comm (729*329) t] at fresh
  rw [Nat.add_mul] at cost
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:Nat)^82 by positivity)
  rw [Nat.add_mul,Nat.mul_assoc z,Nat.mul_assoc b,show (2:Nat)^174 * 2^82 = (2^32)^8 by decide]
  rw [Nat.mul_comm t (2^82)]
  apply h.trans
  apply (Nat.add_le_add fresh chain).trans
  rw [← Nat.add_assoc,Nat.add_comm _ (b * _),Nat.add_assoc]
  exact Nat.add_le_add_left cost _

theorem first_update (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy)
    (eight : v.tops.length = 8) (length : e.length = 42) (room : 192 ≤ m+10) :
    (DenseOrdinaryEvent.events m jobs a v e).card * 2^174 ≤
      (old m jobs v e a).card * 2^174 + Fintype.card (Blocks.Table m) :=
  scale (Finset.card_le_univ _) (DenseReplaySet.total jobs a v e eight length room)
    (repeat_count jobs v e a eight length room)
#print axioms previous
#print axioms repeat_count
#print axioms scale
#print axioms first_update

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRateEnd
