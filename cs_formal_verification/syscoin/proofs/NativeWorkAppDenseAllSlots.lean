import NativeWorkAppDensePacketLink

/-!
Count by the actual draw position even on tables for which the
concrete verifier is never run. Each input position contributes once
to the checkpoint selector, including when queried addresses repeat.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAllSlots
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
open DenseWhir (Query Round)
open DenseQueryError (index)
open DenseTapeCut (items)
open DenseLinkedStep (rows)
attribute [local irreducible] DenseAffineBase.gap DenseEarlyPoly.old
local notation "dec6" => Host.Tower.decode
noncomputable section

theorem positions (r : Round) (qs : List Query) (stack : List Nat) (data : Words) :
    (items r qs stack data).map DenseQueryError.index = qs.map Query.input := by
  induction qs generalizing stack data with
  | nil => rfl
  | cons x xs ih =>
    rw [items,List.map_cons,List.map_cons,ih]
    rfl

theorem perm (raw data : Words) :
    ((items base (DenseWhir.ordered base raw) [] data).map DenseQueryError.index).Perm
      (List.range 328) := by
  rw [positions]
  exact DenseShuffle.slots raw

theorem small (t : DenseQuadratic.Table) (f : Fold) (xs : List Elem)
    (o data raw wire : Words) :
    (DenseWireShift.fromWire t base f xs o data raw wire).natDegree ≤ 329 := by
  unfold DenseWireShift.fromWire DenseQueryError.poly
  refine natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans
      (natDegree_X_le.trans (by decide)))) (DenseQueryError.short (n := 328) _ ?_)
  intro z mem
  exact List.mem_range.mp ((perm raw wire).mem_iff.mp (List.mem_map_of_mem mem))

theorem degree (jobs : Masks.Jobs) (v : View) (e : Words) (q : DenseJournal.Entry Stage) :
    (DenseEarlyPoly.select jobs v e q).natDegree ≤ 329 := by
  unfold DenseEarlyPoly.select
  split
  · simp
  · exact small ..

theorem initial (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result)
    (raw data : Words) :
    (DenseEarlyPoly.poly jobs v e r raw data).eval 0 =
      DenseAffineBase.gap (DenseLinkedStep.rows jobs r) (old jobs v e r) := by
  unfold DenseEarlyPoly.poly DenseWireShift.fromWire
  exact (DenseQueryError.endpoints ..).1

theorem wrong {jobs : Masks.Jobs} {a : Policy} {v : View} {e : Words} {H : Oracle}
    {r : DenseSignal.Result} {w : Nat} {u : Seed}
    (h : Success jobs a (DenseSavedCall.source jobs v H) e H r w u)
    (bad : DenseAffineBase.gap (DenseLinkedStep.rows jobs r)
      (old jobs (DenseSavedCall.source jobs v H) e r) ≠ 0) :
    DenseEarlyPoly.select jobs v e (prior jobs a v e H) ≠ 0 := by
  rw [DenseEarlyPoly.on_success h]
  intro zero
  apply bad
  rw [← initial jobs (DenseSavedCall.source jobs v H) e r
    (DenseSqueeze.packet H w u).raw ((bytes jobs (prior jobs a v e H).value).getD []),zero,eval_zero]
#print axioms positions
#print axioms perm
#print axioms small
#print axioms degree
#print axioms initial
#print axioms wrong

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAllSlots
