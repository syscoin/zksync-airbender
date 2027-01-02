import NativeWorkAppDenseEightTrees

/-!
Propagate the eight-word request count across the actual base caller.
The bound includes early termination, first-fold and outside work and
an arbitrary policy for the query contest. It ends before the reply.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEightBudget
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
local notation "dec6" => Host.Tower.decode
variable {j : Masks.Job} {v : View} {e : Words}

theorem batch (len : (DenseLookup.header v e).length ≠ 8) (j : Masks.Job) :
    Bound 24 (produce j v e) := by
  unfold produce DenseLaunch.launch
  refine DenseEightLog.bind (m := 24) (n := 0) ?_ ?_
  · refine DenseEightLog.bind (n := 0) (DenseEightTrees.gkr j v e len) ?_
    intro r
    unfold DenseLaunch.after
    split
    · exact DenseEightLog.fixed _ _
    · exact DenseEightLog.bind (DenseEightLog.worker _) (fun _ => DenseEightLog.fixed 0 _)
  · intro y
    unfold DenseProposal.proceed
    split
    · split
      · unfold DenseProposal.issue
        exact DenseEightLog.bind (DenseEightLog.worker _) (fun _ => DenseEightLog.fixed 0 _)
      · exact DenseEightLog.fixed _ _
    · exact DenseEightLog.fixed _ _

theorem outside (len : (DenseLookup.header v e).length ≠ 8) (j : Masks.Job) :
    Bound 24 (DenseOutside.run j v e) := by
  unfold DenseOutside.run
  refine DenseEightLog.bind (n := 0) (batch len j) ?_
  intro p
  unfold DenseOutside.after
  split
  · unfold DenseOutside.send
    exact DenseEightLog.bind (DenseEightTrees.branches _ _) fun _ =>
      DenseEightLog.bind (DenseEightLog.worker _) fun _ => DenseEightLog.fixed 0 _
  · exact DenseEightLog.fixed _ _

theorem query (len : (DenseLookup.header v e).length ≠ 8) (a : Policy) (j : Masks.Job) :
    Bound 54 (DenseCheckpoint.query a j v e) := by
  unfold DenseCheckpoint.query
  refine DenseEightLog.bind (n := 30) (outside len j) ?_
  intro p
  unfold DenseCheckpoint.prepare
  split
  · exact DenseEightLog.fixed _ _
  · refine DenseEightLog.bind (n := 30) (DenseEightLog.contest _ _) ?_
    intro w
    unfold DenseCheckpoint.stop
    split
    · exact DenseEightLog.fixed _ _
    · exact DenseEightLog.bind (DenseEightLog.draw _ 31) fun _ => DenseEightLog.fixed 0 _

theorem paused {f : Leaves} (width : ∀ i, (f i).length = 64) (length : e.length = 42)
    (v : View) (a : Policy) (j : Masks.Job) :
    Bound 54 (pause f a j v e) := by
  unfold pause
  refine DenseEightLog.bind (n := 54) (DenseEightTrees.depot width) ?_
  intro img
  have len : (DenseLookup.header (DenseBaseCall.input v img) e).length ≠ 8 := by
    simp only [DenseLookup.header,List.length_append,length]
    omega
  exact DenseEightLog.bind (query len a j) fun _ => DenseEightLog.fixed 0 _

theorem job (length : e.length = 42) (jobs : Masks.Jobs) (v : View) (a : Policy) :
    Bound 54 (prior jobs a v e) :=
  paused (DenseGather.width _) length _ a (jobs 6)
#print axioms batch
#print axioms outside
#print axioms query
#print axioms paused
#print axioms job

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEightBudget
