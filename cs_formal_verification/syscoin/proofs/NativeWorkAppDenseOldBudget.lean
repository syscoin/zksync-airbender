import NativeWorkAppDenseOldTrees

/-!
Four serial searches precede the contest. Limit the ten-word
messages capable of passing its 21-bit threshold to a list of
length at most four, each backed by a full recorded answer.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOldBudget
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
open DenseEightLog (keep)
open Finset
open scoped Classical
attribute [local irreducible] Fintype.card DenseDomain.domain DenseExposure.seen
open DenseDriver (Exposure partialKey)
open DensePrior (Log)
open DenseDispatch (key)
open DenseJournal (search)
open DenseSerial (EndAt)
open DenseSerial.Run (prefixOf ending)
open NativeWorkSchedule (limit)
open DensePaths (Leaves)
open DenseBranches (node forest)
open DenseVectors (Col)
attribute [local irreducible] DenseStages.stage
open DenseOldWins (Bound)
open DenseProposal (produce)
open DenseBaseComplete (view)
open DenseSerialFFT (columns)
open DenseAffineBase (leaves)
local notation "dec6" => Host.Tower.decode
variable {j : Masks.Job} {v : View} {e : Words}

theorem batch (len : (DenseLookup.header v e).length ≠ 10) (j : Masks.Job) :
    Bound 3 (produce j v e) := by
  unfold produce DenseLaunch.launch
  refine DenseOldWins.bind (m := 2) (n := 1) ?_ ?_
  · refine DenseOldWins.bind (n := 1) (DenseOldTrees.gkr j v e len) ?_
    intro r
    unfold DenseLaunch.after
    split
    · exact DenseOldWins.fixed _ _
    · exact DenseOldWins.bind (DenseOldWins.serial _ (show 11 ≤ 16 by decide)) (fun _ => DenseOldWins.fixed 0 _)
  · intro y
    unfold DenseProposal.proceed
    split
    · split
      · unfold DenseProposal.issue
        exact DenseOldWins.bind (DenseOldWins.serial _ (show 7 ≤ 16 by decide)) (fun _ => DenseOldWins.fixed 0 _)
      · exact DenseOldWins.fixed _ _
    · exact DenseOldWins.fixed _ _

theorem outside (len : (DenseLookup.header v e).length ≠ 10) (j : Masks.Job) :
    Bound 4 (DenseOutside.run j v e) := by
  unfold DenseOutside.run
  refine DenseOldWins.bind (n := 1) (batch len j) ?_
  intro p
  unfold DenseOutside.after
  split
  · unfold DenseOutside.send
    exact DenseOldWins.bind (DenseOldTrees.branches _ _) fun _ =>
      DenseOldWins.bind (DenseOldWins.serial _ (show 11 ≤ 16 by decide)) fun _ => DenseOldWins.fixed 0 _
  · exact DenseOldWins.fixed _ _

theorem job (jobs : Masks.Jobs) (v : View) (length : e.length = 42) :
    Bound 4 (DensePreRace.run jobs v e) := by
  unfold DensePreRace.run DensePreRace.before
  refine DenseOldWins.bind (n := 4) (DenseOldTrees.depot (DenseGather.width _)) ?_
  intro img
  have len : (DenseLookup.header (DenseBaseCall.input (view (columns jobs) v) img) e).length ≠ 10 := by
    simp only [DenseLookup.header,List.length_append,length]
    omega
  exact DenseOldWins.bind (outside len _) (fun _ => DenseOldWins.fixed 0 _)
#print axioms batch
#print axioms outside
#print axioms job

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOldBudget
