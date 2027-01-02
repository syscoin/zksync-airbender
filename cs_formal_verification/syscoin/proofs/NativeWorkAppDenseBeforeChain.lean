import NativeWorkAppDenseChainPrice

/-!
Cut the same journal immediately after the query contest and before
the first of the thirty continuation reads. Each halted run remains
halted. The winning seed is produced by the original worker policy.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBeforeChain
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
local notation "dec6" => Host.Tower.decode
def launch (a : Policy) (j : Masks.Job) (o : DenseOutside.Output) : DenseHop.Path :=
  match DenseQueryCall.launch j o with
  | none => DenseJournal.fixed none
  | some s => nextCall (DenseContest.search (DenseRace.spec s) a) fun r =>
      DenseJournal.fixed ((answer r).map Prod.snd)

def before (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words) : DenseHop.Path :=
  nextCall (DenseDepot.build f) fun img =>
  nextCall (DenseOutside.run j (DenseBaseCall.input v img) e) (launch a j)

def start (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy) :=
  before (leaves jobs) a (jobs 6) (view (columns jobs) v) e

variable {f : Leaves} {m : Nat} {v : View} {e : Words}

theorem checked (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10)
    (space : 192 ≤ m+10) (a : Policy) (j : Masks.Job) :
    Checked m (before f a j v e) := by
  apply DenseJournal.compose (DenseDepot.checked width (by omega))
  intro img
  refine DenseJournal.compose (DenseOutside.checked j ?_ space) ?_
  · simp only [DenseLookup.header,DenseBaseCall.input,List.length_append,List.length_take]
    omega
  · intro o
    unfold launch
    split
    · exact DenseJournal.constant ..
    · exact DenseJournal.compose (DenseContest.checked ..) (fun _ => DenseJournal.constant ..)

theorem bounded (width : ∀ i, (f i).length = 64) (length : e.length = 42)
    (v : View) (a : Policy) (j : Masks.Job) :
    Bound 24 (before f a j v e) := by
  refine DenseEightLog.bind (n := 24) (DenseEightTrees.depot width) ?_
  intro img
  have len : (DenseLookup.header (DenseBaseCall.input v img) e).length ≠ 8 := by
    simp only [DenseLookup.header,List.length_append,length]
    omega
  refine DenseEightLog.bind (n := 0) (DenseEightBudget.outside len j) ?_
  intro o
  unfold launch
  split
  · exact DenseEightLog.fixed _ _
  · exact DenseEightLog.bind (DenseEightLog.contest _ _) (fun _ => DenseEightLog.fixed 0 _)

theorem price (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy)
    (eight : v.tops.length = 8) (length : e.length = 42) (room : 192 ≤ m+10) :
    let p := start jobs v e a
    DenseHop.cost m (extend p 30) * (2^32)^8 ≤ DenseHop.cost m p * (2^32)^8 +
      1185 * Fintype.card (Blocks.Table m) := by
  apply DenseChainPrice.thirty
  · apply checked _ _ room
    · exact DenseGather.width _
    · change v.tops.length + e.length + 128 ≤ _
      omega
  · exact bounded (DenseGather.width _) length _ _ _
#print axioms checked
#print axioms bounded
#print axioms price

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBeforeChain
