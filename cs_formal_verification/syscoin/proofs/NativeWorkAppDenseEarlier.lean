import NativeWorkAppDenseFill

/-!
The pre-answer journal contains the full path to the initial GKR
result. Restore it from the observed cells. The initial tree is
retained in the checkpoint, so no second tree traversal is needed.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEarlier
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
open DenseJournal (Checked Call nextCall)
open DenseDriver (Fits)
open DensePaths (Leaves)
open DenseContest (Policy)
open DenseBeforeFresh (pause Stage)
open DenseFill (restore)
attribute [local irreducible] DenseDepot.build DenseLaunch.gkr DenseContest.search
attribute [local irreducible] DenseCheckpoint.prepare DenseProposal.proceed DenseOutside.after
local notation "dec6" => Host.Tower.decode
variable {v : View} {e : Words} {m : Nat} {f : Leaves}
  {a : Policy} {j : Masks.Job} {H : Oracle}

def extract (j : Masks.Job) (v : View) (e : Words) (q : DenseJournal.Entry Stage) :=
  DenseLaunch.gkr j (DenseBaseCall.input v q.value.image) e (restore q.log)

theorem inside (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words) (H : Oracle) :
    let q := pause f a j v e H
    let z := DenseLaunch.gkr j (DenseBaseCall.input v q.value.image) e H
    ∀ x ∈ z.log, x ∈ q.log := by
  intro q z x mem
  simp only [q,pause,nextCall,DenseCheckpoint.query,DenseOutside.run,DenseProposal.produce,
    DenseLaunch.launch,List.mem_append]
  exact .inr (.inl (.inl (.inl (.inl (.inl mem)))))

theorem recovered (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10)
    (space : 192 ≤ m+10) (a : Policy) (j : Masks.Job) (H : Oracle) :
    let q := pause f a j v e H
    extract j v e q = DenseLaunch.gkr j (DenseBaseCall.input v q.value.image) e H := by
  intro q
  have ok := DenseBeforeFresh.checked width room space a j
  have prior := DenseFill.fits (ok.fits H)
  have valid : Fits (restore q.log)
      (DenseLaunch.gkr j (DenseBaseCall.input v q.value.image) e H).log :=
    fun x mem => prior x (inside f a j v e H x mem)
  have hdr : (DenseLookup.header (DenseBaseCall.input v q.value.image) e).length ≤ m+10 := by
    simp only [DenseLookup.header,DenseBaseCall.input,List.length_append,List.length_take]
    omega
  have ch : Checked m (DenseLaunch.gkr j (DenseBaseCall.input v q.value.image) e) := by
    unfold DenseLaunch.gkr
    exact DenseJournal.compose (DenseCausal.checked _ _ _ _ _ hdr)
      (fun _ => DenseJournal.constant ..)
  exact (ch.replay _ _ valid).symm

theorem reproduced (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10)
    (space : 192 ≤ m+10) (a : Policy) (j : Masks.Job) (H : Oracle) :
    let q := pause f a j v e H
    pause f a j v e (restore q.log) = q :=
  DenseFill.checked (DenseBeforeFresh.checked width room space a j) H
#print axioms inside
#print axioms recovered
#print axioms reproduced

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEarlier
