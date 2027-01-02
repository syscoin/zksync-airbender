import NativeWorkAppDenseBeforeChain

/-!
Identify all thirty optional reads with the prefix at the actual
correction cut. The equality includes the complete ordered journal,
including a failed launch or an exhausted contest.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePathCut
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
attribute [local irreducible] DenseCascade.draw DenseChainPrice.extend
local notation "dec6" => Host.Tower.decode
def finalKey : DenseCheckpoint.State → Option Seed
  | .halt _ => none
  | .ready _ _ _ _ d => some d

def project (u : DenseJournal.Entry DenseBeforeFresh.Stage) : DenseJournal.Entry (Option Seed) :=
  ⟨finalKey u.value.query,u.log⟩

def tail : Option Seed → DenseHop.Path
  | none => DenseJournal.fixed none
  | some s => nextCall (DenseCascade.draw s 31) fun d => DenseJournal.fixed (some d.2)

theorem earlier (p : DenseHop.Path) (H : Oracle) :
    extend p 30 H = nextCall p tail H := by
  cases eq : (p H).value with
  | none =>
    rw [DenseChainPrice.absent eq]
    simp only [nextCall,eq,tail,DenseJournal.fixed,List.append_nil]
    rw [← eq]
  | some s =>
    rw [DenseChainPrice.present eq]
    simp only [nextCall,eq,tail,DenseJournal.fixed,List.append_nil]

theorem query (a : Policy) (j : Masks.Job) (o : DenseOutside.Output) (H : Oracle) :
    let x := DenseCheckpoint.prepare a j o H
    (nextCall (DenseBeforeChain.launch a j o) tail H) =
      ⟨finalKey x.value,x.log⟩ := by
  cases fired : DenseQueryCall.launch j o with
  | none =>
    simp only [DenseBeforeChain.launch,DenseCheckpoint.prepare,fired,nextCall,
      DenseJournal.fixed,tail,finalKey,List.append_nil]
  | some s =>
    cases winner : answer (DenseContest.search (DenseRace.spec s) a H).value with
    | none =>
      simp only [DenseBeforeChain.launch,DenseCheckpoint.prepare,fired,nextCall,
        DenseJournal.fixed,DenseCheckpoint.stop,winner,Option.map_none,tail,finalKey,List.append_nil]
    | some pair =>
      obtain ⟨w,u⟩ := pair
      simp only [DenseBeforeChain.launch,DenseCheckpoint.prepare,fired,nextCall,
        DenseJournal.fixed,DenseCheckpoint.stop,winner,Option.map_some,tail,finalKey,
        List.append_nil]

theorem journal (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words) (H : Oracle) :
    extend (DenseBeforeChain.before f a j v e) 30 H = project (pause f a j v e H) := by
  let o := (DenseOutside.run j (DenseBaseCall.input v (DenseDepot.build f H).value) e H).value
  have eq := query a j o H
  simp only [nextCall,o] at eq
  rw [earlier]
  simp only [DenseBeforeChain.before,project,pause,DenseCheckpoint.query,nextCall,
    DenseJournal.fixed,List.append_assoc,List.append_nil]
  exact congrArg (fun x : DenseJournal.Entry (Option Seed) =>
    (⟨x.value,(DenseDepot.build f H).log ++
      ((DenseOutside.run j (DenseBaseCall.input v (DenseDepot.build f H).value) e H).log ++ x.log)⟩ : DenseJournal.Entry (Option Seed))) eq
#print axioms earlier
#print axioms query
#print axioms journal

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePathCut
