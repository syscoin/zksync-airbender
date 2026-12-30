import NativeWorkAppDenseEarlier

/-!
Read the four earlier results from the paused caller, with no inputs
from the returned correction packet. The checkpoint also contains
the winning query nonce, expanded words and final request seed.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSignal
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
open DenseJournal (Entry search nextCall)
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
local notation "dec6" => Host.Tower.decode
structure Result where
  l : Layer
  n : Nat
  d : Seed
  k : Nat
  s : Seed
  i : Nat
  b : Seed

def read (l : Layer) (o : DenseOutside.Output) : Option Result := do
  let (n,d) ← o.prior.batch.bind answer
  let (k,s) ← o.prior.fold.bind answer
  let (i,b) ← o.outside.bind answer
  return ⟨l,n,d,k,s,i,b⟩

def get (j : Masks.Job) (v : View) (e : Words) (q : DenseJournal.Entry Stage) : Option Result :=
  match (DenseEarlier.extract j v e q).value.status, q.value.query with
  | .ready l,.ready o .. => read l o
  | _,_ => none

variable {j : Masks.Job} {v : View} {e : Words} {a : Policy} {H : Oracle}
    {l : Layer} {n k i w : Nat} {s d b u : Seed}

theorem fields {p : DenseProposal.Output} {r : DenseDriver.Result}
    (batch : p.batch.bind answer = some (n,d))
    (fold : p.fold.bind answer = some (k,s))
    (win : answer r = some (i,b)) (l : Layer) (xs : Words) :
    read l ⟨xs,p,some r⟩ = some ⟨l,n,d,k,s,i,b⟩ := by
  simp only [read,batch,fold,Option.bind_some,Bind.bind,win,pure]

theorem retained
    (batch : (produce j v e H).value.batch.bind answer = some (n,d))
    (fold : (produce j v e H).value.fold.bind answer = some (k,s))
    (win : answer (DenseQueryCall.outside (DenseMixing.mix j (gamma d)) s H).value = some (i,b))
    (l : Layer) :
    read l (DenseOutside.run j v e H).value = some ⟨l,n,d,k,s,i,b⟩ := by
  have eq := congrArg (fun q : DenseJournal.Entry DenseOutside.Output => read l q.value)
    (DenseOutside.issued batch fold)
  exact eq.trans (fields batch fold win l _)

theorem armed
    (hit : DenseQueryCall.launch j (DenseOutside.run j v e H).value = some s)
    (query : answer (DenseContest.search (DenseRace.spec s) a H).value = some (w,u)) :
    let p := DenseSqueeze.packet H w u
    let worker := (DenseContest.search (DenseRace.spec s) a H).value
    (DenseCheckpoint.query a j v e H).value =
      .ready (DenseOutside.run j v e H).value worker w p.raw p.last := by
  simp only [DenseCheckpoint.query,nextCall,DenseCheckpoint.prepare,hit,DenseCheckpoint.stop,
    query,(DenseCascade.drawn_value u 31 H).1,DenseJournal.fixed,DenseSqueeze.packet]

theorem paused {f : DensePaths.Leaves} (v : View) (a : Policy)
    (j : Masks.Job) (e : Words) (H : Oracle) :
    let img := (DenseDepot.build f H).value
    (pause f a j v e H).value =
      ⟨img,(DenseCheckpoint.query a j (DenseBaseCall.input v img) e H).value⟩ := rfl
#print axioms fields
#print axioms retained
#print axioms armed
#print axioms paused

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSignal
