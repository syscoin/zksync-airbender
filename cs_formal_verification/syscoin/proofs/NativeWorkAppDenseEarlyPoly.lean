import NativeWorkAppDenseSavedCall
import NativeWorkAppDenseReadGate

/-!
A specific selector defined solely on the earlier journal entry.
It reconstructs the GKR result before comparing the serial job.
The recovery identity holds on every successful modeled table.
No arbitrary comparison state is supplied by the caller.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEarlyPoly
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
open DenseSavedCall (Success source mix start spec)
open DenseJobCut (Comparison)
open DenseFreshMass (Selector)
open DenseBaseError (Recorded Receipt)
open DenseReadGate (entry)
open Polynomial
attribute [local irreducible] Host.Tower.decode DenseSignal.get DenseBeforeFresh.pause
attribute [local irreducible] DenseBeforeFresh.before DenseAffineBase.leaves
attribute [local irreducible] DenseSqueeze.packet DenseBaseComplete.view DenseBaseEval.table
local notation "dec6" => Host.Tower.decode
noncomputable section

def old (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result) :=
  DenseConnection.next (start v e r) (packet (mix jobs r) (start v e r)) r.k

def args (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result) : Comparison :=
  ⟨DenseBaseEval.table jobs (gamma r.d) (gamma r.s), old jobs v e r, gamma r.s,
    List.ofFn r.b, Ext.toList (out (mix jobs r) r.s r.b)⟩

def select (jobs : Masks.Jobs) (v : View) (e : Words) : Selector :=
  fun q =>
    match DenseSignal.get (jobs 6) v e q with
    | none => 0
    | some r =>
      let x := DenseBaseCall.input v q.value.image
      DenseJobCut.pick jobs (fun _ => args jobs x e r) q

def poly (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result) (raw data : Words) :=
  let p := args jobs v e r
  DenseWireShift.fromWire p.rows base p.old [p.alpha] p.outside p.data raw data

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e : Words} {H G : Oracle}
    {r : DenseSignal.Result} {w m : Nat} {u : Seed}

theorem fixed {q : DenseJournal.Entry Stage} {o : DenseOutside.Output}
    {x : DenseDriver.Result} {raw : Words} {last : Seed}
    (hit : DenseSignal.get (jobs 6) v e q = some r)
    (stage : q.value.query = .ready o x w raw last) :
    select jobs v e q = poly jobs (DenseBaseCall.input v q.value.image) e r raw
      ((bytes jobs q.value).getD []) := by
  unfold select
  rw [hit]
  simp only [DenseJobCut.pick,stage,DenseJobCut.raw]
  rfl

theorem image (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) (H : Oracle) :
    DenseBaseCall.input v (prior jobs a v e H).value.image = DenseSavedCall.source jobs v H := by
  unfold prior DenseBeforeFresh.pause
  rfl

theorem on_success (h : Success jobs a (DenseSavedCall.source jobs v H) e H r w u) :
    let q := prior jobs a v e H
    select jobs v e q = poly jobs (DenseSavedCall.source jobs v H) e r
      (DenseSqueeze.packet H w u).raw ((bytes jobs q.value).getD []) := by
  obtain ⟨state,signal⟩ := DenseSavedCall.recovered h
  have eq := fixed signal state
  rw [image] at eq
  exact eq

theorem stable (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words)
    (fits : DenseDriver.Fits G (prior jobs a v e H).log) :
    select jobs v e (prior jobs a v e H) = select jobs v e (prior jobs a v e G) := by
  have ok : DenseJournal.Checked (v.tops.length + e.length + 192) (prior jobs a v e) := by
    apply DenseBeforeFresh.checked
    · unfold leaves
      exact DenseGather.width _
    · unfold view
      change v.tops.length + e.length + 128 ≤ _
      omega
    · omega
  exact congrArg (select jobs v e) (ok.replay H G fits)

theorem total (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words)
    (eight : v.tops.length = 8) (length : e.length = 42) (room : 192 ≤ m+10)
    (d : Nat) :
    let q := prior jobs a v e
    let p := select jobs v e
    (DenseStrata.target m (leaves jobs) a (jobs 6)
      (view (columns jobs) v) e d p).card * (2^32)^6 ≤
      729 * d * (DenseAcrossTables.reached m q d 6 p).card +
        (DenseStrata.repeats m q d 6 p).card * (2^32)^6 := by
  apply DenseStrata.all_tables _ _ room
  · unfold leaves
    exact DenseGather.width _
  · unfold view
    change v.tops.length + e.length + 128 ≤ m+10
    omega
#print axioms fixed
#print axioms image
#print axioms on_success
#print axioms stable
#print axioms total

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEarlyPoly
