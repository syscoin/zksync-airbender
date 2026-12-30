import NativeWorkAppDenseKeptPort

/-!
Derive the next state from the GKR projection through the generated
batch draw and first fold. Both worker inputs are independent of the
four residual streams.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptFold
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
attribute [local irreducible] DenseLaunch.gkr DenseDepot.build
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseOutside.value
attribute [local irreducible] DenseWhir.update DenseWhir.ordered DenseBaseCall.run
attribute [local irreducible] DenseContest.search DenseBranches.make Gkr.draw
attribute [local irreducible] DenseSerialFFT.columns DenseMixing.mix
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
open DenseGkr (Cursor)
open DenseContinuation (relay)
open DenseLanding (loadTail)
open DenseSplice (enter)
open DenseIssuedStep (call)
attribute [local irreducible] DenseShift.context DenseWhir.opens DenseWhir.digest DensePaths.node
attribute [local irreducible] DenseGather.leafAt DenseSupply.branch DenseShipment.assemble
open DenseKeptUpdate (input)
open DenseReceived (Verified Session)
attribute [local irreducible] DenseAffineBase.gap
open DenseKeptPort (port stage)
local notation "dec6" => Host.Tower.decode
noncomputable section

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e data : Words}
    {r : DenseSignal.Result} {w : Nat} {u : Seed} {z : Fold} {p : Receipt}
variable {ref tape calls reads actions : Words} {s : Session} {y : Fold} {c : Cursor}

def after (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result) (c : Cursor) :=
  let f := resume (view (columns jobs) v) e r.l c r.n r.d
  DenseConnection.before f (packet (mix jobs r) f) r.k

theorem issue (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u) (c : Cursor) :
    let src := view (columns jobs) v
    let f := after jobs v e r c
    let g := relay (old jobs src e r) c
    DenseWhir.begin? src e 0 0 (stage jobs v e r c) = some f ∧
      DenseWhir.foldOne 7 (f,[]) = some (g,[gamma r.s]) := by
  let src := view (columns jobs) v
  have through := DenseLaunch.through src e jobs concrete top (DenseBaseComplete.length _ eight)
  rw [DensePassage.Reaches,h.ready] at through
  obtain ⟨_,dim,phys⟩ := through
  have win := h.fold
  unfold work DenseSavedCall.start mix at win
  have paid := DenseConnection.complete (v := src) (e := e) (c := c) phys dim h.batch
    (k := r.k) (b := r.s) win
  unfold DenseKeptPort.stage DenseConnection.staged after old DenseSavedCall.start
  exact ⟨paid.1,paid.2.1⟩

theorem agree (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (read : Verified (view (columns jobs) v) e ref tape calls reads actions y s)
    (lo : s.lo = 0) (hi : s.hi = 0) (ok : port s.gkr (stage jobs v e r c)) :
    s.batchSeed = r.d ∧ gamma s.foldSeed = gamma r.s ∧
      s.next = relay (old jobs (view (columns jobs) v) e r) c := by
  obtain ⟨start,step⟩ := issue top eight h c
  have eq := Option.some.inj ((DenseKeptPort.batch top eight h read lo hi ok).symm.trans start)
  have fold := read.fold
  rw [eq] at fold
  obtain ⟨state,draw⟩ := Prod.mk.inj (Option.some.inj (fold.symm.trans step))
  have seed := read.batch.result
  rw [eq] at seed
  unfold after DenseOpening.resume at seed
  exact ⟨seed.symm,(List.cons.inj draw).1,state⟩
#print axioms issue
#print axioms agree

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptFold
