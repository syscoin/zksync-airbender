import NativeWorkAppDenseKeptUpdate

/-!
Transfer a generated GKR boundary to a received reader. A reader
only needs the seed, point and first 32 claims from the layer, plus
the four suffixes. Position, prior and dimensions come from replay.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptPort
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
local notation "dec6" => Host.Tower.decode
noncomputable section

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e data : Words}
    {r : DenseSignal.Result} {w : Nat} {u : Seed} {z : Fold} {p : Receipt}
variable {ref tape calls reads actions : Words} {s : Session} {y : Fold} {c : Cursor}

def port (x b : DenseGkr.State) :=
  x.layer.seed = b.layer.seed ∧ x.layer.point = b.layer.point ∧
  x.layer.claims.take 32 = b.layer.claims.take 32 ∧
  x.rest.tape = b.rest.tape ∧ x.rest.calls = b.rest.calls ∧
  x.rest.reads = b.rest.reads ∧ x.rest.actions = b.rest.actions

theorem begin_eq {x b : DenseGkr.State}
    (agree : port x b) (pos : x.rest.pos = b.rest.pos) (prior : x.rest.prior = b.rest.prior)
    (count : x.layer.claims.length = b.layer.claims.length) (v : View) (e : Words) :
    DenseWhir.begin? v e 0 0 x = DenseWhir.begin? v e 0 0 b := by
  obtain ⟨seed,point,claims,proof,cs,rs,as⟩ := agree
  have cur : x.rest = b.rest := by
    cases x with | mk _ x =>
      cases b with | mk _ b =>
        cases x; cases b
        simp_all only
  unfold DenseWhir.begin?
  rw [cur,seed,point,count,claims]

def stage (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result) (c : Cursor) :=
  DenseConnection.staged (view (columns jobs) v) e r.l c r.n r.d (mix jobs r) r.k

theorem length (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u) :
    r.l.claims.length = 34 := by
  have through := DenseLaunch.through (view (columns jobs) v) e jobs concrete top
    (DenseBaseComplete.length (columns jobs) eight)
  rw [DensePassage.Reaches,h.ready] at through
  exact through.2.2.1

theorem batch (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (read : Verified (view (columns jobs) v) e ref tape calls reads actions y s)
    (lo : s.lo = 0) (hi : s.hi = 0) (agree : port s.gkr (stage jobs v e r c)) :
    DenseWhir.begin? (view (columns jobs) v) e 0 0 (stage jobs v e r c) = some s.f := by
  have eq := read.begin_
  have cnt : s.gkr.layer.claims.length = (stage jobs v e r c).layer.claims.length :=
    read.batch.length.trans (length top eight h).symm
  rw [lo,hi,begin_eq agree read.batch.pos read.batch.prior cnt] at eq
  exact eq
#print axioms begin_eq
#print axioms length
#print axioms batch

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptPort
