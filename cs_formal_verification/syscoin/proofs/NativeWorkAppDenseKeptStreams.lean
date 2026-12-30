import NativeWorkAppDenseKeptWire

/-!
Sufficient checks on the generated GKR body and the four received
streams. No intermediate verifier state occurs in these checks.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptStreams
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
open DenseKeptPort (port)
open DensePrefixOnly (recover)
attribute [local irreducible] DenseWhir.front DensePrefixOnly.recover DenseAbsorbs.prefixRun
attribute [local irreducible] DenseKeptUpdate.input DenseEarlyPoly.select DenseEarlyPoly.old
open DenseKeptWire (wire body frame)
attribute [local irreducible] DenseKeptWire.body DenseKeptWire.wire
local notation "dec6" => Host.Tower.decode
noncomputable section

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e data : Words}
    {r : DenseSignal.Result} {w : Nat} {u : Seed} {z : Fold} {p : Receipt}
variable {ref tape calls reads actions : Words} {s : Session} {y : Fold} {c : Cursor}

def matchesBody (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result) :=
  let xs := body jobs v e
  let b := recover (view (columns jobs) v) e xs
  xs[136]? = some 0 ∧ xs[137]? = some 0 ∧ b.seed = r.l.seed ∧ b.point = r.l.point ∧
    b.claims.take 32 = r.l.claims.take 32

def streams (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) (r : DenseSignal.Result)
    (w : Nat) (u : Seed) (data : Words) (c : Cursor) (tape calls reads actions : Words) :=
  let x := view (columns jobs) v
  let y := (DenseKeptWire.frame jobs v e r w u data c).rest
  let logs := DenseAbsorbs.prefixRun x e (body jobs v e) 0 0
  tape = wire jobs a v e ++ c.tape ∧ calls.drop 4788 = y.calls ∧
    reads = DenseGates.lookupRead x e 0 0 ++ logs.reads ++ y.reads ∧
    actions = logs.actions ++ y.actions

theorem cuts {xs ys zs : Words} (len : xs.length = 9294) (eq : zs = xs ++ ys) :
    zs.take 9294 = xs ∧ zs.drop 9294 = ys := by
  rw [eq,← len]
  exact ⟨List.take_left, List.drop_left⟩

theorem header {xs : Words} (pre : tape.take 9294 = xs) (lo : xs[136]? = some 0)
    (hi : xs[137]? = some 0) (read : Verified v e ref tape calls reads actions y s) :
    s.lo = 0 ∧ s.hi = 0 := by
  rw [← pre,List.getElem?_take,ite_eq_left (by decide),read.low] at lo
  rw [← pre,List.getElem?_take,ite_eq_left (by decide),read.high] at hi
  exact ⟨Option.some.inj lo,Option.some.inj hi⟩

theorem lifted (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data)
    (read : Verified (view (columns jobs) v) e ref tape calls reads actions y s)
    (link : matchesBody jobs v e r)
    (same : streams jobs a v e r w u data c tape calls reads actions) :
    s.lo = 0 ∧ s.hi = 0 ∧ port s.gkr (DenseKeptWire.frame jobs v e r w u data c) := by
  obtain ⟨t,cs,rs,acts⟩ := same
  obtain ⟨l,b,seed,point,claims⟩ := link
  obtain ⟨pre,post⟩ := cuts (DenseKeptWire.size top eight h)
    (t.trans (DenseKeptWire.whole top eight h sent c))
  obtain ⟨lo,hi⟩ := header pre l b read
  have rewritePrefix : tape.take 9294 = (body jobs v e).take 9294 := by
    rw [← pre,List.take_take,Nat.min_self]
  have recBase := (DensePrefixProject.reconstruct read.front).symm.trans
    (DensePrefixProject.local_to_prefix _ _ rewritePrefix)
  obtain ⟨_,_,proof,callEq⟩ := DenseGkr.checked_prefix (DenseWhir.from_prefix read.front)
  obtain ⟨_,obs,steps⟩ := DenseAbsorbs.launch read.front read.low read.high
  rw [lo,hi,pre] at obs steps
  refine ⟨lo,hi,?_,?_,?_,proof.trans post,callEq.trans cs,
    List.append_cancel_left (obs.symm.trans rs),List.append_cancel_left (steps.symm.trans acts)⟩
  · rw [recBase]; exact seed
  · rw [recBase]; exact point
  · rw [recBase]; exact claims
#print axioms cuts
#print axioms header
#print axioms lifted

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptStreams
