import NativeWorkAppDenseKeptFold
import NativeWorkAppDensePrefixProject

/-!
Split the transmitted proof before the batch nonce and at the next
round. The width of the GKR body follows from the generated return.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptWire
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
open DenseKeptPort (port)
open DensePrefixOnly (recover)
attribute [local irreducible] DenseWhir.front DensePrefixOnly.recover DenseAbsorbs.prefixRun
attribute [local irreducible] DenseKeptUpdate.input DenseEarlyPoly.select DenseEarlyPoly.old
local notation "dec6" => Host.Tower.decode
noncomputable section

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e data : Words}
    {r : DenseSignal.Result} {w : Nat} {u : Seed} {z : Fold} {p : Receipt}
variable {ref tape calls reads actions : Words} {s : Session} {y : Fold} {c : Cursor}

def body (jobs : Masks.Jobs) (v : View) (e : Words) :=
  (DenseLaunch.gkr (jobs 6) (view (columns jobs) v) e concrete).value.sent

def wire (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) :=
  DenseBaseCall.transmitted (DenseIssuedRun.run jobs a v e concrete).value

def frame (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result)
    (w : Nat) (u : Seed) (data : Words) (c : Cursor) :=
  DenseKeptPort.stage jobs v e r (input jobs v e r w u data c).s.c

theorem size (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u) :
    (body jobs v e).length = 9294 := by
  have through := DenseLaunch.through (view (columns jobs) v) e jobs concrete top
    (DenseBaseComplete.length (columns jobs) eight)
  rw [DensePassage.Reaches,h.ready] at through
  exact through.1

theorem split (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data) :
    wire jobs a v e =
      body jobs v e ++ (DenseKeptPort.stage jobs v e r blank).rest.tape ++
        (call jobs v e r w u data).s.c.tape := by
  let src := view (columns jobs) v
  have fs := h.fold
  have win := h.outside
  have qu := h.query
  unfold work DenseSavedCall.start mix at fs
  unfold mix at win
  unfold spec mix at qu
  obtain ⟨_,_,ys,_,payload,_,tape,_⟩ :=
    DenseBaseComplete.complete (v := v) (DenseSerialFFT.canonical jobs) jobs top eight
      h.ready h.batch fs win qu
  have eq := Option.some.inj (payload.symm.trans sent)
  subst ys
  have pre := (DenseConnection.emitted (v := src) jobs top (DenseBaseComplete.length _ eight)
    h.ready h.batch fs).1
  rw [pre] at tape
  unfold call DenseReadGate.entry DenseEarlyPoly.old DenseSavedCall.start
  exact tape

theorem extend (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result) (c : Cursor) :
    (DenseKeptPort.stage jobs v e r c).rest.tape =
      (DenseKeptPort.stage jobs v e r blank).rest.tape ++ c.tape := by
  let f := DenseSavedCall.start (view (columns jobs) v) e r
  let xs := packet (mix jobs r) f
  change (DenseDispatch.low r.n :: DenseDispatch.high r.n ::
      (xs ++ DenseDispatch.low r.k :: DenseDispatch.high r.k :: c.tape)) =
    (DenseDispatch.low r.n :: DenseDispatch.high r.n ::
      (xs ++ [DenseDispatch.low r.k,DenseDispatch.high r.k])) ++ c.tape
  simp only [List.cons_append,List.append_assoc,List.nil_append]

theorem whole (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs a (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs a v e concrete).value.payload = some data)
    (c : Cursor) :
    wire jobs a v e ++ c.tape =
      body jobs v e ++ (frame jobs v e r w u data c).rest.tape := by
  have cut := DenseSplice.tape (old jobs (view (columns jobs) v) e r)
    (mix jobs r) r.i r.b (DenseSqueeze.packet concrete w u) u data c (DenseIssuedStep.empty ..)
  rw [split top eight h sent,frame,extend jobs v e r (input jobs v e r w u data c).s.c]
  unfold DenseKeptUpdate.input call DenseReadGate.entry
  simp only [cut,List.append_assoc]
#print axioms size
#print axioms split
#print axioms extend
#print axioms whole

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptWire
