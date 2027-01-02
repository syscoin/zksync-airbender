import NativeWorkAppDenseEventLink

/-!
Recover the exact prefix at the correction read, allowing any
residual proof, requests, reads and actions from the next step.
The consumer and the producer must leave the same trailing tape.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptTail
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
local notation "dec6" => Host.Tower.decode
variable {f z : Fold} {p : Receipt} {r : Elem} {t : Col}
    {i w : Nat} {a : Policy} {b u : Seed} {data : Words} {c : Cursor}

theorem trim {g : Fold} (h : Recorded g z r p) (eq : p.x.c.tape = data ++ z.s.c.tape) :
    DenseWireShift.cut base p = data := by
  have split := (DenseWireShift.bytes (DenseWireShift.base h)).2.1
  exact List.append_cancel_right (split.symm.trans eq)

theorem fields
    (win : answer (task t f.s.seed).value = some (i,b))
    (qu : answer (DenseContest.search (DenseRace.spec (dest t f.s i b).seed) a concrete).value =
      some (w,u))
    (h : Recorded (enter f t i b (DenseSqueeze.packet concrete w u) u data c)
      (relay z c) r p) :
    let q := DenseSqueeze.packet concrete w u
    p.outside = List.ofFn b ∧ p.data = Ext.toList (out t f.s.seed b) ∧
    p.raw = q.raw ∧ p.x.seed = q.last ∧ p.d = q.delta ∧
    p.x.c.tape = data ++ c.tape ∧ DenseWireShift.cut base p = data := by
  obtain ⟨_,outside,value,arrive⟩ := DenseReadGate.header (f := relay f c)
    (t := t) (i := i) (b := b) (q := DenseSqueeze.packet concrete w u)
    (u := u) (data := data) win h
  obtain ⟨raw,last,tape,delta⟩ := DenseReadback.query
    (s := DenseBaseArrival.insert (dest t (relay f c).s i b) data) h qu arrive
  exact ⟨outside,value,raw,last,delta,tape,trim h tape⟩

theorem shape (f : Fold) (t : Col) (i : Nat) (b : Seed) (q : DenseSqueeze.Packet) (u : Seed)
    (data : Words) (c : Cursor) :
    let j := enter f t i b q u data f.s.c
    let g := enter f t i b q u data c
    (f.s.c.tape = [] ∧ f.s.c.calls = [] ∧ f.s.c.reads = [] ∧ f.s.c.actions = []) →
    g.s.c.tape = j.s.c.tape ++ c.tape ∧ g.s.c.calls = j.s.c.calls ++ c.calls ∧
    g.s.c.reads = j.s.c.reads ++ c.reads ∧ g.s.c.actions = j.s.c.actions ++ c.actions := by
  intro j g e
  obtain ⟨tape,calls,reads,acts⟩ := e
  simp only [j,g,enter,relay,DenseLanding.initial,DenseLanding.before,DenseLanding.loadTail,
    DenseBoundary.prepare,DenseBoundary.restore,DenseBoundary.update,DenseBoundary.post,
    DenseInsertion.nonce,DenseInsertion.paid,DenseInsertion.prepend,DenseUnpack.prepare,
    DenseUnpack.reserve,DenseUnpack.appendFresh,DenseBaseArrival.insert,DenseAscent.wrap,
    tape,calls,reads,acts,List.append_nil,List.append_assoc,List.cons_append,List.nil_append,
    DenseUnpack.charge, and_self]
#print axioms trim
#print axioms fields
#print axioms shape

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseKeptTail
