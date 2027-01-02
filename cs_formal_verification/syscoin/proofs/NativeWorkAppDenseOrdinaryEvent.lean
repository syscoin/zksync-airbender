import NativeWorkAppDenseAllSlots

/-!
Charge a transition from a nonzero incoming discrepancy to zero
using the same selector and packet on every ordinary table. The
transition here evaluates the modeled wire polynomial. Its equality
to a verifier outcome is proved separately on the concrete caller.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOrdinaryEvent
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
open DenseDomain (oracle)
open Finset
attribute [local irreducible] DenseEarlyPoly.select DenseEarlyPoly.poly DenseEarlyPoly.old
attribute [local irreducible] DenseAffineBase.gap DenseIssuedRun.run
local notation "dec6" => Host.Tower.decode
noncomputable section

def incoming (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result) :=
  DenseAffineBase.gap (DenseLinkedStep.rows jobs r) (old jobs v e r)

def after (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) (H : Oracle)
    (r : DenseSignal.Result) (pkt : DenseSqueeze.Packet) :=
  let wire := ((DenseIssuedRun.run jobs a v e H).value.payload).getD []
  (DenseEarlyPoly.poly jobs (DenseSavedCall.source jobs v H) e r pkt.raw wire).eval (dec6 pkt.delta)

def event (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) (H : Oracle) :=
  ∃ r w u, Success jobs a (DenseSavedCall.source jobs v H) e H r w u ∧
    incoming jobs (DenseSavedCall.source jobs v H) e r ≠ 0 ∧
    after jobs a v e H r (DenseSqueeze.packet H w u) = 0

def events (m : Nat) (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) :=
  univ.filter fun t : Blocks.Table m => event jobs a v e (oracle t)

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e : Words} {H : Oracle}
    {r : DenseSignal.Result} {w m : Nat} {u : Seed}

theorem relation (h : Success jobs a (DenseSavedCall.source jobs v H) e H r w u) :
    let pkt := DenseSqueeze.packet H w u
    let sel := DenseEarlyPoly.select jobs v e (prior jobs a v e H)
    sel.eval 0 = incoming jobs (DenseSavedCall.source jobs v H) e r ∧
      sel.eval (dec6 pkt.delta) = after jobs a v e H r pkt := by
  dsimp only
  rw [DenseEarlyPoly.on_success h,after,(DenseIssuedRun.returned h).2.2]
  exact ⟨DenseAllSlots.initial ..,rfl⟩

theorem endpoint :
    event jobs a v e H ↔
    ∃ pkt, DenseAnswerCut.issued (DenseIssuedRun.run jobs a v e H).value = some pkt ∧
      let sel := DenseEarlyPoly.select jobs v e (prior jobs a v e H)
      sel.eval 0 ≠ 0 ∧ sel.eval (dec6 pkt.delta) = 0 := by
  constructor
  · rintro ⟨r,w,u,h,bad,hit⟩
    obtain ⟨left,right⟩ := relation h
    exact ⟨_,(DenseIssuedRun.returned h).1,fun eq => bad (left.symm.trans eq),right.trans hit⟩
  · rintro ⟨pkt,issued,bad,hit⟩
    obtain ⟨r,w,u,h,rfl⟩ := DenseIssuedRun.iff_issued.mp issued
    obtain ⟨left,right⟩ := relation h
    exact ⟨r,w,u,h,fun eq => bad (left.trans eq),right.symm.trans hit⟩

theorem included (m : Nat) (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) :
    events m jobs a v e ⊆ DenseStrata.target m (leaves jobs) a (jobs 6)
      (view (columns jobs) v) e 329 (DenseEarlyPoly.select jobs v e) := by
  intro t mem
  obtain ⟨r,w,u,h,bad,hit⟩ := (mem_filter.mp mem).2
  have found := (relation h).2.trans hit
  have pkt := (DenseIssuedRun.returned h).1
  unfold DenseIssuedRun.run at pkt
  exact mem_filter.mpr ⟨mem_univ _,DenseAllSlots.wrong h bad,DenseAllSlots.degree ..,
    _,pkt,found⟩

theorem total (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words)
    (eight : v.tops.length = 8) (length : e.length = 42) (room : 192 ≤ m+10) :
    let q := prior jobs a v e
    let p := DenseEarlyPoly.select jobs v e
    (events m jobs a v e).card * (2^32)^6 ≤
      729 * 329 * (DenseAcrossTables.reached m q 329 6 p).card +
        (DenseStrata.repeats m q 329 6 p).card * (2^32)^6 :=
  (Nat.mul_le_mul_right _ (card_le_card (included m jobs a v e))).trans
    (DenseEarlyPoly.total jobs a v e eight length room 329)
#print axioms relation
#print axioms endpoint
#print axioms included
#print axioms total

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOrdinaryEvent
