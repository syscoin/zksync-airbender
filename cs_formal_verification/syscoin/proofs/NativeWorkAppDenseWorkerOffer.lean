import NativeWorkAppDenseWorkerFront
import NativeWorkAppDenseWorkerCharge
import NativeWorkAppDenseFrameSlot

/-!
The controller derives the nonce from its report before asking for
the digest. A fixed fallback makes the proposal total on non-joining
runs. This mapping by itself does not assert acceptance.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerOffer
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
open CPU.Bridge.Sequence
open Observed (Observation Op)
open DenseWorkers (Job State)
open DenseDispatch (Oracle concrete input)
open DenseControl (expose)
attribute [local irreducible] DenseWorkers.advance DenseWorkers.move DenseWorkers.done
attribute [local irreducible] DenseWorkers.inputs DenseControl.expose DenseControl.erase
open DenseWorkers (Pool)
open DenseControl (controls)
open DenseCharges (longKey shortKey chosen)
attribute [local irreducible] DenseDriver.drive DenseControl.controls DenseControl.bill
attribute [local irreducible] DenseCharges.chosen DenseCharges.queue DenseWorkers.tickets
open DenseVisitLabels (Offer)
open DenseReceived (Verified Session)
open DenseWhir (Fold)
open DenseVisitReceipt (Matches)
open DenseWorkerFront (Front)
attribute [local irreducible] DensePrefixQuery.querySeed DenseFramePath.pre
attribute [local irreducible] DenseVisitChain.root DenseVisitReceipt.Matches
attribute [local irreducible] DenseFrameSlot.item DenseFramePath.request DenseControl.report

local notation "dec6" => Host.Tower.decode

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}
variable {st ev : List NC4.Sparse.Byte} {js : List Job} {j : Job} {xs : List Observation}

def nonce (r : DenseDriver.Result) : Nat :=
  match r.state.mode with
  | .verify t => t.best
  | _ => 0

def propose (jobs : Masks.Jobs) (v : View) (e pre : Words) (r : DenseDriver.Result) : Offer :=
  ⟨jobs,v,e,pre.take 9452 ++ [DenseDispatch.low (nonce r),DenseDispatch.high (nonce r)]⟩

theorem lookup (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (cut : Front js xs j) :
    j.key = DenseFrameSlot.item v e tape ∧ DenseCharges.chosen j = DenseFramePath.request v e tape := by
  have pos := DenseFrameSlot.fifth h
  rw [← (DenseWorkers.inputs_index plan).2.2.1,List.getElem?_map,cut.pos,Option.map_some,
    Option.some.injEq] at pos
  have same : j.seed.get = (DenseFramePath.pre v e tape).get := by
    rw [(DenseWinners.passing plan cut.pos).2.2,pos,DenseFrameSlot.item,DenseFramePath.pre]
    exact GkrReads.seed_get _
  refine ⟨pos,?_⟩
  rw [DenseCharges.chosen,DenseWinners.winner,DenseDispatch.key_eq,DenseDispatch.input,pos,
    DenseFrameSlot.item,DenseFramePath.request,DenseLinks.rootInput]
  change List.ofFn j.seed.get ++ _ = _
  rw [same]

theorem suffix (len : 9454 ≤ tape.length) :
    tape.take 9452 ++ [tape[9452]?.getD 0,tape[9453]?.getD 0] = tape.take 9454 := by
  have lo := List.getElem?_eq_getElem (l := tape) (show 9452 < tape.length by omega)
  have hi := List.getElem?_eq_getElem (l := tape) (show 9453 < tape.length by omega)
  conv_rhs =>
    rw [List.take_add_one,List.take_add_one,List.append_assoc]
  rw [lo,hi]
  rfl

theorem matches_offer (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (cut : Front js xs j) (jobs : Masks.Jobs) :
    let o := propose jobs v e (tape.take 9452) (expose (js.take 5) xs concrete)
    Matches o jobs v e tape ∧ DenseVisitChain.root o = DenseCharges.chosen j := by
  obtain ⟨key,addr⟩ := lookup h plan cut
  suffices agree : Matches
      (propose jobs v e (tape.take 9452) (expose (js.take 5) xs concrete)) jobs v e tape from
    ⟨agree,(DenseVisitReceipt.project agree).1.trans addr.symm⟩
  rw [Matches]
  refine ⟨rfl,rfl,rfl,?_⟩
  have pick : nonce (expose (js.take 5) xs concrete) = DenseWinners.winner j := by
    rw [nonce,cut.mode,DenseControl.report]
  obtain ⟨lo,hi⟩ := DenseDispatch.split_nonce j.key.lo j.key.hi
  change ((tape.take 9452).take 9452 ++ [DenseDispatch.low (nonce (expose (js.take 5) xs concrete)),
    DenseDispatch.high (nonce (expose (js.take 5) xs concrete))] : Words).take 9454 = _
  rw [pick,DenseWinners.winner,lo,hi,key,DenseFrameSlot.item]
  simp only [List.take_take,Nat.min_self,suffix (DensePrefixQuery.checked h).1]

#print axioms lookup
#print axioms suffix
#print axioms matches_offer

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerOffer
