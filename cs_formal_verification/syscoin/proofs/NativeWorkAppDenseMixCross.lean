import NativeWorkAppDenseMixCut

/-!
Split the full-read membership test without moving any call.
The first-query root may have occurred as an ordinary ten-word
request, including on a previous attempt. Earlier work probes never
establish this full exposure.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixCross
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
open DenseJournal (Call Checked)
open DenseDomain (oracle)
open DensePrior (Log)
open DenseExposure (seen Cell)
open DenseCountReply (visit ask)
open DenseCharges (longKey)
open DenseEightKeys (keys)
open Finset
open scoped Classical
attribute [local irreducible] DenseExposure.seen DenseDomain.domain Fintype.card
attribute [local irreducible] DenseCountReply.ask DenseCountReply.visit DenseEightKeys.keys
open DenseVisitLabels (Offer)
open DenseVisitChain (pause)
open DenseLinks (path block)
open DenseWorkerSeven (prior)
attribute [local irreducible] DenseVisitChain.root DenseVisitChain.pause DenseVisitFresh.key
attribute [local irreducible] DenseLinks.path DenseLinks.reads DenseLinks.block
attribute [local irreducible] DenseWorkerSeven.prior DenseDriver.Fits
open DenseWorkerReturn (returns already)
attribute [local irreducible] DenseWorkerReturn.returns DenseWorkerReturn.already
open DenseWorkerBucket (addresses crossed volume)
open DenseVisitReceipt (compatible Matches)
attribute [local irreducible] DenseWorkerBucket.addresses DenseWorkerBucket.volume
attribute [local irreducible] DenseVisitReceipt.compatible DenseVisitReceipt.Matches
attribute [local irreducible] DenseVisitFresh.later DenseVisitFresh.success
open DenseWorkerCharge (losses residual)
open DenseDriver (Controller Result)
attribute [local irreducible] DenseDriver.drive DenseWorkerCharge.losses DenseWorkerCharge.residual

open DenseReceived (Verified Session)
open DenseWhir (Fold)
open DenseWorkerFront (Front)
open DenseBatch (gamma)
open DenseBaseError (capOf conflict)
open DenseControl (controls)
attribute [local irreducible] DenseWorkerOffer.propose DenseWorkerCall.work DenseWorkerCall.follow
attribute [local irreducible] DenseControl.controls DenseControl.bill DenseCharges.chosen
attribute [local irreducible] DenseKeptTransfer.clears DenseDomain.restrict
attribute [local irreducible] DenseFramePath.request DensePrefixQuery.querySeed

open DenseDriver (Cursor Signal Choice)
open DenseWorkers (Holds)
attribute [local irreducible] DenseDriver.run DenseControl.view
attribute [local irreducible] DenseControl.report DenseDriver.prepend

open DenseJournal (nextCall fixed)
attribute [local irreducible] DenseSegment.step DenseJournal.nextCall DenseJournal.fixed
attribute [local irreducible] DenseJournal.read

open DenseMix (Notice Instruction Frame Policy)
attribute [local irreducible] DenseMix.advance DenseMix.run DenseMix.boot

open DenseMix (atJoin proceed)
attribute [local irreducible] DenseMix.atJoin DenseMix.proceed

open DenseMixTrace (Row nonwork posted)
attribute [local irreducible] DenseMixTrace.posted DenseMixTrace.bill DenseMixTrace.events

open DenseMixCut (Fifth)
open DenseWorkerReveal (Replace)
attribute [local irreducible] DenseWorkerOffer.nonce

local notation "dec6" => Host.Tower.decode

variable {m n : Nat} {p : Policy m} {xs : List DenseMixTrace.Row}
variable {js : List Job} {j : Job} {k : Words} {G : Oracle}

theorem split_full (js : List Job) (xs : List DenseMixTrace.Row) (k : Words) :
    prior (xs.flatMap (DenseMixTrace.bill js)) k ↔
      prior (xs.flatMap nonwork) k ∨
      prior ((xs.flatMap DenseMixTrace.events).flatMap (DenseControl.bill js)) k := by
  induction xs with
  | nil => simp [prior]
  | cons x xs ih =>
    rw [prior,prior,prior] at ih ⊢
    cases x <;> simp only [List.flatMap_cons,DenseMixTrace.bill,DenseMixTrace.events,
      nonwork,List.cons_append,List.nil_append,List.filterMap_append,
      List.mem_append,List.filterMap_cons,longKey,List.mem_cons,ih] <;> tauto

theorem recorded (cut : Fifth js xs j) (ok : posted p js xs DenseMix.boot) (cap : xs.length ≤ n) :
    prior (DenseMix.run p n DenseMix.boot concrete).log k ↔
      prior (xs.flatMap nonwork) k ∨ k ∈ (js.take 4).map DenseCharges.chosen := by
  have eq := (DenseMixCut.align cut ok cap).2.2.2.2
  rw [eq,split_full]
  simp only [prior,cut.front.full]

theorem replace (cut : Fifth js xs j) (ok : posted p js xs DenseMix.boot) (cap : xs.length ≤ n)
    (ordinary : ¬ prior (xs.flatMap nonwork) (DenseCharges.chosen j))
    (worker : DenseCharges.chosen j ∉ (js.take 4).map DenseCharges.chosen)
    (change : Replace concrete G (DenseCharges.chosen j)) :
    DenseMix.run p n DenseMix.boot G = DenseMix.run p n DenseMix.boot concrete := by
  apply (DenseMix.stable _ _ _ _ _).mpr
  apply DenseWorkerReveal.same change
  rw [recorded cut ok cap]
  exact fun h => h.elim ordinary worker

theorem next_read (cut : Fifth js xs j) (ok : posted p js xs DenseMix.boot)
    (cap : xs.length ≤ n)
    (equal : DenseMix.run p n DenseMix.boot G = DenseMix.run p n DenseMix.boot concrete) :
    let f := (DenseMix.run p n DenseMix.boot G).value
    ∃ node, DenseDriver.next f.cursor .digest = some node ∧
      node.see G = [.full (DenseCharges.chosen j) (G (DenseCharges.chosen j))] ∧
      (node.run G).recorded = .digest 8 (List.ofFn (G (DenseCharges.chosen j))) := by
  dsimp only
  rw [equal,(DenseMixCut.align cut ok cap).1]
  exact ⟨.verify (DenseCharges.chosen j) (DenseDriver.digest _ (DenseControl.report j)),
    by rw [DenseCharges.chosen,DenseControl.report]; rfl,rfl,rfl⟩

#print axioms split_full
#print axioms recorded
#print axioms replace
#print axioms next_read

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixCross
