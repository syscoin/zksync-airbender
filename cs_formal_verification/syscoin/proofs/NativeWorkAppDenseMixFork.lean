import NativeWorkAppDenseMixLaunch

/-!
A deterministic scheduler on a common input and table cannot
explain two different worker commands at the same position of an
identical mixed prefix. A worker-only prefix does not establish
that the intervening ordinary calls or scheduler inputs agree.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixFork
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

variable {m : Nat} {js ks : List Job} {p : Policy m} {f : Frame}
variable {xs ys zs : List DenseMixTrace.Row} {a b : Op}

theorem shared
    (left : posted p js (xs ++ .worker (.work a) :: ys) f)
    (right : posted p ks (xs ++ .worker (.work b) :: zs) f) :
    DenseDispatch.forget a = DenseDispatch.forget b := by
  induction xs generalizing f with
  | nil =>
    rw [List.nil_append,posted] at left right
    have la := left.1
    have rb := right.1
    cases cmd : p f.history <;>
      simp only [cmd,DenseMixTrace.requests,DenseControl.erase,Option.some.injEq] at la rb
    exact DenseDriver.Choice.worker.inj (la.symm.trans rb)
  | cons x xs ih =>
    rw [List.cons_append,posted] at left right
    exact ih left.2 right.2

theorem incompatible {job lane base old ticket : Nat}
    (left : posted p js (xs ++ .worker (.work (.poll job lane base old)) :: ys) f) :
    ¬ posted p ks (xs ++ .worker (.work (.complete ticket)) :: zs) f := by
  intro right
  have h := shared left right
  rw [DenseDispatch.forget,DenseDispatch.forget] at h
  contradiction

theorem hidden {c : DenseDriver.Spec} {pool : DenseWorkers.Pool} {w : Word}
    {node : DenseDriver.Node}
    (live : f.cursor.mode = .live c pool)
    (ready : DenseDriver.next f.cursor (.worker (.issue w)) = some node)
    (H G : Oracle) (p : Policy m) :
    let act : Instruction m := .worker (.worker (.issue w))
    let x := (DenseMix.advance f act H).value.history
    let y := (DenseMix.advance f act G).value.history
    x = y ∧ p x = p y := by
  have same := (DenseDriver.private_issue live ready H G).1
  have step : ∀ h : Oracle, (DenseSegment.step f.cursor (some (.worker (.issue w))) h).value.signals =
      [(node.run h).notice] := by
    intro h
    rw [DenseSegment.step,DenseDriver.run]
    split
    · rename_i e
      rw [live] at e
      contradiction
    · simp only [ready,DenseDriver.run,DenseDriver.prepend]
  simp only [DenseMix.advance,nextCall,DenseJournal.fixed,DenseMix.worker,step,same,and_self]

#print axioms shared
#print axioms incompatible
#print axioms hidden

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixFork
