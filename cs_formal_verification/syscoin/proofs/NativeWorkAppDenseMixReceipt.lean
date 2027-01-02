import NativeWorkAppDenseMixChoice

/-!
Derive the submitted nonce at the actual join. The hypothesis on
the public offer ends before the two nonce limbs. It is required only
on the concrete path. The same caller is counted without conditioning
on the worker log or on the verified receipt.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixReceipt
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

open DenseMixChoice (Select submit others matchesPre proposed)
attribute [local irreducible] DenseMixChoice.submit DenseMixChoice.proposed DenseMixChoice.others
attribute [local irreducible] DenseMixChoice.matchesPre

local notation "dec6" => Host.Tower.decode

noncomputable section
variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}
variable {st ev : List NC4.Sparse.Byte} {js : List Job} {j : Job} {jobs : Masks.Jobs}
variable {m n : Nat} {p : Policy m} {b : Select} {xs : List DenseMixTrace.Row}

theorem align (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (cut : Fifth js xs j) (ok : posted p js xs DenseMix.boot) (cap : xs.length ≤ n)
    (pre : matchesPre (proposed p b n) jobs v e tape) :
    Matches (submit p b n concrete).value jobs v e tape ∧
      DenseVisitChain.root (submit p b n concrete).value = DenseCharges.chosen j := by
  have prior := DenseWorkerOffer.matches_offer h plan cut.front jobs
  have cursor := (DenseMixCut.align cut ok cap).1.trans cut.front.mode.symm
  have eq : (submit p b n concrete).value =
      DenseWorkerOffer.propose jobs v e (tape.take 9452)
        (expose (js.take 5) (xs.flatMap DenseMixTrace.events) concrete) := by
    rw [matchesPre,proposed] at pre
    obtain ⟨a,c,d,f⟩ := pre
    simp only [submit,DenseMixChoice.choose,DenseWorkerOffer.propose,DenseWorkerOffer.nonce,
      cursor,a,c,d,f,List.take_take,Nat.min_self]
  rw [eq]
  exact prior

theorem classified (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (clear : DenseKeptTransfer.clears s jobs)
    (cut : Fifth js xs j) (ok : posted p js xs DenseMix.boot) (cap : xs.length ≤ n)
    (pre : matchesPre (proposed p b n) jobs v e tape) :
    v.init ≠ capOf jobs ∨ conflict jobs s.next (gamma s.foldSeed) s.opening ∨
      DenseDomain.restrict m concrete ∈ losses m (submit p b n) := by
  rcases DenseVisitReceipt.actual h (DenseMixChoice.checked p b n)
    (align h plan cut ok cap pre).1 clear with bad | collision | yes
  · exact .inl bad
  · exact .inr (.inl collision)
  · rw [losses]
    exact .inr (.inr (mem_filter.mpr ⟨mem_univ _,yes⟩))

theorem cached (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (cut : Fifth js xs j) (ok : posted p js xs DenseMix.boot) (cap : xs.length ≤ n)
    (pre : matchesPre (proposed p b n) jobs v e tape)
    (old : DenseDomain.restrict m concrete ∈ residual m (submit p b n)) :
    prior (xs.flatMap nonwork) (DenseCharges.chosen j) ∨
      DenseCharges.chosen j ∈ (js.take 4).map DenseCharges.chosen := by
  rw [DenseWorkerCharge.residual] at old
  have first := DenseWorkerReturn.root (mem_filter.mp old).2.1
  rw [DenseVisitReceipt.retained (DenseMixChoice.checked p b n) concrete,
    (align h plan cut ok cap pre).2,submit] at first
  exact (DenseMixCross.recorded cut ok cap).mp first

#print axioms align
#print axioms classified
#print axioms cached

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixReceipt
