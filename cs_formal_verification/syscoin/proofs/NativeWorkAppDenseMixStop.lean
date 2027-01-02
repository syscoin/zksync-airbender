import NativeWorkAppDenseMixProjection

/-!
A proper prefix with another worker event before the fifth join
cannot already be at that join. This lets us choose a single fuel cap
before evaluating the table, including runs that take fewer steps.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixStop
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
attribute [local irreducible] DenseDriver.run DenseControl.view DenseDriver.next
attribute [local irreducible] DenseControl.report DenseDriver.prepend

open DenseJournal (nextCall fixed)
attribute [local irreducible] DenseSegment.step DenseJournal.nextCall DenseJournal.fixed
attribute [local irreducible] DenseJournal.read

open DenseMix (Notice Instruction Frame Policy)
attribute [local irreducible] DenseMix.advance DenseMix.run DenseMix.boot

open DenseMix (atJoin proceed)
attribute [local irreducible] DenseMix.atJoin DenseMix.proceed

local notation "dec6" => Host.Tower.decode

variable {s u : DenseWorkers.State} {os : List Observation} {o : Observation}

theorem reported (wait : s.status = .waitReport) (e : DenseWorkers.advance s o = some u) :
    u.sid = s.sid + 1 := by
  unfold DenseWorkers.advance at e
  split at e <;> try contradiction
  rw [wait] at e
  cases o <;> simp only [Bind.bind,pure,Option.bind_eq_some_iff] at e <;> try contradiction
  obtain ⟨_,_,eq⟩ := e
  cases eq
  rfl

theorem read (wait : s.status = .waitDigest) (e : DenseWorkers.advance s o = some u) :
    u.status = .waitReport ∧ u.sid = s.sid := by
  unfold DenseWorkers.advance at e
  split at e <;> try contradiction
  rw [wait] at e
  cases o <;> simp only [Bind.bind,pure,Option.bind_eq_some_iff] at e <;> try contradiction
  obtain ⟨_,_,eq⟩ := e
  cases eq
  exact ⟨rfl,rfl⟩

theorem unique (run : (o::os).foldlM DenseWorkers.advance s = some u)
    (wait : s.status = .waitDigest) (stop : u.status = .waitDigest) : s.sid < u.sid := by
  simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
  obtain ⟨x,e,rest⟩ := run
  obtain ⟨report,sid⟩ := read wait e
  cases os with
  | nil =>
    cases Option.some.inj rest
    rw [stop] at report
    contradiction
  | cons a tail =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at rest
    obtain ⟨y,b,more⟩ := rest
    have step := reported report b
    have le := (DenseWorkerStop.bounded (k := 0) more).1
    omega

theorem before (run : os.foldlM DenseWorkers.advance s = some u) (ne : os ≠ [])
    (stop : u.status = .waitDigest) (id : u.sid = 4) :
    atJoin (DenseControl.view s) = false := by
  cases os with
  | nil => contradiction
  | cons a tail =>
    have deny : s.status = .waitDigest → s.sid ≠ 4 := by
      intro wait
      have lt := unique run wait stop
      omega
    cases e : s.status <;> cases h : s.rest <;>
      simp only [DenseControl.view,e,h,atJoin]
    exact beq_eq_false_iff_ne.mpr (deny e)

theorem stopped {m : Nat} (p : Policy m) (n : Nat) (f : Frame)
    (hit : atJoin f.cursor = true) (H : Oracle) :
    DenseMix.run p n f H = ⟨f,[]⟩ := by
  cases n with
  | zero => rw [DenseMix.run,DenseJournal.fixed]
  | succ n => simp only [DenseMix.run,proceed,hit,Bool.not_true,Bool.and_false,
      Bool.false_eq_true,↓reduceIte,DenseJournal.fixed]

#print axioms reported
#print axioms read
#print axioms unique
#print axioms before
#print axioms stopped

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixStop
