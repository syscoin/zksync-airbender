import NativeWorkAppDenseMixBound

/-!
Recover each of the first five launch seeds and widths before its
nonce words. The full proof is used to justify the projection. None of
the five functions takes a report, a selected nonce at the current
launch, or an observation stream as input.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixLaunch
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

open DensePrefixRead (absorb AtCut)
open DensePrefixOnly (recover)
open DensePrefixFold (preFold foldKey)
open DensePrefixQuery (querySeed)
open DenseWhir (Work)
attribute [local irreducible] DensePrefixOnly.recover DensePrefixFold.preFold DensePrefixFold.foldKey
attribute [local irreducible] DensePrefixRead.absorb DensePrefixFold.batch DenseGkr.incoming
attribute [local irreducible] DenseWhir.gate DenseWhir.commit DenseShift.finish DenseWhir.foldOne

local notation "dec6" => Host.Tower.decode

def shape (w : Work) := (w.pre,w.bits)

def seeds (v : View) (e tape : Words) : List DenseDriver.Spec :=
  [⟨DenseGkr.incoming v e,0⟩,
   ⟨(recover v e (tape.take 9294)).seed,11⟩,
   ⟨preFold v e (tape.take 9314),7⟩,
   ⟨absorb (foldKey v e (tape.take 9444)) (tape.take 9444) 9316 128,11⟩,
   ⟨querySeed v e (tape.take 9452),21⟩]

def spec (c : DenseDriver.Spec) := (List.ofFn c.seed,c.bits)

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem gate {x y : DenseWhir.State} {bits n : Nat} {raw : Words}
    (ok : DenseWhir.gate x bits n = some (raw,y)) :
    y.history.map shape = (List.ofFn x.seed,bits) :: x.history.map shape := by
  obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := DenseWhir.work_step ok
  rw [eq]; rfl

theorem fold {f g : Fold} {r : Elem} {xs : Words} {d : Seed}
    (cut : AtCut xs 9296 d f.s)
    (ok : DenseWhir.foldOne 7 (f,[]) = some (g,[r])) :
    g.s.history.map shape = (List.ofFn (absorb d xs 9296 18),7) :: f.s.history.map shape := by
  unfold DenseWhir.foldOne at ok
  cases z : f.z with
  | nil => simp only [z] at ok; contradiction
  | cons b bs =>
    simp only [z,DenseWhir.quadratic,Bind.bind,pure,Option.bind_eq_some_iff,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨⟨_,_,_⟩,⟨_,_,⟨data,t⟩,com,_,_,⟨raw,w⟩,draw,rfl,_,_⟩,rfl,_⟩ := ok
    have eq := gate draw
    have key := (DensePrefixRead.frame cut com).2.1
    rw [key,(DenseWhir.commit_words com).2.2.2.2.2.2.2.2.2] at eq
    exact eq

theorem through (h : Verified v e ref tape calls reads actions u s) :
    s.opening.x.history.map shape = ((seeds v e tape).map spec).reverse := by
  have hdr := h.receipt.header
  have a := (DensePrefixFold.batch_at h).2
  have b := (DensePrefixFold.folded h).2.2
  have c := (DensePrefixRead.frame b hdr).2
  have d := (DensePrefixQuery.before h).2.2.2
  have f := fold a h.fold
  rw [← DensePrefixFold.preFold] at f
  have g := gate h.batch.read
  rw [DenseBatch.before,← DensePrefixProject.reconstruct h.front] at g
  obtain ⟨_,_,_,_,_,_,_,_,_,head⟩ := DenseWhir.commit_words hdr
  obtain ⟨_,_,_,_,_,_,_,_,_,data⟩ := DenseWhir.commit_words h.receipt.value
  rw [gate h.receipt.query,d.1,data,gate h.receipt.outside,c.1,head,f,g,seeds,
    DensePrefixCuts.layer v e tape (le_refl _),DensePrefixCuts.coefficients v e tape (le_refl _),
    DensePrefixCuts.cap v e tape (le_refl _),DensePrefixCuts.seed v e tape (le_refl _)]
  rfl


theorem earlier (v : View) (e tape : Words) (n : Nat) (len : 9452 ≤ n) :
    seeds v e (tape.take n) = seeds v e tape := by
  simp only [seeds,List.take_take,Nat.min_eq_left len,
    Nat.min_eq_left (show 9294 ≤ n by omega),Nat.min_eq_left (show 9314 ≤ n by omega),
    Nat.min_eq_left (show 9444 ≤ n by omega)]

theorem first_five (h : Verified v e ref tape calls reads actions u s)
    {st ev : List NC4.Sparse.Byte} {js : List Job}
    (plan : DenseWorkers.inputs u.s st ev = some js) :
    ((js.take 5).map Job.key).map shape = (seeds v e (tape.take 9452)).map spec := by
  obtain ⟨xs,_,chain⟩ := DenseGates.rounds h.tail
  have post : s.post.s.history = s.opening.x.history := by
    rw [h.receipt.result,DenseShift.finish]
    exact h.receipt.draw.next.2.2.2
  have len : s.opening.x.history.reverse.length = 5 := by
    rw [List.length_reverse,DenseFrameSlot.added h,List.length_cons,(DenseFrameIndex.before h).1]
  rw [List.map_take,(DenseWorkers.inputs_index plan).2.2.1,DenseGates.history chain,post,
    ← len,List.take_left,List.map_reverse,through h,List.reverse_reverse,
    earlier v e tape _ (le_refl _)]

#print axioms gate
#print axioms fold
#print axioms through
#print axioms earlier
#print axioms first_five

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixLaunch
