import NativeWorkAppDenseWorkerReveal

/-!
A checked one-command transition can start from a live worker pool.
The controller can be chosen again after ordinary work without
discarding the pool, completion tickets or clock.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSegment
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

local notation "dec6" => Host.Tower.decode

variable {m : Nat} {c : Cursor} {a : Option Choice} {s u : DenseWorkers.State}
variable {o : Observation} {js : List Job}

def step (c : Cursor) (a : Option Choice) : Call Result := fun H =>
  let r := DenseDriver.run H (fun _ => a) 1 c []
  ⟨r,r.reads⟩

theorem ten (c : Cursor) (a : Option Choice) (H : Oracle) :
    DenseDomain.RootsOnly (step c a H).log :=
  DenseDomain.roots_only H (fun _ => a) 1 c []

theorem checked (c : Cursor) (a : Option Choice) : Checked m (step c a) := by
  constructor
  · intro H
    exact DenseDriver.faithful H (fun _ => a) 1 c []
  · intro H G fit
    have eq := (DenseDriver.cylinder H G (fun _ => a) 1 c []).mpr fit
    simp only [step,eq]
  · rintro H p mem
    have len : p.1.length = 10 := by
      rw [seen] at mem
      obtain ⟨r,h,hit⟩ := mem_biUnion.mp mem
      have l := ten c a H r (List.mem_toFinset.mp h)
      cases r with
      | partialWord k w =>
        rw [DenseExposure.slots,mem_singleton] at hit
        subst p
        exact l
      | full k d =>
        obtain ⟨_,_,rfl⟩ := mem_image.mp hit
        exact l
    rcases p with ⟨k,i⟩
    change k.length = 10 at len
    exact DenseDomain.mem_iff.mpr (by rw [len]; omega)

theorem project (c : Cursor) (a : Option Choice) (H : Oracle) :
    DenseEightLog.keep (step c a H).log = [] :=
  List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (DenseEightLog.roots (ten c a H)).2)

theorem actual (good : ∀ y ∈ js, DenseControl.Authorized y) (held : Holds js s)
    (ok : DenseWorkers.advance s o = some u) (cmd : a = DenseControl.erase (js.map input) o) :
    let r := step (DenseControl.view s) a concrete
    r.value.state = DenseControl.view u ∧ r.value.records = [o] ∧
      r.log = DenseControl.bill js o ∧ r.value.reason = .fuel := by
  obtain ⟨ch,n,er,ready,out,ev,reads⟩ := DenseControl.transition good held ok
  have jump := DenseControl.step (ctl := fun _ => a) (pre := []) (cmd.trans er) ready 0
  have stop : ∀ x h, DenseDriver.run concrete (fun _ => a) 0 x h =
      ({state := x,reason := .fuel} : Result) := by intros; rw [DenseDriver.run]
  simp only [step,jump,stop,DenseDriver.prepend,out,ev,reads,List.append_nil,and_self]

#print axioms ten
#print axioms checked
#print axioms project
#print axioms actual

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSegment
