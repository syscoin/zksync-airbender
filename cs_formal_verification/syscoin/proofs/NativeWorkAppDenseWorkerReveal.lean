import NativeWorkAppDenseWorkerApply

/-!
Test the cut by replacing the seven unrevealed words. Subject to no
earlier full read, this preserves the entire caller result through the
join, but the very next digest instruction reads the replacement.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerReveal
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

open DenseWorkerApply (Plan submit target)
open DenseDriver (drive)
attribute [local irreducible] DenseWorkerApply.submit DenseWorkerApply.target

local notation "dec6" => Host.Tower.decode

variable {k : Words} {G H : Oracle} {xs : List Observation} {js : List Job} {j : Job}

def Replace (H G : Oracle) (k : Words) :=
  H k 0 = G k 0 ∧ ∀ a, a ≠ k → H a = G a

theorem same {log : Log} (change : Replace H G k) (fresh : ¬ prior log k) :
    DenseExposure.Same H G (seen log) := by
  rintro ⟨a,i⟩ visible
  by_cases eq : a = k
  · subst a
    have mem : (k,i) ∈ visit k := by
      rw [visit,DenseExposure.slots]
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have zero := mem_singleton.mp (DenseWorkerSeven.overlap fresh (mem_inter.mpr ⟨visible,mem⟩))
    cases zero
    exact change.1
  · exact congrFun (change.2 a eq) i

theorem stable {v : View} {e ref tape calls reads actions : Words}
    {u : Fold} {s : Session} {st ev : List NC4.Sparse.Byte}
    {m : Nat} {q : Call Plan} {jobs : Masks.Jobs}
    (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (cut : Front js xs j)
    (ok : Checked m q) (start : (q concrete).value = DenseWorkerApply.target jobs v e tape js xs)
    (before : ¬ prior (q concrete).log (DenseCharges.chosen j))
    (new : DenseCharges.chosen j ∉ (js.take 4).map DenseCharges.chosen)
    (change : Replace concrete G (DenseCharges.chosen j)) :
    submit q G = submit q concrete := by
  apply (DenseJournal.agrees (DenseWorkerApply.checked ok) concrete G).mpr
  apply same change
  rw [(DenseWorkerApply.align h plan cut start).2.2,prior,List.filterMap_append,cut.full,
    List.mem_append]
  exact fun hit => hit.elim (by rw [prior] at before; exact before) new

theorem next_digest (cut : Front js xs j)
    (new : DenseCharges.chosen j ∉ (js.take 4).map DenseCharges.chosen)
    (change : Replace concrete G (DenseCharges.chosen j)) :
    let z := expose (js.take 5) xs G
    z = expose (js.take 5) xs concrete ∧
      ∃ node, DenseDriver.next z.state .digest = some node ∧
        node.see G = [.full (DenseCharges.chosen j) (G (DenseCharges.chosen j))] ∧
        (node.run G).recorded = .digest 8 (List.ofFn (G (DenseCharges.chosen j))) := by
  have eq : expose (js.take 5) xs G = expose (js.take 5) xs concrete := by
    have fresh : ¬ prior (expose (js.take 5) xs concrete).reads (DenseCharges.chosen j) := by
      rw [prior,cut.reads,cut.full]
      exact new
    have h := same change fresh
    simp only [expose] at h ⊢
    exact (DenseExposure.determined _ _ _ _).mpr h
  dsimp only
  rw [eq,cut.mode]
  exact ⟨rfl,.verify (DenseCharges.chosen j) (DenseDriver.digest _ (DenseControl.report j)),
    by rw [DenseCharges.chosen]; rfl,rfl,rfl⟩

#print axioms same
#print axioms stable
#print axioms next_digest

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerReveal
