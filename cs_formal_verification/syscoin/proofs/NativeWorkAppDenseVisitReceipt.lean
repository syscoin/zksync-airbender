import NativeWorkAppDenseVisitFixed

/-!
Recover the counted event from a verified session. Only the first
9,454 submitted words are compared. Further changes to the nonce or
the earlier transcript cannot be hidden by matching only the sample.
The all-table statement concerns compatible replays of the ordinary
query chain. It does not replace the rest of the verifier by that chain.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitReceipt
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDispatch (Oracle concrete)
open DenseJournal (Call Entry Checked)
open DenseDriver (Exposure Fits partialKey)
open DenseDomain (oracle)
open DenseExposure (seen)
open DensePrior (Log)
open DenseEightKeys (keys)
open scoped Classical
open Finset
attribute [local irreducible] Fintype.card
attribute [local irreducible] DenseSixCells.value DenseSixCells.extra DenseExposure.seen
attribute [local irreducible] DenseDomain.domain DenseEightKeys.keys
open DenseVisit (Ask Policy issue before)
open DenseVisit renaming history → past
attribute [local irreducible] DenseVisit.history DenseVisit.issue
open DenseVisitLabels (Offer Board values forecast)
open DenseLinks (path block)
attribute [local irreducible] DenseLinks.path DenseLinks.block DenseLinks.reads
attribute [local irreducible] DenseVisitLabels.values DenseFramePath.request
attribute [local irreducible] DensePrefixSets.atQuery DenseFrameFits.Same
open DenseVisitChain (pause)
attribute [local irreducible] DenseVisitChain.root DenseVisitChain.pause
open DenseVisitPrice (Forecast hit)
open DenseVisitFirst (visited)
open DenseVisitTotal (bill)
open DenseVisitFresh (success later)
attribute [local irreducible] DenseVisitFresh.key DenseVisitFresh.success
attribute [local irreducible] DenseVisitTotal.bill DenseVisitPrice.price DenseVisitFirst.first
open DenseVisitSelect (submit covered protectedSet missed selected)
open DenseVisitLabels (combine)
attribute [local irreducible] DenseVisitSelect.submit DenseVisitSelect.covered
attribute [local irreducible] DenseVisitLabels.combine DenseVisitLabels.forecast
open DenseWhir (Fold)
open DenseReceived (Verified Session)
open DenseBatch (gamma)
open DenseBaseError (capOf conflict)
attribute [local irreducible] DenseWhir.front DenseWhir.replay DenseWhir.ordered
attribute [local irreducible] DenseKeptTransfer.clears DenseShift.sample DenseShift.key
attribute [local irreducible] DenseBaseError.capOf DenseBaseError.conflict DenseBatch.gamma
attribute [local irreducible] DenseDomain.restrict DenseFramePath.pre DensePrefixQuery.querySeed
local notation "dec6" => Host.Tower.decode

noncomputable section
variable {m : Nat} {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

def Matches (o : Offer) (jobs : Masks.Jobs) (v : View) (e tape : Words) :=
  o.jobs = jobs ∧ o.view = v ∧ o.external = e ∧ o.words.take 9454 = tape.take 9454

theorem project {o : Offer} {jobs : Masks.Jobs} (ok : Matches o jobs v e tape) :
    DenseVisitChain.root o = DenseFramePath.request v e tape ∧
    values o = DensePrefixSets.atQuery jobs v e tape := by
  rcases o with ⟨j,w,d,x⟩
  obtain ⟨rfl,rfl,rfl,cut⟩ := ok
  change x.take 9454 = tape.take 9454 at cut
  have short := congrArg (List.take 9452) cut
  simp only [List.take_take,Nat.min_eq_left (show 9452 ≤ 9454 by decide)] at short
  have left := congrArg (fun xs => xs[9452]?) cut
  have right := congrArg (fun xs => xs[9453]?) cut
  simp only [List.getElem?_take,show 9452 < 9454 by decide,show 9453 < 9454 by decide,
    ↓reduceIte] at left right
  simp only [DenseVisitChain.root,DenseFramePath.request,DenseFramePath.pre,short,left,right,
    values,DensePrefixSets.atQuery,and_self]

def compatible (p : Call Offer) (H : Oracle) :=
  ∃ jobs v e ref tape calls reads actions u s,
    Verified v e ref tape calls reads actions u s ∧
    Matches (p H).value jobs v e tape ∧
    DenseFrameFits.Same H (DenseFramePath.request v e tape) s ∧
    v.init = capOf jobs ∧ ¬ conflict jobs s.next (gamma s.foldSeed) s.opening ∧
    DenseKeptTransfer.clears s jobs

theorem loss {p : Call Offer} {H : Oracle} (ok : compatible p H) :
    success p H := by
  obtain ⟨jobs,v,e,ref,tape,calls,reads,actions,u,s,h,agree,chain,cap,no,clear⟩ := ok
  obtain ⟨root,exceptional⟩ := project agree
  rcases DensePrefixCommon.transfer h jobs with diff | clash | aligned
  · exact (diff cap).elim
  · exact (no clash).elim
  rw [success,DenseVisitFresh.key,root,exceptional,← (DenseFrameFits.preserves h chain).2]
  exact aligned.2.2.2 clear

theorem retained {α : Type} {p : Call α} (ok : Checked m p) (H : Oracle) :
    p (oracle (DenseDomain.restrict m H)) = p H := by
  apply (DenseJournal.agrees ok H _).mpr
  rintro ⟨k,i⟩ mem
  have len := DenseDomain.mem_iff.mp (ok.bound H mem)
  change H k i = oracle (DenseDomain.restrict m H) k i
  rw [DenseDomain.restrict_read H len]

theorem concrete_chain (h : Verified v e ref tape calls reads actions u s) (m : Nat) :
    DenseFrameFits.Same (oracle (DenseDomain.restrict m concrete))
      (DenseFramePath.request v e tape) s := by
  rw [DenseFrameFits.matches_iff h]
  apply (DenseExposure.fits_iff (DenseLinks.sound concrete _ 32)).mpr
  rintro ⟨k,i⟩ mem
  have len := DenseDomain.mem_iff.mp (DenseFrameJournal.bounded (m := m)
    (DenseFrameJournal.width v e tape) concrete mem)
  change concrete k i = oracle (DenseDomain.restrict m concrete) k i
  rw [DenseDomain.restrict_read concrete len]

theorem actual (h : Verified v e ref tape calls reads actions u s)
    {jobs : Masks.Jobs} {p : Call Offer} (ok : Checked m p)
    (align : Matches (p concrete).value jobs v e tape)
    (clear : DenseKeptTransfer.clears s jobs) :
    v.init ≠ capOf jobs ∨ conflict jobs s.next (gamma s.foldSeed) s.opening ∨
      compatible p (oracle (DenseDomain.restrict m concrete)) := by
  by_cases cap : v.init = capOf jobs
  · by_cases clash : conflict jobs s.next (gamma s.foldSeed) s.opening
    · exact .inr (.inl clash)
    · refine .inr (.inr ⟨jobs,v,e,ref,tape,calls,reads,actions,u,s,h,?_,
        concrete_chain h m,cap,clash,clear⟩)
      rw [retained ok]
      exact align
  · exact .inl cap

#print axioms project
#print axioms loss
#print axioms retained
#print axioms concrete_chain
#print axioms actual

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitReceipt
