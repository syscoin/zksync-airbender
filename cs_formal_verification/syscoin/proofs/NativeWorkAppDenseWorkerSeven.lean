import NativeWorkAppDenseCountReply
import NativeWorkAppDenseWorkerEarly

/-!
Before the first full read of a work digest, even many probes of that
input have disclosed at most lane zero. Count the remaining coordinates
over all extensions of an arbitrary checked caller transcript.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerSeven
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
local notation "dec6" => Host.Tower.decode

noncomputable section

def prior (xs : Log) (k : Words) := k ∈ xs.filterMap longKey

theorem overlap {xs : Log} {k : Words} (fresh : ¬ prior xs k) :
    seen xs ∩ visit k ⊆ {(k,0)} := by
  intro c mem
  obtain ⟨old,hit⟩ := mem_inter.mp mem
  rw [visit,DenseExposure.slots] at hit
  obtain ⟨i,_,rfl⟩ := mem_image.mp hit
  rw [seen] at old
  obtain ⟨x,h,slot⟩ := mem_biUnion.mp old
  have inLog := List.mem_toFinset.mp h
  cases x with
  | partialWord a w =>
    rw [DenseExposure.slots,mem_singleton] at slot
    cases slot
    exact mem_singleton_self _
  | full a d =>
    obtain ⟨j,_,eq⟩ := mem_image.mp slot
    cases (Prod.mk.inj eq).1
    exact (fresh (List.mem_filterMap.mpr ⟨_,inLog,rfl⟩)).elim

theorem lanes {xs : Log} {k : Words} (fresh : ¬ prior xs k) :
    (seen xs).card + 7 ≤ (seen xs ∪ visit k).card := by
  have eq := card_union_add_card_inter (seen xs) (visit k)
  have le := card_le_card (overlap fresh)
  rw [DenseCountReply.size] at eq
  rw [card_singleton] at le
  omega

variable {α : Type} {p : Call α} {m : Nat} {k : Words}

theorem cost (ok : Checked m p) (H : Oracle) (len : k.length ≤ m+10)
    (fresh : ¬ prior (p H).log k) :
    (DenseJournal.tables m (DenseCountReply.ask p k) H).card * 2^224 ≤
      (DenseJournal.tables m p H).card := by
  have valid : Checked m (DenseCountReply.ask p k) := by
    rw [DenseCountReply.ask]
    exact DenseJournal.compose ok fun _ => DenseJournal.compose
      (DenseJournal.ordinary len) (fun _ => DenseJournal.constant ..)
  have le : (seen (p H).log).card + 7 ≤ (seen (DenseCountReply.ask p k H).log).card := by
    rw [DenseCountReply.shape]
    simp only [DenseExposure.append,DenseExposure.cons,DenseExposure.empty,union_empty]
    have bound := lanes fresh
    rw [visit,DenseExposure.slots] at bound
    rw [DenseExposure.slots]
    exact bound
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^32 : Nat)^(seen (p H).log).card by positivity)
  rw [DenseJournal.mass ok H,← DenseJournal.mass valid H,Nat.mul_assoc,
    show (2^224 : Nat) = (2^32)^7 by decide,← pow_add,Nat.add_comm 7]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)


theorem multiple (ok : Checked m p) (H : Oracle) (len : k.length ≤ m+10)
    (fresh : ¬ prior (p H).log k) (S : Finset Words) :
    ((DenseJournal.tables m p H).filter fun f => List.ofFn (oracle f k) ∈ S).card *
      2^224 ≤ S.card * (DenseJournal.tables m p H).card := by
  rw [← sum_card_fiberwise_eq_card_filter,Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ S, (DenseJournal.tables m p H).card := by
      apply sum_le_sum
      intro xs _
      let A := (DenseJournal.tables m p H).filter fun f => List.ofFn (oracle f k) = xs
      change A.card * _ ≤ _
      by_cases hit : A.Nonempty
      · obtain ⟨u,mem⟩ := hit
        obtain ⟨pre,val⟩ := mem_filter.mp mem
        have eq := (mem_filter.mp pre).2
        have cls : A = DenseJournal.tables m (DenseCountReply.ask p k) (oracle u) := by
          ext f
          simp only [A,DenseJournal.tables,mem_filter,mem_univ,true_and,DenseCountReply.classify,
            eq,val]
        have base : DenseJournal.tables m p (oracle u) = DenseJournal.tables m p H := by
          unfold DenseJournal.tables
          rw [eq]
        rw [cls,← base]
        exact cost ok (oracle u) len (by rw [eq]; exact fresh)
      · simp only [not_nonempty_iff_eq_empty.mp hit,card_empty,Nat.zero_mul,Nat.zero_le]
    _ = _ := by simp

#print axioms overlap
#print axioms lanes
#print axioms cost
#print axioms multiple

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerSeven
