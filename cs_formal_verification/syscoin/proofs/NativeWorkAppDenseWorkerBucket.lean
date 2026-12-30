import NativeWorkAppDenseWorkerReturn

/-!
Charge a return at position i against the distinct earlier eight-word
inputs on the same table. The earlier history is recovered from a
matching prefix even when the chosen submission is identical across
different histories.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerBucket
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
local notation "dec6" => Host.Tower.decode

noncomputable section
variable {m : Nat} {p : Call Offer} {G H : Oracle} {i : Nat}

def addresses (p : Call Offer) (H : Oracle) := (keys (p H).log).toFinset

theorem previous (ok : Checked m p) (eq : pause p i G = pause p i H) : p G = p H := by
  have fit := (DenseVisitChain.checked ok i).fits G
  rw [eq,pause] at fit
  exact (ok.replay H G ((DenseDriver.appended ..).mp fit).1).symm

theorem local_count (ok : Checked m p) (H : Oracle) (i : Nat) :
    let T := DenseJournal.tables m (pause p i) H
    (T.filter fun f => returns p (oracle f) i).card * 2^224 ≤
      (addresses p H).card * T.card := by
  let q := pause p i
  let k := (q H).value.2
  let T := DenseJournal.tables m q H
  let A := T.filter fun f => returns p (oracle f) i
  change A.card * _ ≤ _ * T.card
  have len : k.length ≤ m+10 := by
    simp only [k,q,pause]
    cases i with
    | zero => rw [path,DenseVisitChain.width]; omega
    | succ j => rw [DenseVisitChain.key_size]; omega
  have same (f : Blocks.Table m) (hf : f ∈ A) :
      ¬ prior (q H).log k ∧ List.ofFn (oracle f k) ∈ addresses p H := by
    obtain ⟨mem,back⟩ := mem_filter.mp hf
    have eq : pause p i (oracle f) = pause p i H := (mem_filter.mp mem).2
    rw [returns] at back
    simp only [eq,previous ok eq] at back
    rw [addresses,List.mem_toFinset]
    exact back
  by_cases hit : A.Nonempty
  · obtain ⟨u,hu⟩ := hit
    have incl : A ⊆ T.filter (fun f => List.ofFn (oracle f k) ∈ addresses p H) :=
      fun f hf => mem_filter.mpr ⟨(mem_filter.mp hf).1,(same f hf).2⟩
    exact (Nat.mul_le_mul_right _ (card_le_card incl)).trans
      (DenseWorkerSeven.multiple (DenseVisitChain.checked ok i) H len (same u hu).1 _)
  · rw [not_nonempty_iff_eq_empty.mp hit,card_empty,Nat.zero_mul]
    exact Nat.zero_le _

def crossed (m : Nat) (p : Call Offer) (i : Nat) :=
  univ.filter fun f : Blocks.Table m => returns p (oracle f) i

def volume (m : Nat) (p : Call Offer) :=
  ∑ f : Blocks.Table m, (addresses p (oracle f)).card

theorem position (ok : Checked m p) (i : Nat) :
    (crossed m p i).card * 2^224 ≤ volume m p := by
  let r := fun f : Blocks.Table m => pause p i (oracle f)
  let S := DenseJournal.paths m (pause p i)
  have maps : ∀ f ∈ univ, r f ∈ S := fun f _ => mem_image_of_mem r (mem_univ f)
  have keep : (crossed m p i).filter (fun f => r f ∈ S) = crossed m p i :=
    filter_true_of_mem fun f _ => maps f (mem_univ f)
  rw [volume,← sum_fiberwise_of_maps_to maps,← keep,← sum_card_fiberwise_eq_card_filter,sum_mul]
  apply sum_le_sum
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  let T := DenseJournal.tables m (pause p i) (oracle u)
  have bucket : ((crossed m p i).filter fun f => r f = pause p i (oracle u)) =
      T.filter fun f => returns p (oracle f) i := by
    ext f
    simp only [T,DenseJournal.tables,crossed,mem_filter,mem_univ,true_and,r]
    exact and_comm
  rw [bucket]
  refine (local_count ok (oracle u) i).trans ?_
  rw [mul_comm]
  apply le_of_eq
  symm
  apply sum_const_nat
  intro f hf
  have eq : pause p i (oracle f) = pause p i (oracle u) := (mem_filter.mp hf).2
  rw [addresses,addresses,previous ok eq]

#print axioms previous
#print axioms local_count
#print axioms position

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerBucket
