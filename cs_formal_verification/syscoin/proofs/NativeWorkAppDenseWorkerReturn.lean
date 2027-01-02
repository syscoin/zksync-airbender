import NativeWorkAppDenseWorkerSeven

/-!
A return to a previous eight-word address is charged at the earliest
transition from a previously unread digest to such an address. A repeated
predecessor would give the same transition earlier. The residual requires
every predecessor to have been read in full before the chain began.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerReturn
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
local notation "dec6" => Host.Tower.decode

noncomputable section
variable {p : Call Offer} {H : Oracle} {k : Words} {xs : Log}

def returns (p : Call Offer) (H : Oracle) (i : Nat) :=
  let q := pause p i H
  ¬ prior q.log q.value.2 ∧ List.ofFn (H q.value.2) ∈ keys (p H).log

theorem full8 (len : k.length = 8) (old : prior xs k) : k ∈ keys xs := by
  rw [prior] at old
  obtain ⟨x,mem,hit⟩ := List.mem_filterMap.mp old
  cases x with
  | partialWord => contradiction
  | full a d =>
    cases Option.some.inj hit
    rw [keys,DenseEightLog.keep]
    exact List.mem_map.mpr ⟨.full k d,List.mem_filter.mpr
      ⟨mem,by simp only [DenseDriver.partialKey,len,beq_self_eq_true]⟩,rfl⟩


def cached (H : Oracle) (xs : Log) (k : Words) :=
  ∀ j < 31, prior xs (path H k j)

theorem backward {n : Nat}
    (hit : path H k n ∈ keys xs)
    (closed : ∀ j < n, path H k (j+1) ∈ keys xs → prior xs (path H k j)) :
    ∀ j < n, prior xs (path H k j) := by
  induction n with
  | zero => exact fun _ lt => (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    have exposed := closed n (Nat.lt_succ_self n) hit
    intro j lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with less | eq
    · have len : (path H k n).length = 8 := by
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        exact DenseVisitChain.key_size H k i
      exact ih (full8 len exposed) (fun i b => closed i (by omega)) j less
    · rw [eq]
      exact exposed

theorem earliest (fresh : ¬ cached H xs k) (hit : path H k 31 ∈ keys xs) :
    ∃ i < 31, ¬ prior (xs ++ DenseLinks.reads H k i) (path H k i) ∧
      List.ofFn (H (path H k i)) ∈ keys xs := by
  have existsStep : ∃ j < 31, ¬ prior xs (path H k j) ∧ path H k (j+1) ∈ keys xs := by
    by_contra no
    apply fresh
    apply backward hit
    intro j small old
    by_contra new
    exact no ⟨j,small,new,old⟩
  let i := Nat.find existsStep
  obtain ⟨lt,missing,reaches⟩ : i < 31 ∧ ¬ prior xs (path H k i) ∧
      path H k (i+1) ∈ keys xs := Nat.find_spec existsStep
  refine ⟨i,lt,?_,by rw [path] at reaches; exact reaches⟩
  rw [prior,List.filterMap_append,List.mem_append]
  rintro (old | repeatKey)
  · rw [prior] at missing
    exact missing old
  · obtain ⟨a,mem,eq⟩ := List.mem_filterMap.mp repeatKey
    rw [DenseLinks.reads] at mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    have same : path H k j = path H k i := Option.some.inj eq
    have eqNext : path H k (j+1) = path H k (i+1) := by rw [path,path,same]
    have small := List.mem_range.mp hj
    have bound : i ≤ j := Nat.find_min' existsStep
      ⟨small.trans lt,by rw [same]; exact missing,by rw [eqNext]; exact reaches⟩
    exact Nat.not_lt_of_ge bound small

def already (p : Call Offer) (H : Oracle) :=
  cached H (p H).log (DenseVisitChain.root (p H).value)

theorem root {p : Call Offer} (old : already p H) :
    prior (p H).log (DenseVisitChain.root (p H).value) := by
  have start := old 0 (by decide)
  rw [path] at start
  exact start

theorem cover (fresh : ¬ already p H)
    (hit : DenseVisitFresh.key p H ∈ keys (p H).log) :
    ∃ i < 31, returns p H i := by
  rw [already] at fresh
  rw [DenseVisitFresh.key] at hit
  obtain ⟨i,lt,unseen,visit⟩ := earliest fresh hit
  exact ⟨i,lt,by simp only [returns,pause]; exact ⟨unseen,visit⟩⟩

#print axioms full8
#print axioms backward
#print axioms earliest
#print axioms root
#print axioms cover

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWorkerReturn
