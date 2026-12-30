import NativeWorkAppDenseVisitLabels

/-!
A submission chosen using an arbitrary earlier checked call fixes the
nonce, reference inputs and predicted set. Run the verifier's ordinary
query chain on the same table, including when the caller has not
requested any of the answers yet. Retain the entire earlier log.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitChain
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
local notation "dec6" => Host.Tower.decode

def root (o : Offer) := DenseFramePath.request o.view o.external o.words

theorem width (o : Offer) : (root o).length = 10 := DenseFrameJournal.width ..

def pause (p : Call Offer) (i : Nat) : Call (Offer × Words) := fun H =>
  let x := p H
  let k := root x.value
  ⟨(x.value,path H k i),x.log ++ DenseLinks.reads H k i⟩

theorem equal {G H : Oracle} {k : Words} {i : Nat}
    (ok : Fits G (DenseLinks.reads H k i)) : path G k i = path H k i := by
  cases i with
  | zero => rw [path,path]
  | succ j =>
    have last := (DenseLinks.stable ok (Nat.lt_succ_self j)).2
    rw [block,block] at last
    rw [path,path,last]

theorem checked {m : Nat} {p : Call Offer} (ok : Checked m p) (i : Nat) :
    Checked m (pause p i) := by
  constructor
  · intro H
    exact (DenseDriver.appended ..).mpr ⟨ok.fits _,DenseLinks.sound H _ i⟩
  · intro H G h
    obtain ⟨old,chain⟩ := (DenseDriver.appended ..).mp h
    simp only [pause,← ok.replay H G old,equal chain,DenseLinks.preserve.mpr chain]
  · intro H
    simp only [pause,DenseExposure.append]
    exact union_subset (ok.bound H) fun _ mem => DenseFrameJournal.bounded (width _) H mem

theorem key_size (H : Oracle) (k : Words) (i : Nat) : (path H k (i+1)).length = 8 := by
  rw [path,List.length_ofFn]

theorem earlier {H : Oracle} {k d : Words} {n : Nat}
    (hit : d ∈ keys (DenseLinks.reads H k n)) :
    ∃ j < n, path H k j = d := by
  rw [keys,DenseEightLog.keep] at hit
  obtain ⟨x,h,eq⟩ := List.mem_map.mp hit
  have mem := (List.mem_filter.mp h).1
  rw [DenseLinks.reads] at mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  exact ⟨j,List.mem_range.mp hj,eq⟩

theorem start {H : Oracle} {k : Words} {xs : Log}
    (ten : k.length = 10) (fresh : path H k 31 ∉ keys xs) :
    ∃ i < 31, path H k (i+1) = path H k 31 ∧
      path H k (i+1) ∉ keys (xs ++ DenseLinks.reads H k (i+1)) := by
  have occurs : ∃ j, path H k j = path H k 31 := ⟨31,rfl⟩
  have h := Nat.find_spec occurs
  have le : Nat.find occurs ≤ 31 := Nat.find_min' occurs rfl
  have ne : Nat.find occurs ≠ 0 := by
    intro zero
    rw [zero,path] at h
    have eq := congrArg List.length h
    rw [ten,DenseFramePause.length] at eq
    contradiction
  obtain ⟨i,step⟩ := Nat.exists_eq_succ_of_ne_zero ne
  rw [step] at h
  refine ⟨i,by omega,h,?_⟩
  rw [show ∀ ys, keys (xs ++ ys) = keys xs ++ keys ys from
    fun ys => by simp [keys,DenseEightLog.keep,List.filter_append]]
  intro hit
  rcases List.mem_append.mp hit with old | same
  · exact fresh (h ▸ old)
  · obtain ⟨j,lt,hj⟩ := earlier same
    have lower := Nat.find_min' occurs (hj.trans h)
    omega

#print axioms width
#print axioms equal
#print axioms checked
#print axioms key_size
#print axioms earlier
#print axioms start

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitChain
