import NativeWorkAppDenseVisitPrice

/-!
Allow any finite list of offers at a cut. Offers are derived from the
earlier observations and the address about to be read. Merge their
exceptional sets before taking the cost, so that identical forecasts
are charged once and different offers on a shared key are all covered.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitLabels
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
attribute [local irreducible] DenseJournal.tables DenseJournal.paths Fintype.card
attribute [local irreducible] DenseSixCells.value DenseSixCells.extra DenseExposure.seen
attribute [local irreducible] DenseDomain.domain DenseEightKeys.keys
open DenseVisit (Ask Policy issue before)
open DenseVisit renaming history → past
attribute [local irreducible] DenseVisit.history DenseVisit.issue
open DenseVisitFirst (first visited)
attribute [local irreducible] DenseVisitFirst.first DenseVisitFirst.visited
open DenseVisitPrice (Forecast price hit events)
attribute [local irreducible] DenseVisitPrice.hit DenseVisitPrice.price DenseVisitPrice.events
open DensePrefixSets (atQuery)
attribute [local irreducible] DensePrefixSets.atQuery
local notation "dec6" => Host.Tower.decode

noncomputable section

structure Offer where
  jobs : Masks.Jobs
  view : View
  external : Words
  words : Words

def values (o : Offer) := atQuery o.jobs o.view o.external o.words

abbrev Board := Log → Words → List Offer

def combine (os : List Offer) := os.foldr (fun o s => values o ∪ s) (∅ : Finset (List Nat))

def forecast (p : Board) : Forecast := fun xs k => combine (p xs k)

theorem members {os : List Offer} {x : List Nat} :
    x ∈ combine os ↔ ∃ o ∈ os, x ∈ values o := by
  induction os with
  | nil => simp [combine]
  | cons o os ih =>
    rw [show combine (o::os) = values o ∪ combine os from rfl,mem_union,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem size (os : List Offer) : (combine os).card ≤ 729 * os.length := by
  induction os with
  | nil => simp [combine]
  | cons o os ih =>
    rw [show combine (o::os) = values o ∪ combine os from rfl,List.length_cons,Nat.mul_succ]
    exact (card_union_le ..).trans ((Nat.add_le_add
      (DensePrefixSets.sizes o.jobs o.view o.external o.words).2.2 ih).trans
      (Nat.add_comm ..).le)

theorem same_prefix {jobs : Masks.Jobs} {v : View} {e xs ys : Words}
    (eq : xs.take 9452 = ys.take 9452) :
    values ⟨jobs,v,e,xs⟩ = values ⟨jobs,v,e,ys⟩ := by
  simp only [values,atQuery,eq]

def issued {m : Nat} (a : Policy m) (p : Board) (xs : Log) :=
  match first a xs with
  | none => []
  | some k => p xs k

theorem bound {m : Nat} (a : Policy m) (p : Board) (xs : Log) :
    price a (forecast p) xs ≤ 729 * (issued a p xs).length := by
  rw [price,issued]
  cases first a xs with
  | none => exact Nat.zero_le _
  | some k => exact size _

#print axioms members
#print axioms size
#print axioms same_prefix
#print axioms bound

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseVisitLabels
