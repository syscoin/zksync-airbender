import NativeWorkAppDenseFreshMass

/-!
Partition all ordinary tables by their complete pre-answer entries.
In each part the caller either stops, issues a repeated or partially
seen key, or issues a key with the specified minimum number of new
words. Count only the specified stratum; no other outcome is erased.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAcrossTables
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
open DenseBeforeFresh (Stage pause)
open DenseDispatch (Oracle)
open DenseContest (Policy)
open DensePaths (Leaves)
open DenseDomain (oracle)
open DenseExposure (seen)
open DenseFreshMass (Selector losses)
open Finset Polynomial
open scoped Classical
attribute [local irreducible] DenseBaseCall.run DenseBeforeFresh.pause DenseWhir.ordered
attribute [local irreducible] Host.Tower.decode DenseJournal.tables Fintype.card
local notation "dec6" => Host.Tower.decode
noncomputable section

def eligible (d b : Nat) (select : Selector) (u : DenseJournal.Entry Stage) :=
  select u ≠ 0 ∧ (select u).natDegree ≤ d ∧
    ∃ p w n raw last, u.value.query = .ready p w n raw last ∧
      b ≤ DenseSixCells.extra (List.ofFn last) (seen u.log)

def vanishes (f : Leaves) (a : Policy) (j : Masks.Job) (v : View) (e : Words)
    (select : Selector) (G : Oracle) :=
  ∃ pkt, DenseAnswerCut.issued (DenseBaseCall.run f a j v e G).value = some pkt ∧
    (select (pause f a j v e G)).eval (dec6 pkt.delta) = 0

def reached (m : Nat) (q : DenseJournal.Call Stage) (d b : Nat) (select : Selector) :=
  univ.filter fun t : Blocks.Table m => eligible d b select (q (oracle t))

variable {v : View} {e : Words} {a : Policy} {j : Masks.Job} {f : Leaves} {m d b : Nat}
  {H : Oracle} {select : Selector}

theorem part (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10) (space : 192 ≤ m+10)
    (keep : eligible d b select (pause f a j v e H)) :
    (losses m f a j v e H select).card * (2^32)^b ≤
      729 * d * DenseJournal.weight m (pause f a j v e H) := by
  obtain ⟨nz,deg,p,w,n,raw,last,eq,more⟩ := keep
  rw [← DenseJournal.free (DenseBeforeFresh.checked width room space a j)]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2^32 : Nat)) more)).trans
    ((DenseFreshMass.price width room space eq select nz).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 729 deg)))

theorem aggregate (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10) (space : 192 ≤ m+10)
    (a : Policy) (j : Masks.Job) (d b : Nat) (select : Selector) :
    let q := pause f a j v e
    let good := reached m q d b select
    (good.filter fun t => vanishes f a j v e select (oracle t)).card * (2^32)^b ≤
      729 * d * good.card := by
  let q := pause f a j v e
  let kept := (DenseJournal.paths m q).filter (eligible d b select)
  let allHits := univ.filter fun t : Blocks.Table m => vanishes f a j v e select (oracle t)
  have eq : ((reached m q d b select).filter fun t => vanishes f a j v e select (oracle t)) =
      allHits.filter fun t => q (oracle t) ∈ kept := by
    ext t
    have mem : q (oracle t) ∈ DenseJournal.paths m q := mem_image_of_mem _ (mem_univ t)
    simp only [reached,allHits,kept,mem_filter,mem,mem_univ,true_and]
    exact and_comm
  have total : (reached m q d b select).card =
      ∑ x ∈ kept, DenseJournal.weight m x :=
    DenseJournal.group (DenseBeforeFresh.checked width room space a j) _
  change ((reached m q d b select).filter _).card * _ ≤ _ * (reached m q d b select).card
  rw [eq,total,← sum_card_fiberwise_eq_card_filter,Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨mem,keep⟩ := mem_filter.mp hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp mem
  have fiber : (allHits.filter fun t => q (oracle t) = q (oracle u)) =
      losses m f a j v e (oracle u) select := by
    ext t
    unfold allHits losses DenseJournal.tables
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    simp only [mem_univ,true_and,vanishes,q]
    exact and_comm
  rw [fiber]
  exact part width room space keep

#print axioms part
#print axioms aggregate

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAcrossTables
