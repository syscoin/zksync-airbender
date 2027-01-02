import NativeWorkAppDensePreRace

/-!
Price a fresh winning input against the entire earlier list. The
separate old-input event requires both an earlier exposure of the
actual winner and an actual return to an earlier eight-word key.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStarter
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
open DenseDispatch (Oracle concrete)
open DenseJournal (Call Checked nextCall)
open DenseEightKeys (keys)
open DenseDomain (oracle)
open DenseEightLog (Bound)
open Finset
open scoped Classical
attribute [local irreducible] Fintype.card DenseDomain.domain DenseExposure.seen
open DenseContest (Policy)
open DensePaths (Leaves)
open DenseHarvest (answer)
open DenseBeforeFresh (pause)
open DenseChainPrice (extend)
open DenseAffineBase (leaves)
open DenseBaseComplete (view)
open DenseSerialFFT (columns)
attribute [local irreducible] DenseOutside.run DenseContest.search DenseDepot.build
attribute [local irreducible] DenseSerialFFT.columns DenseWhir.update Gkr.draw
open DenseExposure (seen)
open DenseCountReply (visit)
open DenseDriver (partialKey)
attribute [local irreducible] DenseJournal.tables
attribute [local irreducible] DenseHop.cost DenseTicket.trials
local notation "dec6" => Host.Tower.decode
noncomputable section

def priorHit (p : DenseHop.Path) (a : Policy) (H : Oracle) :=
  ∃ s i d, (p H).value = some s ∧
    answer (DenseContest.search (DenseRace.spec s) a H).value = some (i,d) ∧
    let k := DenseDispatch.key (DenseRace.spec s) i
    ¬ Disjoint (seen (p H).log) (visit k) ∧ List.ofFn (H k) ∈ keys (p H).log

def previous (m : Nat) (p : DenseHop.Path) (a : Policy) :=
  univ.filter fun t : Blocks.Table m => priorHit p a (oracle t)

variable {p : DenseHop.Path} {a : Policy} {m n : Nat} {H : Oracle}

theorem classify (h : DenseHop.repeatAt (nextCall p (DensePreRace.race a)) H) :
    priorHit p a H ∨ ∃ xy, DenseTicket.fresh (p H) H xy := by
  obtain ⟨s,i,d,hit,answer,mem⟩ := DensePreRace.extract h
  by_cases clean : Disjoint (seen (p H).log) (visit (DenseDispatch.key (DenseRace.spec s) i))
  · obtain ⟨xy,eq⟩ := DenseTicket.nonce s i
    rw [← eq] at clean mem
    exact .inr ⟨xy,s,hit,clean,mem⟩
  · exact .inl ⟨s,i,d,hit,answer,clean,mem⟩

theorem lift_mem {ι α : Type} [Fintype ι] [DecidableEq α] (f : ι → Finset α)
    {x : α} {i : ι} (h : x ∈ f i) : x ∈ univ.biUnion f :=
  mem_biUnion.mpr ⟨i,mem_univ i,h⟩

attribute [local irreducible] Finset.biUnion Finset.univ

theorem split_cost (p : DenseHop.Path) (a : Policy) (m : Nat) :
    DenseHop.cost m (nextCall p (DensePreRace.race a)) ≤
      (previous m p a).card + (DenseTicket.any m p).card := by
  apply le_trans _ (card_union_le _ _)
  unfold DenseHop.cost
  apply card_le_card
  intro t ht
  rcases classify (mem_filter.mp ht).2 with old | ⟨xy,fresh⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,old⟩)
  · refine mem_union_right _ ?_
    unfold DenseTicket.any
    have h : t ∈ DenseTicket.trials m p xy := by
      unfold DenseTicket.trials
      exact mem_filter.mpr ⟨mem_univ _,fresh⟩
    exact @lift_mem DenseTicket.Pair (Blocks.Table m) _ _ (DenseTicket.trials m p) t xy h

theorem counted (ok : Checked m p) (bound : Bound n p) (a : Policy) :
    DenseHop.cost m (nextCall p (DensePreRace.race a)) * (2^32)^8 ≤
      (previous m p a).card * (2^32)^8 + 2^64 * (n * Fintype.card (Blocks.Table m)) := by
  apply (Nat.mul_le_mul_right _ (split_cost p a m)).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (DenseTicket.union ok bound) _

theorem job (jobs : Masks.Jobs) (v : View) (e : Words) (a : Policy)
    (eight : v.tops.length = 8) (length : e.length = 42) (room : 192 ≤ m+10) :
    DenseHop.cost m (DenseBeforeChain.start jobs v e a) * (2^32)^8 ≤
      (previous m (DensePreRace.run jobs v e) a).card * (2^32)^8 +
      2^64 * (24 * Fintype.card (Blocks.Table m)) := by
  rw [DenseBeforeChain.start,DensePreRace.split_call]
  apply counted
  · apply DensePreRace.checked _ _ room
    · exact DenseGather.width _
    · change v.tops.length + e.length + 128 ≤ _
      omega
  · exact DensePreRace.bounded (DenseGather.width _) length _ _
#print axioms classify
#print axioms lift_mem
#print axioms split_cost
#print axioms counted
#print axioms job

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseStarter
