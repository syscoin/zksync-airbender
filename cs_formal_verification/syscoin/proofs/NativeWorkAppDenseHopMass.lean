import NativeWorkAppDenseHop

/-!
Pay once for each transition from a new input to a previously
observed input. Group the ordinary tables by their exact journal
entry so the list compared at each step is fixed within the group.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHopMass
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
open DenseHop (more repeatAt cost)
attribute [local irreducible] DenseJournal.tables
local notation "dec6" => Host.Tower.decode
noncomputable section

def crossed (m : Nat) (p : DenseHop.Path) :=
  univ.filter fun t : Blocks.Table m => DenseHop.first p (oracle t)

variable {m n : Nat} {p : DenseHop.Path}

theorem part (ok : Checked m p) (bound : Bound n p) (H : Oracle) :
    ((crossed m p).filter fun t => p (oracle t) = p H).card * (2^32)^8 ≤
      (n+1) * DenseJournal.weight m (p H) := by
  let bucket := (crossed m p).filter fun t => p (oracle t) = p H
  change bucket.card * _ ≤ _
  by_cases occurs : bucket.Nonempty
  · obtain ⟨u,mem⟩ := occurs
    obtain ⟨cross,eq⟩ := mem_filter.mp mem
    have event := (mem_filter.mp cross).2
    cases start : (p H).value with
    | none =>
      exact False.elim (DenseHop.stopped (p := p) (H := oracle u) (by rw [eq,start]) event)
    | some s =>
      let k := List.ofFn s
      let B := (keys (p H).log ++ [k]).toFinset
      have cap : B.card ≤ n + 1 := by
        apply (List.toFinset_card_le _).trans
        rw [List.length_append,List.length_singleton]
        exact Nat.add_le_add_right (DenseEightKeys.length (bound H)) _
      have miss := (DenseHop.hit (p := p) (H := oracle u) (s := s) (by rw [eq,start]) event).1
      rw [eq] at miss
      have incl : bucket ⊆
          (DenseJournal.tables m p H).filter fun t => List.ofFn (oracle t k) ∈ B := by
        intro t h
        obtain ⟨c,e⟩ := mem_filter.mp h
        have mem := (DenseHop.hit (p := p) (H := oracle t) (s := s)
          (by rw [e,start]) (mem_filter.mp c).2).2
        rw [e] at mem
        exact mem_filter.mpr ⟨by unfold DenseJournal.tables; exact mem_filter.mpr ⟨mem_univ _,e⟩,
          List.mem_toFinset.mpr mem⟩
      rw [← DenseJournal.free ok H]
      exact (Nat.mul_le_mul_right _ (card_le_card incl)).trans
        ((DenseCountReply.multiple ok H (by simp) miss B).trans (Nat.mul_le_mul_right _ cap))
  · rw [not_nonempty_iff_eq_empty.mp occurs,card_empty,Nat.zero_mul]
    exact Nat.zero_le _

theorem total (ok : Checked m p) (bound : Bound n p) :
    (crossed m p).card * (2^32)^8 ≤ (n+1) * Fintype.card (Blocks.Table m) := by
  have paths : (crossed m p).filter (fun t => p (oracle t) ∈ DenseJournal.paths m p) =
      crossed m p := by
    ext t
    exact mem_filter.trans ⟨And.left,fun h => ⟨h,mem_image_of_mem _ (mem_univ t)⟩⟩
  rw [← paths,← DenseJournal.conservation ok,← sum_card_fiberwise_eq_card_filter,
    Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hx
  exact part ok bound (oracle t)

theorem advance (ok : Checked m p) (bound : Bound n p) :
    DenseHop.cost m (more p) * (2^32)^8 ≤ DenseHop.cost m p * (2^32)^8 +
      (n+1) * Fintype.card (Blocks.Table m) := by
  have le : DenseHop.cost m (more p) ≤ DenseHop.cost m p + (crossed m p).card := by
    unfold DenseHop.cost
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro t mem
    by_cases seen : repeatAt p (oracle t)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,seen⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2,seen⟩)
  apply (Nat.mul_le_mul_right ((2^32)^8) le).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (total ok bound) _
#print axioms part
#print axioms total
#print axioms advance

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHopMass
