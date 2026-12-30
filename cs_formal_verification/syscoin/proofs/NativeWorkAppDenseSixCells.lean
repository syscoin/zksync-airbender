import NativeWorkAppDensePriorShift

/-!
Count the first six ordinary words on a fixed earlier journal
in the finite table model. Only newly exposed cells enter the factor.
This includes partial overlap and repeated keys with no new cells.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSixCells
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
open DenseDispatch (Oracle)
open DenseDomain (domain oracle)
open DenseExposure (Cell Same seen)
open DenseJournal (Call Checked)
open Finset
open scoped Classical
attribute [local irreducible] Fintype.card DenseDomain.domain DenseExposure.seen
local notation "dec6" => Host.Tower.decode
noncomputable section

def lane (i : Fin 6) : Fin 8 := ⟨i.val,by omega⟩
def cells (k : Words) : Finset Cell := univ.image fun i : Fin 6 => (k,lane i)
def value (H : Oracle) (k : Words) := List.ofFn fun i : Fin 6 => (H k (lane i)).toNat
def extra (k : Words) (T : Finset Cell) := ((cells k) \ T).card

theorem size (k : Words) : (cells k).card = 6 := by
  have inj : Function.Injective (fun i : Fin 6 => (k,lane i)) :=
    fun _ _ eq => Fin.ext (congrArg (@Fin.val 8) (Prod.mk.inj eq).2)
  rw [cells,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem within {k : Words} {m : Nat} (len : k.length ≤ m+10) :
    cells k ⊆ DenseDomain.domain m := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact DenseDomain.mem_iff.mpr len

theorem same {k : Words} {H G : Oracle} :
    value H k = value G k ↔ Same H G (cells k) := by
  constructor
  · intro eq x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact BitVec.eq_of_toNat_eq (congrFun (List.ofFn_injective eq) i)
  · intro eq
    refine congrArg List.ofFn (funext (fun i => ?_))
    exact congrArg BitVec.toNat (eq (k,lane i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

theorem new_count {k : Words} {T : Finset Cell} (clean : Disjoint (cells k) T) :
    extra k T = 6 := by
  rw [extra,sdiff_eq_self_of_disjoint clean,size]

variable {α : Type} {q : Call α} {m : Nat} {k : Words}

def fiber (m : Nat) (q : Call α) (H : Oracle) (k : Words) (xs : List Nat) :=
  (DenseJournal.tables m q H).filter fun f => value (oracle f) k = xs

theorem classify (ok : Checked m q) (H : Oracle) (k : Words) (xs : List Nat)
    {u : Blocks.Table m} (mem : u ∈ fiber m q H k xs) :
    fiber m q H k xs =
      DenseJoint.tables m (oracle u) (seen (q H).log ∪ cells k) := by
  have h := mem_filter.mp mem
  have a := (DenseJournal.agrees ok H (oracle u)).mp (mem_filter.mp h.1).2
  ext t
  simp only [fiber,DenseJournal.tables,DenseJoint.tables,mem_filter,mem_univ,true_and,
    DenseJournal.agrees ok,← h.2,same]
  constructor
  · rintro ⟨b,c⟩ x hx
    rcases mem_union.mp hx with left | right
    · exact (a x left).symm.trans (b x left)
    · exact (c x right).symm
  · intro b
    exact ⟨fun x hx => (a x hx).trans (b x (mem_union_left _ hx)),
      fun x hx => (b x (mem_union_right _ hx)).symm⟩

theorem exact_mass (ok : Checked m q) (H : Oracle) (len : k.length ≤ m+10) (xs : List Nat)
    (occurs : (fiber m q H k xs).Nonempty) :
    (fiber m q H k xs).card * (2^32)^(extra k (seen (q H).log)) =
      (DenseJournal.tables m q H).card := by
  obtain ⟨u,mem⟩ := occurs
  have union : (seen (q H).log ∪ cells k).card =
      (seen (q H).log).card + extra k (seen (q H).log) := by
    have x := card_union_add_card_inter (cells k) (seen (q H).log)
    have y := card_sdiff_add_card_inter (cells k) (seen (q H).log)
    rw [extra,union_comm]
    omega
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (2^32 : Nat)^(seen (q H).log).card by positivity)
  rw [classify ok H k xs mem,DenseJournal.mass ok H,Nat.mul_assoc,← pow_add,Nat.add_comm
    (extra k (seen (q H).log)),← union]
  exact DenseJoint.mass (union_subset (ok.bound H) (within len)) (oracle u)

theorem multiple (ok : Checked m q) (H : Oracle) (len : k.length ≤ m+10)
    (B : Finset (List Nat)) :
    ((DenseJournal.tables m q H).filter fun f => value (oracle f) k ∈ B).card *
        (2^32)^(extra k (seen (q H).log)) ≤
      B.card * (DenseJournal.tables m q H).card := by
  rw [← sum_card_fiberwise_eq_card_filter,Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ B, (DenseJournal.tables m q H).card := by
      apply sum_le_sum
      intro xs _
      change (fiber m q H k xs).card * _ ≤ _
      by_cases occurs : (fiber m q H k xs).Nonempty
      · exact (exact_mass ok H len xs occurs).le
      · rw [not_nonempty_iff_eq_empty.mp occurs,card_empty,Nat.zero_mul]
        exact Nat.zero_le _
    _ = _ := by simp

#print axioms size
#print axioms within
#print axioms same
#print axioms new_count
#print axioms classify
#print axioms exact_mass
#print axioms multiple

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSixCells
