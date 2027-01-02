import NativeWorkAppDenseEventLink

/-!
A complete eight-word reply at a new key has equally sized fibers
over any checked prefix. Compare it against the earlier list as it
stood before the read. No restriction on the policy is needed here.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCountReply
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
open DenseExposure (Cell seen)
open DenseJournal (Call Checked nextCall)
open DenseEightKeys (keys)
open Finset
open scoped Classical
attribute [local irreducible] Fintype.card DenseDomain.domain DenseExposure.seen
local notation "dec6" => Host.Tower.decode
noncomputable section

def visit (k : Words) := DenseExposure.slots (.full k (fun _ => 0))

variable {α : Type} {q : Call α} {m : Nat} {k : Words}

theorem size (k : Words) : (visit k).card = 8 := by
  have inj : Function.Injective (fun i : Fin 8 => (k,i)) := fun _ _ eq => (Prod.mk.inj eq).2
  rw [visit,DenseExposure.slots,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem disjoint {xs : DensePrior.Log} (len : k.length = 8) (miss : k ∉ keys xs) :
    Disjoint (seen xs) (visit k) := by
  apply disjoint_left.mpr
  intro c mem h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact miss (DenseEightKeys.used len i mem)

def ask (q : Call α) (k : Words) :=
  nextCall q fun z => nextCall (DenseJournal.read k) fun d =>
    DenseJournal.fixed (z,List.ofFn d)

theorem shape (q : Call α) (k : Words) (H : Oracle) :
    ask q k H = ⟨((q H).value,List.ofFn (H k)),(q H).log ++ [.full k (H k)]⟩ := by
  have eq : (DenseJournal.read k H).value.get = H k := DenseCascade.lanes H k
  simp only [ask,nextCall,DenseJournal.fixed,eq,List.append_nil]
  rfl

theorem classify (q : Call α) (k : Words) (H G : Oracle) :
    ask q k G = ask q k H ↔ q G = q H ∧ List.ofFn (G k) = List.ofFn (H k) := by
  rw [shape,shape]
  constructor
  · intro eq
    have a := congrArg (fun x => x.value) eq
    have b := congrArg (fun x => x.log) eq
    obtain ⟨left,right⟩ := Prod.mk.inj a
    have same := List.ofFn_injective right
    simp only [same,List.append_cancel_right_eq] at b
    refine ⟨?_,right⟩
    exact (show ∀ p r : DenseJournal.Entry α, p.value = r.value → p.log = r.log → p = r
      by rintro ⟨x,xs⟩ ⟨y,ys⟩ h g; cases h; cases g; rfl) _ _ left b
  · rintro ⟨same,words⟩
    rw [same,List.ofFn_injective words]

theorem price (ok : Checked m q) (H : Oracle) (len : k.length ≤ m+10)
    (miss : Disjoint (seen (q H).log) (visit k)) :
    (DenseJournal.tables m (ask q k) H).card * (2^32)^8 =
      (DenseJournal.tables m q H).card := by
  have ch : Checked m (ask q k) :=
    DenseJournal.compose ok fun _ => DenseJournal.compose
      (DenseJournal.ordinary (by omega)) (fun _ => DenseJournal.constant ..)
  have width : (seen (ask q k H).log).card = (seen (q H).log).card + 8 := by
    rw [shape]
    simp only [DenseExposure.append,DenseExposure.cons,DenseExposure.empty,union_empty]
    change (seen (q H).log ∪ visit k).card = _
    rw [card_union_of_disjoint miss,size]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (2^32 : Nat)^(seen (q H).log).card by positivity)
  rw [DenseJournal.mass ok H,Nat.mul_assoc,← pow_add,Nat.add_comm 8,← width]
  exact DenseJournal.mass ch H
theorem bound (ok : Checked m q) (H : Oracle) (len : k.length ≤ m+10)
    (miss : Disjoint (seen (q H).log) (visit k)) (B : Finset Words) :
    ((DenseJournal.tables m q H).filter fun t => List.ofFn (oracle t k) ∈ B).card *
        (2^32)^8 ≤ B.card * (DenseJournal.tables m q H).card := by
  rw [← sum_card_fiberwise_eq_card_filter,Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ B, (DenseJournal.tables m q H).card := by
      apply sum_le_sum
      intro xs _
      let bucket := (DenseJournal.tables m q H).filter fun t => List.ofFn (oracle t k) = xs
      change bucket.card * _ ≤ _
      by_cases occurs : bucket.Nonempty
      · obtain ⟨u,mem⟩ := occurs
        obtain ⟨prev,val⟩ := mem_filter.mp mem
        have same := (mem_filter.mp prev).2
        have eq : bucket = DenseJournal.tables m (ask q k) (oracle u) := by
          ext t
          simp only [bucket,DenseJournal.tables,mem_filter,mem_univ,true_and,classify,same,val]
        have pre : DenseJournal.tables m q (oracle u) = DenseJournal.tables m q H := by
          unfold DenseJournal.tables
          rw [same]
        rw [eq,price ok _ len (by rw [same];exact miss),pre]
      · rw [not_nonempty_iff_eq_empty.mp occurs,card_empty,Nat.zero_mul]
        exact Nat.zero_le _
    _ = _ := by simp

theorem multiple (ok : Checked m q) (H : Oracle) (len : k.length = 8)
    (miss : k ∉ keys (q H).log) (B : Finset Words) :
    ((DenseJournal.tables m q H).filter fun t => List.ofFn (oracle t k) ∈ B).card *
        (2^32)^8 ≤ B.card * (DenseJournal.tables m q H).card :=
  bound ok H (by omega) (disjoint len miss) B
#print axioms size
#print axioms disjoint
#print axioms shape
#print axioms classify
#print axioms price
#print axioms bound
#print axioms multiple

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCountReply
