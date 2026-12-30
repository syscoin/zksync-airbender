import NativeWorkAppDenseControl

/-!
Finite resampling of the work-only interface. Replacing all answers on
any fixed finite set of raw keys leaves a bounded run unchanged exactly
when each replacement matches the deepest observation of the key.
This includes unfinished and rejected runs. It is not a frequency
statement for the concrete hash or a distribution on accepted receipts.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseExposure
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Op Observation)
open CPU.Bridge.Worker.Events (Phase)
open DenseWorkers (Job Pool Lane)
open ProbePacket (Packet)
open NativeWorkSchedule (nonce limit rounds)
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDispatch (Oracle concrete)
open DenseDriver (Fits Answers Controller drive)
open Finset
open scoped Classical
noncomputable section
abbrev Read := DenseDriver.Exposure
abbrev Cell := Words × Fin 8
abbrev Value := Fin (2^32)
attribute [local irreducible] Fintype.card

def slots : Read → Finset Cell
  | .partialWord k _ => {(k,0)}
  | .full k _ => univ.image fun i => (k,i)

def seen (es : List Read) := es.toFinset.biUnion slots

theorem empty : seen [] = ∅ := by simp [seen]

theorem cons (e : Read) (es : List Read) : seen (e::es) = slots e ∪ seen es := by
  ext p
  simp only [seen,mem_biUnion,List.mem_toFinset,List.mem_cons,mem_union]
  constructor
  · rintro ⟨a,rfl|h,ha⟩
    · exact .inl ha
    · exact .inr ⟨a,h,ha⟩
  · rintro (h|⟨a,mem,ha⟩)
    · exact ⟨e,.inl rfl,h⟩
    · exact ⟨a,.inr mem,ha⟩

theorem append (xs ys : List Read) : seen (xs ++ ys) = seen xs ∪ seen ys := by
  induction xs with
  | nil => simp [empty]
  | cons x xs ih => rw [List.cons_append,cons,ih,cons,union_assoc]

theorem partial_full (k : Words) (w : Word) (d : Fin 8 → Word) :
    slots (.partialWord k w) ⊆ slots (.full k d) ∧
    (slots (.full k d) \ slots (.partialWord k w)).card = 7 := by
  have sub : slots (.partialWord k w) ⊆ slots (.full k d) := by
    rw [slots,slots,singleton_subset_iff]
    exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
  have inj : Function.Injective (fun i : Fin 8 => (k,i)) := fun _ _ h => (Prod.mk.inj h).2
  refine ⟨sub,?_⟩
  rw [card_sdiff_of_subset sub,slots,slots,card_image_of_injective _ inj,card_univ,
    Fintype.card_fin,card_singleton]

theorem already (pre : List Read) (e : Read) (subset : slots e ⊆ seen pre) :
    seen (pre ++ [e]) = seen pre := by
  rw [append,cons,empty,union_empty,union_eq_left.mpr subset]

def Same (H G : Oracle) (xs : Finset Cell) :=
  ∀ p ∈ xs, H p.1 p.2 = G p.1 p.2

theorem fits_one {e : Read} {H G : Oracle} (known : Answers H e) :
    Answers G e ↔ Same H G (slots e) := by
  cases e with
  | partialWord k w =>
    simp only [Same,slots,mem_singleton,forall_eq,Answers] at *
    rw [known,eq_comm]
  | full k d =>
    change H k = d at known
    change G k = d ↔ _
    subst d
    constructor
    · intro eq p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      rw [eq]
    · intro h
      exact funext fun i => (h (k,i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).symm

theorem fits_iff {es : List Read} {H G : Oracle} (known : Fits H es) :
    Fits G es ↔ Same H G (seen es) := by
  constructor
  · intro fits p hp
    obtain ⟨e,m,h⟩ := mem_biUnion.mp hp
    have hit := List.mem_toFinset.mp m
    exact (fits_one (known e hit)).mp (fits e hit) p h
  · intro h e mem
    apply (fits_one (known e mem)).mpr
    exact fun p hp => h p (mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr mem,hp⟩)

theorem determined (H G : Oracle) (ctl : Controller) (fuel : Nat) :
    drive G ctl fuel = drive H ctl fuel ↔ Same H G (seen (drive H ctl fuel).reads) :=
  (DenseDriver.cells ctl fuel H G).symm.trans
    (fits_iff (DenseDriver.faithful H ctl fuel DenseDriver.boot []))

def replace (H : Oracle) (S : Finset Cell) (a : S → Value) : Oracle :=
  fun k i => if h : (k,i) ∈ S then BitVec.ofFin (a ⟨(k,i),h⟩) else H k i

def choices (H : Oracle) (charged : Finset Cell) (p : Cell) : Finset Value :=
  if p ∈ charged then {(H p.1 p.2).toFin} else univ

theorem selected (H : Oracle) (S T : Finset Cell) (a : S → Value) :
    Same H (replace H S a) T ↔ ∀ i : S, a i ∈ choices H T i := by
  constructor
  · intro h i
    by_cases hit : i.val ∈ T
    · have eq := congrArg BitVec.toFin (h i.val hit)
      simp only [replace,Prod.mk.eta,dite_eq_left i.property,BitVec.toFin_ofFin] at eq
      rw [choices,ite_eq_left hit,mem_singleton]
      exact eq.symm
    · rw [choices,ite_eq_right hit]
      exact mem_univ _
  · rintro ok ⟨k,i⟩ hit
    simp only [replace]
    split
    · rename_i h
      have mem := ok ⟨(k,i),h⟩
      change a ⟨(k,i),h⟩ ∈ choices H T (k,i) at mem
      rw [choices,ite_eq_left hit,mem_singleton] at mem
      rw [mem,BitVec.ofFin_toFin]
    · rfl

def retained (H : Oracle) (S : Finset Cell) (ctl : Controller) (fuel : Nat) :=
  Finset.univ.filter fun a : S → Value => drive (replace H S a) ctl fuel = drive H ctl fuel

theorem rectangular (H : Oracle) (S : Finset Cell) (ctl : Controller) (fuel : Nat) :
    retained H S ctl fuel = Fintype.piFinset
      (fun i : S => choices H (seen (drive H ctl fuel).reads) i) := by
  ext a
  rw [retained,mem_filter,determined,selected,Fintype.mem_piFinset]
  exact and_iff_right (mem_univ _)

theorem free_count (S T : Finset Cell) :
    (univ.filter (fun i : S => i.val ∉ T)).card = (S \ T).card := by
  apply card_bij (fun i _ => i.val)
  · exact fun i hi => mem_sdiff.mpr ⟨i.property,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro p hp
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
    exact ⟨⟨p,hs⟩,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩

theorem mass (H : Oracle) (S : Finset Cell) (ctl : Controller) (fuel : Nat) :
    (retained H S ctl fuel).card = (2^32)^((S \ seen (drive H ctl fuel).reads).card) := by
  let T := seen (drive H ctl fuel).reads
  rw [rectangular,Fintype.card_piFinset,← free_count]
  change (∏ i : S, (choices H T i).card) =
    (2^32)^(univ.filter (fun i : S => i.val ∉ T)).card
  rw [← Finset.prod_const,Finset.prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases h : i.val ∈ T
  · rw [choices,ite_eq_left h,ite_eq_right (not_not.mpr h),card_singleton]
  · rw [choices,ite_eq_right h,ite_eq_left h,card_univ,Fintype.card_fin]

#print axioms empty
#print axioms cons
#print axioms append
#print axioms partial_full
#print axioms already
#print axioms fits_one
#print axioms fits_iff
#print axioms determined
#print axioms selected
#print axioms rectangular
#print axioms free_count
#print axioms mass

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseExposure
