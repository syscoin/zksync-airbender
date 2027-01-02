import NativeWorkWhirSampling
import NativeWorkFirstVisit

/-!
Obtain the sampling product by permuting the original ideal table.
The chosen slots are request keys, not independent calls to a hash.
Only the indicated coordinates are removed from the context. A caller
must still identify the work word, query words and final lane with
the actual shift, or include the occurrence in the residual.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WhirLocal.Packing
open Finset QueryOracle FreshTrials
open NativeMemoryTrials (space)
open NativeSampler.Memory (Lane Linear)
open RetainedEpilogue.Unified.Gkr.Local (Tables)
open scoped Classical
attribute [local irreducible] NativeSampler.LookupWork.all draws space Fintype.card

abbrev Rest := ↥NativeSampler.LookupWork.all × Linear Lane

def cell : Answer space ≃ Rest × Word × Lane where
  toFun a :=
    let h := show a.val.1 ∈ NativeSampler.LookupWork.all ∧
        a.val.2.1 < NativeSampler.limit ∧ a.val.2.2 ∈ space by
      simpa only [draws,mem_product,mem_range] using a.property
    ((⟨a.val.1,h.1⟩,a.val.2.2.1),⟨a.val.2.1,h.2.1⟩,a.val.2.2.2)
  invFun p :=
    ⟨(p.1.1.val,p.2.1.val,p.1.2,p.2.2),by
      simp only [draws,mem_product,mem_range]
      exact ⟨p.1.1.property,p.2.1.isLt,by simp only [space,mem_univ]⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

variable {J : Type}

/-- The special key supplies the work word. Its other 159 siblings
supply the ordered tail. The last lane is a separate coordinate even
when its key is also used for a word. -/
structure Slots (J : Type) where
  key : Option (Fin 159) ↪ J
  delta : J

variable (s : Slots J)

abbrev Other := {j : J // j ∉ Set.range s.key}
abbrev Context := (J → Rest) × (Other s → Word) × ({j : J // j ≠ s.delta} → Lane)

def keys : Option (Fin 159) ⊕ Other s ≃ J :=
  (Equiv.sumCongr (Equiv.ofInjective s.key s.key.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun j => j ∈ Set.range s.key))

def splitWords : (J → Word) ≃ (Word × Input) × (Other s → Word) :=
  (Equiv.arrowCongr (keys s).symm (Equiv.refl Word)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.piOptionEquivProd (β := fun _ => Word)) (Equiv.refl _)))

private def columns : Tables J ≃ (J → Rest) × (J → Word) × (J → Lane) :=
  (Equiv.piCongrRight (fun _ : J => cell)).trans
    ((Equiv.arrowProdEquivProdArrow J (fun _ => Rest) (fun _ => Word × Lane)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowProdEquivProdArrow J
        (fun _ => Word) (fun _ => Lane))))

private def regroup :
    ((J → Rest) × ((Word × Input) × (Other s → Word)) ×
      (Lane × ({j : J // j ≠ s.delta} → Lane))) ≃ Pool (Context s) where
  toFun p := ((p.1,p.2.1.2,p.2.2.2),p.2.1.1.1,p.2.1.1.2,p.2.2.1)
  invFun p := (p.1.1,((p.2.1,p.2.2.1),p.1.2.1),p.2.2.2,p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def productTable : Tables J ≃ Pool (Context s) :=
  columns.trans ((Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (splitWords s) (Equiv.funSplitAt s.delta Lane))).trans (regroup s))

variable (a : Lists (Context s))

abbrev sample := trial (productTable s) a

theorem work_coordinate (f : Tables J) :
    (sample s a f).workWord = (f (s.key none)).val.2.1 := rfl

theorem tail_coordinate (f : Tables J) (i : Fin 159) :
    ((productTable s f).2.2.1 i).val = (f (s.key (some i))).val.2.1 := rfl

theorem delta_coordinate (f : Tables J) :
    (sample s a f).block = NativeSampler.words (f s.delta).val.2.2.2 := rfl

variable [Fintype J]

/-- Both remaining obligations are semantic list bounds. They are
required on every passing work word, before conditioning on openings. -/
structure Sizes : Prop where
  prox : ∀ f ∈ paid (tables J space) (sample s a), (sample s a f).agree.card ≤ 5 * 2^22
  list : ∀ f ∈ paid (tables J space) (sample s a),
    ((sample s a f).vectors.card : ℝ) ≤ Whir.listSize nextRound

theorem table_laws (sz : Sizes s a) : Laws (tables J space) (sample s a) :=
  laws (productTable s) a sz.prox sz.list

theorem table_shift (sz : Sizes s a) :
    ((tables J space).filter fun f => checkedShift (sample s a f)).card * 2^209 ≤
      2^54 * (tables J space).card :=
  shift_bound _ _ (table_laws s a sz)

#print axioms cell
#print axioms keys
#print axioms splitWords
#print axioms productTable
#print axioms work_coordinate
#print axioms tail_coordinate
#print axioms delta_coordinate
#print axioms table_laws
#print axioms table_shift
end Ledger.NativeAdaptiveOracle.WhirLocal.Packing
end
