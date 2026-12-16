import QueryReuse

/-! Sharpness examples for the finite table model. -/
set_option autoImplicit false
noncomputable section
namespace Ledger.QueryOracle.History.Examples
open Finset
open scoped Classical

/-- Read the same bit twice, testing false first and the known answer
second. Both exceptional sets have size one. -/
def repeatBit : Strategy Unit Bool := fun _ => some ()

def adapt : Rule Unit Bool (Finset Bool)
  | [], _ => {false}
  | (_,b) :: _, _ => {b}

theorem two_tests :
    (∀ h k, (adapt h k).card = 1) ∧
    (∀ f, (seen repeatBit f 2 []).card = 1) ∧
    (anyHitAt repeatBit 2 adapt).card = 1 ∧
    (lateOnly repeatBit 2 adapt).card = 1 ∧
    (observed repeatBit 2 adapt).card = 2 := by
  have all : observed repeatBit 2 adapt = univ := by
    ext f
    simp only [observed,mem_filter,mem_univ,true_and,iff_true]
    exact ⟨[((),f ())], (), by simp [visit,repeatBit],by simp [adapt]⟩
  have one : anyHitAt repeatBit 2 adapt = {fun _ => false} := by
    ext f
    rw [hit_iff,mem_singleton,funext_iff]
    simp [seen,before,repeatBit,adapt]
    constructor
    · rintro ⟨⟨⟩, h⟩ ⟨⟩
      exact h
    · exact fun h => ⟨(),h ()⟩
  have total : (observed repeatBit 2 adapt).card = 2 := by
    rw [all,card_univ,Fintype.card_fun]
    simp
  have firstHit : (anyHitAt repeatBit 2 adapt).card = 1 := by rw [one,card_singleton]
  have add := mass repeatBit 2 adapt
  exact ⟨by intro h k; cases h <;> simp [adapt],by intro; simp [seen,repeatBit],
    firstHit,by omega,total⟩

/-- Query false, then true. A fresh second test can legally depend on the
first bit. Equality of the two answers cannot be a union of static tests
on either input. -/
def twoBits : Strategy Bool Bool := fun h => some (!h.isEmpty)

def same : Rule Bool Bool (Finset Bool)
  | [], _ => ∅
  | (_,b) :: _, _ => {b}

theorem same_iff (f : Bool → Bool) :
    f ∈ anyHitAt twoBits 2 same ↔ f false = f true := by
  rw [hit_iff]
  simp [seen,before,twoBits,same,eq_comm]

theorem genuinely_adaptive :
    ¬ ∃ fixed : Bool → Finset Bool, anyHitAt twoBits 2 same = anyHit twoBits 2 fixed := by
  rintro ⟨fixed,e⟩
  have cond (f : Bool → Bool) : f false = f true ↔ f false ∈ fixed false ∨ f true ∈ fixed true := by
    rw [← same_iff,e,← static_eq,hit_iff]
    simp [seen,twoBits]
  have both := (cond (fun _ => false)).mp rfl
  have no₁ := cond id
  have no₂ := cond (!·)
  simp at no₁ no₂
  exact both.elim no₁.1 no₂.2

#print axioms two_tests
#print axioms same_iff
#print axioms genuinely_adaptive

end Ledger.QueryOracle.History.Examples
end
