import NativeWorkWhirLocal

/-!
Finite counting by reversible replacement of a coordinate. The event
being counted can itself be a fiber of an earlier, adaptive observation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WhirLocal
open Finset
open scoped Classical
variable {Ω A B D : Type} [Fintype A]

/-- Remember the old draw in a small set and write an arbitrary new
value. Recovery of the old row is required only on the source set. -/
theorem replace_bound (src dst : Finset Ω) (values : Finset D)
    (read : Ω → A) (write : Ω → A → Ω) (emit : A → D) (inj : Function.Injective emit)
    (keep : ∀ w ∈ src, emit (read w) ∈ values)
    (move : ∀ w ∈ src, ∀ x, write w x ∈ dst)
    (get : ∀ w x, read (write w x) = x)
    (put : ∀ w x, write (write w x) (read w) = w) :
    src.card * Fintype.card A ≤ dst.card * values.card := by
  rw [← card_univ,← card_product,← card_product]
  apply card_le_card_of_injOn (fun p => (write p.1 p.2,emit (read p.1)))
  · intro p hp
    have h := (mem_product.mp hp).1
    exact mem_product.mpr ⟨move _ h _,keep _ h⟩
  · rintro ⟨u,x⟩ _ ⟨v,y⟩ _ eq
    obtain ⟨same,old⟩ := Prod.mk.inj eq
    have draw : read u = read v := inj old
    have xy := congrArg read same
    change read (write u x) = read (write v y) at xy
    rw [get,get] at xy
    have uv : u = v := by
      calc
        u = write (write u x) (read u) := (put _ _).symm
        _ = write (write v y) (read v) := congrArg₂ write same draw
        _ = v := put _ _
    exact Prod.ext uv xy

theorem cap_of_replace [DecidableEq B] [DecidableEq D]
    (s : Finset Ω) (label : Ω → B) (draw : Ω → D)
    (read : Ω → A) (write : Ω → A → Ω) (emit : A → D) (inj : Function.Injective emit)
    (observed : ∀ w, draw w = emit (read w))
    (move : ∀ w ∈ s, ∀ x, write w x ∈ s ∧ label (write w x) = label w)
    (get : ∀ w x, read (write w x) = x)
    (put : ∀ w x, write (write w x) (read w) = w) :
    PointCap s label draw (Fintype.card A) := by
  intro b _ z
  let dst := s.filter fun w => label w = b
  have h := replace_bound (dst.filter fun w => draw w = z) dst {z} read write emit inj
  rw [card_singleton,mul_one] at h
  refine h ?_ ?_ get put
  · intro w hw
    rw [mem_singleton,← observed]
    exact (mem_filter.mp hw).2
  · intro w hw x
    obtain ⟨mem,lb⟩ := mem_filter.mp (mem_filter.mp hw).1
    obtain ⟨inside,same⟩ := move w mem x
    exact mem_filter.mpr ⟨inside,same.trans lb⟩

#print axioms replace_bound
#print axioms cap_of_replace
end Ledger.NativeAdaptiveOracle.WhirLocal
end
