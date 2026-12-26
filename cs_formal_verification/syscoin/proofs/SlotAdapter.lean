import MainSlot
import MainStage

/-! Keep the actual outputs of zero constraints. Zero padding applies
only to the supplied claim, handled separately by Main.padded. -/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer.MainSlot
variable {K : Type} [Field K]

def toMain (ts : Rows K) (ss : List (Slot K)) (live : Nat) : Main K where
  inputs := ts
  slots := ss.map (output ts)
  live := live
  mix := fun r xs => horner r (ss.map (eval xs))

theorem toMain_algebra (ts : Rows K) (ss : List (Slot K)) (live : Nat) (r : K) :
    (toMain ts ss live).algebra r = relation (batchTerms ts r ss) := by
  funext p
  exact (batch_relation ts r ss p).symm

theorem toMain_valid (ts : Rows K) (ss : List (Slot K)) (live : Nat)
    (fit : live ≤ ss.length) : (toMain ts ss live).Valid := by
  constructor
  · simpa only [toMain,List.length_map] using fit
  · intro r
    rw [toMain_algebra]
    exact batch_along ts r ss
  · intro r ps
    rw [toMain_algebra]
    exact batch_weighted ts r ss ps

#print axioms toMain_algebra
#print axioms toMain_valid

end NativeSampler.Layer.MainSlot
end
