import LookupCost
import LookupResidue

/-!
SYSCOIN. A mismatch is a nonzero aggregate signed field weight at a
formal encoding, before either challenge. This supplies the nonvanishing
premise of the existing regular-pair count and per-trial bound.
-/
set_option autoImplicit false

namespace NativeSampler.LookupWork
open Polynomial LookupClearing

theorem Fixed.of_signedWeight {K : Type} [Field K] (k : Ledger.Kind)
    (xs : List (K × K[X])) (f : K[X]) {w : ℕ} (hw : 1 ≤ w)
    (width : ∀ t ∈ xs, t.2.natDegree < w)
    (cost : xs.length * w ≤ (Ledger.table .ff09 k).lookup)
    (mismatch : signedWeight xs f ≠ 0) : Fixed k xs :=
  ⟨numerator_ne_of_signedWeight xs f mismatch, w, hw, width, cost⟩

#print axioms Fixed.of_signedWeight
end NativeSampler.LookupWork
