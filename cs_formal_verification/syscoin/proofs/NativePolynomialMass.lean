import NativeResidue
import DrawLayout

/-! SYSCOIN. Exact finite loss for an arbitrary fixed nonzero polynomial
over the native degree-six tower. The domain consists of all six-u32
tuples, including distinct encodings of the same field element. We do
not assign probabilities to digests or assume a number of trials. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

namespace NativeSampler.Residue.PolynomialMass
open Syscoin.BabyBear6.E39610A6
open Polynomial Finset
open scoped Classical
noncomputable section
attribute [local instance] pPrime quadFact cubicFact

theorem support_iff {n : Nat} {xs : List Nat} :
    xs ∈ support n ↔ xs.length = 6 ∧ ∀ x ∈ xs, x < n := by
  refine ⟨valid,?_⟩
  rintro ⟨len,dom⟩
  let get := fun i : Fin 6 => xs.get (Fin.cast len.symm i)
  let d : Draw n := fun i => ⟨get i,dom _ (xs.get_mem _)⟩
  rw [support]
  refine mem_image.mpr ⟨d,mem_univ _,?_⟩
  change List.ofFn get = xs
  exact (List.ofFn_congr len xs.get).symm.trans (List.ofFn_get xs)

attribute [local irreducible] support

def fiber (x : L) := (lifts (Native.coeffs x)).toFinset

theorem encodes {xs : List Nat} {x : L} :
    xs ∈ fiber x ↔ xs ∈ support limit ∧ Native.point xs = x := by
  rw [fiber,List.mem_toFinset,all_lifts,support_iff]
  constructor
  · rintro ⟨dom,eq⟩
    have len := congrArg List.length eq
    rw [List.length_map] at len
    change xs.length = 6 at len
    have same := (Native.exactPoint xs len dom).trans eq
    exact ⟨⟨len,dom⟩,by rw [← Native.point_coeffs x,← same,Native.point_coeffs]⟩
  · rintro ⟨⟨len,dom⟩,rfl⟩
    exact ⟨dom,(Native.exactPoint xs len dom).symm⟩

def charge (xs : List Nat) :=
  3 ^ xs.countP small * 2 ^ xs.countP (fun x => !small x)

theorem card_fiber (x : L) : (fiber x).card = charge (Native.coeffs x) := by
  rw [fiber,List.toFinset_card_of_nodup (distinct _),exact_count _ (Native.coeffs_range x)]
  rfl

theorem split (xs : List Nat) :
    xs.countP small + xs.countP (fun x => !small x) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    cases small x <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] <;> omega

theorem bounds (xs : List Nat) : 2 ^ xs.length ≤ charge xs ∧ charge xs ≤ 3 ^ xs.length := by
  rw [charge,←split xs,pow_add,pow_add]
  exact ⟨Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)⟩

def hits (f : L[X]) := (support limit).filter fun xs => f.eval (Native.point xs) = 0

theorem hits_eq (f : L[X]) (ne : f ≠ 0) :
    hits f = f.roots.toFinset.biUnion fiber := by
  ext xs
  rw [hits,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨dom,zero⟩
    exact ⟨Native.point xs,Multiset.mem_toFinset.mpr ((mem_roots ne).mpr zero),
      encodes.mpr ⟨dom,rfl⟩⟩
  · rintro ⟨x,hx,mem⟩
    obtain ⟨dom,rfl⟩ := encodes.mp mem
    exact ⟨dom,(mem_roots ne).mp (Multiset.mem_toFinset.mp hx)⟩

theorem exact_mass (f : L[X]) (ne : f ≠ 0) :
    (hits f).card = ∑ x ∈ f.roots.toFinset, charge (Native.coeffs x) := by
  rw [hits_eq f ne,card_biUnion]
  · exact sum_congr rfl fun x _ => card_fiber x
  · intro a _ b _ h
    exact disjoint_left.mpr fun _ ha hb => h ((encodes.mp ha).2.symm.trans (encodes.mp hb).2)

theorem mass_le (f : L[X]) (ne : f ≠ 0) : (hits f).card ≤ 729 * f.natDegree := by
  have counts : f.roots.toFinset.card ≤ f.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)
  rw [exact_mass f ne]
  have upper := sum_le_card_nsmul f.roots.toFinset (fun x => charge (Native.coeffs x)) 729
    (fun x _ => (bounds (Native.coeffs x)).2)
  rw [smul_eq_mul,mul_comm] at upper
  exact upper.trans (Nat.mul_le_mul_left _ counts)

theorem sharp : (X : L[X]).natDegree = 1 ∧ (hits (X : L[X])).card = 729 := by
  refine ⟨natDegree_X,?_⟩
  rw [exact_mass X X_ne_zero,roots_X,Multiset.toFinset_singleton,sum_singleton]
  have eq : Native.coeffs (0 : L) = List.replicate 6 0 := by
    simp [Native.coeffs,Native.coeff,Native.raw]
  rw [eq,charge]
  decide +kernel

#print axioms support_iff
#print axioms encodes
#print axioms card_fiber
#print axioms split
#print axioms bounds
#print axioms hits_eq
#print axioms exact_mass
#print axioms mass_le
#print axioms sharp

end
end NativeSampler.Residue.PolynomialMass
