import NativePolynomialMass

/-! SYSCOIN. Sharpness in the abstract local polynomial model. All
counting is over raw u32 coordinates. No digest or statement reachability
is required or implied. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

namespace NativeSampler.Residue.PolynomialMass
open Syscoin.BabyBear6.E39610A6
open Polynomial Finset
open scoped Classical
noncomputable section
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] support

def scalar (i : Nat) : L := Native.point [i,0,0,0,0,0]

theorem scalar_coeffs {i : Nat} (hi : i ≤ cutoff) :
    Native.coeffs (scalar i) = [i,0,0,0,0,0] := by
  have ip : i < NativeSampler.p :=
    hi.trans_lt (by decide +kernel : cutoff < NativeSampler.p)
  exact Native.normalized_left [i,0,0,0,0,0] rfl
    (by simp [ip,show 0 < NativeSampler.p by decide +kernel])

theorem scalar_injective {i j : Nat} (hi : i ≤ cutoff) (hj : j ≤ cutoff)
    (eq : scalar i = scalar j) : i = j := by
  have same := congrArg Native.coeffs eq
  rw [scalar_coeffs hi,scalar_coeffs hj] at same
  exact (List.cons.inj same).1

theorem scalar_charge {i : Nat} (hi : i < cutoff) :
    charge (Native.coeffs (scalar i)) = 729 := by
  rw [scalar_coeffs hi.le]
  have sm : small i = true := decide_eq_true hi
  simp [charge,sm,show small 0 = true by decide +kernel]

def embed : F →+* L := (algebraMap K L).comp (algebraMap F K)

theorem embed_eq (x : F) : embed x = scalar (Native.raw x) := by
  have z : Native.liftWord 0 = 0 := by simp [Native.liftWord,Native.fromRaw]
  rw [scalar,Native.point_formula]
  simp only [z,zero_mul,add_zero]
  rw [Native.liftWord,Native.fromRaw_raw]
  rfl

theorem endpoints : scalar 0 = 0 ∧ scalar cutoff = 1 := by
  have z := embed_eq 0
  have o := embed_eq 1
  rw [map_zero,show Native.raw 0 = 0 by simp [Native.raw]] at z
  rw [map_one,show Native.raw 1 = cutoff by
    rw [Native.raw,one_mul,Native.radix]
    decide +kernel] at o
  exact ⟨z.symm,o.symm⟩

def values (d : Nat) := (range d).image scalar
def examplePoly (d : Nat) : L[X] := ∏ x ∈ values d, (X - C x)

theorem degree_card {d : Nat} (h : d ≤ cutoff) : (values d).card = d := by
  rw [values,card_image_of_injOn,card_range]
  exact fun i hi j hj eq =>
    scalar_injective ((mem_range.mp hi).le.trans h) ((mem_range.mp hj).le.trans h) eq

theorem stripe (d : Nat) (hd : d ≤ cutoff) :
    examplePoly d ≠ 0 ∧ (examplePoly d).natDegree = d ∧
    (examplePoly d).roots.toFinset = values d := by
  rw [examplePoly]
  refine ⟨prod_ne_zero_iff.mpr (fun x _ => X_sub_C_ne_zero x),?_,?_⟩
  · rw [Polynomial.natDegree_prod _ _ (fun x _ => X_sub_C_ne_zero x)]
    simp [degree_card hd]
  · rw [roots_prod_X_sub_C]
    ext x
    rw [Multiset.mem_toFinset,mem_val]

theorem endpoint_discrepancy {d : Nat} (pos : 0 < d) (hd : d ≤ cutoff) :
    (examplePoly d).eval 0 = 0 ∧ (examplePoly d).eval 1 ≠ 0 := by
  obtain ⟨nonzero,_,roots⟩ := stripe d hd
  have root (x : L) : (examplePoly d).eval x = 0 ↔ x ∈ values d := by
    change Polynomial.IsRoot (examplePoly d) x ↔ _
    rw [← mem_roots nonzero,← Multiset.mem_toFinset,roots]
  constructor
  · rw [root]
    exact mem_image.mpr ⟨0,mem_range.mpr pos,endpoints.1⟩
  · rw [ne_eq,root]
    intro mem
    obtain ⟨i,hi,eq⟩ := mem_image.mp mem
    have lt := (mem_range.mp hi).trans_le hd
    exact lt.ne (scalar_injective lt.le le_rfl (eq.trans endpoints.2.symm))

theorem full (d : Nat) (hd : d ≤ cutoff) : (hits (examplePoly d)).card = 729*d := by
  obtain ⟨nz,_,roots⟩ := stripe d hd
  rw [exact_mass _ nz,roots,mul_comm]
  conv_rhs => rw [← degree_card hd]
  refine sum_const_nat (fun x hx => ?_)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact scalar_charge ((mem_range.mp hi).trans_le hd)

#print axioms scalar_coeffs
#print axioms scalar_charge
#print axioms embed_eq
#print axioms endpoints
#print axioms stripe
#print axioms endpoint_discrepancy
#print axioms full

end
end NativeSampler.Residue.PolynomialMass
