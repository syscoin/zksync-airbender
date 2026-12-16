import NativeTowerProduct

/-! SYSCOIN. Relate the complete product to multiplication in the proved
native tower, using the existing BabyBear6 encoding in its original order. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace RetainedEpilogue.Unified.Host.Tower
open Syscoin.BabyBear6.E39610A6
open Ext (Elem Q)
noncomputable section
attribute [local instance] pPrime quadFact cubicFact

def decode (x : Elem) :=
  Native.triple (norm (Ext.fst2 x)) (norm (Ext.snd2 x)) (norm (Ext.trd2 x))

theorem raw_value (x : Elem) : NC4.Raw.value (Ext.toList x) = decode x := by
  rfl

theorem inputs (x y : Nat) : norm ((Ext.limb x).toNat,(Ext.limb y).toNat) = norm (x,y) := by
  simp only [norm,interp,Ext.limb_val,cast_limb]

private theorem same_triple {a b c d e f : K} (a1 : a = d) (a2 : b = e) (a3 : c = f) :
    Native.triple a b c = Native.triple d e f := by rw [a1,a2,a3]

theorem decode_mk (x y z : Q) :
    decode (Ext.mk x y z) = Native.triple (norm x) (norm y) (norm z) := by
  unfold decode Ext.fst2 Ext.snd2 Ext.trd2 Ext.mk
  rw [Ext.packed_raw]
  exact same_triple (inputs x.1 x.2) (inputs y.1 y.2) (inputs z.1 z.2)

theorem triple_product (a b c d e f : K) :
    Native.triple (a*d + (1+u)*(b*f+c*e)) (a*e+b*d+(1+u)*(c*f)) (a*f+b*e+c*d) =
    Native.triple a b c * Native.triple d e f := by
  simp only [Native.triple_eq,map_add,map_mul,map_one,← v_cube]
  ring

theorem model_mul (x y : Elem) : decode (Ext.mul x y) = decode x * decode y := by
  rw [Ext.mul,decode_mk]
  simp only [norm_mult,wide_add,wide_mult,wide_twist]
  exact triple_product _ _ _ _ _ _

theorem field_mul {x y : Elem} (hx : good x) (hy : good y) :
    NC4.Raw.value (Ext.toList (mul x y)) =
      NC4.Raw.value (Ext.toList x) * NC4.Raw.value (Ext.toList y) := by
  rw [corresponds hx hy,raw_value,raw_value,raw_value,model_mul]

theorem canonical_list {x : Elem} (hx : good x) : NC4.Raw.canonical (Ext.toList x) := by
  refine ⟨List.length_ofFn,?_⟩
  intro w hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  exact (NC4.Raw.checked _).mpr (hx i)

theorem output_packet {x y : Elem} (hx : good x) (hy : good y) :
    Ext.toList (mul x y) = NC4.Raw.packet (decode x * decode y) := by
  rw [← model_mul,corresponds hx hy,← raw_value]
  exact (NC4.Raw.packet_decode _ (canonical_list (Ext.mul_valid _ _))).symm

#print axioms raw_value
#print axioms decode_mk
#print axioms triple_product
#print axioms model_mul
#print axioms field_mul
#print axioms output_packet

end
end RetainedEpilogue.Unified.Host.Tower
