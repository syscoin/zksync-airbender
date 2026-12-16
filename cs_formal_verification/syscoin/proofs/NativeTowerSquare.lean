import NativeTowerField

/-! SYSCOIN. Square uses its own path in ext6.rs:407–443. Prove that
its six limbs agree with both general products without substituting a
square oracle. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace RetainedEpilogue.Unified.Host.Tower
open Syscoin.BabyBear6.E39610A6
open NC4.Sidecar.Coef (addWord store_add)
open NC4.Raw (store)
open Ext (Elem)
attribute [local instance] pPrime quadFact cubicFact

def pairSquare (x : Pair) : Pair :=
  let v0 := Host.mul x.1 x.1
  let v1 := Host.mul x.2 x.2
  let cross := Host.mul x.1 x.2
  (addWord v0 (times11 v1), addWord cross cross)

def square (x : Elem) : Elem :=
  let s0 := pairSquare (a x)
  let ab := product (a x) (b x)
  let s1 := plus ab ab
  let s2 := pairSquare (plus (minus (a x) (b x)) (c x))
  let bc := product (b x) (c x)
  let s3 := plus bc bc
  let s4 := pairSquare (c x)
  join (plus (twist s3) s0) (plus (twist s4) s1)
    (minus (minus (plus (plus s1 s2) s3) s0) s4)

theorem Rep.square {w : Pair} {x : K} (h : Rep w x) :
    Rep (pairSquare w) (x*x) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  refine ⟨a*a+11*b*b,a*b+b*a,?_,(pair_product ..).symm⟩
  simp only [pairSquare,times11,stored_eleven,stored_mul,store_add]
  rw [show a*a+b*b*11 = a*a+11*b*b by ring,mul_comm b a]

theorem square_agrees {x : Elem} (hx : good x) : square x = Ext.mul x x := by
  have ax := first x hx
  have bx := second x hx
  have cx := third x hx
  have s0 := ax.square
  have ab := ax.product bx
  have s1 := ab.plus ab
  have s2 := ((ax.minus bx).plus cx).square
  have bc := bx.product cx
  have s3 := bc.plus bc
  have s4 := cx.square
  have o1 := s3.twist.plus s0
  have o2 := s4.twist.plus s1
  have o3 := (((s1.plus s2).plus s3).minus s0).minus s4
  rw [square,Ext.mul,mk_join]
  refine join_eq (same o1 ?_) (same o2 ?_) (same o3 ?_)
  all_goals simp only [wide_add,wide_mult,wide_twist]
  all_goals ring

theorem square_eq_mul {x : Elem} (hx : good x) : square x = mul x x :=
  (square_agrees hx).trans (corresponds hx hx).symm

theorem square_field {x : Elem} (hx : good x) : decode (square x) = decode x ^ 2 := by
  rw [square_agrees hx,model_mul,pow_two]

#print axioms Rep.square
#print axioms square_agrees
#print axioms square_eq_mul
#print axioms square_field
end RetainedEpilogue.Unified.Host.Tower
