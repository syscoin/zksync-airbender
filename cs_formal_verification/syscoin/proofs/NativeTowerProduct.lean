import NativeTowerWide

/-! SYSCOIN. Word-for-word correspondence between host Karatsuba and the
delayed-reduction Ext.mul used by the fixed callback and sidecar plans. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace RetainedEpilogue.Unified.Host.Tower
open Syscoin.BabyBear6.E39610A6
open Ext (Elem Q)
attribute [local instance] pPrime quadFact cubicFact

theorem mk_join (x y z : Q) : Ext.mk x y z = join (output x) (output y) (output z) := by
  unfold Ext.mk join
  refine congrArg Ext.packed (funext fun i => ?_)
  revert i
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem join_eq {x y z x' y' z' : Pair} (e1 : x = x') (e2 : y = y') (e3 : z = z') :
    join x y z = join x' y' z' := by rw [e1,e2,e3]

theorem same {p : Pair} {x : K} {q : Q} (h : Rep p x) (eq : x = wide q) :
    p = output (Ext.scale Ext.Rinv q) := by
  rw [eq] at h
  exact h.unique (reduced q)

theorem corresponds {x y : Elem} (hx : good x) (hy : good y) : mul x y = Ext.mul x y := by
  have ax := first x hx
  have bx := second x hx
  have cx := third x hx
  have ay := first y hy
  have by' := second y hy
  have cy := third y hy
  have aa := ax.product ay
  have bb := bx.product by'
  have cc := cx.product cy
  have t1 := (by'.plus cy).product (bx.plus cx)
  have t3 := (ay.plus cy).product (ax.plus cx)
  have t2 := (ay.plus by').product (ax.plus bx)
  have out1 := ((t1.minus bb).minus cc).twist.plus aa
  have out3 := ((t3.minus aa).plus bb).minus cc
  have out2 := ((t2.minus aa).minus bb).plus cc.twist
  rw [mul,Ext.mul,mk_join]
  refine join_eq (same out1 ?_) (same out2 ?_) (same out3 ?_)
  all_goals simp only [wide_add,wide_mult,wide_twist]
  all_goals ring

theorem canonical_product {x y : Elem} (hx : good x) (hy : good y) : good (mul x y) := by
  rw [corresponds hx hy]
  exact Ext.mul_valid _ _

#print axioms mk_join
#print axioms same
#print axioms corresponds
#print axioms canonical_product
end RetainedEpilogue.Unified.Host.Tower
