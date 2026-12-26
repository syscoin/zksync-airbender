import NativeTowerAccumulator
import NativeTowerField

/-! SYSCOIN. The checked memory equation at the fixed partition. Both
sides use the non-riscv32 word operations for the complete register and
PC products and their final multiplication into the two accumulators. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Host.Tower
open Syscoin.BabyBear6.E39610A6
open NC4.Sidecar (Word Words)
open NC4.Sidecar.Setup (Cache)
open Counted
open Statement (Totals iterations CompleteSlice Main challengeOK initialProducts)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Ext.mul mul initial

def checkProducts (z : Totals) (r w : Ext.Elem) :=
  Ext.equal (mul z.read r) (mul z.write w)

def checkMemory (h : Words) (b : Word) (z : Totals) (lo hi : Word) :=
  decide (Statement.terms (unified h) b.toNat < 2^40) &&
  challengeOK h (Blake.hashes.hash z.message) lo hi &&
  checkProducts z (initial h).1 (initial h).2

theorem check_products_iff {z : Totals} {r w : Ext.Elem}
    (hz : admissible z) (hr : good r) (hw : good w) :
    checkProducts z r w = true ↔ decode z.read * decode r = decode z.write * decode w := by
  change (Ext.toList (mul z.read r) == Ext.toList (mul z.write w)) = true ↔ _
  rw [beq_iff_eq,output_packet hz.1 hr,output_packet hz.2 hw,NC4.Raw.packet_injective]

theorem unchanged {h : Words} {z : Totals} (len : h.length = 271) (ok : validHead h)
    (hz : admissible z) (a : Totals) (b lo hi : Word) :
    checkMemory h b z lo hi = Statement.memory challengeOK initialProducts h a b z lo hi := by
  obtain ⟨pr,pw⟩ := validity len ok
  rw [checkMemory,checkProducts,corresponds hz.1 pr,corresponds hz.2 pw,initial_eq len ok]
  rfl

theorem field_iff {h : Words} {z : Totals} {b : Word}
    (len : h.length = 271) (ok : validHead h) (hz : admissible z)
    (cap : unified h + b.toNat ≤ 4095) (lo hi : Word) :
    checkMemory h b z lo hi = true ↔
      challengeOK h (Blake.hashes.hash z.message) lo hi = true ∧
      decode z.read * decode (initial h).1 = decode z.write * decode (initial h).2 := by
  obtain ⟨pr,pw⟩ := validity len ok
  rw [checkMemory,decide_eq_true (Statement.term_bound cap),Bool.true_and,Bool.and_eq_true,
    check_products_iff hz pr pw]

variable {t : Cache} {sl : CompleteSlice} {us : List (Call Main)} {bs : List (Call Totals)}

theorem accepted (q : Partition t iterations sl us bs) :
    initial sl.h = initialProducts sl.h ∧
    checkMemory sl.h sl.b sl.d sl.lo sl.hi = true ∧
    decode sl.d.read * decode (initial sl.h).1 =
    decode sl.d.write * decode (initial sl.h).2 := by
  have len := q.matched.headlen
  have ok := q.matched.headOK
  have hz := final_valid q
  have passed : checkMemory sl.h sl.b sl.d sl.lo sl.hi = true := by
    rw [unchanged len ok hz sl.a.data]
    exact q.matched.memory
  exact ⟨initial_eq len ok,passed,((field_iff len ok hz q.matched.cap _ _).mp passed).2⟩

#print axioms check_products_iff
#print axioms unchanged
#print axioms field_iff
#print axioms accepted
end RetainedEpilogue.Unified.Host.Tower
