import NativeWorkAppDenseSameFold

/-!
The actual base correction uses only committed values, nonce
replies, the new full reply and the ordered opening bytes. In two
successful reads these agree even with different auxiliary logs.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSameFields
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open Blocks.Concrete
open DenseWhir (Fold)
open DenseBaseError (Receipt Recorded)
open DenseBoundary (base)
open DenseBatch (gamma)
attribute [local irreducible] DenseWhir.gate DenseWhir.commit DenseWhir.fresh
attribute [local irreducible] DenseWhir.ordered DenseWhir.update DenseWhir.quadratic
attribute [local irreducible] Gkr.draw DenseWhir.field DenseWhir.record DenseWhir.advance
open DenseSameRead (Same Alike)
attribute [local irreducible] DenseWhir.begin? DenseWhir.foldOne DenseWireShift.cut
local notation "dec6" => Host.Tower.decode
variable {f g z y : Fold} {p q : Receipt} {a b : Elem}

theorem cut {p q : Receipt} (raw : p.raw = q.raw) (eq : Same p.x q.x) :
    DenseWireShift.cut base p = DenseWireShift.cut base q := by
  rw [DenseWireShift.cut,DenseWireShift.cut,eq.2,raw]

theorem fields (eq : Same f.s g.s) (left : Recorded f z a p) (right : Recorded g y b q) :
    p.outside = q.outside ∧ p.data = q.data ∧ p.raw = q.raw ∧
      Same p.x q.x ∧ p.d = q.d ∧ DenseWireShift.cut base p = DenseWireShift.cut base q := by
  obtain ⟨_,u⟩ := DenseSameRead.commit eq left.header right.header
  obtain ⟨outside,v⟩ := DenseSameRead.gate u left.outside right.outside
  obtain ⟨data,s⟩ := DenseSameRead.commit v left.value right.value
  obtain ⟨raw,x⟩ := DenseSameRead.gate s left.query right.query
  exact ⟨outside,data,raw,x,DenseSameRead.fresh x left.fresh right.fresh,cut raw x⟩

theorem suffix (eq : Same f.s g.s) (left : Recorded f z a p) (right : Recorded g y b q) :
    z.s.c.tape = y.s.c.tape := by
  obtain ⟨_,_,_,x,_,words⟩ := fields eq left right
  have u := (DenseWireShift.bytes (DenseWireShift.base left)).2.1
  have v := (DenseWireShift.bytes (DenseWireShift.base right)).2.1
  rw [x.2,words,v] at u
  exact List.append_cancel_left u.symm
#print axioms cut
#print axioms fields
#print axioms suffix

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSameFields
