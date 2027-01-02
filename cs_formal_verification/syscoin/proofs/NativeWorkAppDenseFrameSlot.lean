import NativeWorkAppDenseFrameIndex

/-!
Locate the 21-bit query search by order, irrespective of repeated
seeds or nonces. The tail can only extend the chronological history.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameSlot
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Fold)
open DenseBatch (gamma)
open DenseReceived (Verified Session)
open DensePrefixOnly (recover)
attribute [local irreducible] DenseWhir.commit DenseWhir.gate DenseWhir.front DenseWhir.replay
attribute [local irreducible] DenseWhir.foldOne DenseWhir.quadratic Statement.workSeed Gkr.draw
attribute [local irreducible] DensePrefixOnly.recover DenseWhir.field DenseBatch.gamma
attribute [local irreducible] Host.Tower.decode DenseWhir.ordered DenseWhir.update
open DensePrefixRead (AtCut chunk work absorb)
attribute [local irreducible] DensePrefixRead.work DensePrefixRead.absorb DensePrefixRead.chunk
open DensePrefixFold (batch preFold foldKey)
attribute [local irreducible] DensePrefixFold.batch DensePrefixFold.preFold DensePrefixFold.foldKey
open DensePrefixQuery (outside querySeed)
attribute [local irreducible] DensePrefixQuery.outside DensePrefixQuery.querySeed
open Blocks.Concrete
open CPU.Bridge.Sequence
open DenseWhir (Work)
attribute [local irreducible] DenseWhir.recordOK DenseWhir.registered DenseShift.finish
attribute [local irreducible] DenseWhir.begin? DenseWhir.fresh DenseWhir.schedule
attribute [local irreducible] DenseWhir.round DenseWhir.checkedLayer
local notation "dec6" => Host.Tower.decode
def item (v : View) (e xs : Words) : Work :=
  ⟨List.ofFn (querySeed v e (xs.take 9452)),xs[9452]?.getD 0,xs[9453]?.getD 0,21⟩

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem added (h : Verified v e ref tape calls reads actions u s) :
    s.opening.x.history = item v e tape :: s.opening.s.history := by
  obtain ⟨a,b,tail,src,_,_,_,hist,_⟩ := DenseWhir.work_step h.receipt.query
  obtain ⟨key,rest⟩ := (DensePrefixQuery.before h).2.2.2
  have xs := rest.symm.trans src
  have lo : (tape.drop 9452)[0]? = some a := by rw [xs]; rfl
  have hi : (tape.drop 9452)[1]? = some b := by rw [xs]; rfl
  rw [List.getElem?_drop] at lo hi
  change tape[9452]? = some a at lo
  change tape[9453]? = some b at hi
  rw [hist,item,lo,hi,DensePrefixCuts.seed v e tape (le_refl _),key]
  rfl

theorem fifth (h : Verified v e ref tape calls reads actions u s) :
    u.s.history.reverse[4]? = some (item v e tape) := by
  obtain ⟨xs,_,chain⟩ := DenseGates.rounds h.tail
  have post : s.post.s.history = s.opening.x.history := by
    rw [h.receipt.result,DenseShift.finish]
    exact h.receipt.draw.next.2.2.2
  have n : s.opening.s.history.reverse.length = 4 := by
    rw [List.length_reverse]; exact (DenseFrameIndex.before h).1
  rw [DenseGates.history chain,post,added h,List.reverse_cons,List.append_assoc,
    List.getElem?_append_right (by omega),n]
  rfl
#print axioms added
#print axioms fifth

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameSlot
