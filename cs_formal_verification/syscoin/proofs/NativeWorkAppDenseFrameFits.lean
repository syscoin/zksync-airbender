import NativeWorkAppDenseFrameRecord

/-!
An exact comparison criterion for the 31 recorded query blocks and
the complete ordinary reply. Equal inputs may occur more than once.
Only six limbs are used by the correction, but the next seed uses eight.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameFits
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
open DenseFrameSlot (item)
open DenseDispatch (Oracle concrete)
open DenseLinks (rootInput block path)
open Observed (Observation)
open DenseWorkers (Job)
attribute [local irreducible] DenseLinks.path DenseLinks.block DenseFrameSlot.item
attribute [local irreducible] DensePrefixSamples.response DenseShift.sample Statement.advance
open DenseFramePath (request)
open DenseDriver (Fits)
attribute [local irreducible] DenseFramePath.request DenseLinks.reads DenseDriver.Fits
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done DenseWorkers.advance
attribute [local irreducible] DenseSixCells.value DenseOccurrence.Bound DenseWhir.finished
local notation "dec6" => Host.Tower.decode
def Same (H : Oracle) (k : Words) (s : Session) :=
  (∀ i < 31, ∀ j : Fin 8, s.opening.raw[8*i+j.val]? = some (block H k i j)) ∧
  s.opening.y.seed.get = block H k 31

theorem iff_blocks (G H : Oracle) (k : Words) (n : Nat) :
    Fits G (DenseLinks.reads H k n) ↔ ∀ i < n, block G k i = block H k i := by
  constructor
  · intro ok i lt
    exact (DenseLinks.stable ok lt).2
  · intro all
    apply DenseLinks.preserve.mp
    rw [DenseLinks.reads,DenseLinks.reads]
    apply List.map_congr_left
    intro i mem
    have lt := List.mem_range.mp mem
    have eq : path G k i = path H k i := by
      cases i with
      | zero => rw [path,path]
      | succ i =>
        have same := all i (by omega)
        rw [block,block] at same
        rw [path,path,same]
    rw [eq,all i lt]

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem exact_reply (h : Verified v e ref tape calls reads actions u s) :
    s.opening.y.seed.get = block concrete (DenseFramePath.request v e tape) 31 := by
  rw [block,← DenseFramePath.key h,h.receipt.draw.reply]
  rfl

theorem matches_iff (h : Verified v e ref tape calls reads actions u s) (G : Oracle) :
    Same G (DenseFramePath.request v e tape) s ↔
    Fits G (DenseLinks.reads concrete (DenseFramePath.request v e tape) 32) := by
  rw [iff_blocks]
  constructor
  · rintro ⟨raw,last⟩ i hi
    by_cases bound : i < 31
    · funext j
      exact Option.some.inj ((raw i bound j).symm.trans (DenseFramePath.words h i bound j))
    · have eq : i = 31 := by omega
      subst i
      exact last.symm.trans (exact_reply h)
  · intro all
    constructor
    · intro i bound j
      rw [all i (by omega)]
      exact DenseFramePath.words h i bound j
    · rw [all 31 (by decide),exact_reply h]

theorem preserves (h : Verified v e ref tape calls reads actions u s) {G : Oracle}
    (ok : Same G (DenseFramePath.request v e tape) s) :
    let k := path G (DenseFramePath.request v e tape) 31
    DenseShift.key s.opening.x = k ∧ DenseShift.sample s.opening.x = DenseSixCells.value G k := by
  have fit := (matches_iff h G).mp ok
  obtain ⟨a,b⟩ := DenseLinks.stable fit (i := 31) (by decide)
  dsimp only
  refine ⟨(DenseFramePath.key h).trans a.symm,?_⟩
  rw [DenseFramePath.sample h,DenseSixCells.value,DenseSixCells.value]
  rw [block,block] at b
  rw [b]
#print axioms iff_blocks
#print axioms exact_reply
#print axioms matches_iff
#print axioms preserves

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameFits
