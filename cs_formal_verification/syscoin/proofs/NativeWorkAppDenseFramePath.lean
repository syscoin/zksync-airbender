import NativeWorkAppDenseFrameSlot
import NativeWorkAppDenseLinks

/-!
Attach the fixed word offsets to the concrete chain. Ordinal zero
is the full work digest, 1 through 30 are ordinary continuations,
and ordinal 31 is the separate correction reply.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFramePath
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
local notation "dec6" => Host.Tower.decode
def pre (v : View) (e tape : Words) := querySeed v e (tape.take 9452)
def request (v : View) (e tape : Words) :=
  rootInput (pre v e tape) (tape[9452]?.getD 0) (tape[9453]?.getD 0)

theorem last (d : Seed) (n : Nat) : (Gkr.draw Blake.hashes d (n+1)).2 = Statement.advance d n := by
  induction n generalizing d with
  | zero => rw [Gkr.draw,Statement.advance]; rfl
  | succ n ih =>
    rw [Gkr.draw,Statement.advance]
    simp only [Nat.succ_ne_zero,↓reduceIte]
    exact ih _

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem full (h : Verified v e ref tape calls reads actions u s) :
    (s.opening.raw,s.opening.x.seed) = Gkr.draw Blake.hashes
      (Statement.workSeed (pre v e tape) (tape[9452]?.getD 0) (tape[9453]?.getD 0)) 31 := by
  have key := (DensePrefixQuery.checked h).2.2.2
  rw [work,chunk] at key
  simp only [List.getElem?_take,List.getElem?_drop,show 0 < 2 by decide,
    show 1 < 2 by decide,↓reduceIte] at key
  rw [pre,DensePrefixCuts.seed v e tape (le_refl _)]
  exact key

theorem words (h : Verified v e ref tape calls reads actions u s)
    (i : Nat) (lt : i < 31) (j : Fin 8) :
    s.opening.raw[8*i+j.val]? = some (block concrete (request v e tape) i j) := by
  have raw := congrArg Prod.fst (full h)
  dsimp only at raw
  rw [raw,request,DenseLinks.physical]
  exact Statement.draw_at _ _ _ _ lt

theorem key (h : Verified v e ref tape calls reads actions u s) :
    DenseShift.key s.opening.x = path concrete (request v e tape) 31 := by
  have done := congrArg Prod.snd (full h)
  dsimp only at done
  rw [last _ 30] at done
  rw [DenseShift.key,done,request,DenseLinks.path]
  have eq := DenseLinks.physical (pre v e tape) (tape[9452]?.getD 0) (tape[9453]?.getD 0) 30
  rw [block] at eq
  exact congrArg List.ofFn eq.symm

theorem sample (h : Verified v e ref tape calls reads actions u s) :
    DenseShift.sample s.opening.x =
      DenseSixCells.value concrete (path concrete (request v e tape) 31) := by
  rw [← key h,DenseShift.sample]
  rfl
#print axioms last
#print axioms full
#print axioms words
#print axioms key
#print axioms sample

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFramePath
