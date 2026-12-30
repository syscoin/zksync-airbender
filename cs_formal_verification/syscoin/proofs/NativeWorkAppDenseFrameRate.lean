import NativeWorkAppDenseFramePause

/-!
Count on the original table population with the worker controls and
submitted request fixed. Conditioning stops at the last query block.
The correction reply is tested separately and is never a membership
requirement of the denominator.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameRate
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
open DenseControl (expose)
attribute [local irreducible] DenseControl.expose DenseControl.bill DenseFrameFits.Same
attribute [local irreducible] DenseDriver.drive ObservationWire.decode DenseWinners.IsWinner
attribute [local irreducible] DensePrefixEvents.selected DensePrefixEvents.residual
open DenseExposure (seen Cell)
open DenseDomain (oracle domain)
open DenseControl (controls)
open DenseFrameJoined (Reproduces required)
open scoped Classical
open Finset
attribute [local irreducible] Fintype.card DenseExposure.seen DenseDomain.domain
attribute [local irreducible] DenseFrameJoined.required DenseFrameJoined.Reproduces
open DenseSixCells (cells extra)
attribute [local irreducible] DenseFrameJournal.run DenseLinks.links DenseJournal.tables
attribute [local irreducible] DenseSixCells.cells DenseSixCells.extra DensePrefixSets.atQuery
local notation "dec6" => Host.Tower.decode
noncomputable section

def matching (m : Nat) (js : List Job) (os : List Observation) (k : Words) (H : Oracle) :=
  DenseJournal.tables m (DenseFrameJournal.run js os k 31) H

def samples (G : Oracle) (k : Words) := DenseSixCells.value G (path G k 31)

def counted (m : Nat) (js : List Job) (os : List Observation) (k : Words) (H : Oracle)
    (bad : Finset (List Nat)) :=
  (matching m js os k H).filter fun f => samples (oracle f) k ∈ bad

variable {m : Nat} {js : List Job} {os : List Observation} {k : Words} {H : Oracle}

theorem test (f : Blocks.Table m) :
    f ∈ matching m js os k H ↔ expose js os (oracle f) = expose js os H ∧
      ∀ i < 31, block (oracle f) k i = block H k i := by
  rw [matching,DenseJournal.tables,mem_filter,and_iff_right (mem_univ _),
    DenseFramePause.equivalence,DenseFrameFits.iff_blocks]

theorem live (m : Nat) (js : List Job) (os : List Observation) (H : Oracle)
    (len : k.length = 10) : 0 < (matching m js os k H).card := by
  have eq := DenseJournal.mass (DenseFrameJournal.checked js os len m 31) H
  have total : 0 < Fintype.card (Blocks.Table m) := by
    rw [DenseDomain.total]; positivity
  rw [← eq] at total
  exact Nat.pos_of_mul_pos_right total

theorem path_eq {f : Blocks.Table m} (yes : f ∈ matching m js os k H) :
    path (oracle f) k 31 = path H k 31 := by
  have eq := ((test f).mp yes).2 30 (by decide)
  rw [block,block] at eq
  conv_lhs => rw [path,eq]
  conv_rhs => rw [path]

theorem price (m : Nat) (js : List Job) (os : List Observation) (H : Oracle)
    (len : k.length = 10) (new : path H k 31 ∉ DenseLinks.links H k 30)
    (bad : Finset (List Nat)) :
    (counted m js os k H bad).card * 2^192 ≤ bad.card * (matching m js os k H).card := by
  have eq : counted m js os k H bad = (matching m js os k H).filter
      (fun f => DenseSixCells.value (oracle f) (path H k 31) ∈ bad) := by
    ext f
    simp only [counted,mem_filter]
    exact and_congr_right fun yes => by rw [samples,path_eq yes]
  rw [eq]
  have bound := DenseSixCells.multiple (DenseFrameJournal.checked js os len m 31) H
    (k := path H k 31) (by rw [DenseFramePause.length]; omega) bad
  rw [DenseFramePause.fresh js os H len new,show (2^32 : Nat)^6 = 2^192 by decide] at bound
  exact bound
#print axioms test
#print axioms live
#print axioms path_eq
#print axioms price

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameRate
