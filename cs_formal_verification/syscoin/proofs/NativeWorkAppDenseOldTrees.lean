import NativeWorkAppDenseOldWins

/-!
Exclude tree and draw inputs by their exact widths. The only
possible ten-word work winner in the initial GKR caller comes
from the serial lookup.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOldTrees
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
open DenseDispatch (Oracle concrete)
open DenseJournal (Call Checked nextCall)
open DenseEightKeys (keys)
open DenseDomain (oracle)
open DenseEightLog (keep)
open Finset
open scoped Classical
attribute [local irreducible] Fintype.card DenseDomain.domain DenseExposure.seen
open DenseDriver (Exposure partialKey)
open DensePrior (Log)
open DenseDispatch (key)
open DenseJournal (search)
open DenseSerial (EndAt)
open DenseSerial.Run (prefixOf ending)
open NativeWorkSchedule (limit)
open DensePaths (Leaves)
open DenseBranches (node forest)
open DenseVectors (Col)
attribute [local irreducible] DenseStages.stage
open DenseOldWins (Bound)
open DenseProposal (produce)
open DenseBaseComplete (view)
open DenseSerialFFT (columns)
open DenseAffineBase (leaves)
local notation "dec6" => Host.Tower.decode
theorem draw (s : Seed) (n : Nat) : Bound 0 (DenseCascade.draw s n) := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => rw [DenseCascade.draw]; exact DenseOldWins.fixed _ _
  | one => rw [DenseCascade.draw]; exact DenseOldWins.fixed _ _
  | more n _ ih =>
    rw [DenseCascade.draw]
    exact DenseOldWins.bind (DenseOldWins.other _ (by simp)) (fun d =>
      DenseOldWins.bind (ih d) (fun _ => DenseOldWins.fixed 0 _))

theorem hash (k : Words) (length : k.length ≠ 10) :
    Bound 0 (DenseBranches.hash k) :=
  DenseOldWins.bind (DenseOldWins.other k length) (fun _ => DenseOldWins.fixed 0 _)

theorem tree {f : Leaves} (width : ∀ i, (f i).length ≠ 10) (n i : Nat) :
    Bound 0 (node f n i) := by
  induction n generalizing i with
  | zero => rw [node]; exact hash _ (width i)
  | succ n ih =>
    rw [node]
    intro H
    let x := node f n (2*i) H
    let y := node f n (2*i+1) H
    have sum : (x.value.take 8 ++ y.value.take 8).length ≠ 10 := by
      simp [x,y,(DenseBranches.visits f H n (2*i)).1,(DenseBranches.visits f H n (2*i+1)).1]
    exact DenseOldWins.append (ih _ H) (DenseOldWins.append (ih _ H) (hash _ sum H))

theorem trees {f : Leaves} (width : ∀ i, (f i).length ≠ 10) (n : Nat) (xs : List Nat) :
    Bound 0 (forest f n xs) := by
  induction xs with
  | nil => rw [forest]; exact DenseOldWins.fixed _ _
  | cons x xs ih =>
    rw [forest]
    exact DenseOldWins.bind (tree width n x) fun _ =>
      DenseOldWins.bind ih fun _ => DenseOldWins.fixed 0 _

theorem depot {f : Leaves} (width : ∀ i, (f i).length = 64) :
    Bound 0 (DenseDepot.build f) :=
  trees (f := f) (fun i => by rw [width]; decide) 20 (List.range 16)

theorem branches (t : Col) (r : Elem) : Bound 0 (DenseBranches.make t r) :=
  trees (f := DenseStripes.leaf t r) (fun i => by rw [DenseStripes.width]; decide)
    16 (List.range 16)

theorem stages (x y : Nat → Elem) (n : Nat) (l : Layer) :
    Bound 0 (DenseStages.produce x y n l) := by
  induction n generalizing l with
  | zero => rw [DenseStages.produce]; exact DenseOldWins.fixed _ _
  | succ n ih =>
    rw [DenseStages.produce]
    dsimp only
    split
    · exact DenseOldWins.fixed _ _
    · exact DenseOldWins.bind (draw _ 2) fun _ =>
        DenseOldWins.bind (ih _) fun _ => DenseOldWins.fixed 0 _

theorem gkr (j : Masks.Job) (v : View) (e : Words)
    (len : (DenseLookup.header v e).length ≠ 10) :
    Bound 1 (DenseLaunch.gkr j v e) := by
  unfold DenseLaunch.gkr DenseWindow.registered DenseCausal.run
  refine DenseOldWins.bind (n := 0) (m := 1) ?_ (fun _ => DenseOldWins.fixed 0 _)
  refine DenseOldWins.bind (n := 1) (DenseOldWins.other _ len) ?_
  intro s
  unfold DenseCausal.body
  have zero : Bound 1 (DenseLookup.zero s) :=
    DenseOldWins.serial (DenseLookup.initial s) (show 0 ≤ 16 by decide)
  exact DenseOldWins.bind zero fun _ =>
    DenseOldWins.bind (draw _ 2) fun _ =>
    DenseOldWins.bind (draw _ 4) fun _ =>
    DenseOldWins.bind (stages _ _ 20 _) fun _ => DenseOldWins.fixed 0 _
#print axioms draw
#print axioms hash
#print axioms tree
#print axioms trees
#print axioms depot
#print axioms branches
#print axioms stages
#print axioms gkr

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseOldTrees
