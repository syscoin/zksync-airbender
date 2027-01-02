import NativeWorkAppDenseEightLog

/-!
The two tree calls never read an eight-word key. Internal hashes
consume two complete digests, including at a repeated subtree.
The GKR prefix contributes at most 24 such calls in this job.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEightTrees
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
open DenseJournal (search nextCall)
open DenseContest (Policy)
open DenseHarvest (answer)
open DenseBeforeFresh (Stage pause)
open DenseProposal (produce blank packet)
open DenseOpening (resume)
open DenseWhir (Fold)
open DenseBatch (gamma)
open DenseHandoff (task dest out)
open DenseBoundary (base)
open DenseAffineBase (leaves)
open DenseSerialFFT (columns)
open DenseBaseComplete (view)
open DenseJobCut (prior bytes)
open DenseVectors (Col)
open scoped Classical
attribute [local irreducible] DenseLaunch.gkr DenseConnection.next
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseOutside.value
attribute [local irreducible] DenseWhir.update DenseWhir.ordered DenseBaseCall.run
attribute [local irreducible] DenseContest.search Gkr.draw
attribute [local irreducible] DenseSerialFFT.columns DenseOpening.resume DenseMixing.mix
attribute [local irreducible] DenseWireShift.fromWire DenseWhir.gate DenseWhir.commit DenseWhir.fresh
open DenseEightLog (Bound)
open DensePaths (Leaves)
open DenseBranches (node forest)
attribute [local irreducible] DenseStages.stage
local notation "dec6" => Host.Tower.decode
theorem hash (k : Words) (length : k.length ≠ 8) :
    Bound 0 (DenseBranches.hash k) :=
  DenseEightLog.bind (DenseEightLog.other k length) (fun _ => DenseEightLog.fixed 0 _)

theorem tree {f : Leaves} (width : ∀ i, (f i).length ≠ 8) (n i : Nat) :
    Bound 0 (node f n i) := by
  induction n generalizing i with
  | zero => rw [node]; exact hash _ (width i)
  | succ n ih =>
    rw [node]
    intro H
    let x := node f n (2*i) H
    let y := node f n (2*i+1) H
    have sum : (x.value.take 8 ++ y.value.take 8).length ≠ 8 := by
      simp [x,y,(DenseBranches.visits f H n (2*i)).1,(DenseBranches.visits f H n (2*i+1)).1]
    exact DenseEightLog.append (ih _ H) (DenseEightLog.append (ih _ H) (hash _ sum H))

theorem trees {f : Leaves} (width : ∀ i, (f i).length ≠ 8) (n : Nat) (xs : List Nat) :
    Bound 0 (forest f n xs) := by
  induction xs with
  | nil => rw [forest]; exact DenseEightLog.fixed _ _
  | cons x xs ih =>
    rw [forest]
    exact DenseEightLog.bind (tree width n x) fun _ =>
      DenseEightLog.bind ih fun _ => DenseEightLog.fixed 0 _

theorem depot {f : Leaves} (width : ∀ i, (f i).length = 64) :
    Bound 0 (DenseDepot.build f) :=
  trees (f := f) (fun i => by rw [width]; decide) 20 (List.range 16)

theorem branches (t : Col) (r : Elem) : Bound 0 (DenseBranches.make t r) :=
  trees (f := DenseStripes.leaf t r) (fun i => by rw [DenseStripes.width]; decide)
    16 (List.range 16)

theorem stages (x y : Nat → Elem) (n : Nat) (l : Layer) :
    Bound n (DenseStages.produce x y n l) := by
  induction n generalizing l with
  | zero => rw [DenseStages.produce]; exact DenseEightLog.fixed _ _
  | succ n ih =>
    rw [DenseStages.produce]
    dsimp only
    split
    · exact DenseEightLog.fixed _ _
    · rw [show n+1 = (2-1) + (n+0) by omega]
      exact DenseEightLog.bind (DenseEightLog.draw _ 2) fun _ =>
        DenseEightLog.bind (ih _) fun _ => DenseEightLog.fixed 0 _

theorem gkr (j : Masks.Job) (v : View) (e : Words)
    (len : (DenseLookup.header v e).length ≠ 8) :
    Bound 24 (DenseLaunch.gkr j v e) := by
  unfold DenseLaunch.gkr DenseWindow.registered DenseCausal.run
  refine DenseEightLog.bind (n := 0) (m := 24) ?_ (fun _ => DenseEightLog.fixed 0 _)
  refine DenseEightLog.bind (n := 24) (DenseEightLog.other _ len) ?_
  intro s
  unfold DenseCausal.body
  have zero : Bound 0 (DenseLookup.zero s) := DenseEightLog.worker (DenseLookup.initial s)
  exact DenseEightLog.bind zero fun _ =>
    DenseEightLog.bind (DenseEightLog.draw _ 2) fun _ =>
    DenseEightLog.bind (DenseEightLog.draw _ 4) fun _ =>
    DenseEightLog.bind (stages _ _ 20 _) fun _ => DenseEightLog.fixed 0 _
#print axioms hash
#print axioms tree
#print axioms trees
#print axioms depot
#print axioms branches
#print axioms stages
#print axioms gkr

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEightTrees
