import NativeWorkAppDenseOrdinaryEvent

/-!
Restrict the earlier log to eight-word requests. A full entry is
counted every time it is visited. The ten-word worker discipline is
proved before filtering, including rejected and discarded probes.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEightLog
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
attribute [local irreducible] DenseLaunch.gkr DenseConnection.next DenseDepot.build
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseOutside.value
attribute [local irreducible] DenseWhir.update DenseWhir.ordered DenseBaseCall.run
attribute [local irreducible] DenseBranches.make Gkr.draw
attribute [local irreducible] DenseSerialFFT.columns DenseOpening.resume DenseMixing.mix
attribute [local irreducible] DenseWireShift.fromWire DenseWhir.gate DenseWhir.commit DenseWhir.fresh
open DenseDriver (Exposure partialKey)
open DenseJournal (Call)
open DensePrior (Log)
local notation "dec6" => Host.Tower.decode
def keep (xs : Log) := xs.filter fun x => (partialKey x).length == 8

def Valid (n : Nat) (xs : Log) :=
  (∀ k w, Exposure.partialWord k w ∈ xs → k.length = 10) ∧ (keep xs).length ≤ n

def Bound {α : Type} (n : Nat) (q : Call α) := ∀ H, Valid n (q H).log

variable {α β : Type} {m n : Nat} {p : Call α} {q : α → Call β}

theorem append {xs ys : Log} (h : Valid m xs) (g : Valid n ys) :
    Valid (m+n) (xs ++ ys) := by
  constructor
  · intro k w mem
    exact (List.mem_append.mp mem).elim (h.1 k w) (g.1 k w)
  · unfold keep
    rw [List.filter_append,List.length_append]
    exact Nat.add_le_add h.2 g.2

theorem bind (h : Bound m p) (g : ∀ x, Bound n (q x)) :
    Bound (m+n) (nextCall p q) :=
  fun H => append (h H) (g _ H)

theorem fixed (n : Nat) (x : α) : Bound n (DenseJournal.fixed x) := by
  simp [Bound,Valid,keep,DenseJournal.fixed]

theorem roots {xs : Log} (h : DenseDomain.RootsOnly xs) : Valid 0 xs := by
  refine ⟨fun k w mem => h _ mem,?_⟩
  have empty : keep xs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x mem
    obtain ⟨st,eq⟩ := List.mem_filter.mp mem
    have len := h x st
    simp [len] at eq
  simp [empty]

theorem worker (c : DenseDriver.Spec) : Bound 0 (search c) := fun H =>
  roots (DenseDomain.roots_only H (DenseSerial.pick c 0) DenseSerial.Run.fuelBound
    DenseDriver.boot [])

theorem contest (c : DenseDriver.Spec) (a : Policy) : Bound 0 (DenseContest.search c a) :=
  fun H => roots (DenseDomain.roots_only H (DenseContest.force c a) (a.fuel+1)
    (DenseContest.start a) [])

theorem other (k : Words) (length : k.length ≠ 8) : Bound 0 (DenseJournal.read k) := by
  simp [Bound,Valid,keep,DenseJournal.read,partialKey,length]

theorem read (k : Words) : Bound 1 (DenseJournal.read k) := by
  intro H
  constructor
  · simp [DenseJournal.read]
  · exact List.length_filter_le _ _

theorem draw (s : Seed) (n : Nat) : Bound (n-1) (DenseCascade.draw s n) := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => rw [DenseCascade.draw]; exact fixed _ _
  | one => rw [DenseCascade.draw]; exact fixed _ _
  | more n _ ih =>
    rw [DenseCascade.draw]
    have eq : n+2-1 = 1 + ((n+1-1)+0) := by omega
    rw [eq]
    exact bind (read _) (fun d => bind (ih d) (fun _ => fixed _ _))
#print axioms append
#print axioms bind
#print axioms fixed
#print axioms roots
#print axioms worker
#print axioms contest
#print axioms other
#print axioms read
#print axioms draw

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseEightLog
