import NativeWorkAppDenseSixCells

/-!
At a reached base checkpoint, the verified continuation adds one
full read. Relate the six words used by the packet to positions zero
through five of the ordinary reply. Keep the emitted bytes unchanged
and distinguish the additional visits of the recompute caller.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAnswerCut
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
open DenseBeforeFresh (Stage pause)
open DenseDispatch (Oracle)
open DenseContest (Policy)
open DensePaths (Leaves)
open DenseDriver (Result)
open DenseSqueeze (Packet)
open DenseJournal (nextCall)
attribute [local irreducible] DenseWhir.ordered DenseDepot.build DenseCheckpoint.query
attribute [local irreducible] DenseBaseCall.run DenseBeforeFresh.pause DenseRevisit.rebuild
attribute [local irreducible] Host.Tower.decode DensePruning.emit
local notation "dec6" => Host.Tower.decode
def issued (o : DenseBaseCall.Output) := o.prior.response.bind DenseSqueeze.Response.output

def reply (H : Oracle) (n : Nat) (raw : Words) (last : Seed) : Packet :=
  ⟨n,raw,last,(DenseJournal.read (List.ofFn last) H).value⟩

theorem draw (H : Oracle) (n : Nat) (raw : Words) (last : Seed) :
    dec6 (reply H n raw last).delta =
      Native.point (DenseSixCells.value H (List.ofFn last)) := by
  let k := List.ofFn last
  let d := (DenseJournal.read k H).value
  have eq : d.get = H k := DenseCascade.lanes H k
  have lane : NativeSampler.words (Gkr.Local.firstSix d) = DenseSixCells.value H k := by
    unfold NativeSampler.words Gkr.Local.firstSix DenseSixCells.value
    rw [eq]
    rfl
  change dec6 (Ext.get ((List.ofFn d).map reduceRaw) 0) = Native.point (DenseSixCells.value H k)
  rw [Gkr.Local.decode_draw,← lane]
  rfl

variable {v : View} {e : Words} {a : Policy} {j : Masks.Job} {f : Leaves} {m : Nat}
  {H G : Oracle} {n : Nat} {raw : Words} {last : Seed} {p : DenseOutside.Output} {w : Result}

theorem sent (ready : (pause f a j v e H).value.query = .ready p w n raw last) :
    let b := pause f a j v e H
    let r := DenseBaseCall.run f a j v e H
    let k := List.ofFn last
    issued r.value = some (reply H n raw last) ∧
      r.log = b.log ++ [.full k (H k)] ∧
      r.value.prior.words = p.words ++ [DenseDispatch.low n,DenseDispatch.high n] ∧
      r.value.payload = DensePruning.emit (DenseWhir.ordered DenseBoundary.base raw)
        ((DenseWhir.ordered DenseBoundary.base raw).map (DenseRetrieval.get f b.value.image)) [] := by
  dsimp only
  rw [DenseBeforeFresh.factor]
  simp only [nextCall,DenseBeforeFresh.finish,ready]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem same (width : ∀ i, (f i).length = 64)
    (room : v.tops.length + e.length + 128 ≤ m+10) (space : 192 ≤ m+10)
    (ready : (pause f a j v e H).value.query = .ready p w n raw last)
    (fits : DenseDriver.Fits G (pause f a j v e H).log) :
    let u := DenseBaseCall.run f a j v e H
    let z := DenseBaseCall.run f a j v e G
    let k := List.ofFn last
    issued z.value = some (reply G n raw last) ∧
      z.log = (pause f a j v e H).log ++ [.full k (G k)] ∧
      u.value.payload = z.value.payload ∧
      DenseBaseCall.transmitted u.value = DenseBaseCall.transmitted z.value ∧
      (DenseRevisit.rebuild f a j v e G).value = z.value := by
  obtain ⟨eq,_,_,_,wire⟩ := DenseBeforeFresh.agreement width room space a j H G fits
  obtain ⟨ret,log,_,data⟩ := sent (f := f) (a := a) (j := j) (v := v) (e := e) (H := G)
    (by rw [eq,ready])
  rw [eq] at log data
  exact ⟨ret,log,(sent ready).2.2.2.trans data.symm,wire,(DenseRevisit.extra ..).1⟩

theorem payload (width : ∀ i, (f i).length = 64)
    (ready : (pause f a j v e H).value.query = .ready p w n raw last) :
    let r := DenseBaseCall.run f a j v e H
    ∃ xs, r.value.payload = some xs ∧
      xs.length = DenseTapeCut.count DenseBoundary.base
        (DenseWhir.ordered DenseBoundary.base raw) [] ∧
      DenseBaseCall.transmitted r.value =
        p.words ++ [DenseDispatch.low n,DenseDispatch.high n] ++ xs := by
  have found := sent ready
  have size := DenseBaseReady.caller width H a j v e
  dsimp only at size
  unfold issued at found
  rw [found.1] at size
  obtain ⟨xs,exists',len,wire⟩ := size
  refine ⟨xs,exists',?_,wire.trans (by rw [found.2.2.1])⟩
  rw [len,DenseTapeCut.count,DenseTapeCut.base,DenseShuffle.slot_count]
  rfl

#print axioms draw
#print axioms sent
#print axioms same
#print axioms payload

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAnswerCut
