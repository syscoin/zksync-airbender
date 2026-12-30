import NativeWorkAppDenseDrawJoin
import NativeWorkAppDenseMixProjection

/-!
Recover the complete ten-word answers in the captured prefix without
losing duplicates. Partial work probes and the 24 eight-word draws
have distinct roles. Previous attempts are a separate input.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawLedger
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete


noncomputable section
open DenseWorkers (Job)
open DenseDrawOrder (Advances stamp)
open DenseCharges (longKey chosen)
open DensePrior (Log)
open DenseDrawClock (expand checked)
open DenseDrawReceipt (tick)
variable {js : List Job} {job : Job} {ds : Advances} {pre post : List DenseMixTrace.Row}
variable {ts : List Nat} {os : List Observation} {n : Nat} {ws : Words}
attribute [local irreducible] DenseMix.boot DenseMix.run

def ten (xs : Log) := (xs.filterMap longKey).filter fun k => k.length == 10

theorem separate (js : List Job) (rows : List DenseMixTrace.Row) (t : Nat)
    (sizes : ∀ a ∈ stamp t rows, DenseDrawWire.sized a) :
    ten (rows.flatMap (DenseMixTrace.bill js)) =
      ten ((rows.flatMap DenseMixTrace.events).flatMap (DenseControl.bill js)) := by
  have cat (xs ys : Log) : ten (xs ++ ys) = ten xs ++ ten ys := by
    simp only [ten,List.filterMap_append,List.filter_append]
  induction rows generalizing t with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | regular k =>
      have len : k.length = 8 := (sizes _ List.mem_cons_self).2
      have tail := ih t (fun _ h => sizes _ (List.mem_cons_of_mem _ h))
      have none : ten [.full k (concrete k)] = [] := by simp [ten,longKey,len]
      rw [List.flatMap_cons,DenseMixTrace.bill,cat,none,List.nil_append,tail,
        List.flatMap_cons,DenseMixTrace.events,List.nil_append]
    | worker o =>
      rw [List.flatMap_cons,DenseMixTrace.bill,cat,ih (t+1) sizes,List.flatMap_cons,
        DenseMixTrace.events,List.singleton_append,List.flatMap_cons,cat]

theorem full (cut : DenseMixCut.Fifth js pre job)
    (sizes : ∀ a ∈ stamp 0 pre, DenseDrawWire.sized a) :
    ten (pre.flatMap (DenseMixTrace.bill js)) = (js.take 4).map DenseCharges.chosen := by
  rw [separate js pre 0 sizes,ten,cut.front.full]
  apply List.filter_eq_self.mpr
  intro k hk
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
  simp [DenseCharges.chosen,DenseDispatch.key]

theorem ordinary (sizes : ∀ a ∈ ds, DenseDrawWire.sized a) :
    DenseEightKeys.keys (DenseDrawOrder.charges ds) = ds.map Prod.snd := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    have len : a.2.length = 8 := (sizes _ List.mem_cons_self).2
    have tail := ih (fun _ h => sizes _ (List.mem_cons_of_mem _ h))
    simp only [DenseEightKeys.keys,DenseEightLog.keep,DenseDrawOrder.charges] at tail ⊢
    rw [List.map_cons,List.filter_cons_of_pos (by simp [DenseDriver.partialKey,len]),List.map_cons,
      tail,List.map_cons]
    rfl


theorem occurrence (prior : Log) (k : Words)
    (cut : DenseMixCut.Fifth js pre job)
    (sizes : ∀ a ∈ stamp 0 pre, DenseDrawWire.sized a) :
    (ten (prior ++ pre.flatMap (DenseMixTrace.bill js))).count k =
      (ten prior).count k + ((js.take 4).map DenseCharges.chosen).count k := by
  rw [← full cut sizes,ten,List.filterMap_append,List.filter_append,List.count_append]
  rfl

theorem sizes (checkedRows : DenseDrawWire.read 77 ws = some ds)
    (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts)
    (mix : DenseDrawOrder.decode os ds = some (pre ++ post))
    (clk : ds.map Prod.fst = expand ts)
    (cut : DenseMixCut.Fifth js pre job) :
    ∀ a ∈ stamp 0 pre, DenseDrawWire.sized a := by
  rw [(DenseDrawJoin.visible ok mix clk cut).1]
  intro a ha
  exact (DenseDrawWire.decoded checkedRows).2.1 a (List.mem_of_mem_take ha)

theorem stopped {m fuel : Nat} {p : DenseMix.Policy m}
    (checkedRows : DenseDrawWire.read 77 ws = some ds)
    (ok : checked (os.foldl DenseDrawClock.step {}) n = some ts)
    (mix : DenseDrawOrder.decode os ds = some (pre ++ post))
    (clk : ds.map Prod.fst = expand ts)
    (cut : DenseMixCut.Fifth js pre job)
    (fit : DenseMixTrace.posted p js pre DenseMix.boot)
    (cap : tick ts 8 + 24 ≤ fuel) :
    let y := DenseMix.run p fuel DenseMix.boot concrete
    y.value.records = pre.flatMap DenseMixTrace.events ∧
      ten y.log = (js.take 4).map DenseCharges.chosen ∧
      DenseEightKeys.keys y.log = (ds.take 24).map Prod.snd ∧
      (y.log.filterMap DenseCharges.shortKey).length =
        (DenseWorkers.tickets 0 y.value.records).length := by
  obtain ⟨key,len⟩ := DenseDrawJoin.visible ok mix clk cut
  obtain ⟨_,_,records,other,cost⟩ := DenseMixCut.align cut fit (len.trans_le cap)
  have valid := sizes checkedRows ok mix clk cut
  refine ⟨records,?_,?_,?_⟩
  · rw [cost,full cut valid]
  · rw [DenseMixProjection.exact_keys,other,← DenseDrawOrder.ledger 0 pre,ordinary valid,key]
  · rw [cost,records]
    have eq (rows : List DenseMixTrace.Row) :
        ((rows.flatMap (DenseMixTrace.bill js)).filterMap DenseCharges.shortKey) =
        (((rows.flatMap DenseMixTrace.events).flatMap (DenseControl.bill js)).filterMap DenseCharges.shortKey) := by
      induction rows with
      | nil => rfl
      | cons r rs ih =>
        cases r with
        | regular k =>
          simp only [List.flatMap_cons,DenseMixTrace.bill,DenseMixTrace.events,List.nil_append,
            List.singleton_append,List.filterMap_cons,DenseCharges.shortKey]
          exact ih
        | worker o =>
          rw [List.flatMap_cons,DenseMixTrace.bill,List.filterMap_append,ih,
            List.flatMap_cons,DenseMixTrace.events,List.singleton_append,List.flatMap_cons,
            List.filterMap_append]
    rw [eq,cut.front.short]

#print axioms separate
#print axioms full
#print axioms ordinary
#print axioms occurrence
#print axioms sizes
#print axioms stopped

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawLedger
