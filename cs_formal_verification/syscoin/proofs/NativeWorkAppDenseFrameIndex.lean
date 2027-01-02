import NativeWorkAppDensePrefixReport
import NativeWorkAppDenseGates

/-!
Work ordinals through the first correction. Count history entries
and read positions separately. The correction draw does not allocate
a new work entry.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameIndex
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
def Index (s : DenseWhir.State) (n pos prior : Nat) :=
  s.history.length = n ∧ s.c.pos = pos ∧ s.c.prior = prior

variable {x y : DenseWhir.State} {n i j bits blocks size : Nat} {raw : Words} {b : Bool}

theorem gate (idx : Index x n i j) (step : DenseWhir.gate x bits blocks = some (raw,y)) :
    Index y (n+1) (i+2) (j+1+blocks) := by
  obtain ⟨_,_,_,_,_,pos,count,history,_⟩ := DenseWhir.work_step step
  simp only [Index,pos,count,history,List.length_cons,idx.1,idx.2.1,idx.2.2,and_self]

theorem commit (idx : Index x n i j) (step : DenseWhir.commit x size b = some (raw,y)) :
    Index y n (i+size) j := by
  obtain ⟨_,_,_,_,_,pos,count,_,_,history⟩ := DenseWhir.commit_words step
  simp only [Index,pos,count,history,idx.1,idx.2.1,idx.2.2,and_self]

theorem fold {f g : Fold} {a : Elem} (idx : Index f.s n i j)
    (step : DenseWhir.foldOne bits (f,[]) = some (g,[a])) :
    Index g.s (n+1) (i+18+2) (j+1+1) := by
  unfold DenseWhir.foldOne at step
  cases shape : f.z with
  | nil => simp only [shape] at step; contradiction
  | cons z zs =>
    simp only [shape,DenseWhir.quadratic,Bind.bind,pure,Option.bind_eq_some_iff,
      Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨⟨l,r,c⟩,⟨_,_,⟨xs,t⟩,com,_,_,⟨ws,d⟩,read,rfl,_,_⟩,rfl,_⟩ := step
    have checked := gate (commit idx com) read
    exact checked

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem before (h : Verified v e ref tape calls reads actions u s) :
    Index s.opening.s 4 9452 56 := by
  have first : Index (DenseBatch.before v e s.lo s.hi s.gkr) 1 9294 50 :=
    ⟨rfl,h.batch.pos,h.batch.prior⟩
  have f := gate first h.batch.read
  have p := fold f h.fold
  exact commit (gate (commit p h.receipt.header) h.receipt.outside) h.receipt.value

theorem after (h : Verified v e ref tape calls reads actions u s) :
    Index s.opening.x 5 9454 88 :=
  gate (before h) h.receipt.query
#print axioms gate
#print axioms commit
#print axioms fold
#print axioms before
#print axioms after

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFrameIndex
