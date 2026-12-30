import NativeWorkAppDensePrefixRead

/-!
Use the accepted reader's own front, batch and quadratic steps.
The fold updates the call log after the gate. Its seed and unread
words still come from the gate, including for independent submissions.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixFold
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
local notation "dec6" => Host.Tower.decode
def batch (v : View) (e xs : Words) := work (recover v e xs).seed xs 9294

def preFold (v : View) (e xs : Words) := absorb (batch v e xs) xs 9296 18

def foldKey (v : View) (e xs : Words) := work (preFold v e xs) xs 9314

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem batch_at (h : Verified v e ref tape calls reads actions u s) :
    s.batchSeed = batch v e tape ∧ AtCut tape 9296 (batch v e tape) s.f.s := by
  have cut : AtCut tape 9294 (recover v e tape).seed
      (DenseBatch.before v e s.lo s.hi s.gkr) := by
    rw [DensePrefixProject.reconstruct h.front]
    exact ⟨rfl,(DenseGkr.checked_prefix (DenseWhir.from_prefix h.front)).2.2.1⟩
  have next := (DensePrefixRead.draw cut h.batch.read).2
  exact ⟨h.batch.result.symm.trans next.1,next⟩

theorem fold_at {f g : Fold} {r : Elem} {d : Seed}
    (cut : AtCut tape 9296 d f.s)
    (ok : DenseWhir.foldOne 7 (f,[]) = some (g,[r])) :
    AtCut tape 9316 (work (absorb d tape 9296 18) tape 9314) g.s := by
  unfold DenseWhir.foldOne at ok
  cases shape : f.z with
  | nil => simp only [shape] at ok; contradiction
  | cons z zs =>
    simp only [shape,DenseWhir.quadratic,Bind.bind,pure,Option.bind_eq_some_iff,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨⟨a,b,c⟩,⟨_,_,⟨xs,t⟩,com,_,_,⟨raw,x⟩,read,rfl,_,_⟩,rfl,_⟩ := ok
    exact (DensePrefixRead.draw (DensePrefixRead.frame cut com).2 read).2

theorem folded (h : Verified v e ref tape calls reads actions u s) :
    s.words = chunk tape 9296 18 ∧ s.foldSeed = foldKey v e tape ∧
      AtCut tape 9316 (foldKey v e tape) s.next.s := by
  obtain ⟨_,cut⟩ := batch_at h
  obtain ⟨j,k,com,read,seed⟩ := h.draw.replay
  obtain ⟨words,next⟩ := DensePrefixRead.frame cut com
  exact ⟨words,seed.symm.trans (DensePrefixRead.draw next read).2.1,fold_at cut h.fold⟩
#print axioms batch_at
#print axioms fold_at
#print axioms folded

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixFold
