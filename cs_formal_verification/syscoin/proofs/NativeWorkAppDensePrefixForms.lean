import NativeWorkAppDensePrefixCuts

/-!
Comparison polynomials on submitted proof prefixes. The reference jobs
are a separate argument. Only the layer fields enter the batch gap.
The first fold starts with scale one and no accumulated terms.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixForms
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
open Polynomial
open scoped Classical
attribute [local irreducible] DenseBatch.mix DenseBaseEval.table DenseQuadratic.line
attribute [local irreducible] DenseWhir.begin? DenseWhir.fresh DenseAffineBase.discrepancy
local notation "dec6" => Host.Tower.decode
noncomputable section

def initial (jobs : Masks.Jobs) (v : View) (e xs : Words) :=
  DenseBatch.gap jobs ⟨recover v e xs,⟨0,[],[],0,[],[]⟩⟩

def quadratic (jobs : Masks.Jobs) (v : View) (e xs : Words) :=
  let point := (recover v e xs).point
  let t := DenseBatch.mix jobs (dec6 (gamma (DensePrefixFold.batch v e xs)))
  DenseQuadratic.proposed (chunk xs 9296 18) -
    DenseQuadratic.line t (point.tail.map dec6) (dec6 (point.headD Ext.zero)) (dec6 Ext.one)

def affine (jobs : Masks.Jobs) (v : View) (e xs : Words) :=
  let a := gamma (foldKey v e xs)
  let t := DenseBaseEval.table jobs (gamma (DensePrefixFold.batch v e xs)) a
  C ((quadratic jobs v e xs).eval (dec6 a)) +
    C (DenseAffineBase.discrepancy t (List.ofFn (outside v e xs)) (chunk xs 9446 6)) * X

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem first (h : Verified v e ref tape calls reads actions u s) (jobs : Masks.Jobs) :
    initial jobs v e (tape.take 9294) = DenseBatch.gap jobs s.gkr := by
  rw [initial,DensePrefixCuts.layer v e tape (le_refl _),DensePrefixProject.reconstruct h.front]
  rfl

theorem second (h : Verified v e ref tape calls reads actions u s) (jobs : Masks.Jobs)
    {n : Nat} (wide : 9314 ≤ n) :
    quadratic jobs v e (tape.take n) = DenseFirstRound.quadratic s jobs := by
  have pt := h.batch.point.symm.trans h.draw.shape
  obtain ⟨one,empty,_⟩ := h.batch.init
  unfold quadratic DenseFirstRound.quadratic DenseFirstRound.mixed
  rw [DensePrefixCuts.layer v e tape (by omega),DensePrefixProject.reconstruct h.front,
    DensePrefixCuts.previous v e tape (by omega),← (DensePrefixFold.batch_at h).1,
    DensePrefixRead.restrict_chunk tape wide,← (DensePrefixFold.folded h).1,
    DenseQuadratic.delta,DenseQuadratic.honest,pt,one,empty,DenseQuadratic.lines,add_zero]
  rfl

theorem third (h : Verified v e ref tape calls reads actions u s) (jobs : Masks.Jobs) :
    affine jobs v e (tape.take 9452) = DenseBaseLoss.line s jobs := by
  obtain ⟨_,oo,val,_⟩ := DensePrefixQuery.before h
  unfold affine DenseBaseLoss.line DenseFirstRound.atFold DenseFirstRound.outside
    DenseFirstRound.targetTable
  rw [DensePrefixCuts.alpha v e tape (by decide),← (DensePrefixFold.folded h).2.1,
    DensePrefixCuts.previous v e tape (by decide),← (DensePrefixFold.batch_at h).1,
    second h jobs (by decide),DensePrefixCuts.point v e tape (by decide),← oo,
    DensePrefixRead.restrict_chunk tape (i := 9446) (n := 6) (by decide),← val]
#print axioms first
#print axioms second
#print axioms third

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixForms
