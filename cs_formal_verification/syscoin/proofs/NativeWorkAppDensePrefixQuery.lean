import NativeWorkAppDensePrefixFold

/-!
The two query nonce words start at 9452. Recover the preceding
outside draw, six value words and pre-work seed from the proof.
Expose the exact later input and verified output separately.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixQuery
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
local notation "dec6" => Host.Tower.decode
def outside (v : View) (e xs : Words) :=
  work (absorb (foldKey v e xs) xs 9316 128) xs 9444

def querySeed (v : View) (e xs : Words) :=
  absorb (outside v e xs) xs 9446 6

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem before (h : Verified v e ref tape calls reads actions u s) :
    s.opening.cap = chunk tape 9316 128 ∧
    s.opening.outside = List.ofFn (outside v e tape) ∧
    s.opening.data = chunk tape 9446 6 ∧ AtCut tape 9452 (querySeed v e tape) s.opening.s := by
  obtain ⟨cap,t⟩ := DensePrefixRead.frame (DensePrefixFold.folded h).2.2 h.receipt.header
  obtain ⟨words,w⟩ := DensePrefixRead.draw t h.receipt.outside
  obtain ⟨val,a⟩ := DensePrefixRead.frame w h.receipt.value
  exact ⟨cap,words,val,a⟩

theorem checked (h : Verified v e ref tape calls reads actions u s) :
    9454 ≤ tape.length ∧ s.opening.x.c.tape = tape.drop 9454 ∧
    Blocks.Concrete.HashRead.passes (work (querySeed v e tape) tape 9452 0) 21 = true ∧
    (s.opening.raw,s.opening.x.seed) =
      Gkr.draw Blake.hashes (work (querySeed v e tape) tape 9452) 31 := by
  obtain ⟨seed,words⟩ := (before h).2.2.2
  obtain ⟨lo,hi,rest,a,b,_,_,_,pass,draw⟩ := DenseWhir.work_step h.receipt.query
  have xs := words.symm.trans a
  have len := congrArg List.length xs
  rw [List.length_drop,List.length_cons,List.length_cons] at len
  have eq : work (querySeed v e tape) tape 9452 =
      Statement.workSeed s.opening.s.seed lo hi := by
    rw [work,chunk,xs,← seed]
    rfl
  have suffix : tape.drop 9454 = rest := by
    rw [show 9454 = 9452+2 by rfl,← List.drop_drop,xs]
    rfl
  rw [eq,suffix]
  exact ⟨by omega,b,pass,draw⟩
#print axioms before
#print axioms checked

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixQuery
