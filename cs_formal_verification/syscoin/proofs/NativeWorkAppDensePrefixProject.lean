import NativeWorkAppDensePrefixOnly

/-!
A successful GKR front determines the reconstructed layer. The
projection reads 9,294 proof words and no auxiliary stream.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixProject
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
open DenseGkr (Cursor)
attribute [local irreducible] DenseGkr.plan DenseWhir.front Gkr.draw Gkr.step
attribute [local irreducible] DenseGkr.splitPair DenseGkr.validRound DenseGkr.start
open DensePrefixOnly (recover width run single)
attribute [local irreducible] DenseGkr.runLayer DensePrefixOnly.layer
local notation "dec6" => Host.Tower.decode
def size : List DenseGkr.Kind → Nat
  | [] => 0
  | k::ks => width k + size ks

theorem total : size DenseGkr.plan = 8964 := by
  unfold DenseGkr.plan
  decide +kernel

theorem all {h : Hashes} {a b : DenseGkr.State} {ks : List DenseGkr.Kind}
    (ok : ks.foldlM (DenseGkr.runLayer h) a = some b) :
    run h ks a.layer (a.rest.tape.take (size ks)) = b.layer := by
  induction ks generalizing a with
  | nil =>
    have eq : some a = some b := ok
    cases eq
    rfl
  | cons k ks ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨u,left,right⟩ := ok
    have suffix : u.rest.tape = a.rest.tape.drop (width k) := (DenseGkr.layer_width left).2.1
    have rest := ih right
    rw [suffix] at rest
    rw [run,size,List.take_take,Nat.min_eq_left (Nat.le_add_right _ _),single left,
      List.drop_take,Nat.add_sub_cancel_left,rest]

variable {v : View} {e ref tape calls reads actions : Words} {g : DenseGkr.State}

theorem reconstruct (ok : DenseWhir.front v e ref tape calls reads actions = some g) :
    recover v e tape = g.layer := by
  have checked := DenseWhir.from_prefix ok
  simp only [DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at checked
  obtain ⟨x,begun,path⟩ := checked
  obtain ⟨lo,hi,_,low,high,frame,_,init,_,suffix,_⟩ := DenseGkr.checked_front begun
  have h := all path
  rw [total,init,suffix] at h
  unfold recover
  simp only [List.getElem?_take,show 136 < 9294 by decide,show 137 < 9294 by decide,
    ↓reduceIte,low,high,Option.getD_some,List.drop_take,List.take_take,
    show min 192 (9294 - 138) = 192 by decide,frame]
  exact h

theorem local_to_prefix (v : View) (e : Words) {x y : Words}
    (eq : x.take 9294 = y.take 9294) : recover v e x = recover v e y := by
  unfold recover
  rw [eq]
#print axioms total
#print axioms all
#print axioms reconstruct
#print axioms local_to_prefix

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixProject
