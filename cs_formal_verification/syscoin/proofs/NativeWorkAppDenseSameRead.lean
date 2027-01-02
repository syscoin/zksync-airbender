import NativeWorkAppDenseGenIssued

/-!
Compare successful reads on the same proof with arbitrary auxiliary
logs. The checks are required in both executions. No claim of
acceptance follows from the retained fields alone.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSameRead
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
open DenseWhir (Fold)
open DenseBaseError (Receipt Recorded)
open DenseBoundary (base)
open DenseBatch (gamma)
attribute [local irreducible] DenseWhir.gate DenseWhir.commit DenseWhir.fresh
attribute [local irreducible] DenseWhir.ordered DenseWhir.update DenseWhir.quadratic
attribute [local irreducible] Gkr.draw DenseWhir.field DenseWhir.record DenseWhir.advance
local notation "dec6" => Host.Tower.decode
def Same (s t : DenseWhir.State) := s.seed = t.seed ∧ s.c.tape = t.c.tape

def Alike (f g : Fold) := Same f.s g.s ∧ f = {g with s := f.s}

variable {s t x y : DenseWhir.State} {n m : Nat} {b : Bool} {a d : Words}

theorem commit (eq : Same s t) (u : DenseWhir.commit s n b = some (a,x))
    (v : DenseWhir.commit t n b = some (d,y)) : a = d ∧ Same x y := by
  obtain ⟨w,_,_,seed,tail,_⟩ := DenseWhir.commit_words u
  obtain ⟨w',_,_,seed',tail',_⟩ := DenseWhir.commit_words v
  simp only [Same,seed,seed',w,w',tail,tail',eq.1,eq.2,and_self]

theorem gate (eq : Same s t) (u : DenseWhir.gate s n m = some (a,x))
    (v : DenseWhir.gate t n m = some (d,y)) : a = d ∧ Same x y := by
  obtain ⟨lo,hi,z,tape,tail,_,_,_,_,draw⟩ := DenseWhir.work_step u
  obtain ⟨lo',hi',z',tape',tail',_,_,_,_,draw'⟩ := DenseWhir.work_step v
  have e := tape.symm.trans (eq.2.trans tape')
  obtain ⟨rfl,rest⟩ := List.cons.inj e
  obtain ⟨rfl,rfl⟩ := List.cons.inj rest
  rw [eq.1] at draw
  obtain ⟨raw,seed⟩ := Prod.mk.inj (draw.trans draw'.symm)
  exact ⟨raw,seed,tail.trans tail'.symm⟩

theorem fresh {r q : Elem} (eq : Same s t) (u : DenseWhir.fresh s = some (r,x))
    (v : DenseWhir.fresh t = some (q,y)) : r = q := by
  simp only [DenseWhir.fresh,guard,pure,Bind.bind,Option.bind_eq_some_iff] at u v
  obtain ⟨_,_,last⟩ := u
  obtain ⟨_,_,last'⟩ := v
  have left := (Prod.mk.inj (Option.some.inj last)).1
  have right := (Prod.mk.inj (Option.some.inj last')).1
  rw [eq.1] at left
  exact left.symm.trans right
#print axioms commit
#print axioms gate
#print axioms fresh

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSameRead
