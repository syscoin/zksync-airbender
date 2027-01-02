import NativeWorkAppDenseSameEnd

/-!
Project a successful one-block work check or commitment directly from
the submitted words. Offsets count words from the beginning of the
component. Total functions use defaults only off the checked path.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixRead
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
local notation "dec6" => Host.Tower.decode
def chunk (xs : Words) (i n : Nat) := (xs.drop i).take n

def absorb (d : Seed) (xs : Words) (i n : Nat) :=
  Blake.hashes.chain d (chunk xs i n)

def work (d : Seed) (xs : Words) (i : Nat) :=
  let ys := chunk xs i 2
  Statement.workSeed d (ys[0]?.getD 0) (ys[1]?.getD 0)

def AtCut (xs : Words) (i : Nat) (d : Seed) (s : DenseWhir.State) :=
  s.seed = d ∧ s.c.tape = xs.drop i

variable {xs raw : Words} {i n k : Nat} {d : Seed} {b : Bool}
    {s t : DenseWhir.State}

theorem frame (ok : AtCut xs i d s) (h : DenseWhir.commit s n b = some (raw,t)) :
    raw = chunk xs i n ∧ AtCut xs (i+n) (absorb d xs i n) t := by
  obtain ⟨w,_,_,seed,tail,_⟩ := DenseWhir.commit_words h
  simp only [AtCut,w,seed,tail,ok.1,ok.2,absorb,chunk,List.drop_drop,and_self]

theorem draw (ok : AtCut xs i d s) (h : DenseWhir.gate s k 1 = some (raw,t)) :
    raw = List.ofFn (work d xs i) ∧ AtCut xs (i+2) (work d xs i) t := by
  obtain ⟨a,c,ys,tape,tail,_,_,_,_,eq⟩ := DenseWhir.work_step h
  simp only [Gkr.draw,↓reduceIte,List.append_nil,Prod.mk.injEq] at eq
  have key : work d xs i = Statement.workSeed s.seed a c := by
    rw [work,chunk,← ok.2,tape,← ok.1]
    rfl
  rw [key,AtCut,← List.drop_drop,← ok.2,tape]
  exact ⟨eq.1,eq.2,tail⟩

theorem restrict_chunk (xs : Words) (h : i+n ≤ k) :
    chunk (xs.take k) i n = chunk xs i n := by
  rw [chunk,chunk,List.drop_take,List.take_take,Nat.min_eq_left (by omega)]

theorem restrict_work (xs : Words) (d : Seed) (h : i+2 ≤ k) :
    work d (xs.take k) i = work d xs i := by
  rw [work,restrict_chunk xs h]
  rfl

theorem restrict_absorb (xs : Words) (d : Seed) (h : i+n ≤ k) :
    absorb d (xs.take k) i n = absorb d xs i n := by
  rw [absorb,restrict_chunk xs h]
  rfl
#print axioms frame
#print axioms draw
#print axioms restrict_chunk
#print axioms restrict_work
#print axioms restrict_absorb

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixRead
