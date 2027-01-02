import NativeWorkAppDenseWireFlow

/-!
Compare the actual first correction with the reference computation
as polynomials. Expose a specific differing leaf whenever the degree
exceeds one. This does not decide which commitment should be used.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWireBase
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
open DenseBoundary (base)
open DenseReceived (Verified Session)
open DenseBatch (gamma)
open DenseFirstRound (targetTable)
open DenseBaseError (capOf conflict agree)
open DenseWireShift (errorAt)
open Polynomial
attribute [local irreducible] Host.Tower.decode DenseWhir.front DenseWhir.schedule DenseWhir.replay
attribute [local irreducible] DenseWhir.ordered DenseShift.opened
local notation "dec6" => Host.Tower.decode
noncomputable section

def actual (s : Session) (jobs : Masks.Jobs) :=
  DenseWireShift.received (targetTable s jobs) base s.next [gamma s.foldSeed] s.opening

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem size (h : Verified v e ref tape calls reads actions u s) :
    let draws := DenseWhir.ordered base s.opening.raw
    let siblings := (DenseHeightPlan.plan draws []).1
    s.post.s.c.pos = s.opening.x.c.pos + (64*328+8*siblings) ∧
    siblings ≤ 6560 ∧
    s.opening.x.c.tape = DenseWireShift.cut base s.opening ++ s.post.s.c.tape := by
  obtain ⟨len,wire,pos,_⟩ := DenseWireShift.bytes (DenseWireShift.base h.receipt)
  obtain ⟨_,num,_⟩ := DenseBaseError.order h.receipt
  have perm := (DensePaths.queries h.receipt.history).1
  have n := congrArg List.length perm
  rw [List.length_map,num] at n
  rw [len,DenseTapeCut.count,← n,DenseTapeCut.base] at pos
  have bound := DenseHeightPlan.max_count (DenseWhir.ordered base s.opening.raw) []
  rw [← n] at bound
  exact ⟨pos,bound,wire⟩

theorem aligned (h : Verified v e ref tape calls reads actions u s)
    (jobs : Masks.Jobs) (same : agree jobs s.opening) :
    actual s jobs = DenseBaseLoss.line s jobs := by
  obtain ⟨dim,weight,_,_⟩ := DenseReceived.fields h
  have posted := DenseShift.posted h.receipt.history same (targetTable s jobs) s.next
    base [gamma s.foldSeed]
  have eq := DenseAffineBase.affine weight dim jobs (gamma s.foldSeed)
    s.opening.outside s.opening.data s.opening.raw
  rw [actual,DenseWireShift.round_trip (DenseWireShift.base h.receipt),DenseQueryError.poly,
    DenseQueryError.terms,DenseTapeCut.observed,List.map_map,DenseBaseLoss.line,
    DenseFirstRound.balance h]
  dsimp only at eq
  rw [← show targetTable s jobs = DenseBaseEval.table jobs (gamma s.batchSeed) (gamma s.foldSeed) from rfl,DenseShift.forecast] at eq
  rw [posted.symm] at eq
  exact eq

theorem one_hit (h : Verified v e ref tape calls reads actions u s)
    (jobs : Masks.Jobs) (high : 1 < (actual s jobs).natDegree) :
    ∃ j ∈ s.opening.hits,
      (actual s jobs).coeff (j.q.input+2) ≠ 0 ∧
      j.data ≠ DenseAffineBase.leaves jobs j.q.tree := by
  have nonzero : ¬ ∀ j ∈ s.opening.hits,
      errorAt (targetTable s jobs) base s.next [gamma s.foldSeed] (j.q,j.data) = 0 :=
    fun all => (not_le.mpr high) ((DenseWireShift.linear (DenseWireShift.base h.receipt) _).mpr all)
  obtain ⟨j,miss⟩ := not_forall.mp nonzero
  obtain ⟨mem,ne⟩ := not_imp.mp miss
  refine ⟨j,mem,?_,?_⟩
  · rw [actual,DenseWireShift.coefficient (DenseWireShift.base h.receipt) _ _ mem]
    exact ne
  · intro equal
    apply ne
    have m := List.mem_map_of_mem (f := DensePaths.Hit.q) mem
    rw [(DensePaths.queries h.receipt.history).1] at m
    obtain ⟨dim,weight,_,_⟩ := DenseReceived.fields h
    have zero := DenseBaseEval.zero (DenseSerialFFT.matches_job jobs) m
      (gamma s.batchSeed) (gamma s.foldSeed)
    have coeff := congrArg (fun p : L[X] => p.coeff (j.q.input+2)) zero
    simp only [DenseShift.piece,coeff_C_mul_X_pow,ite_true,coeff_zero] at coeff
    rw [errorAt,weight,dim,equal]
    exact coeff

theorem nonlinearity (h : Verified v e ref tape calls reads actions u s)
    (jobs : Masks.Jobs) (high : 1 < (actual s jobs).natDegree) :
    v.init ≠ capOf jobs ∨ conflict jobs s.next (gamma s.foldSeed) s.opening := by
  by_cases cap : v.init = capOf jobs
  · obtain ⟨_,_,eq,_⟩ := DenseReceived.fields h
    rcases DenseBaseError.agreement h.receipt jobs (eq.trans cap) with same | error
    · obtain ⟨j,m,_,diff⟩ := one_hit h jobs high
      exact (diff (same j m)).elim
    · exact .inr error
  · exact .inl cap

#print axioms size
#print axioms aligned
#print axioms one_hit
#print axioms nonlinearity

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWireBase
