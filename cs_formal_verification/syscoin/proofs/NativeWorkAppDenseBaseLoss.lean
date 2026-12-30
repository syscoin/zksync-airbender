import NativeWorkAppDenseFirstRound

/-!
Trace a nonzero discrepancy through the paid fold and the first
correction. Count distinct residue tuples for a fixed polynomial only.
No probability assertion is made about the distribution selected by
a real worker, nor is a different commitment charged as a hash event.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseLoss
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
open DenseBatch (gamma RootHit)
open DenseReceived (Session Verified)
open DenseAffineBase (gap)
open DenseBaseError (capOf conflict agree)
open DenseFirstRound (atFold outside quadratic targetTable mixed)
open DenseQuadratic (Wrong)
open NativeSampler.Residue.PolynomialMass (hits mass_le)
open Polynomial
open Finset
attribute [local irreducible] Host.Tower.decode DenseWhir.front DenseWhir.schedule DenseWhir.replay
attribute [local irreducible] NativeSampler.support DenseWhir.ordered
local notation "dec6" => Host.Tower.decode
noncomputable section

def line (s : Session) (jobs : Masks.Jobs) : L[X] :=
  C (atFold s jobs) + C (DenseFirstRound.outside s jobs) * X

def hit (s : Session) (jobs : Masks.Jobs) : Prop :=
  let p := line s jobs
  p ≠ 0 ∧ p.natDegree ≤ 1 ∧ DenseShift.sample s.opening.x ∈ hits p ∧
    (hits p).card ≤ 729

def remaining (s : Session) (v : View) (jobs : Masks.Jobs) :=
  RootHit (quadratic s jobs) 2 s.foldSeed ∨ v.init ≠ capOf jobs ∨
    conflict jobs s.next (gamma s.foldSeed) s.opening ∨
    (agree jobs s.opening ∧ (hit s jobs ∨ Wrong (targetTable s jobs) s.post))

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem fixed (s : Session) (jobs : Masks.Jobs) (nz : atFold s jobs ≠ 0) :
    line s jobs ≠ 0 ∧ (line s jobs).natDegree ≤ 1 := by
  constructor
  · intro eq
    have h := congrArg (Polynomial.eval (0 : L)) eq
    rw [line,eval_add,eval_mul,eval_X,mul_zero,add_zero,eval_C,eval_zero] at h
    exact nz h
  · unfold line
    exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)

theorem loss (h : Verified v e ref tape calls reads actions u s) (jobs : Masks.Jobs)
    (nz : atFold s jobs ≠ 0) (eq : DenseFirstRound.equation s jobs) :
    hit s jobs ∨ Wrong (targetTable s jobs) s.post := by
  by_cases last : Wrong (targetTable s jobs) s.post
  · exact .inr last
  obtain ⟨nonzero,degree⟩ := fixed s jobs nz
  have zero : (line s jobs).eval (dec6 s.opening.d) = 0 := by
    rw [line,eval_add,eval_C,eval_mul,eval_C,eval_X,← eq,gap,sub_eq_zero]
    exact not_not.mp last
  rw [h.receipt.draw.lane] at zero
  refine .inl ⟨nonzero,degree,?_,(mass_le _ nonzero).trans (Nat.mul_le_mul_left 729 degree)⟩
  apply mem_filter.mpr
  refine ⟨?_,zero⟩
  have mem (n : Nat) (a : NativeSampler.Draw n) :
      NativeSampler.words a ∈ NativeSampler.support n := by
    rw [NativeSampler.support]
    exact mem_image_of_mem _ (mem_univ a)
  exact mem _ _

theorem carry (h : Verified v e ref tape calls reads actions u s) (jobs : Masks.Jobs)
    (bad : DenseBatch.Wrong jobs s.f s.batchSeed) : remaining s v jobs := by
  have prev : Wrong (mixed s jobs) s.f := DenseQuadratic.initial h.batch bad
  rcases DenseQuadratic.branch h.draw prev with root | next
  · exact .inl root
  have nz : atFold s jobs ≠ 0 := by
    rw [DenseFirstRound.balance h,gap,Ne,sub_eq_zero]
    exact next
  rcases DenseFirstRound.compare h jobs with other | conflict' | ⟨ok,eq⟩
  · exact .inr (.inl other)
  · exact .inr (.inr (.inl conflict'))
  · exact .inr (.inr (.inr ⟨ok,loss h jobs nz eq⟩))

#print axioms fixed
#print axioms loss
#print axioms carry

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseLoss
