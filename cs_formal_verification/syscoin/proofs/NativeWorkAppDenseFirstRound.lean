import NativeWorkAppDenseReceived

/-!
Evaluate the actual received quadratic at its paid challenge. For
the same receipt and any comparison job, either the initial commitment
differs, a path conflicts, or the exact residual equation holds.
No honesty hypothesis or externally selected challenge is required.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstRound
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
open DenseReceived (Session Verified)
open DenseAffineBase (gap discrepancy)
open DenseBaseError (capOf conflict agree)
open DenseQuadratic (bindRow truth)
open Polynomial
attribute [local irreducible] DenseWhir.ordered Whir.powers DenseShift.context
attribute [local irreducible] Host.Tower.decode DenseWhir.front DenseWhir.schedule DenseWhir.replay
local notation "dec6" => Host.Tower.decode
noncomputable section

def mixed (s : Session) (jobs : Masks.Jobs) :=
  DenseBatch.mix jobs (dec6 (gamma s.batchSeed))

def targetTable (s : Session) (jobs : Masks.Jobs) :=
  DenseBaseEval.table jobs (gamma s.batchSeed) (gamma s.foldSeed)

def quadratic (s : Session) (jobs : Masks.Jobs) :=
  DenseQuadratic.delta (mixed s jobs) s.f s.z s.zs s.words

def atFold (s : Session) (jobs : Masks.Jobs) :=
  (quadratic s jobs).eval (dec6 (gamma s.foldSeed))

def outside (s : Session) (jobs : Masks.Jobs) :=
  discrepancy (targetTable s jobs) s.opening.outside s.opening.data

def equation (s : Session) (jobs : Masks.Jobs) :=
  gap (targetTable s jobs) s.post =
    atFold s jobs + outside s jobs * dec6 s.opening.d

def compared (s : Session) (v : View) (jobs : Masks.Jobs) :=
  v.init ≠ capOf jobs ∨ conflict jobs s.next (gamma s.foldSeed) s.opening ∨
    (agree jobs s.opening ∧ equation s jobs)

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem balance (h : Verified v e ref tape calls reads actions u s) (jobs : Masks.Jobs) :
    atFold s jobs = gap (targetTable s jobs) s.next := by
  rw [atFold,quadratic,DenseQuadratic.delta,eval_sub,h.draw.at_point,
    DenseQuadratic.updated _ _ h.draw.shape s.next.s s.next.claim (gamma s.foldSeed),
    ← h.draw.next]
  rfl

theorem endpoints (h : Verified v e ref tape calls reads actions u s) (jobs : Masks.Jobs) :
    (quadratic s jobs).eval 0 + (quadratic s jobs).eval 1 = gap (mixed s jobs) s.f := by
  rw [quadratic,DenseQuadratic.delta,eval_sub,eval_sub,sub_add_sub_comm,h.draw.endpoints,
    (DenseQuadratic.formula _ _ h.draw.shape).2]
  rfl

theorem compare (h : Verified v e ref tape calls reads actions u s) (jobs : Masks.Jobs) :
    compared s v jobs := by
  obtain ⟨dim,weights,cap,_⟩ := DenseReceived.fields h
  rcases DenseBaseError.cases_of_update h.receipt jobs weights dim with other | bad | ⟨same,eq⟩
  · rw [cap] at other
    exact .inl other
  · exact .inr (.inl bad)
  · refine .inr (.inr ⟨same,?_⟩)
    rw [equation,balance h]
    exact eq

theorem received (ok : DenseWhir.replay v e ref tape calls reads actions = some u) :
    ∃ s, Verified v e ref tape calls reads actions u s ∧
      (s.opening.hits.map fun x => x.q.input).Perm (List.range 328) ∧
      s.opening.hits.length = 328 ∧ s.post.z.length = 23 ∧
      ∀ jobs, compared s v jobs := by
  obtain ⟨s,h⟩ := DenseReceived.extract ok
  obtain ⟨order,count,_⟩ := DenseBaseError.order h.receipt
  exact ⟨s,h,order,count,(DenseReceived.updated h).1,compare h⟩

#print axioms balance
#print axioms endpoints
#print axioms compare
#print axioms received

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstRound
