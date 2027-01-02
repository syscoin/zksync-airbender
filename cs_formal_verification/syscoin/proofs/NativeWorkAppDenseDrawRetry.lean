import NativeWorkAppDenseMixedRetry
import NativeWorkAppDenseDrawPosted

/-!
The next job may depend on all the public answers up to the thirtieth
notice. A single fixed controller performs both parts of the run. Only
the proof of its stopping time sees the eventual winning nonce.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawRetry

open RetainedEpilogue.Unified
open NC4.Sidecar (Words)
open Blocks.Concrete
open DenseDispatch (Oracle)
open DenseDriver (Spec Controller)
open DenseMix (Policy Notice)
open DenseDrawPosted (handoff)
attribute [local irreducible] Blake.hashes Statement.hash DenseMix.run
attribute [local irreducible] DenseCascade.program DenseAbsorbs.plan

variable {m : Nat}

def route (s : Seed) (tape : Words) (ctl : Controller)
    (job : List Notice → Spec) (later : Policy m) : DenseMixedRetry.Route m :=
  ⟨DenseDrawBoot.caller m s tape ctl, 30, 6, job, later⟩

theorem from_boot (s : Seed) (tape : Words) (ctl : Controller)
    (job : List Notice → Spec) (later : Policy m)
    (H : Oracle) (n : Nat)
    (width : 0 < (job (handoff s tape H).history).bits ∧
      (job (handoff s tape H).history).bits ≤ 16)
    (endpoint : DenseSerial.EndAt H (job (handoff s tape H).history) n)
    (won : n < NativeWorkSchedule.limit) :
    let c := job (handoff s tape H).history
    DenseMix.run (route s tape ctl job later).policy
      (2*n+6+30) DenseMix.boot H =
      ⟨DenseMixedRetry.result H c 6 1 (handoff s tape H) n,
        (DenseDrawBoot.lookupLog s H ++
          DenseDrawPolicy.ledger H (DenseDrawBoot.keys s tape H)) ++
          DenseMixedRetry.jobLog H c n⟩ := by
  let r := route s tape ctl job later
  have arrival := DenseDrawPosted.run_thirty m s tape ctl H
  obtain ⟨_,_,_,cur,_,live⟩ := DenseDrawPosted.projection s tape H
  have ok : DenseMix.proceed (DenseMix.run r.prior 30 DenseMix.boot H).value = true := by
    rw [show r.prior = DenseDrawBoot.caller m s tape ctl by rfl,arrival,
      DenseMix.proceed,cur,live]
    rfl
  obtain ⟨cut, split⟩ := DenseMixedRetry.splice r H 30 (2*n+6) DenseMix.boot rfl ok
  have log := (DenseDrawBoot.thirty m s tape ctl H).1
  rw [show r.prior = DenseDrawBoot.caller m s tape ctl by rfl,arrival] at cut split
  rw [log,DenseMixedRetry.successful r _ 1 cut cur live (c := job (handoff s tape H).history) rfl width (by decide) (H := H) endpoint won] at split
  exact split

#print axioms from_boot

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawRetry
