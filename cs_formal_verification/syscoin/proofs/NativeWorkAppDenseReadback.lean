import NativeWorkAppDenseSignal

/-!
Recover the opening metadata by determinism of the verifier calls.
Use the exact query gate, without deriving the query seed from a
separately supplied challenge.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseReadback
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
open DenseDispatch (Oracle concrete)
open DenseJournal (search nextCall)
open DenseContest (Policy)
open DenseHarvest (answer)
open DenseBeforeFresh (Stage pause)
open DenseProposal (produce blank packet)
open DenseOpening (resume)
open DenseWhir (Fold)
open DenseBatch (gamma)
open DenseHandoff (task dest out)
open DenseBoundary (base)
open DenseAffineBase (leaves)
open DenseSerialFFT (columns)
open DenseBaseComplete (view)
open DenseJobCut (prior bytes)
open DenseVectors (Col)
open scoped Classical
attribute [local irreducible] DenseLaunch.gkr DenseConnection.next DenseDepot.build
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseOutside.value
attribute [local irreducible] DenseWhir.update DenseWhir.ordered DenseBaseCall.run
attribute [local irreducible] DenseContest.search DenseBranches.make Gkr.draw
attribute [local irreducible] DenseSerialFFT.columns DenseOpening.resume DenseMixing.mix
attribute [local irreducible] DenseWireShift.fromWire DenseWhir.gate DenseWhir.commit DenseWhir.fresh
open DenseWhir (State)
open DenseBaseError (Recorded Receipt)
open DenseSqueeze (Packet)
open DenseUnpack (drawn appendFresh prepare)
local notation "dec6" => Host.Tower.decode
variable {f z : Fold} {p : Receipt} {r : Elem} {s : State} {w : Nat} {a : Policy} {u : Seed}

theorem front (h : Recorded f z r p) :
    DenseBoundary.read f.s = some (p.cap,p.outside,p.data,p.s) := by
  simp only [DenseBoundary.read,h.header,h.outside,h.value,pure,Bind.bind,Option.bind_some]

theorem paid (win : answer (DenseContest.search (DenseRace.spec s.seed) a concrete).value =
    some (w,u)) :
    let q := DenseSqueeze.packet concrete w u
    DenseWhir.gate (prepare s u q) 21 31 =
      some (q.raw,drawn (appendFresh s q) q.nonce q.last) := by
  obtain ⟨eq,ok⟩ := DenseContest.actual (show 21 ≤ 32 by decide) win
  let q := DenseSqueeze.packet concrete w u
  have h := DenseUnpack.paid (s := appendFresh s q) eq ok
  simp only [q,DenseSqueeze.packet,DenseCascade.honest,prepare] at h ⊢
  exact h

theorem query (h : Recorded f z r p)
    (win : answer (DenseContest.search (DenseRace.spec s.seed) a concrete).value = some (w,u))
    (atGate : p.s = prepare s u (DenseSqueeze.packet concrete w u)) :
    let q := DenseSqueeze.packet concrete w u
    p.raw = q.raw ∧ p.x.seed = q.last ∧ p.x.c.tape = s.c.tape ∧ p.d = q.delta := by
  have gate := h.query
  rw [atGate] at gate
  obtain ⟨raw,last⟩ := Prod.mk.inj (Option.some.inj (gate.symm.trans (paid (s := s) win)))
  let q := DenseSqueeze.packet concrete w u
  have fp : q.fresh = Blake.hashes.hash (List.ofFn q.last) := by
    simp only [q,DenseSqueeze.packet,DenseCascade.honest]
  have fresh := h.fresh
  rw [last] at fresh
  exact ⟨raw,congrArg State.seed last,congrArg (fun x => x.c.tape) last,
    (Prod.mk.inj (Option.some.inj (fresh.symm.trans (DenseUnpack.fresh fp s)))).1⟩
#print axioms front
#print axioms paid
#print axioms query

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseReadback
