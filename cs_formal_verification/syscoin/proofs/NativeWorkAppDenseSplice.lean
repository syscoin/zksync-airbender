import NativeWorkAppDenseUniform

/-!
Append a later transcript to a successful generated base update.
The verifier computes exactly the same claim, terms, seed and history
while leaving the added streams available at the resulting cursor.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSplice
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
open DenseWhir (Fold State)
open DenseSqueeze (Packet packet)
open DenseBoundary (base post)
open DenseBaseArrival (insert)
open DenseShipment (assemble)
open DenseHarvest (answer)
open DenseContest (Policy)
open DenseDispatch (concrete)
open DenseHandoff (task dest out)
open DenseLanding (front initial loadTail)
open DenseGather (Columns leafAt)
open DenseBatch (gamma)
open DenseQuadratic (truth powers)
open NativeSampler.Layer (interp)
open DenseVectors (Col)
attribute [local irreducible] DenseContest.search DenseLeaf.produce DenseWhir.ordered
attribute [local irreducible] DenseOutside.value DenseBranches.make Gkr.draw
attribute [local irreducible] DenseGather.leafAt DenseSupply.branch DenseShipment.assemble
attribute [local irreducible] DenseWhir.update DenseUnpack.prepare
open DenseContinuation (relay)
open DenseGkr (Cursor)
local notation "dec6" => Host.Tower.decode
def enter (f : Fold) (t : Col) (i : Nat) (b : Seed) (p : Packet) (u : Seed)
    (data : Words) (c : Cursor) : Fold :=
  {f with s := DenseLanding.initial t (relay f c).s i b p u data}

variable {f : Fold} {t : Col} {a : Policy} {i n : Nat} {b u : Seed}
    {data : Words} {bs : List DenseLeaf.Branch} {r : Elem} {z : Fold}

theorem uniform (win : answer (task t f.s.seed).value = some (i,b))
    (query : answer (DenseContest.search (DenseRace.spec (dest t f.s i b).seed) a concrete).value =
      some (n,u)) (ok : assemble f.cap (packet concrete n u).order bs {} = some data) (r : Elem) :
    let p := packet concrete n u
    ∃ y, ∀ c : Cursor, DenseWhir.update base (enter f t i b p u data c) [r] =
      some (relay y c) := by
  let p := packet concrete n u
  let cap := DenseHandoff.cap t f.s.seed
  let x := out t f.s.seed b
  let dst := dest t f.s i b
  obtain ⟨y,read⟩ := DenseUniform.resumed (p := p) (f := f) ok [r] cap (List.ofFn b)
    (Ext.toList x) (DenseUnpack.next dst p)
  refine ⟨y,fun c => ?_⟩
  let s := (relay f c).s
  let j := enter f t i b p u data c
  obtain ⟨eq,pass⟩ := DenseBoundary.winner (s := s) (cap := cap) win
  have parsed := front (s := s) (DenseHandoff.size t f.s.seed)
    (DenseBoundary.valid t (gamma f.s.seed) b) pass p u data
  change (post s (DenseHandoff.cap t f.s.seed) i).seed = b at eq
  rw [eq] at parsed
  have hit : DenseBoundary.read j.s =
    some (cap,List.ofFn b,Ext.toList x,loadTail (dest t s i b) p u data) := parsed
  rw [DenseBoundary.query_boundary j [r] hit,loadTail,
    DenseSelected.selected (s := insert (dest t s i b) data) query]
  exact read c

theorem append (win : answer (task t f.s.seed).value = some (i,b))
    (query : answer (DenseContest.search (DenseRace.spec (dest t f.s i b).seed) a concrete).value =
      some (n,u)) (ok : assemble f.cap (packet concrete n u).order bs {} = some data)
    (step : DenseWhir.update base (enter f t i b (packet concrete n u) u data f.s.c) [r] = some z)
    (c : Cursor) :
    DenseWhir.update base (enter f t i b (packet concrete n u) u data c) [r] = some (relay z c) := by
  obtain ⟨y,h⟩ := uniform (f := f) win query ok r
  have eq := Option.some.inj (step.symm.trans (h f.s.c))
  rw [eq]
  exact h c

theorem tape (f : Fold) (t : Col) (i : Nat) (b : Seed) (p : Packet) (u : Seed)
    (data : Words) (c : Cursor) (empty : f.s.c.tape = []) :
    (enter f t i b p u data c).s.c.tape =
      (DenseLanding.initial t f.s i b p u data).c.tape ++ c.tape := by
  simp only [enter,relay,DenseLanding.initial,DenseLanding.before,DenseLanding.loadTail,
    DenseBoundary.prepare,DenseBoundary.restore,DenseBoundary.update,DenseBoundary.post,
    DenseInsertion.nonce,DenseInsertion.paid,DenseInsertion.prepend,DenseUnpack.prepare,
    DenseUnpack.reserve,DenseUnpack.appendFresh,DenseBaseArrival.insert,DenseAscent.wrap,
    empty,List.append_nil,List.append_assoc,List.cons_append]

#print axioms uniform
#print axioms append
#print axioms tape

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSplice
