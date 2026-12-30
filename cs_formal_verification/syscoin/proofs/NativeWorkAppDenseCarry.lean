import NativeWorkAppDenseBalance

/-!
Relate the first verifier update to its next claim. The same search
returns and attached payload select the parser result and the algebraic
correction, without any equality premise on the returned claim.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCarry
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
attribute [local irreducible] DenseWhir.update DenseUnpack.prepare DenseSelected.resume
local notation "dec6" => Host.Tower.decode
noncomputable section
variable {f : Fold} {t : Col} {a : Policy} {i n : Nat} {b u : Seed}
    {data : Words} {c : Columns} {d : Masks.Jobs} {g r : Elem}

theorem exact_update (h : DenseEncoded.Matches d c)
    (order : f.gamma = Whir.powers g 32) (arity : f.z.length = 23)
    (prev : dec6 f.claim = truth (DenseBaseEval.table d g r) f)
    (win : answer (task t f.s.seed).value = some (i,b))
    (query : answer (DenseContest.search (DenseRace.spec (dest t f.s i b).seed) a concrete).value =
      some (n,u))
    (ok : assemble f.cap (packet concrete n u).order
      ((packet concrete n u).order.map (DenseSupply.branch (leafAt c))) {} = some data)
    (actual : dec6 (out t f.s.seed b) = interp (DenseBaseEval.table d g r) (powers (gamma b) 23)) :
    let p := packet concrete n u
    let j := {f with s := DenseLanding.initial t f.s i b p u data}
    ∃ z, DenseWhir.update base j [r] = some z ∧
      z.z = f.z ∧ z.gamma = f.gamma ∧ z.scale = f.scale ∧
      Host.good z.claim ∧ dec6 z.claim = truth (DenseBaseEval.table d g r) z := by
  let p := packet concrete n u
  let j := {f with s := DenseLanding.initial t f.s i b p u data}
  let v := dest t f.s i b
  let cap := DenseHandoff.cap t f.s.seed
  let x := out t f.s.seed b
  obtain ⟨eq,pass⟩ := DenseBoundary.winner (s := f.s) (cap := cap) win
  have read := front (s := f.s) (DenseHandoff.size t f.s.seed)
    (DenseBoundary.valid t (gamma f.s.seed) b) pass p u data
  change (post f.s (DenseHandoff.cap t f.s.seed) i).seed = b at eq
  rw [eq] at read
  have hit : DenseBoundary.read j.s =
    some (cap,List.ofFn b,Ext.toList x,loadTail v p u data) := read
  dsimp only
  rw [DenseBoundary.query_boundary j [r] hit,loadTail,
    DenseSelected.selected (s := insert v data) query]
  exact DenseBalance.exact_value (p := p) (f := j) (a := r) (x := x)
    h order arity prev ok (DenseUnpack.next v p) cap (List.ofFn b) actual

#print axioms exact_update

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCarry
