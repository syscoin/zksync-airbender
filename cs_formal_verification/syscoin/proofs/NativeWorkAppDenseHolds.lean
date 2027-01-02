import NativeWorkAppDenseCarry

/-!
Derive the true updated claim using the GKR return and the four
actual work returns. The initial cap belongs to the same assembled
openings. The next message uses the table folded at the paid seed.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHolds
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
open DenseDispatch (concrete)
open DenseJournal (search)
open DenseHarvest (answer)
open DenseContest (Policy)
open DenseBatch (gamma)
open DenseProposal (produce blank packet)
open DenseOpening (resume)
open DenseWhir (Fold State)
open DenseHandoff (task dest)
open DenseVectors (Col)
open DenseQueryCall (launch seed)
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseOutside.value
attribute [local irreducible] DenseQueryCall.run DenseContest.search DenseDepot.build
attribute [local irreducible] DenseBranches.make Gkr.draw
open DensePaths (Leaves)
open DenseBaseCall (transmitted)
attribute [local irreducible] DenseWhir.ordered DenseLeaf.produce DensePaths.node DenseBaseCall.run
attribute [local irreducible] DenseBranches.forest DenseBranches.node DenseLaunch.gkr
open DenseGather (Columns leafAt)
open DenseDispatch (Oracle)
open scoped Classical
open DenseQuadratic (truth)
open DenseParabola (folded)
attribute [local irreducible] DenseWhir.update DenseHandoff.out DenseSqueeze.packet
local notation "dec6" => Host.Tower.decode
noncomputable section

def column (jobs : Masks.Jobs) (g a : Elem) :=
  DenseParabola.fold (DenseMixing.mix (jobs 6) g) a

theorem value (jobs : Masks.Jobs) (g a : Elem) :
    dec6 ∘ column jobs g a = DenseBaseEval.table jobs g a := by
  rw [column,folded,DenseMixing.value]
  rfl

variable {c : Columns} {v : View} {e data : Words} {a : Policy}
    {l : Layer} {n k i w : Nat} {s d b u : Seed}

theorem carried (jobs : Masks.Jobs) (h : DenseEncoded.Matches jobs c)
    (top : Masks.TopOK v.tops = true) (len : (DenseCausal.lead v).length = 138)
    (ready : (DenseLaunch.gkr (jobs 6) v e concrete).value.status = .ready l)
    (batch : answer (search ⟨l.seed,11⟩ concrete).value = some (n,d))
    (fold : answer (search (DenseProposal.work (resume v e l blank n d)
      (packet (DenseMixing.mix (jobs 6) (gamma d)) (resume v e l blank n d))) concrete).value =
        some (k,s))
    (win : answer (task (DenseMixing.mix (jobs 6) (gamma d)) s).value = some (i,b))
    (query : answer (DenseContest.search (DenseRace.spec
      (DenseQueryCall.seed (DenseMixing.mix (jobs 6) (gamma d)) s b)) a concrete).value = some (w,u))
    (ok : DenseShipment.assemble v.init (DenseSqueeze.packet concrete w u).order
      ((DenseSqueeze.packet concrete w u).order.map (DenseSupply.branch (leafAt c))) {} = some data) :
    let t := DenseMixing.mix (jobs 6) (gamma d)
    let start := resume v e l blank n d
    let g := DenseConnection.next start (packet t start) k
    let entry := DenseLanding.initial t g.s i b (DenseSqueeze.packet concrete w u) u data
    ∃ z, DenseWhir.update DenseBoundary.base {g with s := entry} [gamma s] = some z ∧
      z.z = l.point.tail ∧ z.z.length = 23 ∧ Host.good z.claim ∧
      dec6 z.claim = truth (dec6 ∘ column jobs (gamma d) (gamma s)) z := by
  let t := DenseMixing.mix (jobs 6) (gamma d)
  let start := resume v e l blank n d
  let g := DenseConnection.next start (packet t start) k
  have launch := DenseLaunch.through v e jobs concrete top len
  rw [DensePassage.Reaches,ready] at launch
  have dim : l.point.length = 24 := launch.2.1
  have arity : g.z.length = 23 := by
    change l.point.tail.length = 23
    rw [List.length_tail,dim]
  have success := (DenseConnection.emitted jobs top len ready batch fold).2.2.2.1
  have same : g.s.seed = s := success.2.1
  have ow : answer (task t g.s.seed).value = some (i,b) := by rw [same]; exact win
  have qw : answer (DenseContest.search (DenseRace.spec (dest t g.s i b).seed) a concrete).value =
      some (w,u) := by
    rw [DenseBaseReturn.origin (f := g) ow,same]
    exact query
  have prior : dec6 g.claim = truth (DenseBaseEval.table jobs (gamma d) (gamma s)) g := by
    rw [← value]
    exact success.2.2.2
  have out := (DenseHandoff.complete jobs top len ready batch fold win).2.2.2.2.2
  rw [DenseMixing.value] at out
  obtain ⟨z,step,point,_,_,good,claim⟩ := DenseCarry.exact_update (f := g) h
    rfl arity prior ow qw ok (by rw [same]; exact out)
  exact ⟨z,step,point,by rw [point]; exact arity,good,by rw [value]; exact claim⟩

#print axioms value
#print axioms carried

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHolds
