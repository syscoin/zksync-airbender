import NativeWorkAppDenseRevisit
import NativeWorkAppDenseGather

/-!
Start with canonical coset evaluations. Derive the cap, assembly,
wire length and updated verifier cursor. No multiproof, stack
condition, preselected cap or verifier success is supplied. Earlier
GKR and work returns remain explicit.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 850000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseComplete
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
attribute [local irreducible] DenseBranches.forest DenseBranches.node DenseLaunch.gkr DenseConnection.next
open DenseGather (Columns leafAt)
open DenseDispatch (Oracle)
open scoped Classical
local notation "dec6" => Host.Tower.decode
def view (c : Columns) (v : View) :=
  DenseBaseCall.input v (DenseDepot.build (leafAt c) concrete).value

variable {c : Columns} {v : View} {e : Words} {a : Policy}
    {l : Layer} {n k i w : Nat} {s d b u : Seed}

theorem initial (c : Columns) (v : View) :
    (view c v).init = (DenseDepot.build (leafAt c) concrete).value.cap := by
  exact List.take_of_length_le (DenseDepot.count (leafAt c) concrete).1.le

theorem length (c : Columns) (eight : v.tops.length = 8) :
    (DenseCausal.lead (view c v)).length = 138 := by
  rw [DenseCausal.lead,List.length_append,List.length_append,initial,(DenseDepot.count _ _).1]
  change v.tops.length + 128 + 2 = 138
  rw [eight]

theorem complete (canonical : DenseGather.Canonical c) (jobs : Masks.Jobs) (top : Masks.TopOK v.tops = true)
    (eight : v.tops.length = 8)
    (ready : (DenseLaunch.gkr (jobs 6) (view c v) e concrete).value.status = .ready l)
    (batch : answer (search ⟨l.seed,11⟩ concrete).value = some (n,d))
    (fold : answer (search (DenseProposal.work (resume (view c v) e l blank n d)
      (packet (DenseMixing.mix (jobs 6) (gamma d)) (resume (view c v) e l blank n d))) concrete).value =
        some (k,s))
    (win : answer (task (DenseMixing.mix (jobs 6) (gamma d)) s).value = some (i,b))
    (query : answer (DenseContest.search (DenseRace.spec
      (DenseQueryCall.seed (DenseMixing.mix (jobs 6) (gamma d)) s b)) a concrete).value = some (w,u)) :
    let t := DenseMixing.mix (jobs 6) (gamma d)
    let start := resume (view c v) e l blank n d
    let g := DenseConnection.next start (packet t start) k
    let p := DenseSqueeze.packet concrete w u
    let r := (DenseBaseCall.run (leafAt c) a (jobs 6) (view c v) e concrete).value
    let wire := transmitted r
    wire.length = 9454 + DenseBaseReady.size p ∧ wire.length ≤ 82926 ∧
      ∃ data z, r.payload = some data ∧ data.length = DenseBaseReady.size p ∧
        let entry := DenseLanding.initial t g.s i b p u data
        wire = (produce (jobs 6) (view c v) e concrete).value.words ++ entry.c.tape ∧
        DenseWhir.update DenseBoundary.base {g with s := entry} [gamma s] = some z ∧
        z.s.c = {blank with pos := wire.length,prior := 89} ∧ z.entries.length = 329 ∧
        z.cap = DenseHandoff.cap t s := by
  have top' : Masks.TopOK (view c v).tops = true := top
  have valid := DenseGather.valid canonical
  have cap := initial c v
  have len := length c eight
  let p := DenseSqueeze.packet concrete w u
  have bound : DensePaths.Bound (leafAt c) 20 (view c v).init := by
    rw [cap]
    exact DenseDepot.bound _
  obtain ⟨data,assembled⟩ := DenseTotal.generated bound valid p
  have count := (DenseBaseReady.cleared (p := p) valid assembled).2
  have given := DenseBaseReturn.complete (v := view c v) jobs top' len ready batch fold win query
  have payload := (DenseBaseTransfer.shipped (v := view c v) (f := leafAt c) cap given assembled).1
  obtain ⟨tape,total,z,step,cursor,terms,newCap⟩ :=
    DenseBaseTransfer.complete (v := view c v) (f := leafAt c) jobs top' len ready batch fold win query cap assembled
  rw [count] at total
  refine ⟨total,?_,data,z,payload,count,tape,step,cursor,terms,newCap⟩
  rw [total]
  exact Nat.add_le_add_left (DenseBaseReady.limit p).2 9454

#print axioms initial
#print axioms length
#print axioms complete

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseComplete
