import NativeWorkAppDenseBaseCall

/-!
Join the guarded registered caller to the first verifier update.
Require the commitment of the supplied leaves to equal the initial
cap. The leaves themselves still need to be derived from the physical
columns. No acceptance premise for the verifier or its suffix is used.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseTransfer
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
attribute [local irreducible] DenseWhir.ordered DenseLeaf.produce DensePaths.node
local notation "dec6" => Host.Tower.decode
variable {v : View} {e data : Words} {a : Policy} {j : Masks.Job} {f : Leaves}
    {l : Layer} {n k i w : Nat} {s d b u : Seed} {state : State}

theorem restored (cap : v.init = (DenseDepot.build f concrete).value.cap) :
    DenseBaseCall.input v (DenseDepot.build f concrete).value = v := by
  rw [DenseBaseCall.input,List.take_of_length_le (DenseDepot.count f concrete).1.le,← cap]

theorem shipped (cap : v.init = (DenseDepot.build f concrete).value.cap)
    (returning : DenseBaseReturn.reaches j v e a state w u)
    (ok : DenseShipment.assemble v.init (DenseSqueeze.packet concrete w u).order
      ((DenseSqueeze.packet concrete w u).order.map (DenseSupply.branch f)) {} = some data) :
    let q := DenseBaseCall.run f a j v e concrete
    q.value.payload = some data ∧
      transmitted q.value = (DenseQueryCall.run a j v e concrete).value.words ++ data ∧
      (transmitted q.value).length = 9454 + data.length := by
  have issued := returning.2.2.1
  have sent : (DenseQueryCall.run a j v e concrete).value.response.bind
      DenseSqueeze.Response.output = some (DenseSqueeze.packet concrete w u) := by
    rw [issued]
    rfl
  rw [cap] at ok
  obtain ⟨h,tape⟩ := DenseBaseCall.wire sent ok
  simp only [DenseBaseCall.run,DenseJournal.nextCall,DenseJournal.fixed,restored cap]
  refine ⟨h,tape,?_⟩
  rw [tape,List.length_append,returning.2.1]

theorem complete (jobs : Masks.Jobs) (top : Masks.TopOK v.tops = true)
    (len : (DenseCausal.lead v).length = 138)
    (ready : (DenseLaunch.gkr (jobs 6) v e concrete).value.status = .ready l)
    (batch : answer (search ⟨l.seed,11⟩ concrete).value = some (n,d))
    (fold : answer (search (DenseProposal.work (resume v e l blank n d)
      (packet (DenseMixing.mix (jobs 6) (gamma d)) (resume v e l blank n d))) concrete).value =
        some (k,s))
    (win : answer (task (DenseMixing.mix (jobs 6) (gamma d)) s).value = some (i,b))
    (query : answer (DenseContest.search (DenseRace.spec
      (DenseQueryCall.seed (DenseMixing.mix (jobs 6) (gamma d)) s b)) a concrete).value = some (w,u))
    (cap : v.init = (DenseDepot.build f concrete).value.cap)
    (ok : DenseShipment.assemble v.init (DenseSqueeze.packet concrete w u).order
      ((DenseSqueeze.packet concrete w u).order.map (DenseSupply.branch f)) {} = some data) :
    let t := DenseMixing.mix (jobs 6) (gamma d)
    let start := resume v e l blank n d
    let g := DenseConnection.next start (packet t start) k
    let wire := transmitted (DenseBaseCall.run f a (jobs 6) v e concrete).value
    let entry := DenseLanding.initial t g.s i b (DenseSqueeze.packet concrete w u) u data
    wire = (produce (jobs 6) v e concrete).value.words ++ entry.c.tape ∧
      wire.length = 9454 + data.length ∧
      ∃ z, DenseWhir.update DenseBoundary.base {g with s := entry} [gamma s] = some z ∧
        z.s.c = {blank with pos := wire.length,prior := 89} ∧ z.entries.length = 329 ∧
        z.cap = DenseHandoff.cap t s := by
  let t := DenseMixing.mix (jobs 6) (gamma d)
  let start := resume v e l blank n d
  let g := DenseConnection.next start (packet t start) k
  have same : g.s.seed = s := (DenseConnection.from_worker fold).1
  have ow : answer (task t g.s.seed).value = some (i,b) := by rw [same]; exact win
  have qw : answer (DenseContest.search (DenseRace.spec (dest t g.s i b).seed) a concrete).value =
      some (w,u) := by
    rw [DenseBaseReturn.origin (f := g) ow,same]
    exact query
  have r := DenseBaseReturn.complete jobs top len ready batch fold win query
  obtain ⟨_,tape,width⟩ := shipped cap r ok
  obtain ⟨pre,_,atQuery,_⟩ := DenseHandoff.complete jobs top len ready batch fold win
  obtain ⟨z,step,post,count,newCap⟩ := DenseLanding.complete (f := g) ow qw ok [gamma s]
  have blank' : g.s.c = {blank with pos := 9316,prior := 54} :=
    (DenseConnection.emitted jobs top len ready batch fold).2.2.2.2
  refine ⟨?_,width,z,step,?_,count,?_⟩
  · rw [tape,r.1,pre,DenseLanding.wire ow]
    have h := (DenseHandoff.linked (f := g) ow).2.1
    rw [h]
    simp only [DenseUnpack.prepare,DenseUnpack.reserve,DenseUnpack.appendFresh,
      DenseSqueeze.Packet.words,atQuery,blank']
    simp only [blank,List.append_nil,List.append_assoc,
      List.cons_append,List.nil_append]
  · rw [post,width,r.2.2.2.2.2.2]
    rfl
  · rw [newCap,same]

#print axioms restored
#print axioms shipped
#print axioms complete

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseTransfer
