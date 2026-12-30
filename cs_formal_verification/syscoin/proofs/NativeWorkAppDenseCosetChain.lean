import NativeWorkAppDenseFive

/-!
Use the same job for the reference initial commitment and the GKR
and WHIR messages. Derive the base claim and read the next five
generated messages on the same verifier streams. Neither a column
oracle nor a supplied verifier acceptance is an argument.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCosetChain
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
open DenseReference (columns)
open DenseBaseComplete (view)
attribute [local irreducible] DenseWhir.update DenseSequence.generate DenseFive.run
attribute [local irreducible] DenseHolds.column DenseSqueeze.packet
attribute [local irreducible] DenseReference.columns
local notation "dec6" => Host.Tower.decode
noncomputable section

variable {v : View} {e : Words} {a : Policy} {l : Layer} {n k i w : Nat} {s d b u : Seed}

theorem generated (jobs : Masks.Jobs) (top : Masks.TopOK v.tops = true)
    (eight : v.tops.length = 8)
    (ready : (DenseLaunch.gkr (jobs 6) (DenseBaseComplete.view (DenseReference.columns jobs) v) e concrete).value.status = .ready l)
    (batch : answer (search ⟨l.seed,11⟩ concrete).value = some (n,d))
    (fold : answer (search (DenseProposal.work (resume (DenseBaseComplete.view (DenseReference.columns jobs) v) e l blank n d)
      (packet (DenseMixing.mix (jobs 6) (gamma d)) (resume (DenseBaseComplete.view (DenseReference.columns jobs) v) e l blank n d))) concrete).value =
        some (k,s))
    (win : answer (task (DenseMixing.mix (jobs 6) (gamma d)) s).value = some (i,b))
    (query : answer (DenseContest.search (DenseRace.spec
      (DenseQueryCall.seed (DenseMixing.mix (jobs 6) (gamma d)) s b)) a concrete).value = some (w,u)) :
    let c := DenseReference.columns jobs
    let src := DenseBaseComplete.view c v
    let t := DenseMixing.mix (jobs 6) (gamma d)
    let start := resume src e l blank n d
    let g := DenseConnection.next start (packet t start) k
    let p := DenseSqueeze.packet concrete w u
    let r := (DenseBaseCall.run (leafAt c) a (jobs 6) src e concrete).value
    let wire := transmitted r
    let col := DenseHolds.column jobs (gamma d) (gamma s)
    wire.length = 9454 + DenseBaseReady.size p ∧
      ∃ data z, r.payload = some data ∧
        DenseWhir.update DenseBoundary.base (DenseSplice.enter g t i b p u data g.s.c) [gamma s] =
          some z ∧ z.cap = DenseHandoff.cap t s ∧ DenseFive.Arrived col z wire ∧
        ∀ ps : List Policy, ps.length = 5 → ∀ o, DenseSequence.generate z col ps = some o →
          let j := DenseSplice.enter g t i b p u data o.front
          wire ++ o.front.tape = (produce (jobs 6) src e concrete).value.words ++ j.s.c.tape ∧
          DenseFive.run j (gamma s) = some (o.last,o.alphas) ∧ DenseFive.Done col z wire o := by
  let c := DenseReference.columns jobs
  let src := DenseBaseComplete.view c v
  let t := DenseMixing.mix (jobs 6) (gamma d)
  let start := resume src e l blank n d
  let g := DenseConnection.next start (packet t start) k
  let p := DenseSqueeze.packet concrete w u
  let col := DenseHolds.column jobs (gamma d) (gamma s)
  have canonical : DenseGather.Canonical c := DenseReference.canonical jobs
  have cap := DenseBaseComplete.initial c v
  have top' : Masks.TopOK src.tops = true := by
    unfold src DenseBaseComplete.view
    exact top
  have len := DenseBaseComplete.length c eight
  have bound : DensePaths.Bound (leafAt c) 20 src.init := by
    change DensePaths.Bound _ _ (DenseBaseComplete.view c v).init
    rw [cap]
    exact DenseDepot.bound _
  obtain ⟨data,ok⟩ := DenseTotal.generated bound (DenseGather.valid canonical) p
  have returns := DenseBaseReturn.complete (v := src) jobs top' len ready batch fold win query
  have payload := (DenseBaseTransfer.shipped (v := src) (f := leafAt c) cap returns ok).1
  obtain ⟨total,limit,other,z,samePayload,_,tape,step,cur,num,newCap⟩ :=
    DenseBaseComplete.complete (v := v) canonical jobs top eight ready batch fold win query
  have eq : other = data := Option.some.inj (samePayload.symm.trans payload)
  subst other
  obtain ⟨y,otherStep,_,dim,good,claim⟩ := DenseHolds.carried (v := src) jobs
    (DenseReference.matches_job jobs) top' len ready batch fold win query ok
  have eqz : y = z := Option.some.inj (otherStep.symm.trans step)
  subst y
  have arrived : DenseFive.Arrived col z
      (transmitted (DenseBaseCall.run (leafAt c) a (jobs 6) src e concrete).value) :=
    ⟨cur,dim,num,limit,good,claim⟩
  refine ⟨total,data,z,payload,step,newCap,arrived,?_⟩
  intro ps size o exec
  have same : g.s.seed = s := (DenseConnection.from_worker fold).1
  have ow : answer (task t g.s.seed).value = some (i,b) := by rw [same]; exact win
  have qw : answer (DenseContest.search (DenseRace.spec (dest t g.s i b).seed) a concrete).value =
      some (w,u) := by
    rw [DenseBaseReturn.origin (f := g) ow,same]
    exact query
  refine ⟨?_,DenseFive.combined (f := g) (r := gamma s) (data := data)
    ow qw ok step arrived size exec⟩
  have append := DenseSplice.tape g t i b p u data o.front rfl
  rw [tape,List.append_assoc,append]

#print axioms generated

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCosetChain
