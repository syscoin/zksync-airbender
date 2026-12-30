import NativeWorkAppDenseSignal

/-!
Relate a successful run of the actual modeled searches to the earlier
signals. The source view uses the tree returned by this execution.
All journaled queries may use a different table on each execution.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSavedCall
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
local notation "dec6" => Host.Tower.decode
def source (jobs : Masks.Jobs) (v : View) (H : Oracle) :=
  DenseBaseCall.input v (DenseDepot.build (leaves jobs) H).value

def mix (jobs : Masks.Jobs) (r : DenseSignal.Result) :=
  DenseMixing.mix (jobs 6) (gamma r.d)

def start (v : View) (e : Words) (r : DenseSignal.Result) :=
  resume v e r.l blank r.n r.d

def work (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result) :=
  DenseProposal.work (start v e r) (packet (mix jobs r) (start v e r))

def spec (jobs : Masks.Jobs) (r : DenseSignal.Result) :=
  DenseRace.spec (DenseQueryCall.seed (mix jobs r) r.s r.b)

structure Success (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) (H : Oracle)
    (r : DenseSignal.Result) (w : Nat) (u : Seed) : Prop where
  ready : (DenseLaunch.gkr (jobs 6) v e H).value.status = .ready r.l
  batch : answer (search ⟨r.l.seed,11⟩ H).value = some (r.n,r.d)
  fold : answer (search (work jobs v e r) H).value = some (r.k,r.s)
  outside : answer (DenseQueryCall.outside (mix jobs r) r.s H).value = some (r.i,r.b)
  query : answer (DenseContest.search (spec jobs r) a H).value = some (w,u)

variable {jobs : Masks.Jobs} {a : Policy} {v : View} {e : Words} {H : Oracle}
    {r : DenseSignal.Result} {w : Nat} {u : Seed}

theorem project {q : DenseJournal.Entry DenseProposal.Output} {xs : Words}
    {t : DensePrior.Log} {f g : DenseDriver.Result} {n k : Nat} {d s : Seed}
    (eq : q = ⟨⟨xs,some f,some g⟩,t⟩) (bs : answer f = some (n,d))
    (fs : answer g = some (k,s)) :
    q.value.batch.bind answer = some (n,d) ∧ q.value.fold.bind answer = some (k,s) := by
  subst q
  exact ⟨bs,fs⟩

theorem produced (h : Success jobs a v e H r w u) :
    (produce (jobs 6) v e H).value.batch.bind answer = some (r.n,r.d) ∧
    (produce (jobs 6) v e H).value.fold.bind answer = some (r.k,r.s) := by
  exact project (DenseProposal.issued h.ready h.batch) h.batch h.fold

theorem signals (h : Success jobs a v e H r w u) :
    let o := (DenseOutside.run (jobs 6) v e H).value
    let p := DenseSqueeze.packet H w u
    DenseSignal.read r.l o = some r ∧
    (DenseCheckpoint.query a (jobs 6) v e H).value =
      .ready o (DenseContest.search (spec jobs r) a H).value w p.raw p.last := by
  obtain ⟨bs,fs⟩ := produced h
  have ow := h.outside
  have qu := h.query
  unfold spec mix at qu
  unfold mix at ow
  unfold spec mix
  cases r
  exact ⟨DenseSignal.retained bs fs ow _,
    DenseSignal.armed (DenseQueryCall.launched bs fs ow) qu⟩

theorem layer (jobs : Masks.Jobs) (a : Policy) (v : View) (e : Words) (H : Oracle) :
    let q := prior jobs a v e H
    DenseEarlier.extract (jobs 6) v e q = DenseLaunch.gkr (jobs 6) (source jobs v H) e H := by
  have room : (view (columns jobs) v).tops.length + e.length + 128 ≤
      (v.tops.length + e.length + 192) + 10 := by
    change v.tops.length + e.length + 128 ≤ _
    omega
  exact DenseEarlier.recovered (f := leaves jobs) (DenseGather.width _) room (by omega) a (jobs 6) H

theorem recovered (h : Success jobs a (source jobs v H) e H r w u) :
    let q := prior jobs a v e H
    let p := DenseSqueeze.packet H w u
    let o := (DenseOutside.run (jobs 6) (source jobs v H) e H).value
    q.value.query = .ready o (DenseContest.search (spec jobs r) a H).value w p.raw p.last ∧
      DenseSignal.get (jobs 6) v e q = some r := by
  obtain ⟨left,right⟩ := signals h
  dsimp only
  refine ⟨right,?_⟩
  have state : (prior jobs a v e H).value.query = _ := right
  rw [DenseSignal.get,layer,h.ready,state]
  exact left
#print axioms project
#print axioms produced
#print axioms signals
#print axioms layer
#print axioms recovered

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSavedCall
