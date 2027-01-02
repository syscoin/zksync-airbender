import NativeWorkAppDenseSelected

/-!
The registered job prefix supplies the input to the parallel driver.
On a returned report, the two generated words and both transcript
records advance the verifier to the opening loop. The original worker
observations and the extra thirty-one reads stay in one journal.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseReturn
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
attribute [local irreducible] DenseQueryCall.run DenseContest.search DenseConnection.next
attribute [local irreducible] DenseBranches.make Gkr.draw
local notation "dec6" => Host.Tower.decode

variable {t : Col} {s d b u : Seed} {n k i w : Nat} {a : Policy} {f : Fold}
    {v : View} {e : Words} {j : Masks.Job} {l : Layer}

theorem origin (win : answer (task t f.s.seed).value = some (i,b)) :
    (dest t f.s i b).seed = DenseQueryCall.seed t f.s.seed b := by
  obtain ⟨eq,_⟩ := DenseBoundary.winner (s := f.s) (cap := DenseHandoff.cap t f.s.seed) win
  change Blake.hashes.chain (DenseBoundary.post f.s (DenseHandoff.cap t f.s.seed) i).seed _ = _
  rw [eq]
  rfl

def reaches (j : Masks.Job) (v : View) (e : Words) (a : Policy) (s : State)
    (n : Nat) (d : Seed) : Prop :=
  let prior := DenseOutside.run j v e concrete
  let q := DenseQueryCall.run a j v e concrete
  let job := DenseContest.search (DenseRace.spec s.seed) a concrete
  let p := DenseSqueeze.packet concrete n d
  let src := DenseUnpack.prepare s d p
  let dst := DenseUnpack.next s p
  q.value.words = prior.value.words ++ src.c.tape ∧ q.value.words.length = 9454 ∧
  q.value.response = some ⟨job.value,some p⟩ ∧
  q.log = prior.log ++ (job.log ++ (DenseSqueeze.expand n d concrete).log) ∧
  q.log.length = prior.log.length + (job.log.length + 31) ∧
  DenseUnpack.read src = some (p.raw,p.delta,dst) ∧
  dst.c = {blank with pos := 9454,prior := 89}

theorem continuation {state : State}
    (atSeed : DenseQueryCall.launch j (DenseOutside.run j v e concrete).value = some state.seed)
    (len : (DenseOutside.run j v e concrete).value.words.length = 9452)
    (here : state.c = {blank with pos := 9452,prior := 56})
    (win : answer (DenseContest.search (DenseRace.spec state.seed) a concrete).value = some (w,u)) :
    reaches j v e a state w u := by
  obtain ⟨tape,response,eq,width⟩ := DenseQueryCall.sent atSeed win
  obtain ⟨read,words,cur,_⟩ := DenseUnpack.verified (s := state) win
  unfold reaches
  dsimp only
  refine ⟨?_,?_,response,eq,width,read,?_⟩
  · rw [words,here,tape]
    exact congrArg (_ ++ ·) (List.append_nil _).symm
  · rw [tape,List.length_append,len]
    rfl
  · rw [cur,here]

theorem launch_seed
    (batch : (produce j v e concrete).value.batch.bind answer = some (n,d))
    (fold : (produce j v e concrete).value.fold.bind answer = some (k,f.s.seed))
    (win : answer (task (DenseMixing.mix j (gamma d)) f.s.seed).value = some (i,b)) :
    let t := DenseMixing.mix j (gamma d)
    DenseQueryCall.launch j (DenseOutside.run j v e concrete).value = some (dest t f.s i b).seed := by
  dsimp only
  rw [origin (f := f) win]
  exact DenseQueryCall.launched batch fold win


theorem complete (jobs : Masks.Jobs) (top : Masks.TopOK v.tops = true)
    (len : (DenseCausal.lead v).length = 138)
    (ready : (DenseLaunch.gkr (jobs 6) v e concrete).value.status = .ready l)
    (batch : answer (search ⟨l.seed,11⟩ concrete).value = some (n,d))
    (fold : answer (search (DenseProposal.work (resume v e l blank n d)
      (packet (DenseMixing.mix (jobs 6) (gamma d)) (resume v e l blank n d))) concrete).value =
        some (k,s))
    (win : answer (task (DenseMixing.mix (jobs 6) (gamma d)) s).value = some (i,b))
    (query : answer (DenseContest.search (DenseRace.spec
      (DenseQueryCall.seed (DenseMixing.mix (jobs 6) (gamma d)) s b)) a concrete).value = some (w,u)) :
    let t := DenseMixing.mix (jobs 6) (gamma d)
    let start := resume v e l blank n d
    let g := DenseConnection.next start (packet t start) k
    reaches (jobs 6) v e a (dest t g.s i b) w u := by
  let t := DenseMixing.mix (jobs 6) (gamma d)
  let start := resume v e l blank n d
  let g := DenseConnection.next start (packet t start) k
  have same : g.s.seed = s := (DenseConnection.from_worker fold).1
  have bs : (produce (jobs 6) v e concrete).value.batch.bind answer = some (n,d) := by
    rw [DenseProposal.issued ready batch]
    exact batch
  have fs : (produce (jobs 6) v e concrete).value.fold.bind answer = some (k,g.s.seed) := by
    rw [DenseProposal.issued ready batch,same]
    exact fold
  have ow : answer (task t g.s.seed).value = some (i,b) := by rw [same]; exact win
  obtain ⟨_,count,cursor,_⟩ := DenseHandoff.complete jobs top len ready batch fold win
  refine continuation (launch_seed (f := g) bs fs ow) count cursor ?_
  rw [origin (f := g) ow,same]
  exact query

#print axioms origin
#print axioms continuation
#print axioms launch_seed
#print axioms complete

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseReturn
