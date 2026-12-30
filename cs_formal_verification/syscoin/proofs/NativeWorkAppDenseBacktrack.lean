import NativeWorkAppDenseSavedCall

/-!
Invert the three pre-query returns in order. A successful query launch
requires more than the presence of nonce fields in a transcript.
The GKR caller must have actually returned a layer, and each earlier
search must have issued its recorded answer on this same table.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBacktrack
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
variable {v : View} {e : Words} {j : Masks.Job} {H : Oracle}
    {n k i : Nat} {d s b : Seed}

theorem result {q : DenseJournal.Entry DenseProposal.Output} {xs : Words}
    {t : DensePrior.Log} {f g : DenseDriver.Result}
    (eq : q = ⟨⟨xs,some f,some g⟩,t⟩) :
    q.value.batch.bind answer = answer f ∧ q.value.fold.bind answer = answer g := by
  subst q
  exact ⟨rfl,rfl⟩

theorem produced
    (bs : (produce j v e H).value.batch.bind answer = some (n,d))
    (fs : (produce j v e H).value.fold.bind answer = some (k,s)) :
    ∃ l, (DenseLaunch.gkr j v e H).value.status = .ready l ∧
      answer (search ⟨l.seed,11⟩ H).value = some (n,d) ∧
      let x := resume v e l blank n d
      answer (search (DenseProposal.work x (packet (DenseMixing.mix j (gamma d)) x)) H).value =
        some (k,s) := by
  cases ready : (DenseLaunch.gkr j v e H).value.status with
  | stopped pos why =>
    rw [DenseProposal.stopped pos why ready] at fs
    cases fs
  | ready l =>
    cases batch : answer (search ⟨l.seed,11⟩ H).value with
    | none =>
      rw [DenseProposal.exhausted ready batch] at fs
      cases fs
    | some pair =>
      obtain ⟨m,u⟩ := pair
      obtain ⟨left,right⟩ := result (DenseProposal.issued ready batch)
      have eq := Option.some.inj (bs.symm.trans (left.trans batch))
      cases eq
      exact ⟨l,rfl,batch,right.symm.trans fs⟩

theorem prior (j : Masks.Job) (v : View) (e : Words) (H : Oracle) :
    (DenseOutside.run j v e H).value.prior = (produce j v e H).value := by
  have aux (p : DenseProposal.Output) : (DenseOutside.after j p H).value.prior = p := by
    unfold DenseOutside.after
    cases p.batch.bind answer with
    | none => rfl
    | some pair =>
      obtain ⟨_,_⟩ := pair
      cases p.fold.bind answer with
      | none => rfl
      | some pair => cases pair; rfl
  unfold DenseOutside.run
  exact aux (produce j v e H).value

theorem issued {q : DenseJournal.Entry DenseOutside.Output} {p : DenseProposal.Output}
    {t : DensePrior.Log} {xs : Words} {f : DenseDriver.Result}
    (eq : q = ⟨⟨xs,p,some f⟩,t⟩) :
    q.value.outside.bind answer = answer f := by subst q; rfl

theorem outside
    (bs : (DenseOutside.run j v e H).value.prior.batch.bind answer = some (n,d))
    (fs : (DenseOutside.run j v e H).value.prior.fold.bind answer = some (k,s))
    (ow : (DenseOutside.run j v e H).value.outside.bind answer = some (i,b)) :
    answer (DenseQueryCall.outside (DenseMixing.mix j (gamma d)) s H).value = some (i,b) := by
  rw [prior] at bs fs
  exact (issued (DenseOutside.issued bs fs)).symm.trans ow

theorem launch {seed : Seed}
    (hit : DenseQueryCall.launch j (DenseOutside.run j v e H).value = some seed) :
    ∃ l n d k s i b, (DenseLaunch.gkr j v e H).value.status = .ready l ∧
      answer (search ⟨l.seed,11⟩ H).value = some (n,d) ∧
      (let x := resume v e l blank n d
       answer (search (DenseProposal.work x (packet (DenseMixing.mix j (gamma d)) x)) H).value =
         some (k,s)) ∧
      answer (DenseQueryCall.outside (DenseMixing.mix j (gamma d)) s H).value = some (i,b) ∧
      DenseQueryCall.seed (DenseMixing.mix j (gamma d)) s b = seed := by
  simp only [DenseQueryCall.launch,Bind.bind,pure] at hit
  obtain ⟨⟨n,d⟩,bs,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨k,s⟩,fs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨i,b⟩,ow,eq⟩ := Option.bind_eq_some_iff.mp h
  have win := outside bs fs ow
  rw [prior] at bs fs
  obtain ⟨l,ready,batch,fold⟩ := produced bs fs
  exact ⟨l,n,d,k,s,i,b,ready,batch,fold,win,Option.some.inj eq⟩
#print axioms result
#print axioms produced
#print axioms prior
#print axioms issued
#print axioms outside
#print axioms launch

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBacktrack
