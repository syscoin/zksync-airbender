import NativeWorkAppDenseBaseLoss

/-!
Start with a discrepancy in the actual received frame. Keep the same
GKR state and received WHIR session across the earlier event alternatives,
batch, first quadratic, base update and the remaining verifier schedule.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixError
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Fold)
open DenseReceived (Session Verified)
open DenseBatch (Earlier RootHit)
attribute [local irreducible] DenseWhir.front DenseWhir.schedule DenseWhir.replay
attribute [local irreducible] DenseProduct.products DenseProduct.standards DenseGkr.begin?
attribute [local irreducible] DenseWhir.checkedLayer DenseGkr.runLayer DenseWhir.round
local notation "dec6" => Host.Tower.decode
noncomputable section

def events (v : View) (e ref : Words) (s : Session) (a b : DenseGkr.State)
    (jobs : Masks.Jobs) :=
  Earlier ⟨jobs,v.tops,e⟩ ref a b s.gkr ∨
    RootHit (DenseBatch.gap jobs s.gkr) 31 s.batchSeed ∨ DenseBaseLoss.remaining s v jobs

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem through (h : Verified v e ref tape calls reads actions u s)
    (top : Masks.TopOK v.tops = true) (jobs : Masks.Jobs)
    (diff : ¬ Weighted.Matches jobs v.tops e 6 ref) :
    ∃ a b,
      DenseGkr.begin? v e ref ⟨0,tape,calls,0,reads,actions⟩ = some a ∧
      (tape.drop 138).take 192 = ref ∧ Reduction.frame ref 6 = true ∧
      DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b ∧
      b.rest.pos = 7290 ∧ b.rest.tape = tape.drop 7290 ∧ b.rest.calls = calls.drop 3780 ∧
      DenseProduct.standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some s.gkr ∧
      events v e ref s a b jobs := by
  obtain ⟨a,b,r,start,frame,check,prod,pos,rem,req,steps,front,alt⟩ :=
    DenseStandard.discrepancy (DenseReceived.replay h) top jobs diff
  have eq : r = s.gkr := Option.some.inj (front.symm.trans h.front)
  subst r
  refine ⟨a,b,start,frame,check,prod,pos,rem,req,steps,?_⟩
  rcases alt with entry | product | ⟨_,res⟩
  · exact .inl (.inl entry)
  · exact .inl (.inr (.inl product))
  · rcases DenseBatch.standard res with early | nz
    · exact .inl (.inr (.inr early))
    · rcases DenseBatch.branch h.batch nz with root | bad
      · exact .inr (.inl root)
      · exact .inr (.inr (DenseBaseLoss.carry h jobs bad))

theorem inclusion (ok : DenseWhir.replay v e ref tape calls reads actions = some u)
    (top : Masks.TopOK v.tops = true) :
    ∃ s, Verified v e ref tape calls reads actions u s ∧
      s.opening.hits.length = 328 ∧ s.post.z.length = 23 ∧
      ∀ jobs, ¬ Weighted.Matches jobs v.tops e 6 ref →
        ∃ a b, DenseGkr.begin? v e ref ⟨0,tape,calls,0,reads,actions⟩ = some a ∧
          DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b ∧
          DenseProduct.standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some s.gkr ∧
          events v e ref s a b jobs := by
  obtain ⟨s,h,_,count,dim,_⟩ := DenseFirstRound.received ok
  refine ⟨s,h,count,dim,fun jobs diff => ?_⟩
  obtain ⟨a,b,start,_,_,prod,_,_,_,steps,loss⟩ := through h top jobs diff
  exact ⟨a,b,start,prod,steps,loss⟩

#print axioms through
#print axioms inclusion

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePrefixError
