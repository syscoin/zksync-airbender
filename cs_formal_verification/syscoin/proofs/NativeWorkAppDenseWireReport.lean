import NativeWorkAppDenseWireBase

/-!
Registered standalone inclusion with arbitrary received data.
The physical comparison job is selected after the session. Keep
the reference and actual-wire conclusions for that same execution.
A root set for a fixed message is not a probability bound.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWireReport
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
open CPU.Bridge.Sequence
open DenseWhir (Fold)
open DenseReceived (Verified Session)
open DenseBatch (Earlier RootHit gamma)
open DenseBoundary (base)
open DenseFirstRound (quadratic targetTable mixed)
open DenseQuadratic (Wrong)
attribute [local irreducible] DenseWhir.ordered DenseWhir.schedule DenseWhir.replay DenseWhir.front
attribute [local irreducible] DenseGkr.begin? DenseWhir.begin? DenseProduct.products
attribute [local irreducible] DenseWhir.checkedLayer DenseGkr.runLayer Host.Tower.decode
attribute [local irreducible] DenseProduct.standards DenseWhir.round DenseWhir.registered
local notation "dec6" => Host.Tower.decode
noncomputable section

def after (s : Session) (jobs : Masks.Jobs) (u : Fold) :=
  RootHit (quadratic s jobs) 2 s.foldSeed ∨
  (Wrong (targetTable s jobs) s.next ∧
    (DenseShift.Root (DenseWireBase.actual s jobs) base s.opening.x ∨
      (Wrong (targetTable s jobs) s.post ∧
        DenseWireFlow.Event (targetTable s jobs) s.post DenseWhir.schedule.tail u)))

def events (v : View) (e ref : Words) (s : Session) (a b : DenseGkr.State)
    (jobs : Masks.Jobs) (u : Fold) :=
  Earlier ⟨jobs,v.tops,e⟩ ref a b s.gkr ∨
    RootHit (DenseBatch.gap jobs s.gkr) 31 s.batchSeed ∨
    (DenseBatch.Wrong jobs s.f s.batchSeed ∧
      DenseBaseLoss.remaining s v jobs ∧ after s jobs u)

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem carry (h : Verified v e ref tape calls reads actions u s) (jobs : Masks.Jobs)
    (bad : DenseBatch.Wrong jobs s.f s.batchSeed) : after s jobs u := by
  have prev : Wrong (mixed s jobs) s.f := DenseQuadratic.initial h.batch bad
  rcases DenseQuadratic.branch h.draw prev with root | next
  · exact .inl root
  refine .inr ⟨next,?_⟩
  rcases DenseWireShift.carry (DenseWireShift.base h.receipt) next with hit | post
  · exact .inl hit
  · exact .inr ⟨post,DenseWireFlow.later h.tail post⟩

theorem discrepancy (h : Verified v e ref tape calls reads actions u s)
    (top : Masks.TopOK v.tops = true) (jobs : Masks.Jobs)
    (diff : ¬ Weighted.Matches jobs v.tops e 6 ref) :
    ∃ a b, DenseGkr.begin? v e ref ⟨0,tape,calls,0,reads,actions⟩ = some a ∧
      DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b ∧
      DenseProduct.standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some s.gkr ∧
      events v e ref s a b jobs u := by
  obtain ⟨a,b,g,lo,hi,f,seed,start,prod,steps,front,x,y,entry,batch,_,alt⟩ :=
    DenseBatch.discrepancy (DenseReceived.replay h) top jobs diff
  have eq : g = s.gkr := Option.some.inj (front.symm.trans h.front)
  have left : lo = s.lo := Option.some.inj (x.symm.trans h.low)
  have right : hi = s.hi := Option.some.inj (y.symm.trans h.high)
  subst g lo hi
  have beginEq : f = s.f := Option.some.inj (entry.symm.trans h.begin_)
  subst f
  have seedEq := batch.result.symm.trans h.batch.result
  subst seed
  refine ⟨a,b,start,prod,steps,?_⟩
  rcases alt with early | root | bad
  · exact .inl early
  · exact .inr (.inl root)
  · exact .inr (.inr ⟨bad,DenseBaseLoss.carry h jobs bad,carry h jobs bad⟩)

theorem registered {owner : Words} {startMem eventMem st ev : List NC4.Sparse.Byte}
    (ok : DenseWhir.registered owner e ref tape calls reads actions startMem eventMem st ev = true) :
    ∃ v run u s rs es, owner = image v ∧ Masks.TopOK v.tops = true ∧
      readRun startMem eventMem = some run ∧
      checkedDraw (seed v) run startMem eventMem e = true ∧
      Verified v e ref tape calls reads actions u s ∧
      u.s.c.tape = [] ∧ u.s.c.calls = [] ∧ u.s.c.reads = [] ∧ u.s.c.actions = [] ∧
      u.s.c.prior = 173 ∧ EventWire.checkPair st ev = some (rs,es) ∧
      rs.length = 36 ∧ es.length = 72 ∧
      (∀ k w, u.s.history.reverse[k]? = some w →
        ∃ r a b, rs[k]? = some r ∧ es[2*k]? = some a ∧ es[2*k+1]? = some b ∧
          DenseWhir.recordOK (w,r,a,b) k = true) ∧
      ∀ jobs, ¬ Weighted.Matches jobs v.tops e 6 ref →
        ∃ a b, DenseGkr.begin? v e ref ⟨0,tape,calls,0,reads,actions⟩ = some a ∧
          DenseProduct.products.foldlM (DenseGkr.runLayer Blake.hashes) a = some b ∧
          DenseProduct.standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some s.gkr ∧
          events v e ref s a b jobs u := by
  obtain ⟨v,run,img,top,mem,draw,_,accepted⟩ := DenseWhir.from_owner ok
  obtain ⟨_,u,rs,es,_,_,_,_,replay,pt,pc,pr,pa,n,_,data,nr,ne,check⟩ :=
    DenseWhir.coverage accepted
  obtain ⟨s,h⟩ := DenseReceived.extract replay
  exact ⟨v,run,u,s,rs,es,img,top,mem,draw,h,pt,pc,pr,pa,n,data,nr,ne,check,discrepancy h top⟩

#print axioms carry
#print axioms discrepancy
#print axioms registered

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWireReport
