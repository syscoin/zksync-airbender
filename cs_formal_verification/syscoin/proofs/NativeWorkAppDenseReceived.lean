import NativeWorkAppDenseBaseError

/-!
Start at a received replay, before choosing the job against which to
compare it. Recover the two initial paid challenges and the exact
opening session. The tail runs on the state returned by that session.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseReceived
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
open DenseWhir (Fold)
open DenseBatch (gamma)
open DenseBoundary (base)
open DenseAffineBase (gap discrepancy)
open DenseQuadratic (Draw transition)
open Polynomial
attribute [local irreducible] Host.Tower.decode DenseWhir.ordered Whir.powers
attribute [local irreducible] DenseWhir.update DenseWhir.foldOne DenseWhir.round DenseWhir.begin?
attribute [local irreducible] DenseWhir.front DenseWhir.schedule DenseShift.context
local notation "dec6" => Host.Tower.decode
structure Session where
  gkr : DenseGkr.State
  lo : Word
  hi : Word
  f : Fold
  batchSeed : Seed
  z : Elem
  zs : List Elem
  words : Words
  foldSeed : Seed
  next : Fold
  opening : DenseBaseError.Receipt
  post : Fold

structure Verified (v : View) (e ref tape calls reads actions : Words) (u : Fold) (s : Session) :
    Prop where
  front : DenseWhir.front v e ref tape calls reads actions = some s.gkr
  low : tape[136]? = some s.lo
  high : tape[137]? = some s.hi
  begin_ : DenseWhir.begin? v e s.lo s.hi s.gkr = some s.f
  batch : DenseBatch.Batch v e s.lo s.hi s.gkr s.f s.batchSeed
  fold : DenseWhir.foldOne 7 (s.f,[]) = some (s.next,[gamma s.foldSeed])
  draw : DenseQuadratic.Draw 7 s.f s.next s.z s.zs s.words s.foldSeed
  update : DenseWhir.update base s.next [gamma s.foldSeed] = some s.post
  receipt : DenseBaseError.Recorded s.next s.post (gamma s.foldSeed) s.opening
  tail : DenseWhir.schedule.tail.foldlM DenseWhir.round s.post = some u

variable {v : View} {e ref tape calls reads actions : Words} {u : Fold} {s : Session}

theorem cut (f : Fold) :
    DenseWhir.round f base = (do
      let (g,as) ← DenseWhir.foldOne 7 (f,[])
      DenseWhir.update base g as) := by
  unfold DenseWhir.round
  change (([0] : List Nat).foldlM (fun q _ => DenseWhir.foldOne 7 q) (f,[])).bind _ = _
  simp only [List.foldlM_cons,List.foldlM_nil,Bind.bind,pure,Option.bind_assoc,Option.bind_some,
    show base.oodBits = 11 by rfl,show (11:Nat) ≠ 0 by decide,↓reduceIte]

theorem extract (ok : DenseWhir.replay v e ref tape calls reads actions = some u) :
    ∃ s, Verified v e ref tape calls reads actions u s := by
  simp only [DenseWhir.replay,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨g,front,lo,left,hi,right,f,entry,tail⟩ := ok
  obtain ⟨d,batch⟩ := DenseBatch.actual entry
  have list : DenseWhir.schedule = base :: DenseWhir.schedule.tail := by
    unfold DenseWhir.schedule; rfl
  rw [list,List.foldlM_cons] at tail
  simp only [Bind.bind,Option.bind_eq_some_iff] at tail
  obtain ⟨t,r,rest⟩ := tail
  rw [cut] at r
  simp only [Bind.bind,Option.bind_eq_some_iff] at r
  obtain ⟨⟨next,as⟩,step,update⟩ := r
  obtain ⟨z,zs,xs,b,draw,rfl⟩ := DenseQuadratic.step step
  obtain ⟨p,run⟩ := DenseBaseError.recorded update
  exact ⟨⟨g,lo,hi,f,d,z,zs,xs,b,next,p,t⟩,front,left,right,entry,batch,step,draw,update,run,rest⟩

theorem replay (h : Verified v e ref tape calls reads actions u s) :
    DenseWhir.replay v e ref tape calls reads actions = some u := by
  have list : DenseWhir.schedule = base :: DenseWhir.schedule.tail := by
    unfold DenseWhir.schedule; rfl
  simp only [DenseWhir.replay,h.front,h.low,h.high,h.begin_,Bind.bind,Option.bind_some]
  rw [list,List.foldlM_cons,cut]
  simp only [h.fold,h.update,Bind.bind,Option.bind_some]
  exact h.tail

theorem iff_replay :
    DenseWhir.replay v e ref tape calls reads actions = some u ↔
      ∃ s, Verified v e ref tape calls reads actions u s :=
  ⟨extract,fun ⟨_,h⟩ => replay h⟩

theorem fields (h : Verified v e ref tape calls reads actions u s) :
    s.next.z.length = 23 ∧ s.next.gamma = Whir.powers (gamma s.batchSeed) 32 ∧
      s.next.cap = v.init ∧ s.next.entries = [] := by
  have dim := h.batch.dimension
  rw [← h.batch.point,h.draw.shape,List.length_cons] at dim
  have sl : s.zs.length = 23 := by omega
  obtain ⟨_,es,cap⟩ := h.batch.init
  rw [h.draw.next]
  simp only [DenseQuadratic.transition,sl,h.batch.weights,cap,es,List.map_nil,and_self]

theorem updated (h : Verified v e ref tape calls reads actions u s) :
    s.post.z.length = 23 ∧ s.post.cap = s.opening.cap ∧ s.post.s.seed = s.opening.y.seed := by
  rw [h.receipt.result]
  exact ⟨(fields h).1,rfl,rfl⟩

#print axioms cut
#print axioms extract
#print axioms replay
#print axioms iff_replay
#print axioms fields
#print axioms updated

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseReceived
