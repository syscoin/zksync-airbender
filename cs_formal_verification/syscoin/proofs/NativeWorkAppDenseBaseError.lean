import NativeWorkAppDenseAffineBase

/-!
Extract the verifier's actual commitments, gated words, fresh draw and
opening history from a received base update. No generated-message or
committed-table equality is assumed. Keep both mismatch cases explicit.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseError
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseBoundary (base)
open DenseWhir (Fold State Window)
open DensePaths (History Hit)
open DenseAffineBase (gap discrepancy)
open DenseShift (context forecast)
open DenseDispatch (concrete)
attribute [local irreducible] DenseWhir.ordered Whir.powers DenseAffineBase.leaves
attribute [local irreducible] DenseDepot.build Host.Tower.decode
attribute [local irreducible] DenseWhir.opens DenseWhir.commit DenseWhir.gate DenseWhir.fresh
local notation "dec6" => Host.Tower.decode
structure Receipt where
  cap : Words
  u : State
  outside : Words
  v : State
  data : Words
  s : State
  raw : Words
  x : State
  d : Elem
  y : State
  last : Window
  hits : List Hit

def ctx (f : Fold) (a : Elem) (p : Receipt) := DenseShift.context base f [a] p.d
def first (f : Fold) (p : Receipt) := DenseShift.start f p.outside p.data p.d p.y

structure Recorded (f z : Fold) (a : Elem) (p : Receipt) : Prop where
  header : DenseWhir.commit f.s 128 false = some (p.cap,p.u)
  outside : DenseWhir.gate p.u 11 1 = some (p.outside,p.v)
  value : DenseWhir.commit p.v 6 true = some (p.data,p.s)
  query : DenseWhir.gate p.s 21 31 = some (p.raw,p.x)
  fresh : DenseWhir.fresh p.x = some (p.d,p.y)
  draw : DenseShift.Fresh p.x p.y p.d
  read : DenseWhir.opens (ctx f a p) (DenseWhir.ordered base p.raw) (first f p) = some p.last
  history : History (ctx f a p) (DenseWhir.ordered base p.raw) (first f p).stack p.last.stack p.hits
  result : z = DenseShift.finish f p.cap p.y p.last

variable {f z : Fold} {a g : Elem} {p : Receipt}

theorem recorded (ok : DenseWhir.update base f [a] = some z) :
    ∃ p, Recorded f z a p := by
  simp only [DenseWhir.update,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨cap,u⟩,head,⟨out,v⟩,draw,⟨data,s⟩,value,⟨raw,x⟩,gate,⟨d,y⟩,fresh,b,opened,eq⟩ := ok
  have run : DenseWhir.opens (DenseShift.context base f [a] d) (DenseWhir.ordered base raw)
      (DenseShift.start f out data d y) = some b := opened
  obtain ⟨hits,hist⟩ := DensePaths.project run
  exact ⟨⟨cap,u,out,v,data,s,raw,x,d,y,b,hits⟩,head,draw,value,gate,fresh,DenseShift.fresh_at fresh,
    run,hist,(Option.some.inj eq).symm⟩

theorem order (h : Recorded f z a p) :
    (p.hits.map fun x => x.q.input).Perm (List.range 328) ∧ p.hits.length = 328 ∧
      (p.hits.map fun x => x.q.input).Nodup := by
  obtain ⟨perm,len,nodup,_⟩ := DensePaths.occurrence (c := ctx f a p) (raw := p.raw) h.history
  exact ⟨perm,len,nodup⟩

noncomputable section

def capOf (jobs : Masks.Jobs) :=
  (DenseDepot.build (DenseAffineBase.leaves jobs) concrete).value.cap

def conflict (jobs : Masks.Jobs) (f : Fold) (a : Elem) (p : Receipt) :=
  ∃ h ∈ p.hits, Hit.bad (ctx f a p) (DenseAffineBase.leaves jobs) h

def agree (jobs : Masks.Jobs) (p : Receipt) :=
  ∀ h ∈ p.hits, h.data = DenseAffineBase.leaves jobs h.q.tree

theorem agreement (h : Recorded f z a p) (jobs : Masks.Jobs) (same : f.cap = capOf jobs) :
    agree jobs p ∨ conflict jobs f a p := by
  have bound : DensePaths.Bound (DenseAffineBase.leaves jobs) 20 f.cap := by
    rw [same]
    exact DenseDepot.bound _
  exact DensePaths.agreement (c := ctx f a p) bound h.history

theorem corrected (h : Recorded f z a p) (jobs : Masks.Jobs) (same : agree jobs p)
    (weights : f.gamma = Whir.powers g 32) (arity : f.z.length = 23) :
    let t := DenseBaseEval.table jobs g a
    gap t z = gap t f + discrepancy t p.outside p.data * dec6 p.d := by
  let t := DenseBaseEval.table jobs g a
  obtain ⟨hs,hist,eq⟩ := DenseShift.accounting (r := base) (f := f) (d := p.d) (as := [a])
    t (fun _ => DenseShift.bounded) h.read
  have align : hs = p.hits := (DensePaths.unique hist h.history).2
  subst hs
  rw [DenseShift.posted hist same] at eq
  have val := DenseShift.difference (cap := p.cap) (outside := p.outside)
    (data := p.data) (y := p.y) (raw := p.raw) eq
  rw [DenseAffineBase.value weights arity] at val
  rw [h.result]
  exact val.symm

theorem cases_of_update (h : Recorded f z a p) (jobs : Masks.Jobs)
    (weights : f.gamma = Whir.powers g 32) (arity : f.z.length = 23) :
    let t := DenseBaseEval.table jobs g a
    f.cap ≠ capOf jobs ∨ conflict jobs f a p ∨
      (agree jobs p ∧ gap t z = gap t f + discrepancy t p.outside p.data * dec6 p.d) := by
  by_cases bound : f.cap = capOf jobs
  · rcases agreement h jobs bound with matched | bad
    · exact .inr (.inr ⟨matched,corrected h jobs matched weights arity⟩)
    · exact .inr (.inl bad)
  · exact .inl bound

#print axioms recorded
#print axioms order
#print axioms agreement
#print axioms corrected
#print axioms cases_of_update

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBaseError
