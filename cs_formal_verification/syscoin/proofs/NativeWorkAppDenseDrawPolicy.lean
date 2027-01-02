import NativeWorkAppDenseDrawTree

/-!
Suspend a worker controller at the first report. During the block only
the public lookup digest and the previously delivered regular replies
are used, in addition to the fixed tape. The worker controller receives
the same masked history when the final request has been answered.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawPolicy
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete


open DenseMix (Notice Instruction Policy)
open DenseDriver (Signal Controller)
open DenseDrawTree (Tree offer answers evalTree beginDraws)
open DenseDispatch (Oracle)
attribute [local irreducible] DenseMix.boot DenseMix.run DenseCascade.program
variable {m : Nat} {tape first : Words} {ctl : Controller}
variable {f : DenseMix.Frame} {q : Tree} {hs : List Notice}

def signals (hs : List Notice) := hs.filterMap fun x => match x with
  | .regular _ _ => none
  | .worker s => some s

def replies (hs : List Notice) := (hs.filterMap fun x => match x with
  | .regular _ d => some d
  | .worker _ => none).reverse

def trigger : List Signal → Option Words
  | .report _ :: .digest k :: rest =>
    if rest.any (fun s => match s with | .report _ => true | _ => false) then none
    else some k
  | _ => none

def fallback (m : Nat) (ctl : Controller) (ss : List Signal) : Instruction m :=
  match ctl ss with
  | none => .stop
  | some c => .worker c

def dispatch (m : Nat) (q : Tree) (ds : List Seed) (alt : Instruction m) : Instruction m :=
  match h : offer q ds with
  | none => alt
  | some k => .regular k (by rw [DenseDrawTree.wellSized q ds h]; omega)

def policy (m : Nat) (tape : Words) (ctl : Controller) : Policy m := fun history =>
  let ss := signals history
  match trigger ss with
  | none => fallback m ctl ss
  | some first => dispatch m (beginDraws tape first) (replies history) (fallback m ctl ss)

theorem outside (m : Nat) (off : trigger (signals hs) = none) :
    policy m tape ctl hs = fallback m ctl (signals hs) := by
  simp only [policy,off]

theorem answer (m : Nat) {k : Words}
    (active : trigger (signals hs) = some first)
    (next : offer (beginDraws tape first) (replies hs) = some k) :
    ∃ h, policy m tape ctl hs = .regular k h := by
  have size := DenseDrawTree.wellSized _ _ next
  simp only [policy,active,dispatch]
  split <;> rename_i hx
  · rw [next] at hx; contradiction
  rw [next] at hx
  cases Option.some.inj hx
  exact ⟨by rw [size]; omega,rfl⟩

theorem release (m : Nat) (active : trigger (signals hs) = some first)
    (done : offer (beginDraws tape first) (replies hs) = none) :
    policy m tape ctl hs = fallback m ctl (signals hs) := by
  simp only [policy,active,dispatch]
  split <;> first | rfl | rename_i hx; rw [done] at hx; contradiction

def push (H : Oracle) (f : DenseMix.Frame) (k : Words) :=
  DenseMix.regular f k (DenseJournal.read k H).value

theorem regular (H : Oracle) (f : DenseMix.Frame) (k : Words) :
    signals (push H f k).history = signals f.history ∧
    replies (push H f k).history = replies f.history ++ answers H [k] ∧
    (push H f k).cursor = f.cursor ∧ (push H f k).records = f.records := by
  simp [push,DenseMix.regular,signals,replies,answers]


theorem pushAll (H : Oracle) (f : DenseMix.Frame) (ks : List Words) :
    let out := ks.foldl (push H) f
    signals out.history = signals f.history ∧
    replies out.history = replies f.history ++ answers H ks ∧
    out.cursor = f.cursor ∧ out.records = f.records ∧ out.live = f.live := by
  induction ks generalizing f with
  | nil => simp [answers]
  | cons k ks ih =>
    obtain ⟨s,d,c,r,l⟩ := ih (push H f k)
    obtain ⟨ss,dd,cc,rr⟩ := regular H f k
    refine ⟨s.trans ss,?_,c.trans cc,r.trans rr,l⟩
    rw [List.foldl_cons,d,dd,List.append_assoc]
    rfl

theorem choice (m : Nat) (ctl : Controller) (H : Oracle)
    (active : trigger (signals f.history) = some first)
    {past ks : List Words} {k : Words}
    (parts : evalTree H (beginDraws tape first) = past ++ k::ks)
    (prev : replies f.history = answers H past) :
    ∃ h, policy m tape ctl f.history = .regular k h := by
  apply answer m active
  have step := DenseDrawTree.next (beginDraws tape first) H past.length
  rw [parts,List.take_left,List.getElem?_append_right (le_refl _),Nat.sub_self,
    List.getElem?_cons_zero] at step
  rwa [prev]

theorem finalChoice (m : Nat) (ctl : Controller) (H : Oracle)
    (active : trigger (signals f.history) = some first)
    (empty : replies f.history = []) :
    let keys := evalTree H (beginDraws tape first)
    let out := keys.foldl (push H) f
    policy m tape ctl out.history = fallback m ctl (signals f.history) := by
  intro keys out
  obtain ⟨sig,ds,_⟩ := pushAll H f keys
  change signals out.history = _ at sig
  change replies out.history = _ at ds
  rw [← sig]
  apply release m (first := first)
  · rwa [sig]
  · rw [ds,empty,List.nil_append]
    exact DenseDrawTree.completed _ _

theorem append {js : List DenseWorkers.Job} {tail : List DenseMixTrace.Row}
    (m : Nat) (ctl : Controller)
    (active : trigger (signals f.history) = some first)
    (past ks : List Words)
    (parts : evalTree concrete (beginDraws tape first) = past ++ ks)
    (prev : replies f.history = answers concrete past) :
    DenseMixTrace.posted (policy m tape ctl) js
      (ks.map DenseMixTrace.Row.regular ++ tail) f ↔
    DenseMixTrace.posted (policy m tape ctl) js tail (ks.foldl (push concrete) f) := by
  induction ks generalizing f past with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨h,act⟩ := choice m ctl concrete active parts prev
    rw [List.map_cons,List.cons_append,DenseMixTrace.posted,act,List.foldl_cons]
    change (k = k ∧ DenseMixTrace.posted _ _ _ (push concrete f k)) ↔ _
    rw [eq_self,true_and]
    obtain ⟨sig,ds,_⟩ := regular concrete f k
    exact ih (f := push concrete f k) (by rw [sig,active]) (past ++ [k])
      (by rw [parts,List.append_assoc,List.singleton_append])
      (by rw [ds,prev];simp only [answers,List.map_append])


def ledger (H : Oracle) (ks : List Words) : DensePrior.Log :=
  ks.map fun k => .full k (H k)

theorem prefixExecution (m : Nat) (ctl : Controller) (H : Oracle)
    (active : trigger (signals f.history) = some first)
    (live : DenseMix.proceed f = true)
    (past ks rest : List Words)
    (parts : evalTree H (beginDraws tape first) = past ++ ks ++ rest)
    (prev : replies f.history = answers H past) :
    DenseMix.run (policy m tape ctl) ks.length f H =
      ⟨ks.foldl (push H) f, ledger H ks⟩ := by
  induction ks generalizing f past with
  | nil => rw [List.length_nil,DenseMix.run]; rfl
  | cons k ks ih =>
    rw [List.append_assoc,List.cons_append] at parts
    obtain ⟨h,act⟩ := choice m ctl H active parts prev
    obtain ⟨sig,ds,_⟩ := regular H f k
    have step := ih (f := push H f k) (by rw [sig,active]) live (past ++ [k])
      (by rw [parts,List.append_assoc,List.append_assoc,List.singleton_append])
      (by rw [ds,prev];simp only [answers,List.map_append])
    rw [List.length_cons,DenseMix.run,ite_eq_left live,act]
    change (let a := DenseMix.run (policy m tape ctl) ks.length (push H f k) H
            (⟨a.value,[.full k (H k)] ++ a.log⟩ : DenseJournal.Entry DenseMix.Frame)) = _
    rw [step]
    rfl

theorem execute (m : Nat) (ctl : Controller) (H : Oracle) (tape : Words)
    (active : trigger (signals f.history) = some first)
    (live : DenseMix.proceed f = true)
    (empty : replies f.history = [])
    (size : first.length = 8) :
    let ks := evalTree H (beginDraws tape first)
    let y := DenseMix.run (policy m tape ctl) 24 f H
    y.log = ledger H ks ∧ y.value.cursor = f.cursor ∧
      y.value.records = f.records ∧ y.value.live = f.live ∧
      replies y.value.history = answers H ks ∧
      policy m tape ctl y.value.history = fallback m ctl (signals f.history) := by
  intro ks y
  have done := prefixExecution m ctl H active live [] ks []
    (tape := tape) (by rw [List.nil_append,List.append_nil]) empty
  have len : ks.length = 24 := DenseDrawTree.fixed_reply H tape first size
  rw [len] at done
  obtain ⟨_,ds,c,r,l⟩ := pushAll H f ks
  rw [empty,List.nil_append] at ds
  dsimp only [y]
  rw [done]
  exact ⟨rfl,c,r,l,ds,finalChoice m ctl H active empty⟩

#print axioms outside
#print axioms answer
#print axioms release
#print axioms regular
#print axioms pushAll
#print axioms choice
#print axioms finalChoice
#print axioms append
#print axioms prefixExecution
#print axioms execute

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawPolicy
