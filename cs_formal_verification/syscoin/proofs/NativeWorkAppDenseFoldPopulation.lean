import NativeWorkAppDenseFoldCapture
import NativeWorkAppDenseFoldResidual
import NativeWorkActionReadback
import NativeWorkFirstCoverage
import NativeWorkReducedLog
import NativeWorkReleaseCensus
import NativeWorkOpeningMass
import NativeWorkTraceCover
import NativeWorkReleaseSymbolic
import NativeWorkReleaseCoverageCount
import NativeWorkReleaseDebits
import NativeWorkDispatchRecord
import NativeWorkFixedExecution
import NativeWorkSourceReadback

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.FoldReplay
open WorkView WorkStops.CPU WorkStops.CPU.Bridge
open FixedExecution (State Driver Row Event Past journal drive step inspect nextStage)
open ReleaseCensus (TableRow)
open ReleaseCoverageCount (answer)
attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Fintype.card

variable {B K A : Type}

def stop {U : Type} (b : FixedExecution.Bound U) (m : FixedExecution.Engine B K A)
    (g : TableRow) := ReleaseCensus.view b m (ReleaseCensus.runLog b m g)

section Tables
variable (s : Scenario Request K) (g : TableRow)

theorem read_at (j : Request) (x : Visible) (newer older : Seen Request)
    (atX : visible s (trace s g) = newer ++ (j,x) :: older) :
    ∃ d, s.next older = some (j,d) ∧ x = answer s g j d := by
  let P := fun h : Seen Request => ∀ t, h = t ++ (j,x) :: older →
    ∃ d, s.next older = some (j,d) ∧ x = answer s g j d
  have go (n : Nat) (h : Seen Request) (ok : P h) :
      P (play s.next (answer s g) n h) := by
    induction n generalizing h with
    | zero => exact ok
    | succ n ih =>
      rw [play]
      cases ask : s.next h with
      | none => exact ok
      | some q =>
        obtain ⟨k,d⟩ := q
        apply ih
        intro t eq
        cases t with
        | nil =>
          obtain ⟨pair,tail⟩ := List.cons.inj eq
          obtain ⟨jk,reply⟩ := Prod.mk.inj pair
          subst k
          subst h
          exact ⟨d,ask,reply.symm⟩
        | cons y ys => exact ok ys (List.cons.inj eq).2
  rw [ReleaseCoverageCount.played] at atX
  exact go s.fuel [] (by intro t ht; have len := congrArg List.length ht; simp at len) newer atX

theorem repeated (j : Request) (x y : Visible) (u v a b : Seen Request)
    (left : visible s (trace s g) = u ++ (j,x) :: v)
    (right : visible s (trace s g) = a ++ (j,y) :: b) :
    HashRead.first x = HashRead.first y ∧ (s.next v = s.next b → x = y) := by
  obtain ⟨d,h,rfl⟩ := read_at s g j x u v left
  obtain ⟨e,k,rfl⟩ := read_at s g j y a b right
  constructor
  · unfold answer
    cases mode s j <;> cases d <;> cases e <;> rfl
  · intro eq
    have same := (Prod.mk.inj (Option.some.inj (h.symm.trans (eq.trans k)))).2
    rw [same]

theorem agrees (f : TableRow)
    (seen : ∀ j d, (j,answer s g j d) ∈ visible s (trace s g) →
      answer s f j d = answer s g j d) :
    visible s (trace s f) = visible s (trace s g) := by
  rw [ReleaseCoverageCount.played] at seen
  rw [ReleaseCoverageCount.played,ReleaseCoverageCount.played]
  exact ReleaseCoverageCount.same_play _ _ _ _ _ seen

end Tables

theorem stop_eq {U : Type} (b : FixedExecution.Bound U) (m : FixedExecution.Engine B K A)
    (g : TableRow) :
    stop b m g = visible (FixedExecution.stopped b (FixedExecution.driver b.app m))
      (trace (FixedExecution.stopped b (FixedExecution.driver b.app m)) g) := by
  exact (congrArg (ReleaseCensus.view b m) (ReleaseCensus.runLog_eq b m g)).trans
    (ReleaseCensus.view_eq b m _)

section Frames

private theorem grow (z : State B) (es : List (Event B)) :
    ∃ ys, (drive z es).frames = ys ++ z.frames := by
  induction es generalizing z with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    obtain ⟨ys,eq⟩ := ih (FixedExecution.step z e)
    change ∃ xs, (drive (FixedExecution.step z e) es).frames = xs ++ z.frames
    rw [eq]
    simp only [FixedExecution.step]
    split
    · rw [← List.singleton_append,← List.append_assoc]
      exact ⟨_,rfl⟩
    · exact ⟨ys,rfl⟩

variable (d : Driver B K A)

private theorem extend (n : Nat) (p : Past) (v : Seen Request) :
    ∃ ys, (inspect d n p v).state.frames = ys ++ (journal d p).frames := by
  induction n generalizing p v with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    have add (x : Sequence.Finished Request) (u : Seen Request) :
        ∃ ys, (inspect d n (x :: p) u).state.frames = ys ++ (journal d p).frames := by
      obtain ⟨ys,eq⟩ := ih (x :: p) u
      obtain ⟨zs,more⟩ := grow (journal d p) (d.block (journal d p) (x :: p))
      exact ⟨ys ++ zs,by rw [eq,journal,more,List.append_assoc]⟩
    rw [inspect]
    cases nextStage d p with
    | none => exact ⟨[],rfl⟩
    | some a =>
      dsimp only
      cases Sequence.cut a.part v with
      | right u t => exact add (a.close u) t
      | left u =>
        dsimp only
        cases a.part.call u with
        | some => exact ⟨[],rfl⟩
        | none => exact add (a.close u) []

private theorem push (n : Nat) (p : Past) (v : Seen Request) (x : Request × Visible) :
    ∃ ys, (inspect d n p (x :: v)).state.frames = ys ++ (inspect d n p v).state.frames := by
  induction n generalizing p v with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    have more := extend d (n+1) p (x :: v)
    rw [inspect,inspect]
    rw [inspect] at more
    cases pick : nextStage d p with
    | none => exact ⟨[],rfl⟩
    | some a =>
      rw [pick] at more
      dsimp only at more ⊢
      rw [Sequence.cut] at more ⊢
      cases cut : Sequence.cut a.part v with
      | right u t => exact ih (a.close u :: p) t
      | left u =>
        rw [cut] at more
        dsimp only at more ⊢
        cases act : a.part.call u with
        | none => exact ih (a.close u :: p) []
        | some q =>
          rw [act] at more
          exact more

def rows (v : Seen Request) := (FixedExecution.atView d v).state.frames.reverse

theorem appended (v more : Seen Request) : ∃ ys, rows d (more ++ v) = rows d v ++ ys := by
  induction more with
  | nil => exact ⟨[],(List.append_nil _).symm⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := push d d.count [] (xs ++ v) x
    change (FixedExecution.atView d (x :: (xs ++ v))).state.frames =
      b ++ (FixedExecution.atView d (xs ++ v)).state.frames at hb
    refine ⟨a ++ b.reverse,?_⟩
    rw [List.cons_append,rows,hb,List.reverse_append]
    exact (congrArg (· ++ b.reverse) ha).trans (List.append_assoc ..)

theorem retained (v more : Seen Request) {i : Nat} {r : FixedExecution.Row B}
    (hit : (rows d v)[i]? = some r) : (rows d (more ++ v))[i]? = some r := by
  obtain ⟨_,eq⟩ := appended d v more
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  rw [eq,List.getElem?_append_left lt,hit]

def charges (v : Seen Request) := Sequence.chronological (FixedExecution.bill d) v

theorem longer (v more : Seen Request) :
    ∃ ys, charges d (more ++ v) = charges d v ++ ys := by
  induction more with
  | nil => exact ⟨[],(List.append_nil _).symm⟩
  | cons x xs ih =>
    obtain ⟨ys,eq⟩ := ih
    refine ⟨ys ++ FixedExecution.bill d (xs ++ v),?_⟩
    change charges d (xs ++ v) ++ _ = _
    rw [eq,List.append_assoc]
    rfl

theorem before_reply {v : Seen Request} {i : Nat} {e : Start}
    (hit : (charges d v)[i]? = some e) :
    ∃ newer older j x k, v = newer ++ (j,x) :: older ∧
      i = (charges d older).length + k ∧ (FixedExecution.bill d older)[k]? = some e := by
  induction v with
  | nil => simp [charges,Sequence.chronological] at hit
  | cons a v ih =>
    change (charges d v ++ FixedExecution.bill d v)[i]? = some e at hit
    by_cases lt : i < (charges d v).length
    · rw [List.getElem?_append_left lt] at hit
      obtain ⟨newer,older,j,x,k,eq,h,bill⟩ := ih hit
      exact ⟨a :: newer,older,j,x,k,congrArg (List.cons a) eq,h,bill⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at hit
      exact ⟨[],v,a.1,a.2,_,rfl,(Nat.add_sub_of_le (Nat.le_of_not_gt lt)).symm,hit⟩

theorem aligned {v : Seen Request} {es : List Matches.Event}
    (h : Aligned (FixedInputs.plan (FixedExecution.compile d)) v es) :
    es.filterMap Matches.charge = charges d v := by
  rw [charges,FixedExecution.bill_eq]
  induction h with
  | nil => rfl
  | step _ paid ih => rw [List.filterMap_append,paid,ih,Sequence.chronological]

end Frames

#print axioms read_at
#print axioms repeated
#print axioms agrees
#print axioms stop_eq
#print axioms grow
#print axioms extend
#print axioms push
#print axioms appended
#print axioms retained
#print axioms longer
#print axioms before_reply
#print axioms aligned

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.FoldReplay

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldPopulation
open NC4.Sidecar (Words)
open NC4.Sparse (bytesOf wordsOf)
open Blocks.Concrete Blocks.WorkView
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open Blocks.Concrete.ReducedReader hiding Readout
open DenseFoldCapture (Archive Context ReleaseRow Packet StageRun StartEvent game drv history
  callerRows events fields Fields nonce Join Finding)
open DenseFoldResidual (Checked)
open DenseFirstCoverage (Programs)
open FoldReplay (rows charges)
open CPU.Bridge (trace)
open ReleaseCensus (TableRow)

attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit Fintype.card
  GuestPublication.replay GuestPublication.publication ReleaseReadback.model
  DenseWhir.replay DenseWhir.front DenseWhir.update DenseWhir.foldOne DenseDispatch.concrete
  DenseWorkers.inputs DenseWorkers.advance

abbrev ViewLog := Seen Blocks.Request
abbrev Frame := FixedExecution.Row

variable {U B K A : Type} {w : Context U B K A} {z : Archive}
variable {v : ReleaseRow U Words} {r : StageRun} {b c : LogReadback.Host}
variable {t : ViewLog} {k : Nat} {p : Packet} {a : ActionReadback.Data} {ws parent : Words}

def origin (w : Context U B K A) (v : ViewLog) :=
  (FoldReplay.rows (drv w) v)[0]?.map fun x => w.engine.fsv.input .unrolled x.product.body

theorem edge {rs : List (Frame B)} {x y : Frame B}
    (safe : FixedExecution.Chain rs) (first : rs.reverse[0]? = some x)
    (second : rs.reverse[1]? = some y) :
    x.task = .app ∧ y.task = .unrolled x.product.body := by
  induction safe with
  | nil => contradiction
  | @cons rs h chain step ih =>
    cases rs with
    | nil => contradiction
    | cons u us =>
      cases us with
      | nil =>
        have hx : u = x := Option.some.inj first
        have hy : h = y := Option.some.inj second
        subst u
        subst h
        cases chain with
        | cons _ act =>
          have task : x.task = .app := (FixedExecution.Phase.proving.inj act).symm
          rw [FixedExecution.frontier,FixedExecution.after,task] at step
          exact ⟨task,(FixedExecution.Phase.proving.inj step).symm⟩
      | cons l ls =>
        rw [List.reverse_cons,List.getElem?_append_left (by simp)] at first
        rw [List.reverse_cons,List.getElem?_append_left (by simp)] at second
        exact ih first second

theorem issued {x : Frame B} (pos : (FoldReplay.rows (drv w) t)[k]? = some x) :
    ∃ pre, FixedExecution.Reached (drv w) pre ∧
      (FixedExecution.atView (drv w) t).state =
        FixedExecution.pipeline w.bound.app w.engine pre ∧
      GuestPublication.Issued w.bound.app w.engine pre x := by
  obtain ⟨pre,path,eq⟩ := FixedExecution.reached (drv w) (drv w).count [] t .start
  have link : (FixedExecution.atView (drv w) t).state =
      FixedExecution.pipeline w.bound.app w.engine pre := eq.trans (FixedExecution.pipeline_eq ..)
  refine ⟨pre,path,link,GuestPublication.issued path ?_⟩
  rw [← link,← List.mem_reverse]
  exact List.mem_of_getElem? pos

theorem stable_origin (w : Context U B K A) (v more : ViewLog) {tape : Words}
    (src : origin w v = some tape) : origin w (more ++ v) = some tape := by
  obtain ⟨x,h,e⟩ := Option.map_eq_some_iff.mp src
  exact Option.map_eq_some_iff.mpr ⟨x,FoldReplay.retained _ v more h,e⟩

structure Bundle where
  command : Nat
  producer : LogReadback.Host
  consumer : LogReadback.Host
  run : StageRun
  layer : NativeChain.Layer
  cells : List (Option Packet)

structure Registry where
  programs : Programs
  entries : List (Option Bundle)

def matchesTape (tape : Words) (o : Option Bundle) : Option Bundle := do
  let u ← o
  if u.consumer.tape = bytesOf tape then some u else none

def index (l : Registry) (tape : Words) :=
  l.entries.filterMap (matchesTape tape)

def single (l : Registry) (tape : Words) : Option Bundle :=
  match index l tape with
  | [u] => some u
  | _ => none

variable {l : Registry} {u : Bundle}

theorem single_iff : single l parent = some u ↔ index l parent = [u] := by
  constructor
  · unfold single
    split
    · rename_i a h
      intro eq
      cases Option.some.inj eq
      exact h
    · intro eq
      contradiction
  · intro h
    rw [single,h]

theorem indexed (found : single l parent = some u) :
    some u ∈ l.entries ∧ u.consumer.tape = bytesOf parent := by
  have mem : u ∈ index l parent := by
    rw [single_iff.mp found]
    exact List.mem_singleton_self _
  obtain ⟨slot,inside,read⟩ := List.mem_filterMap.mp mem
  unfold matchesTape at read
  obtain ⟨b,pos,test⟩ := Option.bind_eq_some_iff.mp read
  split at test
  · rename_i same
    cases Option.some.inj test
    exact ⟨pos ▸ inside,same⟩
  · contradiction

theorem duplicate {a b : Bundle} {before after : List Bundle}
    (collision : index l parent = before ++ a :: b :: after) : single l parent = none := by
  cases h : single l parent with
  | none => rfl
  | some q =>
    have len := congrArg List.length ((single_iff.mp h).symm.trans collision)
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    omega

def registered [DecidableEq U] (w : Context U B K A) (i : Nat) : Bool :=
  decide (SourceReadback.registrations w.reg = w.commands.map GuestPublication.Command.scope ∧
    SubmissionBinding.index w.commands w.bound.app.scope = some i) &&
  ReleaseIndependent.owner w.bound (ReleaseIndependent.prepare w.commands) (some i)

def dispatch (w : Context U B K A) (x y : Frame B) (u : Bundle) : Bool :=
  let b := u.producer
  let c := u.consumer
  decide (b.number = 0 ∧ b.status = .returned ∧ b.header = bytesOf b.entry.input.header ∧
    b.caps = bytesOf b.entry.result.caps ∧ b.registers = bytesOf b.entry.result.registers ∧
    b.entry.result.registers = RegisterTrace.observed ∧
    c.number = 1 ∧ c.header = bytesOf c.entry.input.header) &&
  DispatchRecord.checkRows w.bound.app w.engine.fsv [x,y] [b.launch,c.launch]
    [b.entry.input,c.entry.input] &&
  DispatchExit.joined b.entry c.entry

def debit (u : Bundle) := u.run.events.filterMap CPU.Matches.charge

def eligible (w : Context U B K A) (v : ViewLog) (u : Bundle) : Bool :=
  CPU.Matches.stageOK u.run &&
    CPU.dispatchOK u.run.dispatch (CPU.Matches.results u.run) u.layer &&
    decide ((charges (drv w) v).take (debit u).length = debit u)

section Registered
variable [DecidableEq U]

def route (w : Context U B K A) (l : Registry) (v : ViewLog) : Option Bundle := do
  let x ← (FoldReplay.rows (drv w) v)[0]?
  let y ← (FoldReplay.rows (drv w) v)[1]?
  let u ← single l (w.engine.fsv.input .unrolled x.product.body)
  if registered w u.command = true ∧ dispatch w x y u = true ∧ eligible w v u = true
    then some u else none

structure Routed (w : Context U B K A) (l : Registry) (v : ViewLog)
    (u : Bundle) (x y : Frame B) : Prop where
  first : (FoldReplay.rows (drv w) v)[0]? = some x
  second : (FoldReplay.rows (drv w) v)[1]? = some y
  chosen : single l (w.engine.fsv.input .unrolled x.product.body) = some u
  owner : registered w u.command = true
  pair : dispatch w x y u = true
  cpu : eligible w v u = true

def authorizedApp (w : Context U B K A) (t : ViewLog) : Option (Nat × Frame B) := do
  let i ← SubmissionBinding.index w.commands w.bound.app.scope
  let x ← (FoldReplay.rows (drv w) t)[0]?
  if registered w i then some (i,x) else none

theorem app_iff {i : Nat} {x : Frame B} :
    authorizedApp w t = some (i,x) ↔
      registered w i = true ∧ (FoldReplay.rows (drv w) t)[0]? = some x := by
  constructor
  · intro h
    unfold authorizedApp at h
    obtain ⟨j,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,atY,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i yes
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨yes,atY⟩
    · contradiction
  · rintro ⟨yes,atX⟩
    have own := yes
    simp only [registered,Bool.and_eq_true,decide_eq_true_eq] at own
    have idx := own.1.2
    simp only [authorizedApp,Bind.bind,idx,Option.bind_some,atX]
    exact ite_eq_left yes

theorem source {i : Nat} {x : Frame B} (found : authorizedApp w t = some (i,x)) :
    x.task = .app ∧
    (∀ more, authorizedApp w (more ++ t) = some (i,x)) ∧
    ∃ e, SubmissionBinding.commandAt w.commands w.bound = some e ∧
      w.commands[i]? = some e.cmd ∧ w.bound.guest = e.run.guest ∧
      w.bound.app = ⟨e.cmd.scope,e.cmd.config,e.cmd.id,e.cmd.loaded,e.run.guest.tape⟩ ∧
      ∃ cut, FixedExecution.Reached (drv w) cut ∧ .prove ∈ w.engine.code cut ∧
        w.engine.prove cut ⟨e.cmd.id,e.cmd.loaded,.unrolledFullUnsigned,e.run.guest.tape⟩ =
          some (x.product,some x.endpoint) := by
  obtain ⟨ok,atX⟩ := app_iff.mp found
  have task : x.task = .app := by
    have safe := (FixedExecution.handoff w.bound (drv w) t).1.1
    unfold FoldReplay.rows at atX
    cases path : (FixedExecution.atView (drv w) t).state.frames with
    | nil => rw [path] at atX; contradiction
    | cons r rs =>
      rw [path] at atX safe
      obtain ⟨y,atY,act⟩ := DispatchRecord.first safe
      have eq := Option.some.inj (atY.symm.trans atX)
      exact eq ▸ act
  refine ⟨task,fun more => app_iff.mpr ⟨ok,FoldReplay.retained _ t more atX⟩,?_⟩
  simp only [registered,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨_,idx⟩,owner⟩ := ok
  obtain ⟨_,_,e,slot,guest,app,_⟩ := ReleaseIndependent.owner_execution owner
  have cmd : SubmissionBinding.commandAt w.commands w.bound = some e := by
    rw [SubmissionBinding.command_eq,idx]
    exact slot
  obtain ⟨j,pos,atQ⟩ := SubmissionBinding.command_iff.mp cmd
  have eq := Option.some.inj (((SubmissionBinding.index_iff ..).mpr pos).symm.trans idx)
  subst j
  obtain ⟨_,_,_,cut,_,_,path,op,call⟩ := issued atX
  rw [task,app] at call
  exact ⟨e,cmd,atQ,guest,app,cut,path,op,call⟩

theorem route_iff : route w l t = some u ↔ ∃ x y, Routed w l t u x y := by
  constructor
  · intro h
    unfold route at h
    obtain ⟨x,first,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,second,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,found,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i ok
      cases Option.some.inj h
      exact ⟨x,y,first,second,found,ok.1,ok.2.1,ok.2.2⟩
    · contradiction
  · rintro ⟨x,y,q⟩
    simp only [route,Bind.bind,q.first,Option.bind_some,q.second,q.chosen]
    exact ite_eq_left ⟨q.owner,q.pair,q.cpu⟩

theorem source_of_route (pass : route w l t = some u) :
    ∃ x, authorizedApp w t = some (u.command,x) ∧
      index l (w.engine.fsv.input .unrolled x.product.body) = [u] := by
  obtain ⟨x,_,path⟩ := route_iff.mp pass
  exact ⟨x,app_iff.mpr ⟨path.owner,path.first⟩,single_iff.mp path.chosen⟩

theorem stable_route (pass : route w l t = some u) (more : ViewLog) :
    route w l (more ++ t) = some u := by
  obtain ⟨x,y,h⟩ := route_iff.mp pass
  refine route_iff.mpr ⟨x,y,FoldReplay.retained _ t more h.first,
    FoldReplay.retained _ t more h.second,h.chosen,h.owner,h.pair,?_⟩
  obtain ⟨xs,add⟩ := FoldReplay.longer (drv w) t more
  have ok := h.cpu
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  obtain ⟨both,size⟩ := ok
  have all := List.take_append_drop (debit u).length (charges (drv w) t)
  rw [size] at all
  refine ⟨both,?_⟩
  rw [add,← all,List.append_assoc,List.take_left]

theorem shared (pass : route w l t = some u) (v more : ViewLog) :
    route w l (v ++ t) = route w l (more ++ t) :=
  (stable_route pass v).trans (stable_route pass more).symm

variable {x y : Frame B}

theorem authorized (q : Routed w l t u x y) :
    SourceReadback.registrations w.reg = w.commands.map GuestPublication.Command.scope ∧
    (∀ i a, w.commands[i]? = some a → a.scope = w.bound.app.scope → i = u.command) ∧
    ∃ e, SubmissionBinding.commandAt w.commands w.bound = some e ∧
      w.commands[u.command]? = some e.cmd ∧
      w.bound.app = ⟨e.cmd.scope,e.cmd.config,e.cmd.id,e.cmd.loaded,e.run.guest.tape⟩ ∧
      DenseFirstCoverage.observed u.command w.bound.app.scope 0
        u.producer.launch u.producer.entry.input =
          some (DenseFirstCoverage.expected u.command e.cmd .app) ∧
      ∃ pre more cut, FixedExecution.Reached (drv w) pre ∧
        (FixedExecution.atView (drv w) t).state =
          FixedExecution.pipeline w.bound.app w.engine pre ∧
        pre = more ++ cut ∧ FixedExecution.Reached (drv w) cut ∧
        .prove ∈ w.engine.code cut ∧
        w.engine.prove cut ⟨e.cmd.id,e.cmd.loaded,.unrolledFullUnsigned,e.run.guest.tape⟩ =
          some (x.product,some x.endpoint) := by
  have own := q.owner
  simp only [registered,Bool.and_eq_true,decide_eq_true_eq] at own
  obtain ⟨⟨names,idx⟩,owner⟩ := own
  obtain ⟨_,_,e,slot,_,app,_⟩ := ReleaseIndependent.owner_execution owner
  have cmd : SubmissionBinding.commandAt w.commands w.bound = some e := by
    rw [SubmissionBinding.command_eq,idx]
    exact slot
  obtain ⟨i,pos,atQ⟩ := SubmissionBinding.command_iff.mp cmd
  have eq := Option.some.inj (((SubmissionBinding.index_iff ..).mpr pos).symm.trans idx)
  subst i
  have task := (edge (FixedExecution.handoff w.bound (drv w) t).1.1 q.first q.second).1
  have pair := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp q.pair).1).2
  obtain ⟨f,s,hf,hs,stamp⟩ := DenseFirstCoverage.snapshot u.command pair
    (i := 0) (r := x) rfl
  have frame : u.producer.launch = f := Option.some.inj hf
  have snap : u.producer.entry.input = s := Option.some.inj hs
  subst f
  subst s
  obtain ⟨pre,reach,state,cut,more,split,path,op,call⟩ := issued q.first
  rw [task,app] at call
  refine ⟨names,(SubmissionBinding.unique_index idx).2,e,cmd,atQ,app,?_,
    pre,more,cut,reach,state,split,path,op,call⟩
  rw [stamp,task,app]
  have raw : bytesOf e.run.guest.tape = e.cmd.sample.tape :=
    (NC4.Sparse.bytes_words e.run.guest.decoded).trans (GuestPublication.source e.ok).2.2.2.2.1
  exact congrArg (fun bs => some (DenseFirstCoverage.Stamp.mk u.command e.cmd.scope 0 e.cmd.id
    (DispatchRecord.tag .unrolledFullUnsigned) e.cmd.loaded.bin e.cmd.loaded.text bs)) raw

theorem joined (q : Routed w l t u x y) :
    x.task = .app ∧ y.task = .unrolled x.product.body ∧
    origin w t = some (w.engine.fsv.input .unrolled x.product.body) ∧
    DispatchExit.next u.producer.entry u.consumer.entry
      (w.engine.fsv.input .unrolled x.product.body) ∧
    ∃ pre, FixedExecution.Reached (drv w) pre ∧
      (FixedExecution.atView (drv w) t).state =
        FixedExecution.pipeline w.bound.app w.engine pre ∧
      GuestPublication.Issued w.bound.app w.engine pre y := by
  obtain ⟨app,follow⟩ := edge (FixedExecution.handoff w.bound (drv w) t).1.1 q.first q.second
  have tape := (indexed q.chosen).2
  obtain ⟨buf,next⟩ := (DispatchExit.joined_iff _ _).mp (Bool.and_eq_true_iff.mp q.pair).2
  have read : wordsOf u.consumer.tape = some buf := next.1
  rw [tape,NC4.Sparse.words_bytes,Option.some.injEq] at read
  subst buf
  exact ⟨app,follow,by rw [origin,q.first,Option.map_some],next,issued q.second⟩

theorem one_tape {v' : ViewLog} {u' : Bundle}
    (left : route w l t = some u) (right : route w l v' = some u')
    (eq : origin w t = origin w v') : u = u' := by
  obtain ⟨x,y,q⟩ := route_iff.mp left
  obtain ⟨x',y',q'⟩ := route_iff.mp right
  have tape := Option.some.inj ((joined q).2.2.1.symm.trans (eq.trans (joined q').2.2.1))
  have a := q.chosen
  rw [tape] at a
  exact Option.some.inj (a.symm.trans q'.chosen)

theorem audit (rel : LogReadback.source w = some v) :
    DenseFoldCapture.history w = Blocks.Concrete.fixed (game w) ∧
    (DenseFoldCapture.events w).filterMap CPU.Matches.charge = charges (drv w) (DenseFoldCapture.history w) := by
  have cert := SourceReadback.certify_iff.mp rel
  obtain ⟨replay,hit,_⟩ := SourceReadback.recorded_cpu cert.source
  have cpu := cert.source.cpu
  unfold OuterSource.cpuSide at cpu
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp cpu
  obtain ⟨_,_,test⟩ := Option.bind_eq_some_iff.mp more
  split at test
  · rename_i yes
    constructor
    · apply ReleaseDebits.confirm_stop (FixedExecution.selection w.bound)
        (OuterSource.program w.bound w.engine) w.evidence.journal
      apply Bool.and_eq_true_iff.mpr
      refine ⟨yes.1,?_⟩
      rw [ReleaseDebits.starts,yes.2.1]
      exact (CPU.Reservation.sole_output replay hit).2.2.2.2.2.2
    · have ok := yes.1
      rw [GuestPublication.audit_exact] at ok
      exact FoldReplay.aligned (drv w)
        (Chronology.aligned _ _ ((ReadCheck.audit_iff _ _ _).mp ok).1).1
  · contradiction

theorem fixed_only {w' : Context U B K A} {v' : ReleaseRow U Words}
    (a : LogReadback.source w = some v) (b : LogReadback.source w' = some v')
    (same : game w = game w') : DenseFoldCapture.history w = DenseFoldCapture.history w' := by
  rw [(audit a).1,(audit b).1,same]

theorem old_gap (z : Archive) (h : DenseFoldCapture.Stop)
    (other : visible (game w) h ≠ Blocks.Concrete.fixed (game w)) :
    DenseFoldCapture.Unresolved w z h := by
  cases found : LogReadback.source w with
  | none => exact DenseFoldCapture.no_release found z h
  | some v => exact Or.inl fun e => other (e.trans (audit found).1)

def extract (w : Context U B K A) (z : Archive) : Option Bundle := do
  let v ← LogReadback.source w
  let r ← v.ticket.runs[0]?
  let b ← z.dispatch.hosts[0]?
  let c ← z.dispatch.hosts[1]?
  let layer ← v.ticket.layers.getLast?
  if DenseFoldCapture.dispatchOK w z v b c then
    some ⟨z.dispatch.command,b,c,r,layer,z.cells⟩
  else none

def frozen (w : Context U B K A) (z : Archive) : Registry :=
  ⟨z.programs,[extract w z]⟩

theorem from_join (j : Join w z k p a v r b c ws parent) :
    ∃ u, extract w z = some u ∧ u.run = r ∧ u.producer = b ∧ u.consumer = c ∧
      u.cells = z.cells ∧ route w (frozen w z) (DenseFoldCapture.history w) = some u := by
  have pay := DenseFoldCapture.paid j.release j.app
  obtain ⟨layer,last,ok⟩ := pay.dispatch
  let u : Bundle := ⟨z.dispatch.command,b,c,r,layer,z.cells⟩
  have read : extract w z = some u := by
    simp only [extract,Bind.bind,Option.bind,j.release,j.app,j.left,j.right,last]
    exact ite_eq_left (DenseFoldCapture.dispatch_iff.mpr j.dispatch)
  refine ⟨u,read,rfl,rfl,rfl,rfl,?_⟩
  obtain ⟨_,_,_,x,hx,_,tape,_⟩ := DenseFoldCapture.join_source j
  have len := (DispatchRecord.lengths j.dispatch.rows).2
  rw [DenseFoldCapture.snaps,List.length_map] at len
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp j.right
  rw [len] at lt
  obtain ⟨y,hy⟩ : ∃ y, (callerRows w)[1]? = some y :=
    ⟨_,List.getElem?_eq_getElem lt⟩
  refine route_iff.mpr ⟨x,y,hx,hy,?_,?_,?_,?_⟩
  · apply single_iff.mpr
    have bytes : c.tape = bytesOf (w.engine.fsv.input .unrolled x.product.body) :=
      (NC4.Sparse.bytes_words j.tape).symm.trans (congrArg bytesOf tape)
    change [extract w z].filterMap (matchesTape (w.engine.fsv.input .unrolled x.product.body)) = [u]
    have hit : matchesTape (w.engine.fsv.input .unrolled x.product.body) (some u) = some u :=
      ite_eq_left bytes
    simp only [read,List.filterMap_cons,hit,List.filterMap_nil]
  · have cert := SourceReadback.certify_iff.mp j.release
    have link := cert.source.link
    unfold SourceReadback.aligned at link
    have own := (SourceReadback.original j.release).2.1
    rw [j.dispatch.command] at own
    exact Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ⟨(of_decide_eq_true link).1,j.dispatch.command⟩,own⟩
  · obtain ⟨f₁,s₁,_,g₁⟩ := DispatchRecord.occurrence j.dispatch.rows hx
    obtain ⟨f₂,s₂,_,g₂⟩ := DispatchRecord.occurrence j.dispatch.rows hy
    rw [← j.dispatch.launches,List.getElem?_map,j.left,Option.map_some,Option.some.injEq] at f₁
    rw [← j.dispatch.launches,List.getElem?_map,j.right,Option.map_some,Option.some.injEq] at f₂
    rw [DenseFoldCapture.snaps,List.getElem?_map,j.left,Option.map_some,Option.some.injEq] at s₁
    rw [DenseFoldCapture.snaps,List.getElem?_map,j.right,Option.map_some,Option.some.injEq] at s₂
    obtain ⟨b₀,b₁,b₂,b₃,b₄,b₅⟩ := j.dispatch.producer
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ⟨b₀,b₁,b₂,b₃,b₄,b₅,j.dispatch.consumer⟩,?_⟩,j.dispatch.next⟩
    change DispatchRecord.checkRows w.bound.app w.engine.fsv [x,y] [b.launch,c.launch]
      [b.entry.input,c.entry.input] = true
    simp [DispatchRecord.checkRows,g₁,g₂,f₁,f₂,s₁,s₂]
  · obtain ⟨rest,_,ev⟩ := pay.initial
    have eq := (audit j.release).2
    rw [ev,List.filterMap_append] at eq
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨pay.stage,ok⟩,?_⟩
    apply decide_eq_true
    rw [← eq]
    exact List.take_left

end Registered

theorem charge_erases (es : List StartEvent) (n m : UInt64) :
    (CPU.Matches.Event.lookup DenseFoldCapture.key n :: DenseFoldCapture.start :: es).filterMap
      CPU.Matches.charge =
    (CPU.Matches.Event.lookup DenseFoldCapture.key m :: es).filterMap CPU.Matches.charge ∧
    CPU.Matches.Event.lookup DenseFoldCapture.key n :: DenseFoldCapture.start :: es ≠
      CPU.Matches.Event.lookup DenseFoldCapture.key m :: es := by
  refine ⟨rfl,?_⟩
  intro eq
  have impossible := congrArg List.length eq
  simp at impossible

def lookupKeys (es : List StartEvent) := (es.filterMap CPU.Matches.winner).map Prod.fst

def ordinal : List StartEvent → Option Nat
  | [] => none
  | e :: es =>
    if (CPU.Matches.winner e).map Prod.fst = some DenseFoldCapture.key then some 0
    else (ordinal es).map Nat.succ

theorem position {es : List StartEvent} {n : UInt64} (ok : (lookupKeys es).Nodup)
    (hit : es[k]? = some (.lookup DenseFoldCapture.key n)) : ordinal es = some k := by
  induction es generalizing k with
  | nil => simp at hit
  | cons e es ih =>
    cases k with
    | zero =>
      have eq : e = .lookup DenseFoldCapture.key n := Option.some.inj hit
      subst e
      exact ite_eq_left rfl
    | succ k =>
      have here : es[k]? = some (.lookup DenseFoldCapture.key n) := hit
      have mem : DenseFoldCapture.key ∈ lookupKeys es :=
        List.mem_map.mpr ⟨(DenseFoldCapture.key,n),List.mem_filterMap.mpr
          ⟨_,List.mem_of_getElem? here,rfl⟩,rfl⟩
      rw [ordinal]
      cases e with
      | lookup j m =>
        have good : (j :: lookupKeys es).Nodup := ok
        obtain ⟨fresh,rest⟩ := List.nodup_cons.mp good
        have ne : j ≠ DenseFoldCapture.key := by rintro rfl; exact fresh mem
        have diff : (CPU.Matches.winner (.lookup j m)).map Prod.fst ≠
            some DenseFoldCapture.key := fun h => ne (Option.some.inj h)
        rw [ite_eq_right diff]
        exact congrArg (Option.map Nat.succ) (ih rest here)
      | memory c v =>
        have diff : (CPU.Matches.winner (.memory c v)).map Prod.fst ≠
            some DenseFoldCapture.key := by intro h; cases h
        rw [ite_eq_right diff]
        exact congrArg (Option.map Nat.succ) (ih ok here)
      | whir j =>
        have diff : (CPU.Matches.winner (.whir j)).map Prod.fst ≠
            some DenseFoldCapture.key := by intro h; cases h
        rw [ite_eq_right diff]
        exact congrArg (Option.map Nat.succ) (ih ok here)

structure Readout where
  number : Nat
  packet : Packet
  data : ActionReadback.Data

noncomputable def Readout.sub (o : Readout) (g : Programs) := o.packet.sub g o.data

def Readout.check (o : Readout) : Bool :=
  let a := o.data
  DenseWhir.registered a.owner a.challenges (ActionReadback.reference a) a.proof
    a.requests a.reads a.actions (bytesOf a.memStarts) (bytesOf a.memEvents)
    (bytesOf a.starts) (bytesOf a.events)

theorem registration (o : Readout) (g : Programs) : o.check = (o.sub g).ok := rfl

theorem sub_independent (o : Readout) (g g' : Programs) : o.sub g = o.sub g' := by
  obtain ⟨i,⟨work,files,wit,off,chunks⟩,data⟩ := o
  cases work <;> rfl

def inputs : DenseFirstCoverage.Invocation → App.View × Words × Masks.Jobs
  | .coded r => (r.fields.base,r.fields.extra,r.fields.jobs)
  | .direct d => (d.base,d.extra,d.jobs)

def packetOK (p : Packet) (a : ActionReadback.Data) (ws : Words) (r : StageRun) :=
  let v := App.parse a.owner
  let d := inputs p.work
  decide (a.products.length = 2112 ∧ d.2.1 = a.challenges ∧
      {d.1 with init := v.init} = v ∧
      (readRun (bytesOf a.memStarts) (bytesOf a.memEvents)).map Run.winner = some r.memory) &&
    Witness.check a.owner ws && Masks.capture ws v.tops d.2.2 &&
    DenseFoldCapture.inventory r ws v

theorem packet_eq (g : Programs) (p : Packet) (a : ActionReadback.Data)
    (ws : Words) (r : StageRun) : packetOK p a ws r = fields g p a ws r := by
  obtain ⟨work,files,wit,off,chunks⟩ := p
  cases work <;> rfl

def retrieve (u : Bundle) : Option Readout := do
  let k ← ordinal u.run.events
  let buf ← wordsOf u.consumer.tape
  let cell ← u.cells[k]?
  let p ← cell
  let ws ← wordsOf p.witness
  let a ← ActionReadback.unpack p.files
  if u.run.events[k]? = some (.lookup DenseFoldCapture.key (nonce a)) ∧
      packetOK p a ws u.run = true ∧
      u.producer.entry.result.caps.length + 99 ≤ p.offset ∧
      (buf.drop p.offset).take a.proof.length = a.proof then
    some ⟨k,p,a⟩
  else none

structure ReadAt (g : Programs) (u : Bundle) (o : Readout) (ws buf : Words) : Prop where
  place : ordinal u.run.events = some o.number
  tape : wordsOf u.consumer.tape = some buf
  slot : u.cells[o.number]? = some (some o.packet)
  witness : wordsOf o.packet.witness = some ws
  raw : o.packet.files = o.data.map bytesOf
  hit : u.run.events[o.number]? = some (.lookup DenseFoldCapture.key (nonce o.data))
  args : Fields g o.packet o.data ws u.run
  offset : u.producer.entry.result.caps.length + 99 ≤ o.packet.offset
  part : (buf.drop o.packet.offset).take o.data.proof.length = o.data.proof

variable {o : Readout}

theorem retrieve_iff (g : Programs) : retrieve u = some o ↔ ∃ ws buf, ReadAt g u o ws buf := by
  constructor
  · intro found
    unfold retrieve at found
    obtain ⟨i,idx,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨buf,tape,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨cell,pos,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨p,read,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨ws,wit,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨a,raw,found⟩ := Option.bind_eq_some_iff.mp found
    split at found
    · rename_i ok
      cases Option.some.inj found
      subst cell
      exact ⟨ws,buf,idx,tape,pos,wit,ActionReadback.unpack_iff.mp raw,
        ok.1,DenseFoldCapture.fields_iff.mp ((packet_eq g p a ws u.run).symm.trans ok.2.1),
        ok.2.2.1,ok.2.2.2⟩
    · contradiction
  · rintro ⟨ws,buf,h⟩
    simp only [retrieve,Bind.bind,h.place,Option.bind_some,h.tape,h.slot,h.witness,
      ActionReadback.unpack_iff.mpr h.raw]
    rw [packet_eq g]
    exact ite_eq_left ⟨h.hit,DenseFoldCapture.fields_iff.mpr h.args,h.offset,h.part⟩

section Replay
variable [DecidableEq U]

def replay (w : Context U B K A) (l : Registry) (v : ViewLog) :=
  (route w l v).bind retrieve

theorem replay_independent (w : Context U B K A) (l : Registry) (g : Programs) (t : ViewLog) :
    replay w {l with programs := g} t = replay w l t := rfl

def run (w : Context U B K A) (l : Registry) (f : TableRow) :=
  replay w l (FoldReplay.stop w.bound w.engine f)

theorem run_eq (w : Context U B K A) (l : Registry) (f : TableRow) :
    run w l f = replay w l (visible (game w) (trace (game w) f)) := by
  exact congrArg (replay w l) (FoldReplay.stop_eq w.bound w.engine f)

theorem same_reads (w : Context U B K A) (l : Registry) (f h : TableRow)
    (agree : ∀ j d, (j,ReleaseCoverageCount.answer (game w) f j d) ∈
        visible (game w) (trace (game w) f) →
      ReleaseCoverageCount.answer (game w) h j d = ReleaseCoverageCount.answer (game w) f j d) :
    run w l h = run w l f := by
  rw [run_eq,run_eq,FoldReplay.agrees _ f h agree]

theorem stable (q : route w l t = some u) (more : ViewLog) :
    replay w l (more ++ t) = replay w l t := by
  rw [replay,replay,stable_route q more,q]

theorem replay_prefix (hit : replay w l t = some o) (more : ViewLog) :
    replay w l (more ++ t) = some o := by
  obtain ⟨u,used,_⟩ := Option.bind_eq_some_iff.mp hit
  exact (stable used more).trans hit

theorem replay_iff : replay w l t = some o ↔
    ∃ u x y ws buf, Routed w l t u x y ∧ ReadAt l.programs u o ws buf := by
  constructor
  · intro h
    obtain ⟨u,sel,found⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,y,q⟩ := route_iff.mp sel
    obtain ⟨ws,buf,atK⟩ := (retrieve_iff l.programs).mp found
    exact ⟨u,x,y,ws,buf,q,atK⟩
  · rintro ⟨u,x,y,ws,buf,q,atK⟩
    exact Option.bind_eq_some_iff.mpr
      ⟨u,route_iff.mpr ⟨x,y,q⟩,(retrieve_iff l.programs).mpr ⟨ws,buf,atK⟩⟩

theorem original (j : Join w z k p a v r b c ws parent) :
    replay w (frozen w z) (DenseFoldCapture.history w) = some ⟨k,p,a⟩ := by
  obtain ⟨u,_,hr,hb,hc,cells,used⟩ := from_join j
  refine Option.bind_eq_some_iff.mpr ⟨u,used,(retrieve_iff z.programs).mpr ⟨ws,parent,?_⟩⟩
  have ord := position (es := r.events) (k := k)
    (DenseFoldCapture.distinct_keys (DenseFoldCapture.paid j.release j.app)) j.lookup
  refine ⟨?_,?_,?_,j.witness,j.raw,?_,?_,?_,j.slice⟩
  · rw [hr]; exact ord
  · rw [hc]; exact j.tape
  · rw [cells]; exact j.cell
  · rw [hr]; exact j.lookup
  · rw [hr]; exact j.args
  · rw [hb]; exact j.afterBank

theorem no_invention (hit : replay w (frozen w z) t = some o) :
    DenseFoldCapture.atStart w z o.number = some (o.packet,o.data) := by
  obtain ⟨u,x,y,ws,buf,q,read⟩ := replay_iff.mp hit
  have inside := (indexed q.chosen).1
  change some u ∈ [extract w z] at inside
  have src := (List.mem_singleton.mp inside).symm
  unfold extract at src
  obtain ⟨v,rel,src⟩ := Option.bind_eq_some_iff.mp src
  obtain ⟨r,app,src⟩ := Option.bind_eq_some_iff.mp src
  obtain ⟨b,left,src⟩ := Option.bind_eq_some_iff.mp src
  obtain ⟨c,right,src⟩ := Option.bind_eq_some_iff.mp src
  obtain ⟨layer,_,src⟩ := Option.bind_eq_some_iff.mp src
  split at src
  · rename_i ok
    cases Option.some.inj src
    exact DenseFoldCapture.atStart_iff.mpr
      ⟨v,r,b,c,ws,buf,rel,app,left,right,read.tape,read.slot,read.witness,read.raw,
        read.hit,DenseFoldCapture.dispatch_iff.mp ok,read.args,read.offset,read.part⟩
  · contradiction

theorem exact_frozen :
    replay w (frozen w z) t = some o ↔
      (route w (frozen w z) t).isSome = true ∧
      DenseFoldCapture.atStart w z o.number = some (o.packet,o.data) := by
  constructor
  · intro hit
    obtain ⟨u,yes,_⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨Option.isSome_iff_exists.mpr ⟨u,yes⟩,no_invention hit⟩
  · rintro ⟨ok,check⟩
    obtain ⟨u,path⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨v,r,b,c,ws,buf,j⟩ := DenseFoldCapture.atStart_iff.mp check
    obtain ⟨u',src,_,_,_,_,here⟩ := from_join j
    obtain ⟨x,y,q⟩ := route_iff.mp path
    have inside := (indexed q.chosen).1
    change some u ∈ [extract w z] at inside
    have eq := Option.some.inj ((List.mem_singleton.mp inside).trans src)
    subst u'
    have old := original j
    rw [replay,here] at old
    rw [replay,path]
    exact old

theorem payload (hit : replay w l t = some o) :
    ∃ u x y ws, Routed w l t u x y ∧
      ReadAt l.programs u o ws (w.engine.fsv.input .unrolled x.product.body) ∧
      o.packet.files.proof = bytesOf
        (((w.engine.fsv.input .unrolled x.product.body).drop o.packet.offset).take
          o.data.proof.length) ∧
      (∀ i n, u.run.events[i]? = some (.lookup DenseFoldCapture.key n) →
        i = o.number ∧ n = nonce o.data) ∧
      ∃ tail, charges (drv w) t = debit u ++ tail := by
  obtain ⟨u,x,y,ws,buf,q,atK⟩ := replay_iff.mp hit
  have tape := atK.tape
  rw [(indexed q.chosen).2,NC4.Sparse.words_bytes,Option.some.injEq] at tape
  subst buf
  have good := q.cpu
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨stage,links⟩,paid⟩ := good
  have distinct : (lookupKeys u.run.events).Nodup :=
    ((CPU.Matches.stage_matches stage links).2.1.map Prod.fst).nodup_iff.mpr
      ((CPU.dispatch_spec _ _ _).mp links).2.1
  refine ⟨u,x,y,ws,q,atK,?_,?_,?_⟩
  · rw [atK.part]
    exact congrArg ActionReadback.Files.proof atK.raw
  · intro i n atI
    have eq := Option.some.inj ((position distinct atI).symm.trans atK.place)
    subst i
    exact ⟨rfl,(CPU.Matches.Event.lookup.inj (Option.some.inj (atI.symm.trans atK.hit))).2⟩
  · have h := List.take_append_drop (debit u).length (charges (drv w) t)
    rw [paid] at h
    exact ⟨_,h.symm⟩

theorem issued_lookup {f : TableRow} (hit : run w l f = some o) :
    let v := visible (game w) (trace (game w) f)
    ∃ u newer older j x depth i,
      route w l v = some u ∧
      u.run.events[o.number]? = some (.lookup DenseFoldCapture.key (nonce o.data)) ∧
      v = newer ++ (j,x) :: older ∧
      FixedExecution.askNext (drv w) older = some (j,depth) ∧
      x = ReleaseCoverageCount.answer (game w) f j depth ∧
      ((u.run.events.take o.number).filterMap CPU.Matches.charge).length =
        (charges (drv w) older).length + i ∧
      (FixedExecution.bill (drv w) older)[i]? = some .lookup := by
  intro v
  rw [run_eq] at hit
  obtain ⟨u,a,b,_,path,read,_,_,tail,paid⟩ := payload hit
  have loc := read.hit
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp loc
  let early := (u.run.events.take o.number).filterMap CPU.Matches.charge
  have atBill : (charges (drv w) v)[early.length]? = some .lookup := by
    have cut := List.take_append_drop o.number u.run.events
    rw [List.drop_eq_getElem_cons lt,eq] at cut
    change charges (drv w) v = u.run.events.filterMap CPU.Matches.charge ++ tail at paid
    rw [← cut,List.filterMap_append,List.filterMap_cons,CPU.Matches.charge] at paid
    rw [paid,List.append_assoc,List.getElem?_append_right
      (show early.length ≤ early.length from le_rfl),Nat.sub_self]
    all_goals rfl
  obtain ⟨newer,older,j,x,i,split,pos,charge⟩ := FoldReplay.before_reply (drv w) atBill
  obtain ⟨depth,ask,ans⟩ := FoldReplay.read_at (game w) f j x newer older split
  exact ⟨u,newer,older,j,x,depth,i,route_iff.mpr ⟨a,b,path⟩,loc,split,
    (FixedExecution.ask_eq w.bound (drv w) older).trans ask,ans,pos,charge⟩

end Replay

section Observations
variable [DecidableEq U]

def body (w : Context U B K A) (t : ViewLog) :=
  ReleaseCoverageCount.bodyAt w.bound w.engine t

def readOK (w : Context U B K A) (l : Registry) (t : ViewLog) :=
  (body w t).isSome && (replay w l t).any Readout.check

def allRead (w : Context U B K A) (l : Registry) (panel : ReleaseCensus.Panel) :=
  panel.complete (ReleaseCensus.runLog w.bound w.engine) &&
    (List.finRange panel.n).all fun i =>
      readOK w l (FoldReplay.stop w.bound w.engine (panel.row i))

theorem uniform {panel : ReleaseCensus.Panel} (ok : allRead w l panel = true) (f : TableRow) :
    ∃ x o, body w (visible (game w) (trace (game w) f)) = some x ∧
      run w l f = some o ∧ (o.sub l.programs).ok = true := by
  obtain ⟨full,passes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i,_,same⟩ := ReleaseCensus.exhaustion panel w.bound w.engine full f
  have yes := List.all_eq_true.mp passes i (List.mem_finRange i)
  have eq : FoldReplay.stop w.bound w.engine (panel.row i) =
      visible (game w) (trace (game w) f) :=
    (FoldReplay.stop_eq ..).trans (congrArg (visible (game w)) same.symm)
  rw [eq,readOK] at yes
  obtain ⟨published,read⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨x,vis⟩ := Option.isSome_iff_exists.mp published
  rw [run_eq]
  cases res : replay w l (visible (game w) (trace (game w) f)) with
  | none => rw [res] at read; contradiction
  | some o =>
    rw [res] at read
    exact ⟨x,o,vis,rfl,read⟩

theorem binding (hit : replay w l t = some o) (reg : (o.sub l.programs).ok = true) :
    let d := o.sub l.programs
    ∃ s f xs, Checked d s f xs ∧ xs.length = 297 ∧ Finding d xs ∧
      (o.data.proof.drop 138).take 192 = (o.data.products.drop (192*6)).take 192 ∧
      (d.jobs 6).used = 0 ∧ (d.jobs 6).cols.size = Witness.width 6 ∧
      (∀ m, DenseFoldCapture.offerOK o.packet l.programs m o.data →
        ((DenseFoldCapture.offered o.packet l.programs m).words.drop 138).take 192 =
          ActionReadback.reference o.data) ∧
      (¬ Weighted.Matches d.jobs d.view.tops d.e 6 d.ref →
        DenseFoldResidual.LedgerEvent d.view d.e d.ref d.tape d.calls d.reads d.actions
          s f d.jobs xs) := by
  intro d
  obtain ⟨_,_,_,_,_,_,atK⟩ := replay_iff.mp hit
  obtain ⟨s,f,xs,ok⟩ := DenseFoldResidual.registered reg
  obtain ⟨_,_,_,_,_,used,width,six,_⟩ := DenseFoldCapture.all_jobs atK.args ok
  exact ⟨s,f,xs,ok,ok.report.2.1,DenseFoldCapture.finding ok,six,used,width,
    fun _ offer => (DenseFoldCapture.offer_fields ok offer).2.2,ok.cover⟩

theorem measured {y : ActionReadback.Result}
    (hit : replay w l t = some o)
    (pass : ActionReadback.check o.packet.files o.packet.chunks = some y) :
    let d := o.sub l.programs
    ∃ s f xs es os, Checked d s f xs ∧ Finding d xs ∧
      ActionReadback.Evidence o.data o.packet.chunks.flatten y es os ∧
      f = y.plan.fold ∧
      (∃ j z, DenseRegisteredPrior.Opened d.view d.e d.reads d.actions f s y.plan.jobs os j z) ∧
      ∀ i site, DenseFoldResidual.Violated xs i site →
        i < 297 ∧ DenseFoldResidual.Failure [] site ∧
        (∃ k : Fin 31, site.paid.job = 5+k.val) ∧
        DenseFoldResidual.Discards y.plan.jobs os y.last.worker ∧
        DenseFoldResidual.BoundSite (ConcreteActions.entry d.view d.e d.tape d.calls d.reads
          d.actions) f.s y.plan.jobs os site := by
  intro d
  obtain ⟨_,_,_,_,_,_,atK⟩ := replay_iff.mp hit
  obtain ⟨a,es,os,raw,ev⟩ := ActionReadback.sound pass
  have same := Option.some.inj ((ActionReadback.unpack_iff.mpr raw).symm.trans
    (ActionReadback.unpack_iff.mpr atK.raw))
  subst a
  have reg : d.ok = true := ev.bound.registration
  obtain ⟨s,f,xs,ok⟩ := DenseFoldResidual.registered reg
  exact ⟨s,f,xs,es,os,ok,DenseFoldCapture.finding ok,ev,
    DenseFoldCapture.physical (jobs := d.jobs) ok ev⟩

def Located (w : Context U B K A) (l : Registry) (t : ViewLog) :=
  (body w t).isSome = true ∧ ∃ o, replay w l t = some o ∧ (o.sub l.programs).bad

def Pending (w : Context U B K A) (l : Registry) (t : ViewLog) :=
  body w t = none ∨ replay w l t = none ∨
    ∃ o, replay w l t = some o ∧
      let d := o.sub l.programs
      d.ok = false ∨ Weighted.Matches d.jobs d.view.tops d.e 6 d.ref

theorem pending_iff : Pending w l t ↔ ¬ Located w l t := by
  constructor
  · rintro absent ⟨pub,o,hit,ok,bad⟩
    rcases absent with no | no | ⟨a,found,other⟩
    · rw [no] at pub; contradiction
    · rw [no] at hit; contradiction
    · cases Option.some.inj (found.symm.trans hit)
      rcases other with reject | same
      · exact Bool.false_ne_true (reject.symm.trans ok)
      · exact bad same
  · intro no
    cases out : body w t with
    | none => exact Or.inl out
    | some x =>
      cases hit : replay w l t with
      | none => exact Or.inr (Or.inl hit)
      | some o =>
        refine Or.inr (Or.inr ⟨o,hit,?_⟩)
        by_cases ok : (o.sub l.programs).ok = true
        · apply Or.inr
          by_contra wrong
          exact no ⟨Option.isSome_iff_exists.mpr ⟨x,out⟩,o,hit,ok,wrong⟩
        · exact Or.inl (Bool.eq_false_iff.mpr ok)

theorem unread (miss : readOK w l t = false) : Pending w l t := by
  apply pending_iff.mpr
  rintro ⟨pub,o,hit,yes,_⟩
  have valid : o.check = true := yes
  rw [readOK,pub,hit] at miss
  change (true && o.check) = false at miss
  rw [valid] at miss
  contradiction

theorem resolved (hit : Located w l t) :
    ∃ x o, body w t = some x ∧ replay w l t = some o ∧
      let d := o.sub l.programs
      d.bad ∧ ∃ s f xs, Checked d s f xs ∧ xs.length = 297 ∧ Finding d xs ∧
        DenseFoldResidual.LedgerEvent d.view d.e d.ref d.tape d.calls d.reads d.actions
          s f d.jobs xs := by
  obtain ⟨pub,o,h,bad⟩ := hit
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp pub
  obtain ⟨s,f,xs,ok,len,finding,_⟩ := binding h bad.1
  exact ⟨x,o,hx,h,bad,s,f,xs,ok,len,finding,ok.cover bad.2⟩

theorem fixed_equivalence (valid : NativeChain.Digest → Prop) (h : DenseFoldCapture.Stop)
    (same : visible (game w) h = DenseFoldCapture.history w) :
    Located w (frozen w z) (visible (game w) h) ↔ DenseFoldCapture.Traced w z valid h := by
  rw [← DenseFoldCapture.traced_iff valid]
  constructor
  · rintro ⟨_,o,hit,bad⟩
    obtain ⟨v,r,b,c,ws,buf,j⟩ := DenseFoldCapture.atStart_iff.mp (no_invention hit)
    have atO : (DenseFoldCapture.capture w z h)[o.number]? =
        some (some (o.sub z.programs)) :=
      DenseFoldCapture.captured.mpr ⟨same,o.packet,o.data,v,r,b,c,ws,buf,j,rfl⟩
    apply (DenseFoldResidual.stopped (DenseFoldCapture.capture w z h) id).resolve_left
    exact fun no => no ⟨o.number,_,_,atO,rfl,bad⟩
  · rintro ⟨i,row,d,_,_,_,pos,eq,bad,_⟩
    change row = some d at eq
    subst row
    obtain ⟨_,p,a,v,r,b,c,ws,buf,j,rfl⟩ := DenseFoldCapture.captured.mp pos
    have cand := (SourceReadback.request (SourceReadback.certify_iff.mp j.release)).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,vis,_⟩ :=
      FixedExecution.candidate w.bound w.engine (DenseFoldCapture.history w) cand
    rw [same]
    exact ⟨Option.isSome_iff_exists.mpr ⟨_,vis⟩,⟨i,p,a⟩,original j,bad⟩

theorem frozen_transfer (pass : route w (frozen w z) t = some u)
    (out : (body w t).isSome = true) :
    Located w (frozen w z) t ↔
      ∃ i p a, DenseFoldCapture.atStart w z i = some (p,a) ∧ (p.sub z.programs a).bad := by
  constructor
  · rintro ⟨_,o,hit,bad⟩
    exact ⟨o.number,o.packet,o.data,no_invention hit,bad⟩
  · rintro ⟨i,p,a,h,bad⟩
    exact ⟨out,⟨i,p,a⟩,exact_frozen.mpr ⟨Option.isSome_iff_exists.mpr ⟨u,pass⟩,h⟩,bad⟩

theorem no_packet (h : extract w z = none) (v : ViewLog) : Pending w (frozen w z) v := by
  apply pending_iff.mpr
  rintro ⟨_,_,hit,_⟩
  obtain ⟨u,x,y,_,_,q,_⟩ := replay_iff.mp hit
  have mem := (indexed q.chosen).1
  change some u ∈ [extract w z] at mem
  rw [h,List.mem_singleton] at mem
  contradiction

end Observations

theorem output (w : Context U B K A) (valid : NativeChain.Digest → Prop)
    (h : DenseFoldCapture.Stop) :
    let sel := FixedExecution.selection w.bound
    let prog := OuterSource.program w.bound w.engine
    let x := body w (visible (game w) h)
    LocalPrices.chosenOutput sel prog h = ReleaseSymbolic.output w.bound w.engine x ∧
    (ReleaseSymbolic.accepted w.bound w.engine valid w.bits w.bad x ↔
      LocalPrices.wireOK sel prog w.bits w.bad h ∧
        LocalPrices.anchored sel prog valid w.bits w.bad h) :=
  ⟨ReleaseSymbolic.output_eq w.bound w.engine h,
    ReleaseSymbolic.accepted_iff w.bound w.engine valid w.bits w.bad h⟩

theorem costs (w : Context U B K A) (f : TableRow) :
    let v := FoldReplay.stop w.bound w.engine f
    let prog := OuterSource.program w.bound w.engine
    ReleaseDebits.cpu (charges (drv w) v) + ReleaseDebits.cpu (ReleaseDebits.lastBatch prog v) =
      ReleaseDebits.cpu (ReleaseDebits.settled prog v) ∧
    ReleaseDebits.cpu (ReleaseDebits.settled prog v) ≤ ReleaseDebits.cpuLimit := by
  intro v prog
  constructor
  · have p : (charges (drv w) v).Perm (Blocks.Concrete.issued (FixedInputs.plan prog) v) := by
      rw [FoldReplay.charges,FixedExecution.bill_eq]
      exact CPU.Bridge.Sequence.chronological_perm _ _
    rw [ReleaseDebits.cpu_perm p,ReleaseDebits.settled]
    simp only [ReleaseDebits.cpu,List.map_append,List.sum_append,add_comm]
  · dsimp only [v]
    rw [FoldReplay.stop_eq]
    exact (ReleaseDebits.stopped_jobs (FixedExecution.selection w.bound) prog f).2

#print axioms edge
#print axioms issued
#print axioms stable_origin
#print axioms single_iff
#print axioms indexed
#print axioms duplicate
#print axioms app_iff
#print axioms source
#print axioms route_iff
#print axioms source_of_route
#print axioms stable_route
#print axioms shared
#print axioms authorized
#print axioms joined
#print axioms one_tape
#print axioms audit
#print axioms fixed_only
#print axioms old_gap
#print axioms from_join
#print axioms charge_erases
#print axioms position
#print axioms registration
#print axioms sub_independent
#print axioms packet_eq
#print axioms retrieve_iff
#print axioms replay_independent
#print axioms run_eq
#print axioms same_reads
#print axioms stable
#print axioms replay_prefix
#print axioms replay_iff
#print axioms original
#print axioms no_invention
#print axioms exact_frozen
#print axioms payload
#print axioms issued_lookup
#print axioms uniform
#print axioms binding
#print axioms measured
#print axioms pending_iff
#print axioms unread
#print axioms resolved
#print axioms fixed_equivalence
#print axioms frozen_transfer
#print axioms no_packet
#print axioms output
#print axioms costs

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldPopulation

noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.OpeningMass.FoldPopulation
open Finset WorkView WorkStops.CPU Bridge Bridge.Adaptive
open NativeMemoryTrials (space)
open ReleaseCensus (TableRow History)
open ReleaseCoverageCount (Pick Event stops)
open ReleaseDebits (code)
open NativeChain (Digest)
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldCapture
  (Context Archive game)
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldPopulation
  (Registry ViewLog Readout replay retrieve frozen Located Pending pending_iff body
    extract no_packet route_iff indexed readOK unread)
open scoped Classical
attribute [local irreducible] space NativeSampler.limit Fintype.card ReleaseReadback.model

variable {U B K A H : Type}

section Weights
variable (s : Scenario Request K) (E : Event)

def population :=
  (tables Request space).filter fun f => E (trace s f)

def weightOf (h : History) :=
  ReleaseCensus.radix ^ (Fintype.card Request - (ReleaseCensus.addresses h).card)

theorem fiber_exact (h : History) (hit : h ∈ stops s E) :
    ((population s E).filter fun f => trace s f = h).card = weightOf h := by
  obtain ⟨⟨f,rfl⟩,yes⟩ := (ReleaseCoverageCount.mem_stops s E h).mp hit
  have eq : (population s E).filter (fun g => trace s g = trace s f) =
      WorkStops.CPU.Bridge.fiber s f := by
    ext g
    simp only [population,WorkStops.CPU.Bridge.fiber,mem_filter]
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.symm ▸ yes⟩,a.2⟩⟩
  rw [eq,WorkStops.CPU.Bridge.fiber_size,WorkStops.CPU.Bridge.weight,weightOf,
    ReleaseCensus.address_count,ReleaseCensus.answer_size]

theorem raw_mass : (population s E).card = ∑ h ∈ stops s E, weightOf h := by
  have maps : Set.MapsTo (trace s) ↑(population s E) ↑(stops s E) := by
    intro f hf
    exact (ReleaseCoverageCount.mem_stops s E _).mpr
      ⟨⟨f,rfl⟩,(mem_filter.mp hf).2⟩
  rw [card_eq_sum_card_fiberwise maps]
  exact sum_congr rfl (fiber_exact s E)

def views := (stops s E).image (visible s)

def multiplicity (v : ViewLog) :=
  ∑ h ∈ (stops s E).filter (fun h => visible s h = v), weightOf h

theorem visible_mass : (population s E).card = ∑ v ∈ views s E, multiplicity s E v := by
  have maps : ∀ h ∈ stops s E, visible s h ∈ views s E :=
    fun _ hx => mem_image_of_mem _ hx
  rw [raw_mass]
  exact (sum_fiberwise_of_maps_to maps weightOf).symm

theorem all_mass :
    (tables Request space).card =
      ∑ v ∈ views s (fun _ => True), multiplicity s (fun _ => True) v := by
  rw [← visible_mass]
  simp [population]

end Weights

section Replay
variable [DecidableEq U] (w : Context U B K A) (l : Registry)

def prepared : List Readout :=
  l.entries.filterMap fun slot => slot.bind retrieve

def distinct (E : Event) :=
  ((views (game w) E).image (Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldPopulation.replay w l)).erase none

theorem image_bound (E : Event) :
    (distinct w l E).card ≤ l.entries.length := by
  have sub : distinct w l E ⊆ (prepared l).toFinset.image some := by
    intro z hz
    obtain ⟨ne,mem⟩ := mem_erase.mp hz
    obtain ⟨v,_,eq⟩ := mem_image.mp mem
    cases z with
    | none => exact (ne rfl).elim
    | some o =>
      obtain ⟨u,sel,read⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨_,_,path⟩ := route_iff.mp sel
      have inside := (indexed path.chosen).1
      exact mem_image.mpr ⟨o,List.mem_toFinset.mpr
        (List.mem_filterMap.mpr ⟨some u,inside,read⟩),rfl⟩
  calc
    _ ≤ ((prepared l).toFinset.image some).card := card_le_card sub
    _ ≤ (prepared l).toFinset.card := card_image_le
    _ ≤ (prepared l).length := List.toFinset_card_le _
    _ ≤ l.entries.length := List.length_filterMap_le _ _

theorem singleton_bound (z : Archive) (E : Event) :
    (distinct w (frozen w z) E).card ≤ 1 :=
  image_bound w (frozen w z) E

variable (valid : Digest → Prop)

def linked (v : ViewLog) :=
  ReleaseSymbolic.accepted w.bound w.engine valid w.bits w.bad (body w v)

def found (E : Event) (h : History) :=
  E h ∧ Located w l (visible (game w) h) ∧ linked w valid (visible (game w) h)

def pending (E : Event) (h : History) :=
  E h ∧ (Pending w l (visible (game w) h) ∨ ¬ linked w valid (visible (game w) h))

theorem partition (E : Event) (h : History) :
    (E h ↔ found w l valid E h ∨ pending w l valid E h) ∧
      ¬ (found w l valid E h ∧ pending w l valid E h) := by
  unfold found pending
  rw [pending_iff]
  tauto

theorem table_split (E : Event) :
    (population (game w) (found w l valid E)).card +
      (population (game w) (pending w l valid E)).card = (population (game w) E).card := by
  have eq : population (game w) (found w l valid E) ∪
      population (game w) (pending w l valid E) = population (game w) E := by
    ext f
    simp only [population,mem_union,mem_filter]
    rw [(partition w l valid E (trace (game w) f)).1]
    tauto
  have apart : Disjoint (population (game w) (found w l valid E))
      (population (game w) (pending w l valid E)) := by
    apply disjoint_left.mpr
    intro f left right
    exact (partition w l valid E _).2 ⟨(mem_filter.mp left).2,(mem_filter.mp right).2⟩
  rw [← card_union_of_disjoint apart,eq]

theorem full_population :
    (∑ v ∈ views (game w) (found w l valid (fun _ => True)),
      multiplicity (game w) (found w l valid (fun _ => True)) v) +
    (∑ v ∈ views (game w) (pending w l valid (fun _ => True)),
      multiplicity (game w) (pending w l valid (fun _ => True)) v) =
      (tables Request space).card := by
  rw [← visible_mass,← visible_mass,table_split]
  simp [population]

theorem missing_archive (z : Archive) (absent : extract w z = none) (E : Event) :
    population (game w) (pending w (frozen w z) valid E) = population (game w) E := by
  apply Finset.ext
  intro f
  constructor
  · intro h
    obtain ⟨base,ok⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨base,ok.1⟩
  · intro h
    obtain ⟨base,ok⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨base,ok,Or.inl (no_packet absent _)⟩

theorem refused_mass (f : TableRow)
    (miss : readOK w l (FoldReplay.stop w.bound w.engine f) = false) :
    weightOf (trace (game w) f) ≤
      (population (game w) (pending w l valid (fun _ => True))).card := by
  have failed := unread miss
  rw [FoldReplay.stop_eq] at failed
  have mem : trace (game w) f ∈ stops (game w) (pending w l valid (fun _ => True)) :=
    (ReleaseCoverageCount.mem_stops _ _ _).mpr ⟨⟨f,rfl⟩,trivial,Or.inl failed⟩
  rw [← fiber_exact _ _ _ mem]
  exact card_le_card (filter_subset _ _)

theorem probe_only (pick : Pick) (f : TableRow)
    (no : Pending w l (visible (game w) (trace (game w) f)))
    (probes : (visible (game w) (trace (game w) f)).filterMap ReleaseDebits.readCode = []) :
    2^192 ≤ (LocalPrices.tags (game w) pick (pending w l valid (fun _ => True))).card := by
  refine (ReleaseCoverageCount.full_or_large (game w) f _ ?_).resolve_left ?_
  · intro g same
    refine ⟨_,ReleaseCoverageCount.chosen (game w) pick (pending w l valid (fun _ => True))
      g ⟨trivial,Or.inl ?_⟩⟩
    rw [same]
    exact no
  · rintro ⟨_,_,mem⟩
    rw [probes] at mem
    contradiction

theorem tag_union (pick : Pick) (E : Event) :
    (LocalPrices.tags (game w) pick E).image code =
      (LocalPrices.tags (game w) pick (found w l valid E)).image code ∪
      (LocalPrices.tags (game w) pick (pending w l valid E)).image code := by
  ext c
  rw [mem_union,ReleaseCoverageCount.mem_codes,ReleaseCoverageCount.mem_codes,
    ReleaseCoverageCount.mem_codes]
  constructor
  · rintro ⟨f,yes,eq⟩
    rcases (partition w l valid E _).1.mp yes with a | b
    · exact .inl ⟨f,a,eq⟩
    · exact .inr ⟨f,b,eq⟩
  · rintro (⟨f,h,eq⟩ | ⟨f,h,eq⟩)
    · exact ⟨f,h.1,eq⟩
    · exact ⟨f,h.1,eq⟩

def names (pick : Pick) (E : Event) :=
  (LocalPrices.tags (game w) pick (found w l valid E)).image code

def total (pick : Pick) (E : Event) :=
  ReleaseCoverageCount.count (game w) pick (found w l valid E) +
    ReleaseCoverageCount.unpaid (game w) pick (pending w l valid E) (names w l valid pick E)

theorem total_eq (pick : Pick) (E : Event) (f : TableRow) :
    total w l valid pick E = (LocalPrices.tags (game w) pick E).card := by
  let F := names w l valid pick E
  let P := (LocalPrices.tags (game w) pick (pending w l valid E)).image code
  have exactCount : F.card + (P \ F).card = (F ∪ P).card := by
    have one := card_union_add_card_inter F P
    have two := card_sdiff_add_card_inter P F
    rw [inter_comm] at two
    omega
  rw [total,ReleaseCoverageCount.count_eq _ _ _ f,ReleaseCoverageCount.unpaid_eq _ _ _ f,
    ← card_image_of_injective (LocalPrices.tags (game w) pick (found w l valid E))
      ReleaseDebits.code_inj,
    ← card_image_of_injective (LocalPrices.tags (game w) pick E) ReleaseDebits.code_inj,
    tag_union w l valid pick E]
  exact exactCount

end Replay

theorem deployments {C : Type} [DecidableEq U] (coins : Finset C)
    (w : C → Context U B K A) (z : C → Archive) (valid : Digest → Prop) :
    (∑ c ∈ coins, (population (game (w c))
        (found (w c) (frozen (w c) (z c)) valid (fun _ => True))).card) +
    (∑ c ∈ coins, (population (game (w c))
        (pending (w c) (frozen (w c) (z c)) valid (fun _ => True))).card) =
      coins.card * (tables Request space).card := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ _c ∈ coins, (tables Request space).card := by
      refine sum_congr rfl fun c _ => ?_
      rw [table_split]
      simp [population]
    _ = _ := by rw [sum_const,smul_eq_mul]

section Ledger
variable [DecidableEq U] (w : Context U B K A) (l : Registry)
variable {plan : Plan Request} {f : TableRow} {n : Nat}
variable (p : MeasuredBudget.Positions Request n)
  (t : TreeReceipt.Full (game w) plan f) (valid : Digest → Prop)
  (a : LocalPrices.Sheet Request n) (g : Guide Request K H)
local notation "model" => ReleaseReadback.model valid
local notation "E" => baseGap p t model a g

theorem gap (h : History) (bad : LocalPrices.gap p t model a h) :
    (∃ i, First model (LocalPrices.record (game w) model h)
      (g.extract (visible (game w) h)) i) ∨
    found w l valid E h ∨ pending w l valid E h :=
  (gap_cases g bad).imp_right (partition w l valid E h).1.mp

theorem anchored {h : History} (yes : found w l valid E h) :
    let sel := FixedExecution.selection w.bound
    let prog := OuterSource.program w.bound w.engine
    LocalPrices.source model (LocalPrices.record (game w) model h) none ∧
      LocalPrices.wireOK sel prog w.bits w.bad h ∧
      LocalPrices.anchored sel prog valid w.bits w.bad h :=
  ⟨yes.1.2.2.1,
    (ReleaseSymbolic.accepted_iff w.bound w.engine valid w.bits w.bad h).mp yes.2.2⟩

def Allowance (tag : Pick) :=
  let N := (tables Request space).card
  (book (game w) model g).bill model (tables Request space) * 2^209 +
    ReceiptCoverage.tagUnits (total w l valid tag E) * N ≤
      (MeasuredBudget.remaining n - LocalPrices.debit a) * N

theorem exact_room (tag : Pick) :
    Allowance w l p t valid a g tag ↔ Fits p t model a g tag := by
  simp only [Allowance,Fits,baseTags,LocalPrices.rounded,ReceiptCoverage.tagUnits,
    total_eq w l valid tag E f]

theorem bounded (tag : Pick)
    (rates : (book (game w) model g).Certified model (tables Request space))
    (paid : Allowance w l p t valid a g tag) :
    Composition.Bound (tables Request space)
      (fun row => LocalPrices.gap p t model a (trace (game w) row))
      (MeasuredBudget.remaining n - LocalPrices.debit a) :=
  gap_bound p t model a g tag rates ((exact_room w l p t valid a g tag).mp paid)

end Ledger

theorem room [DecidableEq U] (w : Context U B K A) (l : Registry)
    (valid : Digest → Prop) (a : LocalPrices.Assignment) (g : Guide Request K H)
    (paid : Allowance w l a.position
      ((FixedInputs.invariant (FixedExecution.selection w.bound)
        (OuterSource.program w.bound w.engine) (FoldCapture.issuing w)).tree a.initial)
      valid a.sheet g (a.localPick none)) :
    Room (FixedExecution.selection w.bound) (OuterSource.program w.bound w.engine)
      valid (FoldCapture.issuing w) a g :=
  (exact_room w l a.position ((FixedInputs.invariant (FixedExecution.selection w.bound)
    (OuterSource.program w.bound w.engine) (FoldCapture.issuing w)).tree a.initial)
    valid a.sheet g (a.localPick none)).mp paid

#print axioms fiber_exact
#print axioms raw_mass
#print axioms visible_mass
#print axioms all_mass
#print axioms image_bound
#print axioms singleton_bound
#print axioms partition
#print axioms table_split
#print axioms full_population
#print axioms missing_archive
#print axioms refused_mass
#print axioms probe_only
#print axioms tag_union
#print axioms total_eq
#print axioms deployments
#print axioms gap
#print axioms anchored
#print axioms exact_room
#print axioms bounded
#print axioms room

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.OpeningMass.FoldPopulation
end
