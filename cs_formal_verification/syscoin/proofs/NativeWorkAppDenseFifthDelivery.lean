import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseQuerySender
import NativeWorkAppDenseDrawQueries
import NativeWorkAppDenseDrawJoin
import NativeWorkAppDenseFrameFits
import NativeWorkAppDenseReadback

/-!
The stop of DenseMix.run at Verification 8 is intentional. Resume with
two worker instructions through DenseMix.advance. The winning digest
is block zero, so only thirty regular instructions precede the pause
at the correction. The thirty-first regular instruction reads it.

The producer below uses neither a wire nor a job list as its control.
The physical interpretation and the accepted-reader identification
are separate theorems about that very same journal.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 750000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFifthDelivery

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation Op)
open DenseDispatch (Oracle input concrete key)
open DenseDriver (Choice Signal Node Report Exposure)
open DenseJournal (Call Checked Entry nextCall fixed)
open DenseMix (Notice Frame Instruction Policy)
open DenseMixTrace (Row posted)
open DenseWorkers (Job)
open DenseWinners (winner)
open DenseReceived (Session Verified)
open DenseWhir (Fold)
open DenseLinks (path links)
open DenseDrawPolicy (push ledger)
open DenseParallelFifth (Route Ready Physical tick reports fifthRows)

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed
attribute [local irreducible] DenseDispatch.concrete DenseMix.run
attribute [local irreducible] DenseCascade.program DenseAbsorbs.plan
attribute [local irreducible] DenseWhir.replay DenseFramePath.request
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done

variable {m n t : Nat} {f : Frame} {rep : Report} {p : Policy m}
variable {js : List Job} {j : Job} {os pre : List Observation} {ops : List Op}
variable {a : Seed} {r : Route m}

/-- At report the digest is immediately underneath. Subsequently only
the last ordinary answer matters. The order is newest first. -/
def latest : List Notice → Words
  | .worker (.report _) :: .worker (.digest d) :: _ => d
  | .regular _ d :: _ => List.ofFn d.get
  | _ => []

def draw (m : Nat) : Policy m := fun xs =>
  let k := latest xs
  if h : k.length = 8 then .regular k (by omega) else .stop

def joined (f : Frame) : Bool :=
  f.live && DenseMix.atJoin f.cursor &&
    match f.cursor.mode with
    | .verify x => x.cfg.bits == 21
    | _ => false

/-- The report choice reads only the newest public digest. -/
def passing (f : Frame) : Bool :=
  match f.history with
  | .worker (.digest ws) :: _ => HashRead.passes (ws[0]?.getD 0) 21
  | _ => false

def finish (m n : Nat) (x : Frame) : Call Frame :=
  if passing x then
    nextCall (DenseMix.advance x (.worker .report : Instruction m))
      (DenseMix.run (draw m) n)
  else DenseJournal.fixed x

def resume (m n : Nat) (f : Frame) : Call Frame :=
  if joined f then
    nextCall (DenseMix.advance f (.worker .digest : Instruction m)) (finish m n)
  else DenseJournal.fixed f

def run (p : Policy m) (bound n : Nat) : Call Frame :=
  nextCall (DenseMix.run p bound DenseMix.boot) (resume m n)

theorem checked (p : Policy m) (bound n : Nat) : Checked m (run p bound n) := by
  unfold run
  apply DenseJournal.compose (DenseMix.checked _ _ _)
  intro x
  rw [resume]
  split
  · apply DenseJournal.compose (DenseMix.admitted _ _)
    intro y
    rw [finish]
    split
    · exact DenseJournal.compose (DenseMix.admitted _ _) (DenseMix.checked _ _)
    · exact DenseJournal.constant _ _
  · exact DenseJournal.constant _ _

theorem stopped (p : Policy m) (bound n : Nat) (H : Oracle)
    (stop : joined (DenseMix.run p bound DenseMix.boot H).value = false) :
    run p bound n H = DenseMix.run p bound DenseMix.boot H := by
  simp only [run,nextCall,resume,stop,Bool.false_eq_true,↓reduceIte,DenseJournal.fixed,List.append_nil]

theorem one (m : Nat) (H : Oracle) {b : Choice} {y : Node}
    (h : DenseDriver.next f.cursor b = some y) :
    DenseMix.advance f (.worker b : Instruction m) H =
      ⟨DenseDrawBoot.continueWith H f y,y.see H⟩ := by
  have once := DenseSerial.step H (ctl := fun _ => some b) (pre := []) (cmd := b) rfl h 0
  simp only [DenseMix.advance,nextCall,DenseSegment.step,once,DenseJournal.fixed,List.append_nil]
  simp only [DenseDriver.prepend,DenseDriver.run,List.append_nil]
  rfl

def root (rep : Report) : Words := key rep.cfg rep.best

def received (f : Frame) (t : Nat) (rep : Report) (d : Fin 8 → Word) : Frame :=
  ⟨⟨t+1,4,if HashRead.passes (d 0) rep.cfg.bits then
      .publish rep (List.ofFn d) else .rejected⟩,
   .worker (.digest (List.ofFn d)) :: f.history,
   f.records ++ [.digest 8 (List.ofFn d)],f.other,true⟩

def sent (f : Frame) (t : Nat) (rep : Report) (d : Words) : Frame :=
  ⟨⟨t+2,5,.idle⟩,.worker (.report rep) :: .worker (.digest d) :: f.history,
    (f.records ++ [.digest 8 d]) ++ [.event 9],f.other,true⟩

theorem visible (f : Frame) (t : Nat) (rep : Report) (d : Fin 8 → Word) :
    passing (received f t rep d) = HashRead.passes (d 0) 21 := by
  change HashRead.passes ((List.ofFn d)[0]?.getD 0) 21 = _
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; decide),List.getElem_ofFn]
  rfl

theorem verification (m : Nat) (H : Oracle)
    (cur : f.cursor = ⟨t,4,.verify rep⟩) :
    DenseMix.advance f (.worker .digest : Instruction m) H =
      ⟨received f t rep (H (root rep)),[.full (root rep) (H (root rep))]⟩ := by
  have h : DenseDriver.next f.cursor .digest =
      some (.verify (root rep) (DenseDriver.digest ⟨t,4,.verify rep⟩ rep)) := by
    rw [cur]
    rfl
  exact one m H h

theorem publication (m : Nat) (H : Oracle) (f : Frame) (t : Nat)
    (rep : Report) (d : Fin 8 → Word)
    (pass : HashRead.passes (d 0) rep.cfg.bits = true) :
    DenseMix.advance (received f t rep d) (.worker .report : Instruction m) H =
      ⟨sent f t rep (List.ofFn d),[]⟩ := by
  have h : DenseDriver.next (received f t rep d).cursor .report =
      some (.skip ⟨⟨t+2,5,.idle⟩,.report rep,.event 9⟩) := by
    simp only [received,pass,↓reduceIte]
    rfl
  exact one m H h

theorem entered (cur : f.cursor = ⟨t,4,.verify rep⟩)
    (live : f.live = true) (bits : rep.cfg.bits = 21) : joined f = true := by
  simp [joined,cur,live,DenseMix.atJoin,bits]

theorem rejected (m n : Nat) (H : Oracle)
    (cur : f.cursor = ⟨t,4,.verify rep⟩)
    (live : f.live = true) (bits : rep.cfg.bits = 21)
    (bad : HashRead.passes (H (root rep) 0) rep.cfg.bits = false) :
    let x := received f t rep (H (root rep))
    resume m n f H = ⟨x,[.full (root rep) (H (root rep))]⟩ ∧
      x.cursor.mode = .rejected := by
  intro x
  have fail : passing x = false := by
    rw [show x = received f t rep (H (root rep)) by rfl,visible,← bits]
    exact bad
  rw [resume,ite_eq_left (entered cur live bits),nextCall,verification m H cur]
  change (⟨(finish m n x H).value,[.full (root rep) (H (root rep))] ++
    (finish m n x H).log⟩ : DenseJournal.Entry Frame) = _ ∧ _
  rw [finish,ite_eq_right (by simp [fail] : ¬ passing x = true)]
  exact ⟨rfl,by simp [x,received,bad]⟩

def tailKeys (H : Oracle) (k : Words) (i n : Nat) : List Words :=
  (List.range n).map (fun a => path H k (i+a+1))

theorem tail_succ (H : Oracle) (k : Words) (i n : Nat) :
    tailKeys H k i (n+1) = path H k (i+1) :: tailKeys H k (i+1) n := by
  rw [tailKeys,List.range_succ_eq_map,List.map_cons,List.map_map,tailKeys]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,show i+1+a = i+(a+1) by omega]

theorem next_key (m : Nat) (H : Oracle) (k : Words) (i : Nat)
    (head : latest f.history = path H k (i+1)) :
    ∃ h, draw m f.history = .regular (path H k (i+1)) h ∧
      latest (push H f (path H k (i+1))).history = path H k (i+1+1) := by
  have size : (path H k (i+1)).length = 8 := by rw [path,List.length_ofFn]
  refine ⟨by omega,?_,?_⟩
  · simp only [draw,head,dite_eq_left size]
  · exact DenseDrawChain.reply H (path H k (i+1))

theorem follow (m : Nat) (H : Oracle) (k : Words) (i n : Nat)
    (go : DenseMix.proceed f = true)
    (head : latest f.history = path H k (i+1)) :
    let ks := tailKeys H k i n
    DenseMix.run (draw m) n f H =
      ⟨ks.foldl (push H) f,ledger H ks⟩ ∧
    latest (ks.foldl (push H) f).history = path H k (i+n+1) := by
  induction n generalizing i f with
  | zero =>
    rw [DenseMix.run]
    exact ⟨rfl,head⟩
  | succ n ih =>
    obtain ⟨_,act,next⟩ := next_key m H k i head
    obtain ⟨step,last⟩ := ih (i+1) (f := push H f (path H k (i+1))) go next
    dsimp only
    rw [tail_succ,List.foldl_cons]
    constructor
    · rw [DenseMix.run,ite_eq_left go,act]
      change (let z := DenseMix.run (draw m) n (push H f (path H k (i+1))) H
              (⟨z.value,[.full (path H k (i+1)) (H (path H k (i+1)))] ++ z.log⟩ :
                DenseJournal.Entry Frame)) = _
      rw [step]
      rfl
    · rw [show i+(n+1)+1 = i+1+n+1 by omega]
      exact last

theorem other_reads (H : Oracle) (ks : List Words) (f : Frame) :
    (ks.foldl (push H) f).other = f.other ++ ledger H ks := by
  induction ks generalizing f with
  | nil => exact (List.append_nil _).symm
  | cons k ks ih =>
    have eq : (DenseJournal.read k H).value.get = H k := DenseCascade.lanes H k
    rw [List.foldl_cons,ih]
    change (f.other ++ [.full k (DenseJournal.read k H).value.get]) ++ ledger H ks =
      f.other ++ (.full k (H k) :: ledger H ks)
    rw [eq,List.append_assoc]
    rfl


def out (H : Oracle) (k : Words) (f : Frame) (t : Nat) (rep : Report) (n : Nat) :=
  (links H k n).foldl (push H) (sent f t rep (List.ofFn (H k)))

theorem continued (m n : Nat) (H : Oracle)
    (cur : f.cursor = ⟨t,4,.verify rep⟩)
    (live : f.live = true) (bits : rep.cfg.bits = 21)
    (pass : HashRead.passes (H (root rep) 0) rep.cfg.bits = true) :
    let k := root rep
    resume m n f H = ⟨out H k f t rep n,DenseLinks.reads H k (n+1)⟩ ∧
    latest (out H k f t rep n).history = path H k (n+1) := by
  intro k
  let d := H k
  let x := sent f t rep (List.ofFn d)
  have yes : passing (received f t rep d) = true := by
    rw [visible,← bits]
    exact pass
  obtain ⟨chain,last⟩ := follow m H k 0 n (f := x) rfl rfl
  have ks : tailKeys H k 0 n = links H k n := by
    simp only [tailKeys,links,Nat.zero_add]
  rw [ks] at chain last
  rw [Nat.zero_add] at last
  refine ⟨?_,last⟩
  rw [resume,ite_eq_left (entered cur live bits),nextCall,verification m H cur]
  change (⟨(finish m n (received f t rep d) H).value,
    [.full k d] ++ (finish m n (received f t rep d) H).log⟩ : DenseJournal.Entry Frame) = _
  have endEq : finish m n (received f t rep d) H = DenseMix.run (draw m) n x H := by
    rw [finish,ite_eq_left yes,nextCall,publication m H f t rep d pass]
    rfl
  rw [endEq,chain,DenseLinks.itinerary]
  rfl

theorem output (H : Oracle) (k : Words) (f : Frame) (t : Nat) (rep : Report) (n : Nat) :
    let z := out H k f t rep n
    z.cursor = ⟨t+2,5,.idle⟩ ∧ z.live = true ∧
    z.records = (f.records ++ [.digest 8 (List.ofFn (H k))]) ++ [.event 9] ∧
    z.other = f.other ++ ledger H (links H k n) ∧
    DenseDrawPolicy.replies z.history = DenseDrawPolicy.replies f.history ++
      DenseDrawTree.answers H (links H k n) := by
  intro z
  let x := sent f t rep (List.ofFn (H k))
  obtain ⟨_,answers,cur,records,live⟩ := DenseDrawPolicy.pushAll H x (links H k n)
  exact ⟨cur,live,records,other_reads H _ x,answers⟩

/-- A single checked public caller for every table. The last block of
the raw query is already available at n=30. No correction has yet
been requested by this suffix at that instant. -/
theorem through (p : Policy m) (bound n : Nat) (H : Oracle)
    (cur : (DenseMix.run p bound DenseMix.boot H).value.cursor = ⟨t,4,.verify rep⟩)
    (live : (DenseMix.run p bound DenseMix.boot H).value.live = true)
    (bits : rep.cfg.bits = 21)
    (pass : HashRead.passes (H (root rep) 0) rep.cfg.bits = true) :
    let y := DenseMix.run p bound DenseMix.boot H
    let k := root rep
    run p bound n H = ⟨out H k y.value t rep n,y.log ++ DenseLinks.reads H k (n+1)⟩ ∧
    latest (run p bound n H).value.history = path H k (n+1) := by
  intro y k
  obtain ⟨e,last⟩ := continued m n H cur live bits pass
  have eq : run p bound n H =
      ⟨out H k y.value t rep n,y.log ++ DenseLinks.reads H k (n+1)⟩ := by
    simp only [run,nextCall,e,y,k]
  refine ⟨eq,?_⟩
  rw [eq]
  exact last

theorem more (H : Oracle) (k : Words) (f : Frame) (t : Nat) (rep : Report) (n : Nat) :
    out H k f t rep (n+1) = push H (out H k f t rep n) (path H k (n+1)) ∧
    DenseLinks.reads H k (n+1+1) = DenseLinks.reads H k (n+1) ++
      [.full (path H k (n+1)) (H (path H k (n+1)))] := by
  constructor
  · rw [out,links,List.range_succ,List.map_append,List.foldl_append]
    rfl
  · rw [DenseLinks.reads,List.range_succ,List.map_append]
    rfl

theorem correction (p : Policy m) (bound : Nat) (H : Oracle)
    (cur : (DenseMix.run p bound DenseMix.boot H).value.cursor = ⟨t,4,.verify rep⟩)
    (live : (DenseMix.run p bound DenseMix.boot H).value.live = true)
    (bits : rep.cfg.bits = 21)
    (pass : HashRead.passes (H (root rep) 0) rep.cfg.bits = true) :
    let x := run p bound 30 H
    let k := path H (root rep) 31
    (∃ h, draw m x.value.history = .regular k h) ∧
    run p bound 31 H =
      ⟨push H x.value k, x.log ++ [.full k (H k)]⟩ ∧
    run p bound 31 H =
      nextCall (run p bound 30) (fun y => DenseMix.advance y (draw m y.history)) H := by
  intro x k
  obtain ⟨pre,last⟩ := through p bound 30 H cur live bits pass
  obtain ⟨_,act,_⟩ := next_key m H (root rep) 30 (f := x.value) last
  have eq : run p bound 31 H = ⟨push H x.value k, x.log ++ [.full k (H k)]⟩ := by
    obtain ⟨a,b⟩ := more H (root rep) (DenseMix.run p bound DenseMix.boot H).value t rep 30
    dsimp only [x,k]
    rw [(through p bound 31 H cur live bits pass).1,pre,a,b,List.append_assoc]
  refine ⟨⟨_,act⟩,eq,?_⟩
  rw [eq,nextCall]
  change _ = (⟨(DenseMix.advance x.value (draw m x.value.history) H).value,
    x.log ++ (DenseMix.advance x.value (draw m x.value.history) H).log⟩ : DenseJournal.Entry Frame)
  rw [act]
  rfl

/-! Derive the entrance clock and the posted fifth suffix from earlier
rows. An ordinary request increments neither the sid nor the worker tick. -/

open DenseMixTrace (events)
open DenseWorkers (State Holds)

def Tracks (c : DenseDriver.Cursor) (hs : List Notice) : Prop :=
  tick hs = c.tick ∧ reports hs = c.sid ∧
    (c.mode = .idle → DenseParallelFifth.view hs = none)

theorem tracksNode {c : DenseDriver.Cursor} {b : Choice} {x : Node} {hs : List Notice}
    (H : Oracle) (inv : Tracks c hs) (ready : DenseDriver.next c b = some x) :
    Tracks (x.run H).state (DenseMix.publicSignal (x.run H).notice :: hs) := by
  obtain ⟨ht,hr,_⟩ := inv
  unfold DenseDriver.next at ready
  split at ready <;> try contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ready
    obtain ⟨_,_,eq⟩ := ready
    cases eq
    exact ⟨congrArg Nat.succ ht,hr,by intro e; cases e⟩
  · obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp ready
    rw [DenseDriver.worker_step]
    generalize z.visible = w
    cases w <;> exact ⟨congrArg Nat.succ ht,hr,by intro e; cases e⟩
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ready
    obtain ⟨_,_,eq⟩ := ready
    cases eq
    exact ⟨congrArg Nat.succ ht,hr,by intro e; cases e⟩
  · cases ready
    refine ⟨congrArg Nat.succ ht,hr,?_⟩
    simp only [Node.run,DenseDriver.digest]
    split <;> intro e <;> cases e
  · cases ready
    exact ⟨congrArg Nat.succ ht,congrArg Nat.succ hr,fun _ => rfl⟩

theorem tracksAdvance (H : Oracle) (b : Instruction m) (f : Frame)
    (iv : Tracks f.cursor f.history) :
    let z := (DenseMix.advance f b H).value
    Tracks z.cursor z.history := by
  dsimp only
  cases b with
  | regular k len => exact ⟨iv.1,iv.2.1,fun _ => rfl⟩
  | stop => exact iv
  | worker a =>
    cases h : DenseDriver.next f.cursor a with
    | some node =>
      rw [one m H h]
      exact tracksNode H iv h
    | none =>
      cases mode : f.cursor.mode <;>
        simp only [DenseMix.advance,nextCall,DenseSegment.step,DenseJournal.fixed,
          DenseMix.worker,DenseDriver.run,mode,h,List.map_nil,List.nil_append] <;> exact iv

theorem arrived {xs : List DenseMixTrace.Row} {s q z : State} {tail : List Observation}
    (good : ∀ y ∈ js, DenseControl.Authorized y) (held : Holds js s)
    (cur : f.cursor = DenseControl.view s) (live : f.live = true)
    (inv : Tracks f.cursor f.history)
    (queue : DenseQueryForecast.Queue js f s)
    (published : DenseQuerySender.ReportsOK js f s)
    (steps : (xs.flatMap DenseMixTrace.events).foldlM DenseWorkers.advance s = some q)
    (sentBefore : posted p js xs f)
    (later : (.start 4 :: tail).foldlM DenseWorkers.advance q = some z)
    (wait : z.status = .waitDigest) (id : z.sid = 4) :
    let y := DenseMix.run p xs.length f concrete
    y.value.cursor = DenseControl.view q ∧ y.value.live = true ∧
      y.value.records = f.records ++ xs.flatMap DenseMixTrace.events ∧
      Tracks y.value.cursor y.value.history ∧
      DenseQueryForecast.Queue js y.value q ∧ DenseQuerySender.ReportsOK js y.value q := by
  induction xs generalizing s f with
  | nil =>
    cases Option.some.inj steps
    rw [List.length_nil,DenseMix.run]
    exact ⟨cur,live,(List.append_nil _).symm,inv,queue,published⟩
  | cons row rs ih =>
    obtain ⟨cmd,rest⟩ := sentBefore
    have all : ((row::rs).flatMap DenseMixTrace.events ++ .start 4 :: tail).foldlM
        DenseWorkers.advance s = some z := by
      rw [List.foldlM_append,steps]
      exact later
    have go : DenseMix.proceed f = true := by
      rw [DenseMix.proceed,live,cur,DenseMixStop.before all (by simp) wait id]
      rfl
    simp only [List.flatMap_cons,List.foldlM_append,Bind.bind,Option.bind_eq_some_iff] at steps
    obtain ⟨w,step,more⟩ := steps
    obtain ⟨state,alive,recEq,_⟩ := DenseMixTrace.single good held cur live cmd step
    obtain ⟨a,b,c,d,qe,rp⟩ := ih ((DenseWorkers.run step).jobs js held) state alive
      (tracksAdvance concrete (p f.history) f inv)
      (DenseQueryForecast.preserve good held cur queue cmd step)
      (DenseQuerySender.maintain good held cur published cmd step) more rest
    rw [List.length_cons,DenseMix.run,ite_eq_left go,nextCall]
    refine ⟨a,b,?_,d,qe,rp⟩
    exact c.trans (by rw [recEq,List.append_assoc,List.flatMap_cons])

theorem start_state {s q : State} {i : Nat}
    (step : DenseWorkers.advance s (.start i) = some q) :
    s.status = .beginJob ∧ s.sid = i := by
  unfold DenseWorkers.advance at step
  split at step <;> try contradiction
  cases mode : s.status <;> rw [mode] at step <;> try contradiction
  simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at step
  obtain ⟨_,test,_⟩ := step
  split at test <;> try contradiction
  rename_i yes
  exact ⟨rfl,(beq_iff_eq.mp yes).symm⟩

variable {xs : List DenseMixTrace.Row} {bound : Nat}

def prior (r : Route m) (xs : List DenseMixTrace.Row) : DenseJournal.Entry Frame :=
  DenseMix.run r.prior xs.length DenseMix.boot concrete

theorem entrance (cut : DenseMixCut.Fifth js (xs ++ fifthRows ops) j)
    (sentBefore : posted r.prior js xs DenseMix.boot)
    (offer : DenseQueryForecast.replies (prior r xs).value.history = DenseQuerySender.full js →
      DenseQuerySender.reports (prior r xs).value.history = DenseQuerySender.paid js →
      r.offer (prior r xs).value.history = some a) :
    Ready r (prior r xs).value a ∧
    tick (prior r xs).value.history = (xs.flatMap DenseMixTrace.events).length ∧
    (prior r xs).value.records = xs.flatMap DenseMixTrace.events ∧
    DenseQueryForecast.replies (prior r xs).value.history = DenseQuerySender.full js := by
  obtain ⟨z,steps⟩ := cut.prefixRun
  obtain ⟨wait,id,_⟩ := DenseMixCut.state cut.front steps
  simp only [List.flatMap_append,List.foldlM_append,Bind.bind,Option.bind_eq_some_iff] at steps
  obtain ⟨q,first,tail⟩ := steps
  change (.start 4 :: (DenseParallelFifth.tailRows ops).flatMap DenseMixTrace.events).foldlM
    DenseWorkers.advance q = some z at tail
  have tmp := tail
  simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at tmp
  obtain ⟨_,step,_⟩ := tmp
  obtain ⟨mode,id4⟩ := start_state step
  have init : DenseMix.boot.cursor = DenseControl.view ({rest := js} : State) := by
    rw [DenseMix.boot,DenseControl.view]; rfl
  obtain ⟨cur,alive,record,tracks,queue,published⟩ := arrived cut.good (by rfl) init rfl
    ⟨rfl,rfl,fun _ => rfl⟩ rfl rfl first sentBefore tail wait id
  have held := (DenseWorkers.run first).jobs js (by rfl)
  have seen := DenseQueryForecast.delivered held queue id4 (.inl mode)
  have left : q.rest = js.drop 4 := by rw [← id4]; exact held
  rw [DenseQuerySender.ReportsOK,DenseQuerySender.rest,left] at published
  have splitJobs : (js.map fun y => DenseQuerySender.limbs y.key) =
      DenseQuerySender.paid js ++ ((js.drop 4).map fun y => DenseQuerySender.limbs y.key) := by
    rw [DenseQuerySender.paid,← List.map_append,List.take_append_drop]
  have paid := List.append_cancel_right (published.trans splitJobs)
  have time : q.tick = (xs.flatMap DenseMixTrace.events).length := by
    exact (DenseWorkers.run first).tick.trans (Nat.zero_add _)
  have eq : (prior r xs).value.cursor = ⟨(xs.flatMap DenseMixTrace.events).length,4,.idle⟩ := by
    rw [prior,cur,DenseControl.view,mode,id4,time]
  change Tracks (prior r xs).value.cursor (prior r xs).value.history at tracks
  rw [eq] at tracks
  obtain ⟨clock,four,clear⟩ := tracks
  have clock' : tick (prior r xs).value.history = (xs.flatMap DenseMixTrace.events).length := clock
  exact ⟨⟨eq.trans (congrArg (fun t => DenseDriver.Cursor.mk t 4 .idle) clock'.symm),
    alive,four,clear rfl,offer seen paid⟩,clock',record,seen⟩


open DenseParallelFifth (rows opening Selects Earlier)

theorem projected (xs : List DenseMixTrace.Row) (ops : List Op) :
    ((xs ++ fifthRows ops).flatMap DenseMixTrace.events) =
      ((xs.flatMap DenseMixTrace.events ++ [.start 4]) ++ DenseParallelFifth.rows ops) ++ [.event 8] := by
  have map (as : List Observation) : (as.map DenseMixTrace.Row.worker).flatMap DenseMixTrace.events = as := by
    induction as with
    | nil => rfl
    | cons o os ih =>
      simp only [List.map_cons,List.flatMap_cons,DenseMixTrace.events,ih,List.singleton_append]
  simp only [List.flatMap_append,fifthRows,DenseParallelFifth.tailRows,List.flatMap_cons,
    DenseMixTrace.events,map,List.flatMap_nil,List.append_nil,List.append_assoc]

theorem link_rows {ys : List DenseMixTrace.Row}
    (early : Earlier r concrete xs.length f)
    (go : DenseMix.proceed (DenseMix.run r.prior xs.length f concrete).value = true)
    (old : posted r.prior js xs f)
    (body : posted r.policy js ys (DenseMix.run r.prior xs.length f concrete).value) :
    posted r.policy js (xs ++ ys) f := by
  induction xs generalizing f with
  | nil =>
    rw [List.length_nil,DenseMix.run] at body
    exact body
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := early
    obtain ⟨req,posts⟩ := old
    have eq : r.policy f.history = r.prior f.history := by
      rcases first with ne | ⟨empty,no⟩
      · rw [Route.policy,ite_eq_right ne]
      · by_cases four : reports f.history = 4
        · simp only [Route.policy,four,↓reduceIte,empty,no]
        · rw [Route.policy,ite_eq_right four]
    have live := DenseMixedRetry.initial_live r.prior (x::xs).length f concrete go
    rw [List.length_cons,DenseMixedRetry.next_frame _ _ _ _ live] at go body
    rw [List.cons_append,posted,eq]
    exact ⟨req,ih rest go posts body⟩

theorem work_bound {H : Oracle} {c : DenseDispatch.Input}
    {hs : List Notice} {pool last : DenseWorkers.Pool}
    {ns : List Signal} {es : List Exposure} {k : Nat}
    (pathway : DenseParallelFifth.Walk r H c hs t pool ns os es k last)
    (multi : 16 < c.bits) (safe : DenseLocks.Safe c t pool) :
    os.length ≤ DenseRank.rank c pool := by
  induction pathway with
  | done _ => exact Nat.zero_le _
  | more _ step _ ih =>
    have tail := ih (DenseLocks.advance H safe step)
    have smaller := DenseRank.decreases H multi safe step
    rw [List.length_cons]
    omega

theorem enough (capture : Physical js os j pre ops a)
    (choice : Selects r j (opening f (input j)).history (pre.length+1)
      (input j).initial ops) :
    (fifthRows ops).length ≤ DenseParallelFifth.fuel := by
  have bits : j.key.bits = 21 := congrArg DenseDispatch.Input.bits capture.cfg
  have multi : 16 < j.key.bits := by omega
  obtain ⟨z,ok⟩ := capture.checked
  obtain ⟨_,pathway⟩ := DenseParallelFifth.reconstruct capture.pos multi ok choice
  have lt := work_bound pathway multi (DenseLocks.start _ _)
  rw [DenseRank.initial (c := input j) multi,DenseParallelFifth.rows,List.length_map] at lt
  simp only [fifthRows,DenseParallelFifth.tailRows,DenseParallelFifth.rows,List.length_cons,List.length_append,
    List.length_map,List.length_nil,DenseParallelFifth.fuel]
  omega

variable {st ev : List NC4.Sparse.Byte} {endState : State} {count : Nat}
variable {u : Fold} {s : Session} {v : View} {e ref tape calls reads actions : Words}

/-- The physical suffix after the two finalization records starts with
the next launch. This concerns the worker projection only. -/
theorem next_start {q z : State} {ds : Words} {tail : List Observation}
    (wait : q.status = .waitDigest) (sid : q.sid = 4)
    (steps : (Observation.digest 8 ds :: .event 9 :: tail).foldlM
      DenseWorkers.advance q = some z) (past : 5 < z.sid) :
    ∃ rest, tail = .start 5 :: rest := by
  simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
  obtain ⟨x,d,y,p,rest⟩ := steps
  obtain ⟨report,ident⟩ := DenseMixStop.read wait d
  have changeId := DenseMixStop.reported report p
  have mode : y.status = .beginJob := by
    rcases DenseWorkerStop.increment p with eq | h
    · omega
    · exact h.2.1
  have idx : y.sid = 5 := by omega
  cases tail with
  | nil => cases Option.some.inj rest; omega
  | cons o os =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at rest
    obtain ⟨w,go,_⟩ := rest
    cases o with
    | start i =>
      have hi := (start_state go).2
      exact ⟨os,by rw [← hi,idx]⟩
    | _ =>
      unfold DenseWorkers.advance at go
      split at go <;> try contradiction
      rw [mode] at go
      contradiction

/-- Reconstruct the precise Fifth witness for the same physical split.
No condition on the remaining ordinary draws or the subsequent scheduler. -/
theorem physical_cut {base : DenseWhir.State}
    (plan : DenseWorkers.inputs base st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some endState)
    (done : DenseWorkers.done endState count = true)
    (capture : Physical js os j (xs.flatMap DenseMixTrace.events) ops a) :
    DenseMixCut.Fifth js (xs ++ fifthRows ops) j ∧
      ∃ rest, os = (xs ++ fifthRows ops).flatMap DenseMixTrace.events ++
        .digest 8 j.digest :: .event 9 :: .start 5 :: rest := by
  let front := (xs.flatMap DenseMixTrace.events ++ [.start 4]) ++ DenseParallelFifth.rows ops
  let part := front ++ [.event 8]
  obtain ⟨suffix,eq⟩ := capture.stream
  have splitOs : os = part ++ .digest 8 j.digest :: .event 9 :: suffix := by
    simp only [part,front,List.append_assoc,List.nil_append,List.cons_append,eq]
  have good := DenseControl.admitted plan steps done
  rw [splitOs,List.foldlM_append] at steps
  obtain ⟨q,first,later⟩ := Option.bind_eq_some_iff.mp steps
  have end8 : q.status = .waitDigest ∧ q.sid = 4 := by
    have oneStep := first
    rw [show part = front ++ [.event 8] by rfl,List.foldlM_append] at oneStep
    simp only [Bind.bind,Option.bind_eq_some_iff,List.foldlM_cons,List.foldlM_nil] at oneStep
    obtain ⟨_,_,_,last,eq'⟩ := oneStep
    cases eq'
    exact DenseMixCut.eighth last
  obtain ⟨wait,id⟩ := end8
  obtain ⟨rest,hrest⟩ := next_start wait id later
    (by rw [(DenseWorkers.closed done).2.2.1]; decide)
  have starts : ∀ k, Observation.start k ∈ part → k < 5 := by
    intro k mem
    have le := (DenseWorkerStop.bounded first).2 mem
    omega
  have stats := DenseWorkers.run first
  have hd : q.rest[0]? = some j := by
    rw [show q.rest = js.drop q.sid from stats.jobs js rfl,id,List.getElem?_drop,Nat.add_zero,capture.pos]
  have jobs : ∃ ys, q.rest = j :: ys := by
    cases h : q.rest with
    | nil => rw [h] at hd; contradiction
    | cons b bs =>
      rw [h] at hd
      have eq' : b = j := Option.some.inj hd
      exact ⟨bs,by rw [eq']⟩
  obtain ⟨_,restJobs⟩ := jobs
  obtain ⟨records,reads,state,_⟩ := DenseControl.generated good (by rfl) first
    (DenseWorkerEarly.follows starts)
  obtain ⟨short,full,paid⟩ := DenseWorkerPending.paid first wait id
  have frontOk : DenseWorkerFront.Front js part j := by
    refine ⟨capture.pos,⟨front,rfl⟩,?_,?_,?_,short,full,paid,
      DenseWorkerPending.winners first wait id,
      DenseWorkerPending.unique plan first wait id capture.pos⟩
    · rw [DenseControl.expose,DenseDriver.drive]
      exact records
    · rw [DenseControl.expose,DenseDriver.drive]
      exact state.trans (by simp [DenseControl.view,wait,id,restJobs,stats.tick])
    · rw [DenseControl.expose,DenseDriver.drive]
      exact reads
  have proj : (xs ++ fifthRows ops).flatMap DenseMixTrace.events = part := projected xs ops
  have last : DenseMixTrace.ends (xs ++ fifthRows ops) := by
    have eq' : xs ++ fifthRows ops =
        (xs ++ (.worker (.start 4) :: (DenseParallelFifth.rows ops).map DenseMixTrace.Row.worker)) ++ [.worker (.event 8)] := by
      rw [List.append_assoc]
      rfl
    rw [eq']
    exact DenseMixTrace.final_event _ _
  rw [hrest] at splitOs
  exact ⟨⟨by rw [proj]; exact frontOk,last,good,⟨q,by rw [proj]; exact first⟩⟩,
    rest,by rw [proj]; exact splitOs⟩


/-- Only the old controller's posts, the noninterference of the new
route before the handoff, and the public dispatch choices are compared
against the worker capture. Neither clock is supplied by the caller. -/
structure Scheduling (r : Route m) (xs : List DenseMixTrace.Row) (js : List Job)
    (j : Job) (ops : List Op) (bound : Nat) : Prop where
  old : posted r.prior js xs DenseMix.boot
  before : Earlier r concrete xs.length DenseMix.boot
  turns : Selects r j (opening (prior r xs).value (input j)).history
    ((xs.flatMap DenseMixTrace.events).length+1) (input j).initial ops
  room : xs.length + DenseParallelFifth.fuel ≤ bound

def joinedRun (r : Route m) (bound : Nat) :=
  DenseMix.run r.policy bound DenseMix.boot concrete

def clock (xs : List DenseMixTrace.Row) (ops : List Op) :=
  (xs.flatMap DenseMixTrace.events).length + 1 + ops.length + 1

/-- This is output evidence. In particular the job slice is never an
argument to the continuation or to the policy. -/
structure Delivery (r : Route m) (xs : List DenseMixTrace.Row) (js : List Job)
    (j : Job) (ops : List Op) (bound : Nat) (os : List Observation) : Prop where
  cut : DenseMixCut.Fifth js (xs ++ fifthRows ops) j
  posts : posted r.policy js (xs ++ fifthRows ops) DenseMix.boot
  room : (xs ++ fifthRows ops).length ≤ bound
  split : DenseQuerySender.atTime r.policy xs.length = (prior r xs).value
  launch : DenseQueryForecast.Launch r.policy js j (DenseQuerySender.atTime r.policy xs.length)
  workers : DenseParallelFifth.Delivered r (prior r xs).value js j ops
  cursor : (joinedRun r bound).value.cursor =
    ⟨clock xs ops,4,.verify (DenseControl.report j)⟩
  live : (joinedRun r bound).value.live = true
  bits : (DenseControl.report j).cfg.bits = 21
  hit : HashRead.passes (concrete (root (DenseControl.report j)) 0)
    (DenseControl.report j).cfg.bits = true
  digest : j.digest = List.ofFn (concrete (root (DenseControl.report j)))
  records : (joinedRun r bound).value.records = (xs ++ fifthRows ops).flatMap DenseMixTrace.events
  audit : (joinedRun r bound).log = (xs ++ fifthRows ops).flatMap (DenseMixTrace.bill js)
  price : (joinedRun r bound).log = (prior r xs).log ++ DenseParallelFifth.bill js ops
  other : (joinedRun r bound).value.other = (prior r xs).value.other
  losses : ∀ w, ((DenseParallelFifth.rows ops).map (DenseParallelFifth.hits w)).sum =
    ((DenseParallelFifth.rows ops).map (DenseParallelFifth.publications w)).sum
  boundary : ∃ rest, os = (joinedRun r bound).value.records ++
    .digest 8 j.digest :: .event 9 :: .start 5 :: rest
  execute : ∀ n, run r.policy bound n concrete =
    ⟨out concrete (root (DenseControl.report j)) (joinedRun r bound).value
      (clock xs ops) (DenseControl.report j) n,
      (joinedRun r bound).log ++ DenseLinks.reads concrete (root (DenseControl.report j)) (n+1)⟩
  request : ∀ n, latest (run r.policy bound n concrete).value.history =
    path concrete (root (DenseControl.report j)) (n+1)

theorem produce {base : DenseWhir.State}
    (plan : DenseWorkers.inputs base st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some endState)
    (done : DenseWorkers.done endState count = true)
    (capture : Physical js os j (xs.flatMap DenseMixTrace.events) ops a)
    (sched : Scheduling r xs js j ops bound)
    (offer : DenseQueryForecast.replies (prior r xs).value.history = DenseQuerySender.full js →
      DenseQuerySender.reports (prior r xs).value.history = DenseQuerySender.paid js →
      r.offer (prior r xs).value.history = some a) :
    Delivery r xs js j ops bound os := by
  obtain ⟨cut,rest,stream⟩ := physical_cut plan steps done capture
  obtain ⟨ready,time,recs,seen⟩ := entrance cut sched.old offer
  have turns := sched.turns
  have size := enough capture turns
  rw [← time] at turns
  have sent := DenseParallelFifth.selected_delivery capture ready time turns
  obtain ⟨posted5,cur,_,other,price,_,losses,_⟩ :=
    DenseParallelFifth.coupled r xs.length bound capture sched.before ready time recs turns sched.room
  have go : DenseMix.proceed (prior r xs).value = true := by
    rw [DenseMix.proceed,ready.live,ready.idle]; rfl
  have all := link_rows sched.before go sched.old posted5
  have room : (xs ++ fifthRows ops).length ≤ bound := by
    rw [List.length_append]
    exact (Nat.add_le_add_left size xs.length).trans sched.room
  obtain ⟨_,live,records,_,audit⟩ := DenseMixCut.align cut all room
  have bits : (DenseControl.report j).cfg.bits = 21 :=
    congrArg DenseDispatch.Input.bits capture.cfg
  have hit : HashRead.passes (concrete (root (DenseControl.report j)) 0)
      (DenseControl.report j).cfg.bits = true := capture.auth.2.2.2
  have same : DenseQuerySender.atTime r.policy xs.length = (prior r xs).value := by
    have eq := DenseParallelFifth.splice r concrete xs.length 0 DenseMix.boot sched.before go
    rw [Nat.zero_add] at eq
    rw [DenseQuerySender.atTime,eq]
    rw [DenseMix.run]
    rfl
  have launch : DenseQueryForecast.Launch r.policy js j (DenseQuerySender.atTime r.policy xs.length) := by
    rw [same]
    refine ⟨ready.live,?_,?_,seen,?_⟩
    · rw [ready.idle]
    · rw [ready.idle]
    · rw [capture.cfg]
      exact DenseParallelFifth.launch_choice ready
  exact ⟨cut,all,room,same,launch,sent,cur,live,bits,hit,capture.auth.2.2.1,records,audit,price,other,
    losses,⟨rest,by rw [joinedRun,records]; exact stream⟩,
    fun n => (through r.policy bound n concrete cur live bits hit).1,
    fun n => (through r.policy bound n concrete cur live bits hit).2⟩

theorem completed (d : Delivery r xs js j ops bound os) (n : Nat) :
    let k := root (DenseControl.report j)
    let y := run r.policy bound n concrete
    y.value.cursor = ⟨clock xs ops+2,5,.idle⟩ ∧ y.value.live = true ∧
      y.value.records = (((xs ++ fifthRows ops).flatMap DenseMixTrace.events ++
        [.digest 8 j.digest]) ++ [.event 9]) ∧
      (∃ rest, os = y.value.records ++ .start 5 :: rest) ∧
      y.value.other = (prior r xs).value.other ++ ledger concrete (links concrete k n) ∧
      y.log = ((prior r xs).log ++ DenseParallelFifth.bill js ops) ++
        DenseLinks.reads concrete k (n+1) := by
  intro k y
  obtain ⟨cur,live,records,other,_⟩ :=
    output concrete k (joinedRun r bound).value (clock xs ops) (DenseControl.report j) n
  obtain ⟨rest,next⟩ := d.boundary
  have dg : j.digest = List.ofFn (concrete k) := d.digest
  rw [← dg] at records
  dsimp only [y]
  rw [d.execute]
  refine ⟨cur,live,records.trans (by rw [d.records]),⟨rest,?_⟩,
    other.trans (by rw [d.other]),?_⟩
  · change os = (out concrete k _ _ _ n).records ++ _
    rw [records,List.append_assoc,List.append_assoc]
    exact next
  · exact congrArg (fun z => z ++ DenseLinks.reads concrete k (n+1)) d.price

/-- A comparison with the unconditioned tables at the actual caller,
including every repeated and single-lane exposure before Verification 8. -/
theorem replay_iff (d : Delivery r xs js j ops bound os)
    (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (G : Oracle) :
    run r.policy bound 31 G = run r.policy bound 31 concrete ↔
      DenseDriver.Fits G ((xs ++ fifthRows ops).flatMap (DenseMixTrace.bill js)) ∧
      DenseFrameFits.Same G (DenseFramePath.request v e tape) s := by
  have k : root (DenseControl.report j) = DenseFramePath.request v e tape :=
    (DenseWorkerOffer.lookup h plan d.cut.front).2
  have ok := checked r.policy bound 31
  have logEq : (run r.policy bound 31 concrete).log =
      (xs ++ fifthRows ops).flatMap (DenseMixTrace.bill js) ++
        DenseLinks.reads concrete (DenseFramePath.request v e tape) 32 := by
    rw [d.execute]
    change (joinedRun r bound).log ++ DenseLinks.reads concrete (root (DenseControl.report j)) 32 = _
    rw [d.audit,k]
  rw [DenseJournal.agrees ok concrete G,← DenseExposure.fits_iff (ok.fits concrete),
    logEq,DenseDriver.appended,DenseFrameFits.matches_iff h]

/-- At every occurrence the index is relative to the original mixed
journal, rather than a regrouping into work and ordinary keys. -/
theorem occurrences (d : Delivery r xs js j ops bound os)
    (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) :
    let k := DenseFramePath.request v e tape
    let offset := (joinedRun r bound).log.length
    let z := run r.policy bound 31 concrete
    (∀ i < 31, z.log[offset+i]? =
        some (.full (path concrete k i) (DenseLinks.block concrete k i)) ∧
      ∀ l : Fin 8, s.opening.raw[8*i+l.val]? =
        some (DenseLinks.block concrete k i l)) ∧
    z.log[offset+31]? = some (.full (DenseShift.key s.opening.x) s.opening.y.seed.get) ∧
    latest z.value.history = List.ofFn s.opening.y.seed.get := by
  intro k offset z
  have eq : root (DenseControl.report j) = k := (DenseWorkerOffer.lookup h plan d.cut.front).2
  have pos (i : Nat) (lt : i < 32) : z.log[offset+i]? =
      some (.full (path concrete k i) (DenseLinks.block concrete k i)) := by
    have l : (joinedRun r bound).log.length ≤ offset+i := Nat.le_add_right _ _
    dsimp only [z]
    rw [d.execute]
    change ((joinedRun r bound).log ++ DenseLinks.reads concrete (root (DenseControl.report j))
      32)[offset+i]? = _
    rw [eq,List.getElem?_append_right l,show offset+i-(joinedRun r bound).log.length = i
      by exact Nat.add_sub_cancel_left _ _]
    exact DenseLinks.issued concrete k lt
  refine ⟨fun i lt => ⟨pos i (by omega),DenseFramePath.words h i lt⟩,?_,?_⟩
  · rw [DenseFramePath.key h,DenseFrameFits.exact_reply h]
    exact pos 31 (by decide)
  · dsimp only [z]
    rw [d.request,eq,DenseFrameFits.exact_reply h]
    rfl

/-- The visit pause and the state of the real caller agree before the
correction. Equality of the log is literal, including the old prefix. -/
theorem visit (d : Delivery r xs js j ops bound os) (b : DenseMixChoice.Select)
    (same : DenseVisitChain.root (DenseMixChoice.submit r.policy b bound concrete).value =
      DenseCharges.chosen j) :
    let sub := DenseMixChoice.submit r.policy b bound
    let z := DenseVisitChain.pause sub 31 concrete
    let y := run r.policy bound 30 concrete
    z = ⟨((sub concrete).value,latest y.value.history),y.log⟩ ∧
    run r.policy bound 31 concrete =
      ⟨push concrete y.value z.value.2, z.log ++ [.full z.value.2 (concrete z.value.2)]⟩ ∧
    Checked m (DenseVisitChain.pause sub 31) := by
  intro sub z y
  have eq : DenseVisitChain.root (sub concrete).value = root (DenseControl.report j) := same
  have last : z.value.2 = latest y.value.history := by
    change path concrete (DenseVisitChain.root (sub concrete).value) 31 = _
    rw [eq]
    exact (d.request 30).symm
  have charges : z.log = y.log := by
    change (sub concrete).log ++ DenseLinks.reads concrete (DenseVisitChain.root (sub concrete).value) 31 =
      (run r.policy bound 30 concrete).log
    rw [eq,d.execute]
    rfl
  refine ⟨?_,?_,DenseVisitChain.checked (DenseMixChoice.checked r.policy b bound) 31⟩
  · rw [← last,← charges]
    rfl
  · have addr : z.value.2 = path concrete (root (DenseControl.report j)) 31 := by
      rw [last]
      exact d.request 30
    rw [addr,charges]
    exact (correction r.policy bound concrete d.cursor d.live d.bits d.hit).2.1


/-! Readback from the generated wire. In particular we derive the
premise called atGate in DenseReadback.query. The cursor tails need
not have been generated by the query worker. -/

open DenseDispatch (low high)
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Gkr.draw DenseContest.search
attribute [local irreducible] DenseWhir.gate DenseWhir.fresh DenseWhir.commit
attribute [local irreducible] DenseSerialFFT.columns DenseOutside.run DenseBaseCall.run
attribute [local irreducible] DenseDepot.build DenseProposal.produce DenseLaunch.gkr
attribute [local irreducible] DenseOpening.resume DenseMixing.mix DenseBranches.make

def strip (x y : DenseWhir.State) (rest : Words) : DenseWhir.State :=
  {x with c := {x.c with
    tape := rest, reads := y.c.reads.drop 11, actions := y.c.actions.drop 19}}

/-- The work read and the fresh read determine both auxiliary
stream prefixes. Strip just those prefixes and the two nonce limbs. -/
theorem prepared {x y z : DenseWhir.State} {w : Nat} {d : Seed} {rest raw : Words}
    {delta : Ext.Elem}
    (tapeEq : x.c.tape = low w :: high w :: rest)
    (work : d = Statement.workSeed x.seed (low w) (high w))
    (gate : DenseWhir.gate x 21 31 = some (raw,y))
    (fresh : DenseShift.Fresh y z delta) :
    x = DenseUnpack.prepare (strip x y rest) d (DenseSqueeze.packet concrete w d) := by
  let q := DenseSqueeze.packet concrete w d
  let charge := DenseUnpack.charge x w d q.raw
  have first : y.seed = q.last ∧ y.c.prior = x.c.prior+32 ∧
      y.c.actions = x.c.actions ∧ y.c.reads = x.c.reads.drop charge.length ∧
      x.c.reads.take charge.length = charge := by
    simp only [DenseWhir.gate,tapeEq,← work,guard,pure,Bind.bind,
      Option.bind_eq_some_iff] at gate
    obtain ⟨_,_,_,ok,last⟩ := gate
    split at ok <;> try contradiction
    rename_i yes
    have eq := (Prod.mk.inj (Option.some.inj last)).2.symm
    rw [eq]
    refine ⟨?_,rfl,rfl,?_,?_⟩
    · simp only [q,DenseSqueeze.packet,DenseCascade.honest]
    · simp only [charge,q,DenseSqueeze.packet,DenseCascade.honest,DenseUnpack.charge]
    · simp only [charge,q,DenseSqueeze.packet,DenseCascade.honest,DenseUnpack.charge]
      exact beq_iff_eq.mp yes
  obtain ⟨seed,pr,acts,rd,take⟩ := first
  have fq : q.fresh = DenseShift.answer y := by
    simp only [DenseShift.answer,DenseShift.key,seed,q,DenseSqueeze.packet,DenseCascade.honest]
  have act : DenseUnpack.action (x.c.prior+32) q.last q.fresh ++ y.c.actions.drop 19 =
      x.c.actions := by
    rw [fq,← pr,← seed]
    change ([2,BitVec.ofNat 32 y.c.prior,8] ++ DenseShift.key y ++
      List.ofFn (DenseShift.answer y)) ++ _ = _
    rw [← fresh.actions,List.take_append_drop,acts]
  have rs : charge ++ (VerifierReads.raw 1 (List.ofFn q.fresh) ++ y.c.reads.drop 11) =
      x.c.reads := by
    rw [fq,← fresh.reads,List.take_append_drop,rd]
    exact (congrArg (fun l => l ++ x.c.reads.drop charge.length) take.symm).trans
      (List.take_append_drop _ _)
  change x = {x with c := {x.c with
    tape := low w :: high w :: rest,
    reads := charge ++ (VerifierReads.raw 1 (List.ofFn q.fresh) ++ y.c.reads.drop 11),
    actions := DenseUnpack.action (x.c.prior+32) q.last q.fresh ++ y.c.actions.drop 19}}
  rw [rs,act,← tapeEq]

variable {jobs : Masks.Jobs} {contest : DenseContest.Policy} {pkt : DenseSqueeze.Packet}

def baseView (jobs : Masks.Jobs) (v : View) :=
  DenseBaseComplete.view (DenseSerialFFT.columns jobs) v

def source (jobs : Masks.Jobs) (v : View) (e : Words) : DenseQuerySender.Source :=
  fun _ => DenseQuerySender.staged (jobs 6) v e concrete

def forecast (jobs : Masks.Jobs) (v : View) (e ref : Words)
    (src : DenseQuerySender.Source) :=
  DenseQuerySender.packet jobs v e ref src (DenseQuerySender.physical (jobs 6))

def selector (jobs : Masks.Jobs) (v : View) (e ref : Words)
    (src : DenseQuerySender.Source) :=
  DenseQuerySender.select jobs v e ref src (DenseQuerySender.physical (jobs 6))

theorem outside_length (jobs : Masks.Jobs) {seed : Seed}
    (top : Masks.TopOK v.tops = true) (wide : (DenseCausal.lead v).length = 138)
    (hit : DenseQueryCall.launch (jobs 6) (DenseOutside.run (jobs 6) v e concrete).value =
      some seed) :
    (DenseOutside.run (jobs 6) v e concrete).value.words.length = 9452 := by
  obtain ⟨z,i,d,k,b,l,x,ready,_,_,_,_,wire,_⟩ := DenseQuerySender.emitted hit
  let pre := DenseQuerySender.messages (jobs 6) v e z i d b concrete
  have start := DenseLaunch.through v e jobs concrete top wide
  rw [DensePassage.Reaches,ready] at start
  have size : DenseQuerySender.Sized pre :=
    ⟨start.1,DenseProposal.width (DenseMixing.mix (jobs 6) (DenseBatch.gamma d))
      (DenseOpening.resume v e z DenseProposal.blank i d),
      (DenseBranches.total (DenseMixing.mix (jobs 6) (DenseBatch.gamma d)) (DenseBatch.gamma b) concrete).1⟩
  have six : (DenseQuerySender.data (jobs 6) d b x).length = 6 := List.length_ofFn
  rw [wire]
  change (DenseQuerySender.encode pre i k l (DenseQuerySender.data (jobs 6) d b x)).length = _
  simp only [DenseQuerySender.encode,DenseQuerySender.nonce,List.length_append,List.length_cons,
    List.length_nil,size.1,size.2.1,size.2.2,six]

/-- No agreement of a future packet, read stream, action stream or
opening state is needed in addition to acceptance of the issued wire. -/
theorem readback
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs contest v e concrete).value = some pkt)
    (ys : Words)
    (h : Verified (baseView jobs v) e ref (DenseKeptWire.wire jobs contest v e ++ ys)
      calls reads actions u s) :
    let base := baseView jobs v
    let tape := DenseKeptWire.wire jobs contest v e ++ ys
    (DenseQuerySender.staged (jobs 6) base e concrete).Read tape ∧
    (∀ old, DenseQuerySender.received s (DenseQuerySender.physical (jobs 6)) old =
      s.opening.data) ∧
    s.opening.raw = pkt.raw ∧ s.opening.x.seed = pkt.last ∧ s.opening.d = pkt.delta ∧
    s.opening.y.seed = pkt.fresh ∧
    tape[9452]?.getD 0 = low pkt.nonce ∧ tape[9453]?.getD 0 = high pkt.nonce := by
  intro base tape
  obtain ⟨res,w,d,success,packet⟩ := DenseIssuedRun.iff_issued.mp ok
  obtain ⟨bs,fs⟩ := DenseSavedCall.produced success
  let seed := DenseQueryCall.seed (DenseSavedCall.mix jobs res) res.s res.b
  have hit : DenseQueryCall.launch (jobs 6) (DenseOutside.run (jobs 6) base e concrete).value =
      some seed := DenseQueryCall.launched bs fs success.outside
  have wide : (DenseCausal.lead base).length = 138 :=
    DenseBaseComplete.length (DenseSerialFFT.columns jobs) eight
  have top' : Masks.TopOK base.tops = true := top
  have len := outside_length jobs top' wide hit
  have win : DenseHarvest.answer
      (DenseContest.search (DenseRace.spec seed) contest concrete).value = some (w,d) :=
    success.query
  let q := DenseQueryCall.run contest (jobs 6) base e concrete
  let old := (DenseOutside.run (jobs 6) base e concrete).value.words
  have sentEq : q.value.words = old ++ (DenseSqueeze.packet concrete w d).words :=
    (DenseQueryCall.sent hit win).1
  have prev : (DenseIssuedRun.run jobs contest v e concrete).value.prior = q.value :=
    (DenseBaseCall.chronology (DenseAffineBase.leaves jobs) contest (jobs 6) base e concrete).1
  let rest := (DenseIssuedRun.run jobs contest v e concrete).value.payload.getD [] ++ ys
  have parts : tape = old ++ low w :: high w :: rest := by
    dsimp only [tape,DenseKeptWire.wire,DenseBaseCall.transmitted]
    rw [prev,sentEq,List.append_assoc,List.append_assoc]
    rfl
  have hv : Verified base e ref tape calls reads actions u s := h
  have generated :
      (DenseQuerySender.staged (jobs 6) base e concrete).Read tape ∧
      (∀ old, DenseQuerySender.received s (DenseQuerySender.physical (jobs 6)) old =
        s.opening.data) ∧ s.opening.s.seed = seed ∧ DenseFirstRound.quadratic s jobs = 0 := by
    rw [parts] at hv ⊢
    exact DenseQuerySender.producer jobs top' wide hit _ hv
  obtain ⟨valid,send,same,_⟩ := generated
  have size : old.length = 9452 := len
  have drop : tape.drop 9452 = low w :: high w :: rest := by
    rw [parts,← size,List.drop_left]
  have words := (DensePrefixQuery.before hv).2.2.2.2.trans drop
  let start := strip s.opening.s s.opening.x rest
  have before : start.seed = seed := same
  have sel : DenseHarvest.answer
      (DenseContest.search (DenseRace.spec start.seed) contest concrete).value = some (w,d) := by
    rw [before]
    exact win
  have dg : d = Statement.workSeed s.opening.s.seed (low w) (high w) := by
    rw [same]
    exact (DenseContest.actual (c := DenseRace.spec seed) (show 21 ≤ 32 by decide) win).1
  have atGate := prepared words dg hv.receipt.query hv.receipt.draw
  obtain ⟨raw,last,_,delta⟩ := DenseReadback.query hv.receipt sel atGate
  have fresh : s.opening.y.seed = (DenseSqueeze.packet concrete w d).fresh := by
    rw [hv.receipt.draw.reply,DenseShift.answer,DenseShift.key,last]
    simp only [DenseSqueeze.packet,DenseCascade.honest]
  have lo : tape[9452]? = some (low w) := by
    have e0 : (tape.drop 9452)[0]? = some (low w) := by rw [drop]; rfl
    rw [List.getElem?_drop] at e0
    exact e0
  have hi : tape[9453]? = some (high w) := by
    have e1 : (tape.drop 9452)[1]? = some (high w) := by rw [drop]; rfl
    rw [List.getElem?_drop] at e1
    exact e1
  rw [packet,lo,hi]
  exact ⟨valid,send,raw,last,delta,fresh,rfl,rfl⟩


/-! Attach the public sender. The source may depend on the public
history through the third report. Only the concrete comparison uses
the separately staged producer. -/

abbrev Pick := List Notice → Nat → DenseWorkers.Pool → Option DenseDispatch.Command

def route (old : Policy m) (pick : Pick) (jobs : Masks.Jobs) (base : View) (e ref : Words)
    (src : DenseQuerySender.Source) : Route m :=
  ⟨old,fun hs => some (forecast jobs base e ref src hs).seed,pick⟩

theorem frozen (d : Delivery r xs js j ops bound os) :
    DenseQuerySender.past r.policy bound =
      DenseQuerySender.earlier (prior r xs).value.history := by
  have lt : xs.length < (xs ++ fifthRows ops).length := by
    rw [List.length_append,fifthRows,List.length_cons]
    omega
  rw [← DenseQuerySender.frozen d.cut d.posts d.room lt d.launch,
    DenseQuerySender.past,d.split]

def outgoing (p : Policy m) (bound : Nat) (jobs : Masks.Jobs)
    (base : View) (e ref : Words) (src : DenseQuerySender.Source) :=
  DenseMixChoice.submit p (selector jobs base e ref src) bound

/-- The same offer, state and journal instantiate the visit and
receipt interfaces. In particular the offer is already available
before taking the correction step. -/
structure Identified (r : Route m) (xs : List DenseMixTrace.Row) (js : List Job) (j : Job)
    (ops : List Op) (bound : Nat) (os : List Observation) (jobs : Masks.Jobs)
    (base : View) (e ref tape : Words) (src : DenseQuerySender.Source)
    (s : Session) (pkt : DenseSqueeze.Packet) : Prop where
  delivery : Delivery r xs js j ops bound os
  online : DenseQueryForecast.Online jobs base e tape js j r.policy
    (xs ++ fifthRows ops).length bound (forecast jobs base e ref src)
  matched : DenseVisitReceipt.Matches
    (outgoing r.policy bound jobs base e ref src concrete).value jobs base e tape
  address : DenseVisitChain.root (outgoing r.policy bound jobs base e ref src concrete).value =
    DenseFramePath.request base e tape
  paused : DenseVisitChain.pause (outgoing r.policy bound jobs base e ref src) 31 concrete =
    ⟨((outgoing r.policy bound jobs base e ref src concrete).value,
      latest (run r.policy bound 30 concrete).value.history),(run r.policy bound 30 concrete).log⟩
  before : latest (run r.policy bound 30 concrete).value.history = DenseShift.key s.opening.x
  actual : run r.policy bound 31 concrete =
    nextCall (run r.policy bound 30)
      (fun y => DenseMix.advance y (draw m y.history)) concrete
  journal : (run r.policy bound 31 concrete).log =
    (xs ++ fifthRows ops).flatMap (DenseMixTrace.bill js) ++
      DenseLinks.reads concrete (DenseFramePath.request base e tape) 32
  raw : s.opening.raw = pkt.raw
  last : s.opening.x.seed = pkt.last
  delta : s.opening.d = pkt.delta
  fresh : s.opening.y.seed = pkt.fresh
  delivered : latest (run r.policy bound 31 concrete).value.history = List.ofFn pkt.fresh
  nonce : j.key.lo = low pkt.nonce ∧ j.key.hi = high pkt.nonce
  outside : DenseFirstRound.outside s jobs = 0
  quadratic : DenseFirstRound.quadratic s jobs = 0

variable {old : Policy m} {pick : Pick} {src : DenseQuerySender.Source}

/-- Supply earlier committed messages only at the public cut. The
comparison here is weaker than equality of producers or full traces. -/
theorem identify
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs contest v e concrete).value = some pkt)
    (ys : Words)
    (h : Verified (baseView jobs v) e ref (DenseKeptWire.wire jobs contest v e ++ ys)
      calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some endState)
    (done : DenseWorkers.done endState count = true)
    (capture : Physical js os j (xs.flatMap DenseMixTrace.events) ops
      (DenseFramePath.pre (baseView jobs v) e (DenseKeptWire.wire jobs contest v e ++ ys)))
    (sched : Scheduling (route old pick jobs (baseView jobs v) e ref src)
      xs js j ops bound)
    (supply : (src (DenseQuerySender.earlier
      (DenseMix.run old xs.length DenseMix.boot concrete).value.history)).Read
        (DenseKeptWire.wire jobs contest v e ++ ys)) :
    Identified (route old pick jobs (baseView jobs v) e ref src) xs js j ops bound os
      jobs (baseView jobs v) e ref (DenseKeptWire.wire jobs contest v e ++ ys) src s pkt := by
  let base := baseView jobs v
  let tape := DenseKeptWire.wire jobs contest v e ++ ys
  let policy := route old pick jobs base e ref src
  obtain ⟨_,send,raw,last,delta,fresh,lo,hi⟩ := readback top eight ok ys h
  have offer :
      DenseQueryForecast.replies (prior policy xs).value.history = DenseQuerySender.full js →
      DenseQuerySender.reports (prior policy xs).value.history = DenseQuerySender.paid js →
      policy.offer (prior policy xs).value.history = some (DenseFramePath.pre base e tape) := by
    intro seen published
    have eq := DenseQuerySender.packet_eq h plan jobs src (DenseQuerySender.physical (jobs 6))
      (hs := (prior policy xs).value.history) supply (send _) seen published
    exact congrArg (fun q : DenseQueryForecast.Post => some q.seed) eq
  have d := produce plan steps done capture sched offer
  obtain ⟨_,_,_,outside,quad,_⟩ :=
    DenseQuerySender.issued top eight ok ys h plan d.cut d.posts d.room
  have prev : (src (DenseQuerySender.past policy.policy bound)).Read tape := by
    rw [frozen d]
    exact supply
  have online := DenseQuerySender.online h plan d.cut d.posts d.room jobs src
    (DenseQuerySender.physical (jobs 6)) prev (send _)
  have proposed := DenseQuerySender.matched (rows := xs ++ fifthRows ops) online
  obtain ⟨matched,addr⟩ := DenseMixReceipt.align h plan d.cut d.posts d.room proposed
  have address := (DenseVisitReceipt.project matched).1
  have chosen : root (DenseControl.report j) = DenseFramePath.request base e tape :=
    addr.symm.trans address
  have slot := (DenseWorkerOffer.lookup h plan d.cut.front).1
  have post := (visit d (selector jobs base e ref src) addr).1
  have corrected := (correction policy.policy bound concrete d.cursor d.live d.bits d.hit).2.2
  have value := (occurrences d h plan).2.2
  rw [fresh] at value
  refine ⟨d,online,matched,address,post,?_,corrected,?_,raw,last,delta,fresh,value,?_,outside,quad⟩
  · rw [d.request,chosen,DenseFramePath.key h]
  · rw [d.execute]
    change (joinedRun policy bound).log ++ DenseLinks.reads concrete (root (DenseControl.report j)) 32 = _
    rw [d.audit,chosen]
  · rw [slot]
    exact ⟨lo,hi⟩

/-- The pinned sender itself discharges the public source comparison.
Its staged prior is fixed once as a parameter to the policy. -/
theorem issued
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs contest v e concrete).value = some pkt)
    (ys : Words)
    (h : Verified (baseView jobs v) e ref (DenseKeptWire.wire jobs contest v e ++ ys)
      calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some endState)
    (done : DenseWorkers.done endState count = true)
    (capture : Physical js os j (xs.flatMap DenseMixTrace.events) ops
      (DenseFramePath.pre (baseView jobs v) e (DenseKeptWire.wire jobs contest v e ++ ys)))
    (sched : Scheduling (route old pick jobs (baseView jobs v) e ref
      (source jobs (baseView jobs v) e)) xs js j ops bound) :
    let base := baseView jobs v
    let src := source jobs base e
    Identified (route old pick jobs base e ref src) xs js j ops bound os
      jobs base e ref (DenseKeptWire.wire jobs contest v e ++ ys) src s pkt :=
  identify top eight ok ys h plan steps done capture sched (readback top eight ok ys h).1


/-! Compare the delivered occurrences with the independent draw wire.
The producer and its stopping time above take no draw file. -/

open DenseDrawOrder (Advances)

theorem worker_time (d : Delivery r xs js j ops bound os) :
    (joinedRun r bound).value.records.length = clock xs ops := by
  rw [d.records,projected]
  simp only [clock,List.length_append,List.length_singleton,DenseParallelFifth.rows,List.length_map]

theorem report_time (d : Delivery r xs js j ops bound os) {ts : List Nat}
    (ok : DenseDrawClock.checked (os.foldl DenseDrawClock.step {}) count = some ts) :
    DenseDrawReceipt.tick ts 9 = clock xs ops + 2 := by
  obtain ⟨rest,all⟩ := d.boundary
  have seq : os = ((joinedRun r bound).value.records ++ [.digest 8 j.digest]) ++
      .event 9 :: .start 5 :: rest := by
    rw [List.append_assoc]
    exact all
  rw [DenseDrawJoin.markerAfter ok seq,List.length_append,worker_time d,List.length_singleton]

theorem scheduled_keys {work : List DenseWhir.Work}
    (pos : work[4]? = some (DenseFrameSlot.item v e tape)) :
    ∃ head tail, DenseDrawPlan.inputs tape concrete work = head ++
      DenseLinks.children concrete tail ∧ head.length = 24 ∧
      tail[3]? = some (DenseFramePath.request v e tape,31) ∧
      DenseDrawSlices.cursor tail 3 = 0 := by
  cases work with
  | nil => contradiction
  | cons a work =>
    cases work with
    | nil => contradiction
    | cons b work =>
      cases work with
      | nil => contradiction
      | cons c work =>
        cases work with
        | nil => contradiction
        | cons d work =>
          cases work with
          | nil => contradiction
          | cons x work =>
            have eq : x = DenseFrameSlot.item v e tape := Option.some.inj pos
            subst x
            exact ⟨DenseDrawPlan.stage a tape concrete,
              DenseDrawPlan.tail (b :: c :: d :: DenseFrameSlot.item v e tape :: work),
              rfl,(DenseDrawPlan.start a tape concrete).1,
              by unfold DenseFramePath.request; rfl,rfl⟩

theorem wire (d : Delivery r xs js j ops bound os)
    (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) {ws : Words} {ds : Advances} {ts : List Nat}
    (ok : DenseDrawClock.checked (os.foldl DenseDrawClock.step {}) count = some ts)
    (file : DenseDrawWire.demand u tape ws = some ds)
    (timing : DenseDrawWire.offsets 77 ws = DenseDrawClock.expand ts) :
    DenseDrawQueries.queryKeys ws = links concrete (DenseFramePath.request v e tape) 31 ∧
    ∀ i < 31,
      let y := run r.policy bound i concrete
      let k := latest y.value.history
      ds[24+i]? = some (y.value.cursor.tick,k) ∧
      DenseDrawQueries.input ws (24+i) = k ∧
      DenseDrawQueries.output ws (24+i) = List.ofFn (concrete k) ∧
      (run r.policy bound 31 concrete).log[(joinedRun r bound).log.length+(i+1)]? =
        some (.full k (concrete k)) := by
  have rootEq : root (DenseControl.report j) = DenseFramePath.request v e tape :=
    (DenseWorkerOffer.lookup h plan d.cut.front).2
  obtain ⟨rd,keys⟩ := DenseDrawWire.accepted file
  obtain ⟨head,tail,inputs,len,at3,zero⟩ := scheduled_keys (DenseFrameSlot.fifth h)
  rw [inputs] at keys
  have clocks := (DenseDrawWire.ticks rd).symm.trans timing
  obtain ⟨rest,time⟩ := DenseDrawReceipt.first ts
  rw [time,report_time d ok] at clocks
  have atPos (i : Nat) (lt : i < 31) :
      ds[24+i]? = some (clock xs ops+2,path concrete (DenseFramePath.request v e tape) (i+1)) := by
    have k := DenseDrawSlices.position concrete at3 (j := i) lt
    rw [zero,Nat.zero_add] at k
    have address : (ds.map Prod.snd)[24+i]? =
        some (path concrete (DenseFramePath.request v e tape) (i+1)) := by
      rw [keys,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]
      exact k
    have instant : (ds.map Prod.fst)[24+i]? = some (clock xs ops+2) := by
      rw [clocks,List.getElem?_append_right (by simp),List.length_replicate,
        Nat.add_sub_cancel_left,List.getElem?_append_left (by simpa using lt),
        List.getElem?_eq_getElem (by simpa using lt),List.getElem_replicate]
    rw [List.getElem?_map] at address instant
    obtain ⟨z,found,snd⟩ := Option.map_eq_some_iff.mp address
    rw [found,Option.map_some,Option.some.injEq] at instant
    rw [found]
    exact congrArg some (Prod.ext instant snd)
  constructor
  · exact List.map_congr_left fun i mem =>
      (DenseDrawWire.atIndex rd (atPos i (List.mem_range.mp mem))).2.1
  · intro i lt y k
    have addr : k = path concrete (DenseFramePath.request v e tape) (i+1) :=
      (d.request i).trans (congrArg (fun w => path concrete w (i+1)) rootEq)
    have cursor : y.value.cursor.tick = clock xs ops+2 :=
      congrArg DenseDriver.Cursor.tick (completed d i).1
    rw [addr,cursor]
    obtain ⟨_,first,second⟩ := DenseDrawWire.atIndex rd (atPos i lt)
    refine ⟨atPos i lt,first,second,?_⟩
    rw [d.execute]
    change ((joinedRun r bound).log ++ DenseLinks.reads concrete (root (DenseControl.report j))
      32)[(joinedRun r bound).log.length+(i+1)]? = _
    rw [rootEq,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact DenseLinks.issued concrete _ (i := i+1) (n := 32) (by omega)

/-! The first worker of round two. Extract the actual next committed
words from the accepted reader. Generation of those words is a separate
producer obligation, so the caller accepts a public function for them. -/

def sixthSpec (d data : Words) : DenseDriver.Spec :=
  let seed := Blake.hashes.chain ⟨d.toArray⟩ data
  ⟨⟨(List.ofFn seed).toArray⟩,19⟩

theorem sixth_slot (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) :
    let data := s.post.s.c.tape.take 18
    data.length = 18 ∧ data.all canonical = true ∧
    ∃ y, js[5]? = some y ∧ input y = sixthSpec (List.ofFn s.opening.y.seed) data := by
  intro data
  let r2 : DenseWhir.Round := ⟨5,19,10,18,150,20,2,12,25⟩
  have tail : (r2 :: DenseWhir.schedule.drop 2).foldlM DenseWhir.round s.post = some u :=
    h.tail
  rw [List.foldlM_cons] at tail
  obtain ⟨last,head,rest⟩ := Option.bind_eq_some_iff.mp tail
  simp only [DenseWhir.round,Bind.bind,Option.bind_eq_some_iff] at head
  obtain ⟨⟨g,alphas⟩,fs,up⟩ := head
  change DenseWhir.update r2 g alphas = some last at up
  change ([0,1,2,3,4] : List Nat).foldlM (fun x _ => DenseWhir.foldOne 19 x)
    (s.post,[]) = some (g,alphas) at fs
  rw [List.foldlM_cons] at fs
  obtain ⟨⟨x,as⟩,oneStep,moreSteps⟩ := Option.bind_eq_some_iff.mp fs
  obtain ⟨sites,_,chain⟩ := DenseGates.combine (DenseGates.folds moreSteps)
    (DenseGates.combine (DenseGates.update up) (DenseGates.rounds rest))
  simp only [DenseWhir.foldOne,Bind.bind,pure] at oneStep
  split at oneStep <;> try contradiction
  obtain ⟨⟨y,_,_⟩,quad,result⟩ := Option.bind_eq_some_iff.mp oneStep
  have hs : x.s.history = y.history := by
    exact congrArg (fun f : Fold => f.s.history) (Prod.mk.inj (Option.some.inj result)).1.symm
  obtain ⟨msg,_,_,_,com,_,_,gate,_,_,hist,_⟩ := DenseWhir.quadratic_step quad
  obtain ⟨slice,len,can,seed,_⟩ := DenseWhir.commit_words com
  obtain ⟨lo,hi,_,_,_,_,_,new,_⟩ := DenseWhir.work_step gate
  have size : s.post.s.history.reverse.length = 5 := by
    rw [List.length_reverse,h.receipt.result,DenseShift.finish]
    exact (congrArg List.length h.receipt.draw.next.2.2.2).trans (DenseFrameIndex.after h).1
  have start : s.post.s.seed = s.opening.y.seed := by
    rw [h.receipt.result,DenseShift.finish]
  have slot : u.s.history.reverse[5]? =
      some (DenseWhir.Work.mk (List.ofFn (Blake.hashes.chain s.opening.y.seed msg)) lo hi 19) := by
    rw [DenseGates.history chain,hs,hist,new,DenseGates.commit com,seed,start,
      List.reverse_cons,List.append_assoc,List.getElem?_append_right (by omega),size]
    rfl
  rw [← (DenseWorkers.inputs_index plan).2.2.1,List.getElem?_map,
    Option.map_eq_some_iff] at slot
  obtain ⟨job,hit,jobKey⟩ := slot
  have seedEq := (DenseWinners.passing plan hit).2.2
  change msg = data at slice
  rw [← slice]
  refine ⟨len,can rfl,job,hit,?_⟩
  simp only [input,seedEq,jobKey,sixthSpec,DenseQueryForecast.rechain]


abbrev Generate := List Notice → Option Words

def sixth (m : Nat) (make : Generate) : Policy m := fun hs =>
  match make hs with
  | some data =>
    if data.length == 18 && data.all canonical then
      .worker (.launch (sixthSpec (latest hs) data))
    else .stop
  | none => .stop

def openSix (m : Nat) (make : Generate) (y : Frame) : Call Frame :=
  match y.cursor.mode with
  | .idle =>
    if y.live && y.cursor.sid == 5 then DenseMix.advance y (sixth m make y.history)
    else DenseJournal.fixed y
  | _ => DenseJournal.fixed y

def toSix (p : Policy m) (bound : Nat) (make : Generate) : Call Frame :=
  nextCall (run p bound 31) (openSix m make)

theorem sixth_checked (p : Policy m) (bound : Nat) (make : Generate) :
    Checked m (toSix p bound make) := by
  unfold toSix
  apply DenseJournal.compose (checked _ _ _)
  intro y
  rw [openSix]
  split
  · split
    · exact DenseMix.admitted _ _
    · exact DenseJournal.constant _ _
  · exact DenseJournal.constant _ _

def launched (y : Frame) (i : Nat) (c : DenseDriver.Spec) : Frame :=
  ⟨⟨i+1,5,.live c c.initial⟩,.worker (.launch c) :: y.history,
    y.records ++ [.start 5],y.other,true⟩

theorem sixth_step (m : Nat) (make : Generate) (H : Oracle) (y : Frame) (i : Nat)
    (c : DenseDriver.Spec) (width : c.bits = 19)
    (cur : y.cursor = ⟨i,5,.idle⟩) (live : y.live = true)
    (act : sixth m make y.history = .worker (.launch c)) :
    openSix m make y H = ⟨launched y i c,[]⟩ := by
  have go : DenseDriver.next y.cursor (.launch c) =
      some (.skip ⟨⟨i+1,5,.live c c.initial⟩,.launch c,.start 5⟩) := by
    have le : c.bits ≤ 32 := by omega
    simp only [cur,DenseDriver.next,le,guard,↓reduceIte,Bind.bind,pure,Option.bind_some]
  have enter : openSix m make y =
      DenseMix.advance y (sixth m make y.history) := by
    simp only [openSix,cur,live,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rw [enter,act]
  exact one m H go

/-- At the next worker instruction the external comparison refers
only to the new 18-word commitment. The seed, worker id, width,
worker clock, next start record and unchanged exposure journal follow. -/
theorem launch_six (d : Delivery r xs js j ops bound os)
    (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (make : Generate)
    (words : make (run r.policy bound 31 concrete).value.history =
      some (s.post.s.c.tape.take 18)) :
    let y := run r.policy bound 31 concrete
    let z := toSix r.policy bound make concrete
    ∃ job, js[5]? = some job ∧ (input job).bits = 19 ∧
      sixth m make y.value.history = .worker (.launch (input job)) ∧
      z = ⟨launched y.value (clock xs ops+2) (input job),y.log⟩ ∧
      ∃ suffix, os = z.value.records ++ suffix := by
  intro y z
  obtain ⟨len,canonicalWords,job,pos,eq⟩ := sixth_slot h plan
  have width : (input job).bits = 19 := by rw [eq]; rfl
  have last : latest y.value.history = List.ofFn s.opening.y.seed :=
    (occurrences d h plan).2.2
  have issue : sixth m make y.value.history = .worker (.launch (input job)) := by
    change make y.value.history = _ at words
    simp only [sixth,words,len,beq_self_eq_true,canonicalWords,Bool.and_self,↓reduceIte,last,eq]
  obtain ⟨cur,live,_,⟨rest,record⟩,_⟩ := completed d 31
  have step := sixth_step m make concrete y.value _ (input job) width cur live issue
  have result : z = ⟨launched y.value (clock xs ops+2) (input job),y.log⟩ := by
    change (⟨(openSix m make y.value concrete).value,
      y.log ++ (openSix m make y.value concrete).log⟩ : DenseJournal.Entry Frame) = _
    rw [step]
    simp only [List.append_nil]
  refine ⟨job,pos,width,issue,result,rest,?_⟩
  rw [result]
  change os = (y.value.records ++ [.start 5]) ++ rest
  rw [List.append_assoc]
  exact record


/-! Table-parametric composition. The prior controller may reach
the launch at different times with different offers. A sentinel
takes the same real full test, without assuming it passes. -/

open DenseParallelFifth (spec closed Started)
open DenseDriver (summary)

theorem all_tables (r : Route m) (H : Oracle) (jumps bound : Nat)
    (before : Earlier r H jumps DenseMix.boot)
    (ready : Ready r (DenseMix.run r.prior jumps DenseMix.boot H).value a)
    (room : jumps + DenseParallelFifth.fuel ≤ bound) :
    let x := DenseMix.run r.prior jumps DenseMix.boot H
    ∃ ns records es i z,
      Started r H x.value (spec a) ns records es i z ∧
      DenseBill.Account H (spec a) (z.lanes.map DenseWorkers.Lane.count) es ∧
      DenseMinimum.ResultOK H (spec a) es z.best ∧
      (∀ w, (records.map (DenseParallelFifth.hits w)).sum =
        (records.map (DenseParallelFifth.publications w)).sum) ∧
      let atJoin := closed (spec a) (opening x.value (spec a)) ns records i z
      let rep := summary (spec a) z
      let k := key (spec a) z.best
      let prefixLog := x.log ++ es
      DenseMix.run r.policy bound DenseMix.boot H = ⟨atJoin,prefixLog⟩ ∧
      ∀ n, run r.policy bound n H =
        if HashRead.passes (H k 0) 21 then
          ⟨out H k atJoin (i+1) rep n,prefixLog ++ DenseLinks.reads H k (n+1)⟩
        else
          ⟨received atJoin (i+1) rep (H k),prefixLog ++ [.full k (H k)]⟩ := by
  intro x
  obtain ⟨ns,records,es,i,z,walk,eq,paid,best⟩ :=
    DenseParallelFifth.from_boot r H jumps bound before ready room
  refine ⟨ns,records,es,i,z,walk,paid,best,fun w =>
    DenseParallelFifth.all_successes (f := x.value) (c := spec a) w (show 16 < 21 by decide) walk,?_⟩
  intro atJoin rep k prefixLog
  refine ⟨eq,?_⟩
  intro n
  have cur : atJoin.cursor = ⟨i+1,4,.verify rep⟩ := rfl
  have live : atJoin.live = true := rfl
  have bits : rep.cfg.bits = 21 := rfl
  rw [run,nextCall,eq]
  change (⟨(resume m n atJoin H).value,prefixLog ++ (resume m n atJoin H).log⟩ : DenseJournal.Entry Frame) = _
  cases pass : HashRead.passes (H k 0) 21 with
  | true =>
    rw [(continued m n H cur live bits pass).1]
    rfl
  | false =>
    rw [(rejected m n H cur live bits pass).1]
    rfl

/-! The route cannot preempt the old policy if its rows finish at
the fourth report. This check does not inspect the future selector. -/

theorem returning {q z : State} {o : Observation}
    (step : DenseWorkers.advance q o = some z) (idle : z.status = .beginJob) :
    q.sid < z.sid := by
  unfold DenseWorkers.advance at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,h⟩ := step
    cases h
    contradiction
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,h⟩ := step
    cases op <;> cases h <;> contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,h⟩ := step
    cases h
    contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,h⟩ := step
    cases h
    contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,h⟩ := step
    cases h
    exact Nat.lt_succ_self _

theorem strictly_before {q z : State}
    (steps : os.foldlM DenseWorkers.advance q = some z)
    (ne : os ≠ []) (idle : z.status = .beginJob) : q.sid < z.sid := by
  induction os generalizing q with
  | nil => exact False.elim (ne rfl)
  | cons o tail ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
    obtain ⟨y,step,more⟩ := steps
    by_cases empty : tail = []
    · subst tail
      cases Option.some.inj more
      exact returning step idle
    have less := ih more empty
    rcases DenseWorkerStop.increment step with same | inc
    · omega
    · have next := inc.1
      omega

theorem not_early_launch {q z : State}
    (good : ∀ y ∈ js, DenseControl.Authorized y)
    (held : Holds js q) (cur : f.cursor = DenseControl.view q)
    (live : f.live = true) (inv : Tracks f.cursor f.history)
    (steps : (xs.flatMap DenseMixTrace.events).foldlM DenseWorkers.advance q = some z)
    (id : z.sid = 4) (idle : z.status = .beginJob)
    (last : DenseMixTrace.ends xs) (requests : posted r.prior js xs f) :
    Earlier r concrete xs.length f := by
  induction xs generalizing f q with
  | nil => exact True.intro
  | cons x rest ih =>
    obtain ⟨ne,tail⟩ := last
    obtain ⟨cmd,posts⟩ := requests
    have lt := strictly_before steps ne idle
    have n : reports f.history = q.sid := by
      have eq := inv.2.1
      rw [cur] at eq
      exact eq
    simp only [List.flatMap_cons,List.foldlM_append,Bind.bind,Option.bind_eq_some_iff] at steps
    obtain ⟨y,step,more⟩ := steps
    obtain ⟨state,alive,_⟩ := DenseMixTrace.single good held cur live cmd step
    exact ⟨.inl (by omega),ih ((DenseWorkers.run step).jobs js held) state alive
      (tracksAdvance concrete (r.prior f.history) f inv) more tail posts⟩

theorem earlier_rows (cut : DenseMixCut.Fifth js (xs ++ fifthRows ops) j)
    (last : DenseMixTrace.ends xs) (requests : posted r.prior js xs DenseMix.boot) :
    Earlier r concrete xs.length DenseMix.boot := by
  obtain ⟨z,steps⟩ := cut.prefixRun
  simp only [List.flatMap_append,List.foldlM_append,Bind.bind,Option.bind_eq_some_iff] at steps
  obtain ⟨q,first,tail⟩ := steps
  change (.start 4 :: (DenseParallelFifth.tailRows ops).flatMap DenseMixTrace.events).foldlM
    DenseWorkers.advance q = some z at tail
  simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at tail
  obtain ⟨_,step,_⟩ := tail
  obtain ⟨mode,id⟩ := start_state step
  have init : DenseMix.boot.cursor = DenseControl.view ({rest := js} : State) := by
    rw [DenseMix.boot,DenseControl.view]; rfl
  exact not_early_launch cut.good (by rfl) init rfl ⟨rfl,rfl,fun _ => rfl⟩
    first id mode last requests

/-- From the input checker and observation fold, extract the worker
slice once. A caller supplies posts only for earlier rows and compares
the public lane choices only on this slice. The bound is set before
execution. No worker command or draw after Verification 8 is supplied. -/
theorem release (m : Nat)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs contest v e concrete).value = some pkt)
    (ys : Words)
    (h : Verified (baseView jobs v) e ref (DenseKeptWire.wire jobs contest v e ++ ys)
      calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some endState)
    (done : DenseWorkers.done endState count = true) :
    let base := baseView jobs v
    let tape := DenseKeptWire.wire jobs contest v e ++ ys
    let src := source jobs base e
    ∃ j pre ops, Physical js os j pre ops (DenseFramePath.pre base e tape) ∧
      ∀ (old : Policy m) (pick : Pick) (xs : List DenseMixTrace.Row) (bound : Nat),
      let r := route old pick jobs base e ref src
      xs.flatMap DenseMixTrace.events = pre →
      DenseMixTrace.ends xs →
      posted old js xs DenseMix.boot →
      Selects r j (opening (prior r xs).value (input j)).history
        (pre.length+1) (input j).initial ops →
      xs.length + DenseParallelFifth.fuel ≤ bound →
      Identified r xs js j ops bound os jobs base e ref tape src s pkt := by
  intro base tape src
  obtain ⟨j,pre,ops,capture,_⟩ := DenseParallelFifth.received h plan steps done
  refine ⟨j,pre,ops,capture,?_⟩
  intro old pick xs bound r projection last previous turns room
  subst pre
  have cut := (physical_cut plan steps done capture).1
  have before : Earlier r concrete xs.length DenseMix.boot :=
    earlier_rows (r := r) cut last previous
  have sched : Scheduling r xs js j ops bound := ⟨previous,before,turns,room⟩
  exact issued (old := old) (pick := pick) top eight ok ys h plan steps done capture sched


/-- Put worker and ordinary rows back into a single chronological
ledger. In particular no second work-root read is inserted. -/
def recordRows (front : List DenseMixTrace.Row) (j : Job) (H : Oracle) (n : Nat) :=
  front ++ (.worker (.digest 8 j.digest) :: .worker (.event 9) ::
    (links H (root (DenseControl.report j)) n).map DenseMixTrace.Row.regular)

theorem ordered (d : Delivery r xs js j ops bound os) (n : Nat) :
    let z := run r.policy bound n concrete
    let front := xs ++ fifthRows ops
    let stream := recordRows front j concrete n
    z.log = stream.flatMap (DenseMixTrace.bill js) ∧
    z.value.records = stream.flatMap DenseMixTrace.events ∧
    DenseDrawOrder.stamp 0 stream = DenseDrawOrder.stamp 0 front ++
      (links concrete (root (DenseControl.report j)) n).map
        (fun k => (clock xs ops+2,k)) := by
  intro z front stream
  let k := root (DenseControl.report j)
  have reg (ks : List Words) :
      (ks.map DenseMixTrace.Row.regular).flatMap (DenseMixTrace.bill js) = ledger concrete ks ∧
      (ks.map DenseMixTrace.Row.regular).flatMap DenseMixTrace.events = [] ∧
      ∀ t, DenseDrawOrder.stamp t (ks.map DenseMixTrace.Row.regular) = ks.map (fun w => (t,w)) := by
    induction ks with
    | nil => exact ⟨rfl,rfl,fun _ => rfl⟩
    | cons w ws ih =>
      refine ⟨?_,?_,?_⟩
      · exact congrArg (fun l => Exposure.full w (concrete w) :: l) ih.1
      · exact ih.2.1
      · intro t
        exact congrArg (fun l => (t,w) :: l) (ih.2.2 t)
  have digest : DenseMixTrace.bill js (.worker (.digest 8 j.digest)) =
      [.full k (concrete k)] := by
    change (match js[4]? with
      | some x => [Exposure.full (key (input x) (winner x)) (concrete (key (input x) (winner x)))]
      | none => []) = _
    rw [d.cut.front.pos]
    rfl
  have t : (front.flatMap DenseMixTrace.events).length = clock xs ops :=
    (congrArg List.length d.records.symm).trans (worker_time d)
  obtain ⟨bill,evs,stamps⟩ := reg (links concrete k n)
  refine ⟨?_,?_,?_⟩
  · have price : z.log = front.flatMap (DenseMixTrace.bill js) ++ DenseLinks.reads concrete k (n+1) := by
      dsimp only [z]
      rw [d.execute]
      exact congrArg (fun l => l ++ DenseLinks.reads concrete k (n+1)) d.audit
    rw [price,DenseLinks.itinerary]
    change _ = (front ++ DenseMixTrace.Row.worker (.digest 8 j.digest) :: DenseMixTrace.Row.worker (.event 9) ::
      (links concrete k n).map DenseMixTrace.Row.regular).flatMap (DenseMixTrace.bill js)
    conv_rhs => rw [List.flatMap_append,List.flatMap_cons,digest,List.flatMap_cons,bill]
    rfl
  · have shape : z.value.records = (front.flatMap DenseMixTrace.events ++ [.digest 8 j.digest]) ++ [.event 9] :=
      (completed d n).2.2.1
    rw [shape,List.append_assoc]
    change _ = (front ++ DenseMixTrace.Row.worker (.digest 8 j.digest) :: DenseMixTrace.Row.worker (.event 9) ::
      (links concrete k n).map DenseMixTrace.Row.regular).flatMap DenseMixTrace.events
    conv_rhs => rw [List.flatMap_append,List.flatMap_cons,List.flatMap_cons,evs]
    rfl
  · change DenseDrawOrder.stamp 0 (front ++ DenseMixTrace.Row.worker (.digest 8 j.digest) ::
      DenseMixTrace.Row.worker (.event 9) :: (links concrete k n).map DenseMixTrace.Row.regular) = _
    rw [DenseDrawOrder.appended,t,Nat.zero_add,DenseDrawOrder.stamp,DenseDrawOrder.stamp]
    exact congrArg (fun l => DenseDrawOrder.stamp 0 front ++ l) (stamps (clock xs ops+2))

/-- If the correction key has not already occurred at the join,
locate its first visit on an actual earlier state of this caller.
It may occur before the last regular step. -/
theorem first_visit (d : Delivery r xs js j ops bound os)
    (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (new : DenseShift.key s.opening.x ∉ DenseEightKeys.keys (joinedRun r bound).log) :
    ∃ i < 31,
      let y := run r.policy bound i concrete
      latest y.value.history = DenseShift.key s.opening.x ∧
      DenseShift.key s.opening.x ∉ DenseEightKeys.keys y.log ∧
      ∃ len, draw m y.value.history = .regular (DenseShift.key s.opening.x) len := by
  have eq : root (DenseControl.report j) = DenseFramePath.request v e tape :=
    (DenseWorkerOffer.lookup h plan d.cut.front).2
  have addr : DenseShift.key s.opening.x = path concrete (root (DenseControl.report j)) 31 := by
    rw [eq,DenseFramePath.key h]
  rw [addr] at new
  have ten : (root (DenseControl.report j)).length = 10 := by
    rw [eq]
    exact DenseFrameJournal.width ..
  obtain ⟨i,lt,hit,fresh⟩ := DenseVisitChain.start ten new
  refine ⟨i,lt,?_⟩
  intro y
  obtain ⟨len,act,_⟩ := next_key m concrete (root (DenseControl.report j)) i
    (f := y.value) (d.request i)
  rw [addr,← hit]
  refine ⟨d.request i,?_,len,act⟩
  dsimp only [y]
  rw [d.execute]
  exact fresh


/-- Transport the actual cut to any table consistent only through
the last query block. In particular no constraint on the correction
reply is supplied here. Repeated addresses still obey all old reads. -/
theorem at_pause (d : Delivery r xs js j ops bound os)
    (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (G : Oracle) (fits : DenseDriver.Fits G (run r.policy bound 30 concrete).log) :
    let x := run r.policy bound 30 concrete
    let k := DenseShift.key s.opening.x
    run r.policy bound 30 G = x ∧
    (∃ len, draw m x.value.history = .regular k len) ∧
    run r.policy bound 31 G =
      ⟨push G x.value k,x.log ++ [.full k (G k)]⟩ ∧
    (run r.policy bound 31 G = run r.policy bound 31 concrete ↔ G k = concrete k) := by
  intro x k
  let w := root (DenseControl.report j)
  have rootEq : w = DenseFramePath.request v e tape :=
    (DenseWorkerOffer.lookup h plan d.cut.front).2
  have logEq : x.log = (joinedRun r bound).log ++ DenseLinks.reads concrete w 31 :=
    congrArg (fun y : DenseJournal.Entry Frame => y.log) (d.execute 30)
  have fit : DenseDriver.Fits G x.log := fits
  rw [logEq,DenseDriver.appended] at fit
  have joinEq : DenseMix.run r.policy bound DenseMix.boot G = joinedRun r bound :=
    ((DenseMix.checked r.policy bound DenseMix.boot).replay concrete G fit.1).symm
  have cur : (DenseMix.run r.policy bound DenseMix.boot G).value.cursor =
      ⟨clock xs ops,4,.verify (DenseControl.report j)⟩ := by
    rw [joinEq,d.cursor]
  have live : (DenseMix.run r.policy bound DenseMix.boot G).value.live = true := by
    rw [joinEq,d.live]
  have sameRoot : G w = concrete w :=
    (DenseLinks.stable fit.2 (i := 0) (by decide)).2
  have pass : HashRead.passes (G w 0) (DenseControl.report j).cfg.bits = true := by
    rw [sameRoot]
    exact d.hit
  have addr : path G w 31 = k :=
    (DenseVisitChain.equal fit.2).trans
      ((congrArg (fun b => path concrete b 31) rootEq).trans (DenseFramePath.key h).symm)
  have prev : run r.policy bound 30 G = x :=
    ((checked r.policy bound 30).replay concrete G fits).symm
  obtain ⟨⟨len,act⟩,answer,_⟩ := correction r.policy bound G cur live d.bits pass
  change draw m (run r.policy bound 30 G).value.history = .regular (path G w 31) len at act
  have nextEq : run r.policy bound 31 G = ⟨push G x.value k,x.log ++ [.full k (G k)]⟩ := by
    rw [← prev,← addr]
    exact answer
  have original : run r.policy bound 31 concrete =
      ⟨push concrete x.value k,x.log ++ [.full k (concrete k)]⟩ := by
    have keyEq : k = path concrete w 31 :=
      (DenseFramePath.key h).trans (congrArg (fun b => path concrete b 31) rootEq.symm)
    rw [keyEq]
    exact (correction r.policy bound concrete d.cursor d.live d.bits d.hit).2.1
  refine ⟨prev,?_,nextEq,?_⟩
  · rw [← prev,← addr]
    exact ⟨len,act⟩
  · rw [nextEq,original]
    constructor
    · intro eq
      have logs := congrArg (fun y : DenseJournal.Entry Frame => y.log) eq
      have last : [Exposure.full k (G k)] = [.full k (concrete k)] :=
        List.append_cancel_left logs
      exact (Exposure.full.inj (List.cons.inj last).1).2
    · intro eq
      simp only [push,DenseJournal.read,eq]

#print axioms checked
#print axioms stopped
#print axioms one
#print axioms visible
#print axioms verification
#print axioms publication
#print axioms entered
#print axioms rejected
#print axioms tail_succ
#print axioms next_key
#print axioms follow
#print axioms other_reads
#print axioms continued
#print axioms output
#print axioms through
#print axioms more
#print axioms correction
#print axioms tracksNode
#print axioms tracksAdvance
#print axioms arrived
#print axioms start_state
#print axioms entrance
#print axioms projected
#print axioms link_rows
#print axioms work_bound
#print axioms enough
#print axioms next_start
#print axioms physical_cut
#print axioms produce
#print axioms completed
#print axioms replay_iff
#print axioms occurrences
#print axioms visit
#print axioms prepared
#print axioms outside_length
#print axioms readback
#print axioms frozen
#print axioms identify
#print axioms issued
#print axioms worker_time
#print axioms report_time
#print axioms scheduled_keys
#print axioms wire
#print axioms sixth_slot
#print axioms sixth_checked
#print axioms sixth_step
#print axioms launch_six
#print axioms all_tables
#print axioms returning
#print axioms strictly_before
#print axioms not_early_launch
#print axioms earlier_rows
#print axioms release
#print axioms ordered
#print axioms first_visit
#print axioms at_pause

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFifthDelivery
