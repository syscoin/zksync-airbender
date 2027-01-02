import NativeWorkAppDenseDriver

/-!
Matching a successful capture to the public-choice driver. The reference
jobs are used to prove the correspondence, not to choose the candidate,
finalize a search, or produce an oracle reply. An observed script is one
realization. It is not an all-table instance of the application caller.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseControl
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Op Observation)
open CPU.Bridge.Worker.Events (Phase)
open DenseWorkers (Job Pool Lane)
open ProbePacket (Packet)
open NativeWorkSchedule (nonce limit rounds)
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWorkers (State Holds)
open DenseDispatch (Oracle input concrete)
open DenseWinners (winner)
open DenseDriver (Spec Choice Mode Node Exposure Frame Cursor Signal Controller Result)

def Authorized (j : Job) :=
  j.key.bits ≤ 32 ∧ winner j < limit ∧
    let d := concrete (DenseDispatch.key (input j) (winner j))
    j.digest = List.ofFn d ∧ HashRead.passes (d 0) j.key.bits = true

variable {js : List Job} {os : List Observation} {s u : State} {k : Nat} {j : Job}

theorem admitted {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (endJob : DenseWorkers.done u n = true) : ∀ j ∈ js, Authorized j := by
  intro j mem
  obtain ⟨k,pos⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨finished,_,keys,_⟩ := DenseWorkers.inputs_index plan
  simp only [DenseWhir.finished,Bool.and_eq_true,beq_iff_eq] at finished
  have widths : js.map (fun j => j.key.bits) = DenseWhir.widths := by
    rw [← finished.2,← keys,List.map_map]
    rfl
  have small : j.key.bits ≤ 32 := by
    have all : DenseWhir.widths.all (fun i => decide (i ≤ 32)) = true := by decide +kernel
    rw [← widths,List.all_eq_true] at all
    exact of_decide_eq_true (all _ (List.mem_map_of_mem (f := fun j => j.key.bits) mem))
  obtain ⟨i,p,atPos,lo,hi,pass,_,_,_⟩ := DenseWinners.same_answer plan ok endJob pos
  obtain ⟨job,h,valid⟩ := DenseWorkers.probe_ordinal ok atPos
  have same := Option.some.inj (h.symm.trans pos)
  subst job
  obtain ⟨lane,cap,number,word,flag⟩ := DenseWorkers.valid_iff.mp valid
  have value : p.value = winner j := by rw [Packet.value,lo,hi]; rfl
  have size : winner j < limit := by
    rw [← value,number]
    exact DenseDispatch.within (c := input j) lane cap
  have real : concrete (DenseDispatch.key (input j) (winner j)) =
      (Statement.workSeed j.seed j.key.lo j.key.hi).get := by
    rw [winner,DenseDispatch.key_eq]
    rfl
  refine ⟨small,size,?_⟩
  dsimp only
  rw [real]
  refine ⟨(DenseWinners.passing plan pos).2.1,?_⟩
  rw [lo,hi] at word
  rw [← word,← flag,pass]

def report (j : Job) : DenseDriver.Report := ⟨input j,winner j,j.lengths,j.passing⟩

def view (s : State) : Cursor :=
  let mode := match s.status,s.rest with
    | .beginJob,_ => Mode.idle
    | .active p,j::_ => .live (input j) p
    | .waitDigest,j::_ => .verify (report j)
    | .waitReport,j::_ => .publish (report j) j.digest
    | _,_ => .rejected
  ⟨s.tick,s.sid,mode⟩

def erase (cs : List Spec) : Observation → Option Choice
  | .start i => cs[i]?.map Choice.launch
  | .work op => some (.worker (DenseDispatch.forget op))
  | .event i => some (if i % 2 = 0 then .join else .report)
  | .digest _ _ => some .digest

def controls (cs : List Spec) (os : List Observation) : Controller :=
  let cmds := os.map (erase cs)
  fun history => cmds[history.length]?.join

def bill (js : List Job) : Observation → List Exposure
  | .work (.probe i p) =>
    match js[i]? with
    | some j => [.partialWord (DenseDispatch.key (input j) p.value) p.raw]
    | none => []
  | .digest i _ =>
    match js[i/2]? with
    | some j =>
      let k := DenseDispatch.key (input j) (winner j)
      [.full k (concrete k)]
    | none => []
  | _ => []

theorem matched {p : Pool} (auth : Authorized j) (ok : j.matches p = true) :
    DenseDriver.close (input j) p = true ∧ DenseDriver.summary (input j) p = report j := by
  simp only [Job.matches,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨empty,done⟩,ns⟩,ps⟩,best⟩ := ok
  change p.best = winner j at best
  simp only [DenseDriver.close,empty,done,auth.2.1,decide_true,Bool.or_true,Bool.true_and,
    DenseDriver.summary,report,ns,ps,best,true_and]

theorem charged {p q : Pool} {o : Op} {tick : Nat}
    (atPos : js[k]? = some j) (ok : DenseWorkers.move j k tick p o = some q)
    {v : DenseDispatch.Plan}
    (ready : DenseDispatch.dispatch (input j) k tick p (DenseDispatch.forget o) = some v)
    (a : Cursor) : (DenseDriver.worker a (input j) v).see concrete = bill js (.work o) := by
  cases o with
  | poll | publish | complete =>
    all_goals
      simp only [DenseDispatch.forget,DenseDispatch.dispatch,Bind.bind,pure,Option.bind_eq_some_iff] at ready
      first
      | obtain ⟨_,_,_,_,eq⟩ := ready; cases eq; rfl
      | obtain ⟨_,_,_,_,_,_,eq⟩ := ready; cases eq; rfl
  | probe id packet =>
    obtain ⟨rfl,_,_,x,row,_,valid,_⟩ := DenseWorkers.issued_at ok
    obtain ⟨y,lane,_,_,rfl⟩ := DenseDispatch.issue ready
    have eq := Option.some.inj (lane.symm.trans row)
    subst y
    obtain ⟨_,_,n,word,_⟩ := DenseWorkers.valid_iff.mp valid
    have n' : nonce (input j).width packet.worker.toNat x.count = packet.value := n.symm
    simp only [DenseDispatch.reservation,DenseDriver.worker,Node.see,n',bill,atPos,
      DenseDispatch.raw]
    rw [word]
    rfl


def Match (js : List Job) (s u : State) (o : Observation) :=
  ∃ cmd node,
    erase (js.map input) o = some cmd ∧ DenseDriver.next (view s) cmd = some node ∧
    (node.run concrete).state = view u ∧ (node.run concrete).recorded = o ∧
    node.see concrete = bill js o

theorem transition {o : Observation}
    (good : ∀ y ∈ js, Authorized y) (held : Holds js s)
    (ok : DenseWorkers.advance s o = some u) : Match js s u o := by
  unfold DenseWorkers.advance at ok
  split at ok <;> try contradiction
  rename_i j tail rest
  have pos : js[s.sid]? = some j := by
    have head : s.rest[0]? = some j := by rw [rest]; rfl
    rw [show s.rest = _ from held,List.getElem?_drop,Nat.add_zero] at head
    exact head
  have auth := good j (List.mem_of_getElem? pos)
  split at ok <;> try contradiction
  · rename_i a st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,guarded,last⟩ := ok
    split at guarded <;> try contradiction
    rename_i test
    cases beq_iff_eq.mp test
    cases last
    refine ⟨.launch (input j),.skip ⟨⟨s.tick+1,s.sid,.live (input j) j.initial⟩,
      .launch (input j),.start s.sid⟩,?_,?_,?_,rfl,rfl⟩
    · rw [erase,List.getElem?_map,pos]; rfl
    · have le : (input j).bits ≤ 32 := auth.1
      simp only [DenseDriver.next,view,st,rest,le,guard,Bind.bind,pure,↓reduceIte]
      rfl
    · simp only [Node.run,view,rest]
  · rename_i p op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨q,h,last⟩ := ok
    obtain ⟨v,choose,frame⟩ := DenseDispatch.reconstruct h
    refine ⟨.worker (DenseDispatch.forget op),DenseDriver.worker (view s) (input j) v,rfl,?_,
      ?_,?_,charged pos h choose _⟩
    · simp only [DenseDriver.next,view,st,rest,choose,Option.map_some]
    · rw [DenseDriver.worker_step,frame]
      cases op <;> cases last <;> simp only [DenseDriver.change,view,rest]
    · rw [DenseDriver.worker_step,frame]
      rfl
  · rename_i p a st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,guarded,last⟩ := ok
    split at guarded <;> try contradiction
    rename_i test
    obtain ⟨k,yes⟩ := Bool.and_eq_true_iff.mp test
    have e := beq_iff_eq.mp k
    subst a
    cases last
    obtain ⟨can,result⟩ := matched auth yes
    refine ⟨.join,.skip ⟨⟨s.tick+1,s.sid,.verify (DenseDriver.summary (input j) p)⟩,
      .join p.best,.event (2*s.sid)⟩,?_,?_,?_,rfl,rfl⟩
    · simp only [erase,show 2*s.sid%2 = 0 by omega,↓reduceIte]
    · simp only [DenseDriver.next,view,st,rest,can,guard,Bind.bind,pure,↓reduceIte]
      rfl
    · simp only [Node.run,view,result,rest]
  · rename_i a ws st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,guarded,last⟩ := ok
    split at guarded <;> try contradiction
    rename_i test
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨rfl,rfl⟩ := test
    cases last
    let r := report j
    let h := DenseDispatch.key (input j) (winner j)
    have pass : HashRead.passes (concrete h 0) r.cfg.bits = true := auth.2.2.2
    have words : j.digest = List.ofFn (concrete h) := auth.2.2.1
    refine ⟨.digest,.verify h (DenseDriver.digest (view s) r),rfl,?_,?_,?_,?_⟩
    · simp only [DenseDriver.next,view,st,rest]
      rfl
    · rw [Node.run,DenseDriver.digest,pass,ite_eq_left rfl,← words]
      simp only [view,rest]
      rfl
    · rw [Node.run,DenseDriver.digest,← words]
      rfl
    · rw [bill,show 2*s.sid/2 = s.sid by omega,pos]
      rfl
  · rename_i a st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,guarded,last⟩ := ok
    split at guarded <;> try contradiction
    rename_i test
    have e := beq_iff_eq.mp test
    subst a
    cases last
    refine ⟨.report,.skip ⟨⟨s.tick+1,s.sid+1,.idle⟩,.report (report j),.event (2*s.sid+1)⟩,
      ?_,?_,rfl,rfl,rfl⟩
    · rw [erase,ite_eq_right (by omega)]
    · simp only [DenseDriver.next,view,rest,st]


def Follows (cs : List Spec) (ctl : Controller) (seen : List Signal)
    (os : List Observation) : Prop :=
  ∀ (pre : List Signal) (i : Nat) (o : Observation), pre.length = seen.length+i →
    os[i]? = some o → ctl pre = erase cs o

theorem follows (cs : List Spec) (os : List Observation) :
    Follows cs (controls cs os) [] os := by
  intro pre i o h hit
  unfold controls
  rw [h,List.length_nil,Nat.zero_add,List.getElem?_map,hit]
  rfl

theorem step {ctl : Controller} {pre : List Signal} {s : Cursor} {cmd : Choice} {n : Node}
    (atCmd : ctl pre = some cmd) (st : DenseDriver.next s cmd = some n) (m : Nat) :
    DenseDriver.run concrete ctl (m+1) s pre =
      DenseDriver.prepend concrete n (DenseDriver.run concrete ctl m
        (n.run concrete).state ((n.run concrete).notice::pre)) := by
  rw [DenseDriver.run]
  split
  · rename_i stop
    simp only [DenseDriver.next,stop] at st
    contradiction
  · simp only [atCmd,st]

theorem generated {ctl : Controller} {pre : List Signal}
    (good : ∀ y ∈ js, Authorized y) (held : Holds js s)
    (ok : os.foldlM DenseWorkers.advance s = some u)
    (chosen : Follows (js.map input) ctl pre os) :
    let z := DenseDriver.run concrete ctl os.length (view s) pre
    z.records = os ∧ z.reads = os.flatMap (bill js) ∧ z.state = view u ∧ z.reason = .fuel := by
  induction os generalizing s pre with
  | nil =>
    cases Option.some.inj ok
    exact ⟨rfl,rfl,rfl,rfl⟩
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,h,tail⟩ := ok
    obtain ⟨cmd,n,eq,ready,out,event,reads⟩ := transition good held h
    have atCmd := (chosen pre 0 o rfl rfl).trans eq
    have more : Follows (js.map input) ctl ((n.run concrete).notice::pre) os := by
      intro p i a len hit
      exact chosen p (i+1) a (by rw [len,List.length_cons]; omega) hit
    obtain ⟨seq,keys,finish,reason⟩ := ih ((DenseWorkers.advances h).jobs js held) tail more
    simp only [List.length_cons,step atCmd ready,DenseDriver.prepend,out,event,reads,seq,keys,
      finish,reason,List.flatMap_cons,and_self]

def expose (js : List Job) (os : List Observation) (H : Oracle) :=
  DenseDriver.drive H (controls (js.map input) os) os.length

theorem recovery {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (endJob : DenseWorkers.done u n = true) :
    let z := expose js os concrete
    z.records = os ∧ z.reads = os.flatMap (bill js) ∧
      z.state = ⟨n,36,.idle⟩ ∧ z.reason = .fuel := by
  obtain ⟨seq,keys,finish,reason⟩ :=
    generated (s := {rest := js}) (admitted plan ok endJob) (by rfl) ok (follows _ _)
  obtain ⟨st,_,sid,tick,_⟩ := DenseWorkers.closed endJob
  refine ⟨seq,keys,?_,reason⟩
  have eq : view u = ⟨n,36,.idle⟩ := by simp only [view,st,sid,tick]
  exact finish.trans eq

theorem precisely {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (endJob : DenseWorkers.done u n = true) (G : Oracle) :
    expose js os G = expose js os concrete ↔ DenseDriver.Fits G (os.flatMap (bill js)) := by
  rw [← (recovery plan ok endJob).2.1]
  exact (DenseDriver.cells _ _ concrete G).symm

theorem full {f : DenseWhir.State} {st ev bs : List NC4.Sparse.Byte}
    {r : ObservationWire.Stream}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : DenseWorkers.Segments js bs r u) (eof : ObservationWire.finish r = true)
    (endJob : DenseWorkers.done u r.count = true) :
    ∃ os, ObservationWire.decode bs = some os ∧
      (expose js os concrete).records = os ∧
      (expose js os concrete).reads = os.flatMap (bill js) ∧
      (expose js os concrete).state = ⟨r.count,36,.idle⟩ ∧
      (∀ H, expose js os H = expose js os concrete ↔ DenseDriver.Fits H (os.flatMap (bill js))) ∧
      ∃ skipped : Finset Nat, skipped.card = u.issued - 36 ∧
        ∀ i, i ∈ skipped ↔ i ∈ ((DenseWorkers.tickets 0 os).map Prod.fst).toFinset ∧
          ¬ DenseWinners.IsWinner js os i := by
  obtain ⟨os,decode,steps,_⟩ := DenseWorkers.exact_stream ok eof endJob
  obtain ⟨seq,keys,done,_⟩ := recovery plan steps endJob
  obtain ⟨_,sid,_,skipped,card,exact'⟩ := DenseWinners.discarded plan steps endJob
  rw [sid] at card
  exact ⟨os,decode,seq,keys,done,precisely plan steps endJob,skipped,card,exact'⟩

#print axioms admitted
#print axioms matched
#print axioms charged
#print axioms transition
#print axioms follows
#print axioms step
#print axioms generated
#print axioms recovery
#print axioms precisely
#print axioms full

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseControl
