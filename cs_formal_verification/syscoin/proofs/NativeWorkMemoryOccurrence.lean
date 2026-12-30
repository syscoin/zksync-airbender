import NativeWorkMemoryDecode
import NativeWorkSourceReadback
import NativeWorkObservedSequence
import NativeWorkWorkerEvents

/-!
FF09 v33, 7eda3f0f8f344af48acf363a8bbe32857a44739f. Lean 4.35.0.

A completed memory search has one recorded issue stream, one finalizer
verification and one host draw. A separate verifier checks the nonce
again and reads the iterator. The latter two reads carry no new issue.
Compare the forward memory projection of the *original* CPU journal to
this grammar. The remaining launches keep their global start numbers.

Inputs are the old export, original reader and interpreter files, plus
the saved worker configurations, launches, reports and finalizer data by
absolute start number. Neither a journal index, a winning packet, a
completion ID nor a claim about coverage is an input. The observation
offset is computed from Start. Worker ticks are relative to it. The
candidate number is used only inside its checked, nonce-distinct start.

This is a strict profile of consecutive searches followed by the registered
verifier, with both verification and challenge requests recorded. It can
reject perfectly meaningful cuts, other verifiers or other schedules.
Keep all such evidence in the population. The split at the end makes no
deduction for it. The source registration concerns command scopes and
does not identify a memory owner. Independent extraction, common process
and clock, the completeness of the saved journal and the physical
provenance of the files remain external. No security price is changed.
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24576

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryOccurrence

open Blocks.Concrete
open CPU.Bridge.Sequence
open CPU.Bridge.Worker.Events (Operation)
open CPU.Bridge.Worker.RecordedRun (Input)
open Observed (Observation Op Capture packets)
open NC4.Sidecar (Words)
open RetainedEpilogue.Unified
open ProbePacket (Packet)
open MemoryAttachment (Record)
open MemoryLabels (memory probe observed slots)
open MemoryDecode (full verification positions codes earlier priorAt missingIssue withIssue)
open BudgetProjection (Journal Evidence)
open FixedInputs (Selection Program)
open CursorEvidence (Recording)

attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space
  NativeSampler.limit Fintype.card V33.Guest.keccak

variable {A B C D S U W Z : Type} {rs : Journal} {r : Record}
  {d : MemoryLabels.Export} {o : MemoryLabels.Output} {z : Recording}
  {k i j n : Nat} {sel : Selection W} {prog : Program S Z A}

/-! ## Registration and retained CPU runs -/

def memoryStart : CPU.Matches.Event → Option (Nat × UInt64)
  | .memory w u => some (w,u)
  | _ => none

def launches (log : Journal) := (Chronology.events log).filterMap memoryStart

theorem after_first {seen : CPU.Slots} {left : List CPU.Matches.Winner}
    {es : MemoryLabels.Jobs} (ok : CPU.Matches.consume seen left es = true) :
    es.filterMap memoryStart = [] := by
  induction es generalizing seen left with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | memory => contradiction
    | lookup a u => exact ih (Bool.and_eq_true_iff.mp ok).2
    | whir a => exact ih (Bool.and_eq_true_iff.mp ok).2

theorem one_stage {a : CPU.Matches.Capture D} (ok : CPU.Matches.stageOK a = true) :
    a.events.filterMap memoryStart = [(a.dispatch.caps.count,a.memory)] := by
  unfold CPU.Matches.stageOK at ok
  split at ok
  · rename_i w u es cut
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨width,nonce⟩ := of_decide_eq_true first
    rw [cut,width,nonce,List.filterMap_cons,memoryStart,after_first rest]
  · contradiction

theorem ordered_starts {runs : List (CPU.Matches.Capture D)}
    (stages : runs.all CPU.Matches.stageOK = true) :
    (runs.flatMap CPU.Matches.Capture.events).filterMap memoryStart =
      runs.map (fun a => (a.dispatch.caps.count,a.memory)) := by
  induction runs with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp stages
    simp only [List.flatMap_cons,List.filterMap_append,one_stage first,ih more,
      List.map_cons,List.singleton_append]

section Source

variable {bits : Nat} {bad : Adapter.Reader} {reg : SourceReadback.Log}
  {qs : List (GuestPublication.Command U)} {b : FixedExecution.Bound U}
  {m : FixedExecution.Engine B Z A} {ev : Evidence D} {src : SubmissionBinding.Source}
  {a : HistoryRead.Observation D} {t : CPU.Reservation.Output D}
  {h : ReleaseStream.History} {report : ReleaseStream.Report}

/-- The unique scope and complete ordered launch vector are obtained
before guest replay. The marker log supplies no individual issue ID. -/
theorem registration
    (ok : SourceReadback.released bits bad reg qs b m ev src a = some (t,h,report)) :
    (SubmissionBinding.positions qs b.app.scope).length = 1 ∧
    GuestPublication.auditAt (FixedExecution.selection b) (OuterSource.program b m)
      ev.journal = true ∧
    Chronology.events ev.journal = t.runs.flatMap CPU.Matches.Capture.events ∧
    launches ev.journal = t.runs.map (fun x => (x.dispatch.caps.count,x.memory)) ∧
    (launches ev.journal).length = report.rounds + 3 ∧
    ReleaseDebits.journalCost ev.journal = (a.attempts.map ReleaseDebits.attemptCost).sum ∧
    ReleaseDebits.journalCost ev.journal ≤ ReleaseDebits.cpuLimit := by
  have p := SourceReadback.released_iff.mp ok
  obtain ⟨paid,hit,frames⟩ := SourceReadback.recorded_cpu p
  obtain ⟨_,claims,_,_,order,matched,quota⟩ := CPU.Reservation.sole_output paid hit
  have rel := (OuterSource.inspect_iff.mp (OuterSource.entry_parts p.entry).1).1
  obtain ⟨l,r,_⟩ := HistoryRead.frames frames
  have size : t.runs.length = t.layers.length := by
    simpa only [List.length_reverse] using r.symm.trans l
  have cpu := p.cpu
  unfold OuterSource.cpuSide at cpu
  obtain ⟨u,_,more⟩ := Option.bind_eq_some_iff.mp cpu
  obtain ⟨g,_,test⟩ := Option.bind_eq_some_iff.mp more
  split at test
  · rename_i yes
    obtain ⟨audit,events,_,_,align,_⟩ := yes
    obtain ⟨et,eh⟩ := Prod.mk.inj (Option.some.inj test)
    subst u
    subst g
    have rounds := (HistoryRead.aligned (Option.filter_eq_some_iff.mp rel).1 paid hit align).2.1
    have vec : launches ev.journal = t.runs.map (fun x => (x.dispatch.caps.count,x.memory)) := by
      rw [launches,events,order]
      exact ordered_starts (Bool.and_eq_true_iff.mp matched).1
    refine ⟨(SourceReadback.multiplicity p.link).trans claims,audit,events.trans order,vec,
      by rw [vec,List.length_map,size,rounds],?_,?_⟩
    · rw [ReleaseDebits.journalCost,ReleaseDebits.starts,events]
      exact (ReleaseDebits.attempts_eq a.attempts).symm
    · rw [ReleaseDebits.journalCost,ReleaseDebits.starts,events]
      exact ReleaseDebits.cpu_le quota
  · contradiction

end Source

/-! ## Worker position and completion

Count every preceding packet, including failed probes. An offset in a job's
operation body is distinct from a packet ordinal and an absolute ticket.
-/

variable {sid base : Nat} {os : List Op} {xs : List Input} {pkt : Packet}

theorem completed (run : Observed.Projects sid base 1 [] os xs)
    (atK : os[k]? = some (.probe sid pkt)) :
    ∃ q, k < q ∧ os[q]? = some (.complete (base+1+k)) ∧
      xs[q]? = some (.quiet pkt.index (.complete (1+k) pkt.raw.toNat pkt.passed)) ∧
      (Observed.completions os).Nodup := by
  have issue : base+1+k ∈ Observed.issues (base+1) os :=
    (Observed.issue_position _ _).mpr ⟨k,sid,pkt,rfl,atK⟩
  have mem := run.tickets.2.mem_iff.mpr issue
  obtain ⟨op,atOp,eq⟩ := List.mem_filterMap.mp mem
  cases op with
  | poll | publish | probe => contradiction
  | complete id =>
    change some id = some (base+1+k) at eq
    have same := Option.some.inj eq
    subst id
    obtain ⟨q,atQ⟩ := List.mem_iff_getElem?.mp atOp
    obtain ⟨u,lt,p,key,old,quiet⟩ := run.origin atQ
    have pos : u = k := by omega
    subst u
    cases Option.some.inj (old.symm.trans atK)
    exact ⟨q,lt,atQ,quiet,run.tickets.1⟩

theorem packet_split {pre post : List Packet} (cut : packets os = pre ++ pkt :: post) :
    ∃ left who right, os = left ++ .probe who pkt :: right ∧
      packets left = pre ∧ packets right = post := by
  induction os generalizing pre with
  | nil => simp [packets] at cut
  | cons x os ih =>
    cases x with
    | poll a w b v =>
      obtain ⟨l,s,r,h,p,q⟩ := ih cut
      exact ⟨.poll a w b v :: l,s,r,by rw [h,List.cons_append],p,q⟩
    | publish a w u v =>
      obtain ⟨l,s,r,h,p,q⟩ := ih cut
      exact ⟨.publish a w u v :: l,s,r,by rw [h,List.cons_append],p,q⟩
    | complete t =>
      obtain ⟨l,s,r,h,p,q⟩ := ih cut
      exact ⟨.complete t :: l,s,r,by rw [h,List.cons_append],p,q⟩
    | probe a p =>
      cases pre with
      | nil =>
        obtain ⟨eq,tail⟩ := List.cons.inj cut
        subst p
        exact ⟨[],a,os,rfl,rfl,tail⟩
      | cons y ys =>
        obtain ⟨eq,tail⟩ := List.cons.inj cut
        obtain ⟨l,s,r,h,first,last⟩ := ih tail
        refine ⟨.probe a p :: l,s,r,by rw [h,List.cons_append],?_,last⟩
        change p :: packets l = y :: ys
        rw [eq,first]

theorem split_at {α : Type} {ys a b : List α} {x : α}
    (eq : ys = a ++ x :: b) : ys[a.length]? = some x := by
  rw [eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

/-- Split the checked stream at a specific operation. The prefix length
is the packet rank even if the completion order was reversed. -/
theorem packet_at (hit : os[k]? = some (.probe sid pkt)) :
    packets os = packets (os.take k) ++ pkt :: packets (os.drop (k+1)) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have cut := List.take_append_drop k os
  rw [List.drop_eq_getElem_cons lt,eq] at cut
  have app (a b : List Op) : packets (a ++ b) = packets a ++ packets b := by
    induction a with
    | nil => rfl
    | cons x a ih =>
      cases x with
      | probe _ p => exact congrArg (List.cons p) ih
      | poll | publish | complete => exact ih
  calc
    _ = packets (os.take k ++ .probe sid pkt :: os.drop (k+1)) := congrArg packets cut.symm
    _ = _ := by rw [app,packets]

/-- Uniqueness is scoped to this run. No global nonce, key or word
injectivity, and no choice of a preferred occurrence across launches. -/
theorem unique_tick (nd : ((packets os).map Packet.value).Nodup)
    {p q : Packet} {a b : Nat}
    (x : os[i]? = some (.probe a p)) (y : os[j]? = some (.probe b q))
    (same : p.value = q.value) : i = j := by
  induction os generalizing i j with
  | nil => simp at x
  | cons op os ih =>
    cases op with
    | poll | publish | complete =>
      cases i <;> cases j <;> simp at x y
      exact congrArg Nat.succ (ih nd x y)
    | probe who z =>
      have h := List.nodup_cons.mp
        (show (z.value :: (packets os).map Packet.value).Nodup from nd)
      cases i with
      | zero =>
        cases Option.some.inj x
        cases j with
        | zero => rfl
        | succ j =>
          have mem : q ∈ packets os := by
            rw [packet_at (os := os) (k := j) y]
            exact List.mem_append_right _ List.mem_cons_self
          exact (h.1 (List.mem_map.mpr ⟨q,mem,same.symm⟩)).elim
      | succ i =>
        cases j with
        | zero =>
          cases Option.some.inj y
          have mem : p ∈ packets os := by
            rw [packet_at (os := os) (k := i) x]
            exact List.mem_append_right _ List.mem_cons_self
          exact (h.1 (List.mem_map.mpr ⟨p,mem,same⟩)).elim
        | succ j => exact congrArg Nat.succ (ih h.2 x y)

/-! ## Decode by global start number

The saved job has the original configuration, launch preimage, lane
counts, winner, finalizer and host draw. It has no observation offsets.
The body is taken from the same capture decoded by MemoryLabels.
-/

abbrev Job := Observed.Job Blocks.Request

structure Saved where
  deterministic : Bool
  jobs : List (Option Job)

structure Block where
  sid : Nat
  base : Nat
  width : Nat
  job : Job
  ops : List Op

def Block.spec (x : Block) := (x.width,x.job.winner)
def Block.ps (x : Block) := packets x.ops
def Block.message (x : Block) := x.job.l.src.message
def Block.number (x : Block) := x.job.winner.toNat
def Block.chunk (x : Block) := x.job.block x.sid (2*x.sid) x.ops

def locate (t : Capture) (a : Nat) (w : Nat) (job : Job) : Block :=
  let pos := t.obs.findIdx (fun q => decide (q = .start a))
  ⟨a,pos,w,job,Observed.body (t.obs.drop (pos+1))⟩

def Block.accept (x : Block) (t : Capture) (det : Bool) : Bool :=
  decide (x.job.c.deterministic = det ∧ x.job.l.src.isMemory = true ∧
    Observed.linked (.search x.job) = true ∧
    x.base + x.chunk.obs.length ≤ t.obs.length - 136 ∧
    2*x.sid + 1 < t.events.length - 68 ∧
    (t.starts.drop x.sid).take 1 = x.chunk.starts ∧
    (t.events.drop (2*x.sid)).take 2 = x.chunk.events ∧
    (t.obs.drop x.base).take x.chunk.obs.length = x.chunk.obs) &&
  match Observed.scan x.sid x.base 1 [] x.ops with
  | none => false
  | some turns => x.job.check x.ops turns

variable {x : Block} {t : Capture} {det : Bool} {s : Saved} {bs : List Block}

theorem worker (ok : x.accept t det = true) :
    (t.obs.drop x.base).take x.chunk.obs.length = x.chunk.obs ∧
    x.base + x.chunk.obs.length ≤ t.obs.length - 136 ∧
    (t.starts.drop x.sid).take 1 = x.chunk.starts ∧
    (t.events.drop (2*x.sid)).take 2 = x.chunk.events ∧
    2*x.sid + 1 < t.events.length - 68 ∧
    x.job.l.src.isMemory = true ∧
    ∃ turns, Observed.Projects x.sid x.base 1 [] x.ops turns ∧
      x.job.check x.ops turns = true := by
  unfold Block.accept at ok
  obtain ⟨data,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,mem,_,bound,ev,start,events,obs⟩ := of_decide_eq_true data
  refine ⟨obs,bound,start,events,ev,mem,?_⟩
  split at checked
  · contradiction
  · rename_i turns scan
    exact ⟨turns,Observed.projection scan,checked⟩

theorem work_offset {op : Op} (ok : x.accept t det = true)
    (hit : x.ops[k]? = some op) :
    t.obs[x.base+1+k]? = some (.work op) := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have small : k+1 < x.chunk.obs.length := by
    simp only [Block.chunk,Observed.Job.block,List.length_append,List.length_cons,
      List.length_nil,List.length_map]
    omega
  have h := congrArg (fun a : List Observation => a[k+1]?) (worker ok).1
  change ((t.obs.drop x.base).take x.chunk.obs.length)[k+1]? = x.chunk.obs[k+1]? at h
  rw [List.getElem?_take,ite_eq_left small,List.getElem?_drop,Block.chunk,Observed.Job.block] at h
  change t.obs[x.base+(k+1)]? =
    ((Observation.start x.sid :: x.ops.map Observation.work) ++
      [.event (2*x.sid),.digest (2*x.sid) (List.ofFn x.job.final.output),
        .event (2*x.sid+1)])[k+1]? at h
  rw [List.getElem?_append_left (by simpa using lt),List.getElem?_cons_succ,
    List.getElem?_map,hit,Option.map_some] at h
  rw [show x.base+1+k = x.base+(k+1) by omega]
  exact h

theorem search (ok : x.accept t det = true) :
    ProbePacket.Checked x.job.l x.job.ns x.ps ∧
    FinalizeRead.Rechecked x.job.l x.job.winner x.job.final ∧
    x.job.final.passed = true ∧
    (⟨.padded,x.job.padded,x.job.reduced,x.job.last⟩ : RepeatReads.Draw).Faithful
      x.job.l x.job.final ∧
    ∃ pre p post, x.ps = pre ++ p :: post ∧
      FinalizeRead.Winner x.job.l x.job.winner x.job.final p
        (ProbePacket.ordinal p.index pre) := by
  obtain ⟨turns,_,pass⟩ := (worker ok).2.2.2.2.2.2
  have done := Observed.Job.checked pass
  obtain ⟨log,_,recheck,paid,draw⟩ := RepeatReads.finished done
  refine ⟨log,recheck,paid,draw,?_⟩
  unfold Observed.Job.done CPU.Bridge.Worker.RecordedRun.finish at done
  split at done
  · obtain ⟨r,final,test⟩ := Option.bind_eq_some_iff.mp done
    split at test
    · cases Option.some.inj test
      exact ((FinalizeRead.finalize_iff log _ _ _).mp final).2
    · contradiction
  · contradiction

/-- The packet rank in the host's actual issue sequence and the absolute
issue and completion records. In particular, a later equal request from
another block cannot supply this witness. -/
theorem winner (run : MemoryLabels.run d rs = some o)
    (ok : x.accept o.capture det = true) :
    ∃ (l : List Op) (p : Packet) (u : List Op) (q : Nat),
      x.ops = l ++ .probe x.sid p :: u ∧
      x.ps = packets l ++ p :: packets u ∧
      FinalizeRead.Winner x.job.l x.job.winner x.job.final p
        (ProbePacket.ordinal p.index (packets l)) ∧
      l.length < q ∧ q < x.ops.length ∧
      ObservationWire.At d.wire (x.base+1+l.length) (.work (.probe x.sid p)) ∧
      ObservationWire.At d.wire (x.base+1+q) (.work (.complete (x.base+1+l.length))) ∧
      (Observed.completions x.ops).Nodup ∧
      ∀ (a : Nat) (v : Packet), x.ops[a]? = some (.probe x.sid v) →
        v.value = x.number → a = l.length := by
  obtain ⟨turns,order,_⟩ := (worker ok).2.2.2.2.2.2
  obtain ⟨log,_,_,_,pre,p,post,cut,win⟩ := search ok
  obtain ⟨l,who,u,splitOp,left,right⟩ := packet_split (os := x.ops) cut
  have pos := split_at splitOp
  have id := (order.issue pos).1
  subst who
  obtain ⟨q,lt,atQ,_,nd⟩ := completed order pos
  have wire := (MemoryLabels.decoded run).wire
  rw [← left,← right] at cut
  rw [← left] at win
  refine ⟨l,p,u,q,splitOp,cut,win,lt,(List.getElem?_eq_some_iff.mp atQ).choose,
    (ObservationWire.at_iff wire).mpr (work_offset ok pos),
    (ObservationWire.at_iff wire).mpr (work_offset ok atQ),nd,?_⟩
  intro a v hit eq
  exact unique_tick (log.order.nodup_iff.mpr (NativeWorkSchedule.candidates_nodup _))
    hit pos (eq.trans win.nonce.symm)

/-- Start order includes skipped lookup and WHIR jobs. -/
def collect (s : Saved) (t : Capture) : Nat → MemoryLabels.Jobs → Option (List Block)
  | _,[] => some []
  | a,.memory w u :: rest => do
    let job ← (s.jobs[a]?).bind id
    let x := locate t a w job
    if job.winner = u ∧ x.accept t s.deterministic = true then
      let tail ← collect s t (a+1) rest
      some (x :: tail)
    else none
  | a,.lookup .. :: rest => collect s t (a+1) rest
  | a,.whir .. :: rest => collect s t (a+1) rest

theorem collected {es : MemoryLabels.Jobs}
    (ok : collect s t sid es = some bs) :
    bs.map Block.spec = es.filterMap memoryStart ∧
    (∀ y ∈ bs, y.accept t s.deterministic = true ∧ sid ≤ y.sid ∧
      es[y.sid-sid]? = some (.memory y.width y.job.winner) ∧
      (s.jobs[y.sid]?).bind id = some y.job ∧ y = locate t y.sid y.width y.job) ∧
    (bs.map Block.sid).Nodup := by
  induction es generalizing sid bs with
  | nil =>
    rw [collect] at ok
    cases Option.some.inj ok
    exact ⟨rfl,fun _ h => by contradiction,.nil⟩
  | cons e rest ih =>
    have advance {y : Block} (bound : sid+1 ≤ y.sid)
        (eq : rest[y.sid-(sid+1)]? = some (.memory y.width y.job.winner)) :
        (e :: rest)[y.sid-sid]? = some (.memory y.width y.job.winner) := by
      rw [show y.sid-sid = y.sid-(sid+1)+1 by omega,List.getElem?_cons_succ]
      exact eq
    cases e with
    | lookup | whir =>
      rw [collect] at ok
      obtain ⟨shape,all,nd⟩ := ih ok
      refine ⟨shape,?_,nd⟩
      intro y hy
      obtain ⟨pass,lt,ev,more⟩ := all y hy
      exact ⟨pass,by omega,advance lt ev,more⟩
    | memory w u =>
      rw [collect] at ok
      obtain ⟨job,atJ,test⟩ := Option.bind_eq_some_iff.mp ok
      dsimp only at test
      split at test
      · rename_i yes
        obtain ⟨who,pass⟩ := yes
        obtain ⟨tail,read,eq⟩ := Option.bind_eq_some_iff.mp test
        cases Option.some.inj eq
        obtain ⟨shape,all,nd⟩ := ih read
        refine ⟨?_,?_,?_⟩
        · rw [List.map_cons,shape,List.filterMap_cons,memoryStart,← who]
          all_goals rfl
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | more
          · refine ⟨pass,le_rfl,?_,atJ,rfl⟩
            change (CPU.Matches.Event.memory w u :: rest)[sid-sid]? = some (.memory w job.winner)
            rw [Nat.sub_self,who]
            all_goals rfl
          · obtain ⟨valid,lt,ev,extra⟩ := all y more
            exact ⟨valid,by omega,advance lt ev,extra⟩
        · rw [List.map_cons,List.nodup_cons]
          refine ⟨?_,nd⟩
          intro mem
          obtain ⟨y,hy,h⟩ := List.mem_map.mp mem
          change y.sid = sid at h
          have lt := (all y hy).2.1
          omega
      · contradiction

/-! ## Compare operations, with multiplicity

Use the operation of Worker.Events.expected. The ordinary audit supplies
the physical request equality, all read values and the consistency of
constructor and source. Verification and issue have the same public
depth, so comparing only Chronology.seen here would lose information.
-/

abbrev Mark := Words × Operation

def note (v : Record) : Option Mark :=
  if memory v then some (v.read.args.src.message,CPU.Bridge.Worker.Events.expected v) else none

def forward (log : Journal) := log.filterMap note

def issues (w : Words) (ps : List Packet) : List Mark :=
  ps.map fun p => (w,.probe p.value)

def pair (w : Words) (u : Nat) : List Mark := [(w,.verify u),(w,.full u)]

def Block.emitted (y : Block) :=
  issues y.message y.ps ++ pair y.message y.number

def host (ys : List Block) := ys.flatMap Block.emitted

def terminal (a : Recording) :=
  pair (MemoryDecode.source (MemoryDecode.stream a)).message a.memory.row.nonce.toNat

def Block.slotsIn (y : Block) : List MemoryLabels.Slot :=
  y.ps.map fun p => (y.sid,p)

def startId : Observation → Option Nat
  | .start a => some a
  | _ => none

def bindRows (saved : Saved) (out : MemoryLabels.Output) (a : Recording)
    (log : Journal) : Option (List Block) := do
  let jobs := Chronology.events log
  let ys ← collect saved out.capture 0 jobs
  if out.capture.obs.filterMap startId = List.range jobs.length ∧
      out.capture.starts.length = jobs.length ∧
      slots jobs out.capture.obs = ys.flatMap Block.slotsIn ∧
      forward log = host ys ++ terminal a then some ys else none

theorem bound (ok : bindRows s o z rs = some bs) :
    bs.map Block.spec = launches rs ∧
    (∀ y ∈ bs, y.accept o.capture s.deterministic = true ∧
      (Chronology.events rs)[y.sid]? = some (.memory y.width y.job.winner) ∧
      (s.jobs[y.sid]?).bind id = some y.job ∧ y = locate o.capture y.sid y.width y.job) ∧
    (bs.map Block.sid).Nodup ∧
    o.capture.obs.filterMap startId = List.range (Chronology.events rs).length ∧
    o.capture.starts.length = (Chronology.events rs).length ∧
    slots (Chronology.events rs) o.capture.obs = bs.flatMap Block.slotsIn ∧
    forward rs = host bs ++ terminal z := by
  unfold bindRows at ok
  obtain ⟨ys,read,test⟩ := Option.bind_eq_some_iff.mp ok
  split at test
  · rename_i yes
    cases Option.some.inj test
    obtain ⟨shape,all,nd⟩ := collected read
    refine ⟨shape,?_,nd,yes⟩
    intro y hy
    obtain ⟨pass,_,ev,more⟩ := all y hy
    rw [Nat.sub_zero] at ev
    exact ⟨pass,ev,more⟩
  · contradiction

theorem emitted (ok : bindRows s o z rs = some bs) :
    forward rs = host bs ++ terminal z := (bound ok).2.2.2.2.2.2

theorem project_cut {left right : List Mark} {a : Mark}
    (eq : forward rs = left ++ a :: right) :
    ∃ pre x post, rs = pre ++ x :: post ∧
      forward pre = left ∧ note x = some a ∧ forward post = right := by
  unfold forward at *
  induction rs generalizing left with
  | nil => simp at eq
  | cons x xs ih =>
    rw [List.filterMap_cons] at eq
    cases h : note x with
    | none =>
      rw [h] at eq
      obtain ⟨l,v,u,cut,first,hit,last⟩ := ih eq
      refine ⟨x :: l,v,u,by rw [cut,List.cons_append],?_,hit,last⟩
      rw [List.filterMap_cons,h,first]
    | some b =>
      rw [h] at eq
      cases left with
      | nil =>
        obtain ⟨head,tail⟩ := List.cons.inj eq
        exact ⟨[],x,xs,rfl,rfl,h.trans (congrArg some head),tail⟩
      | cons d ds =>
        obtain ⟨head,tail⟩ := List.cons.inj eq
        obtain ⟨l,v,u,cut,first,hit,last⟩ := ih tail
        refine ⟨x :: l,v,u,by rw [cut,List.cons_append],?_,hit,last⟩
        rw [List.filterMap_cons,h,head,first]

theorem local_read (audit : GuestPublication.auditAt sel prog rs = true)
    (mem : r ∈ rs) : MemoryDecode.checkedRead r = true := by
  rw [GuestPublication.audit_exact] at audit
  have v := ((ReadCheck.audit_iff _ _ _).mp audit).2.1 r mem
  exact MemoryDecode.checked_iff.mpr ⟨v.request,v.args,v.words⟩

theorem note_eq {a : Mark} :
    note r = some a ↔ memory r = true ∧ (r.read.args.src.message,CPU.Bridge.Worker.Events.expected r) = a := by
  rw [note,Option.ite_none_right_eq_some,Option.some.injEq]

theorem probe_note {w : Words} :
    note r = some (w,.probe n) ↔ (probe r).isSome = true ∧
      r.read.args.src.message = w ∧ r.read.args.nonce.toNat = n := by
  rw [note_eq]
  cases h : r.read.reading <;> cases m : r.read.args.src.isMemory <;>
    simp [CPU.Bridge.Worker.Events.expected,probe,memory,h,m]

theorem verify_note {w : Words} :
    note r = some (w,.verify n) ↔ verification r = true ∧
      r.read.args.src.message = w ∧ r.read.args.nonce.toNat = n := by
  rw [note_eq]
  cases h : r.read.reading <;> simp [CPU.Bridge.Worker.Events.expected,verification,h]

theorem full_note {w : Words} (checked : MemoryDecode.checkedRead r = true) :
    note r = some (w,.full n) ↔ full r = true ∧
      r.read.args.src.message = w ∧ r.read.args.nonce.toNat = n := by
  have no := (MemoryDecode.one_code (MemoryDecode.checked_iff.mp checked).2.2).2
  rw [note_eq]
  cases h : r.read.reading <;> cases m : r.read.args.src.isMemory <;>
    simp [CPU.Bridge.Worker.Events.expected,MemoryDecode.full,MemoryDecode.crossed,memory,h,m] at no ⊢

theorem earlier_of_mem {pre : Journal}
    (audit : GuestPublication.auditAt sel prog rs = true)
    (sub : ∀ v ∈ pre, v ∈ rs) (mem : r ∈ rs)
    (seen : (r.read.args.src.message,Operation.probe r.read.args.nonce.toNat) ∈ forward pre) :
    earlier pre r = true := by
  obtain ⟨v,hv,entry⟩ := List.mem_filterMap.mp seen
  obtain ⟨p,src,nonce⟩ := probe_note.mp entry
  obtain ⟨req,av,_⟩ := MemoryDecode.checked_iff.mp (local_read audit (sub v hv))
  obtain ⟨key,ar,_⟩ := MemoryDecode.checked_iff.mp (local_read audit mem)
  have seed : v.read.args.src.seed = r.read.args.src.seed := congrArg Blake.hashes.hash src
  have eq : v.read.key = r.read.key := by
    rw [req,key,HashRead.Args.request,HashRead.Args.request,av.seed,ar.seed,
      seed,UInt64.toNat_inj.mp nonce]
  simp only [earlier,List.any_eq_true,Bool.and_eq_true,ReadCheck.request_iff,decide_eq_true_eq]
  exact ⟨v,hv,p,eq,src⟩

def isProbe : Mark → Bool
  | (_, .probe _) => true
  | (_, .verify _) | (_, .full _) => false

def isVerify : Mark → Bool
  | (_, .verify _) => true
  | (_, .probe _) | (_, .full _) => false

def isFull : Mark → Bool
  | (_, .full _) => true
  | (_, .probe _) | (_, .verify _) => false

theorem probe_rank (log : Journal) : (forward log).countP isProbe = observed log := by
  unfold forward
  induction log with
  | nil => rfl
  | cons y ys ih =>
    rw [MemoryLabels.observed_cons,List.filterMap_cons]
    cases h : y.read.reading <;> cases m : y.read.args.src.isMemory <;>
      simp only [note,CPU.Bridge.Worker.Events.expected,h,memory,m,probe,↓reduceIte,List.countP_cons,isProbe,
        Option.isSome_some,Option.isSome_none,Bool.false_eq_true,ih,Nat.add_zero]

theorem counts (audit : GuestPublication.auditAt sel prog rs = true) :
    (forward rs).countP isVerify = rs.countP verification ∧
    (forward rs).countP isFull = rs.countP full := by
  have go (log : Journal) (sub : ∀ v ∈ log, v ∈ rs) :
      (forward log).countP isVerify = log.countP verification ∧
      (forward log).countP isFull = log.countP full := by
    unfold forward
    induction log with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨u,v⟩ := ih (fun y hy => sub y (List.mem_cons_of_mem _ hy))
      have no := (MemoryDecode.one_code (MemoryDecode.checked_iff.mp
        (local_read audit (sub x List.mem_cons_self))).2.2).2
      cases h : x.read.reading <;> cases m : x.read.args.src.isMemory <;>
        simp only [List.filterMap_cons,note,memory,m,CPU.Bridge.Worker.Events.expected,h,verification,MemoryDecode.full,
          MemoryDecode.crossed,Bool.false_eq_true,↓reduceIte,List.countP_cons,isVerify,
          isFull,u,v,Nat.add_zero,eq_self,true_and] at no ⊢
      all_goals contradiction
  exact go rs (fun _ h => h)

theorem issue_counts (w : Words) (ps : List Packet) :
    (issues w ps).countP isProbe = ps.length ∧
    (issues w ps).countP isVerify = 0 ∧ (issues w ps).countP isFull = 0 := by
  induction ps with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨a,b,c⟩ := ih
    change (List.cons (w,Operation.probe p.value) (issues w ps)).countP isProbe = _ ∧
      (List.cons (w,Operation.probe p.value) (issues w ps)).countP isVerify = _ ∧
      (List.cons (w,Operation.probe p.value) (issues w ps)).countP isFull = _
    simp only [List.countP_cons,isProbe,isVerify,isFull,Bool.false_eq_true,↓reduceIte,
      a,b,c,List.length_cons,Nat.add_zero,eq_self,true_and]

theorem host_counts (ys : List Block) :
    (host ys).countP isProbe = (ys.flatMap Block.slotsIn).length ∧
    (host ys).countP isVerify = ys.length ∧ (host ys).countP isFull = ys.length := by
  induction ys with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons y ys ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨p,q,r⟩ := issue_counts y.message y.ps
    have cons : host (y :: ys) = (issues y.message y.ps ++ pair y.message y.number) ++ host ys := rfl
    rw [cons]
    simp only [List.countP_append,p,q,r,a,b,c,List.flatMap_cons,List.length_append,
      Block.slotsIn,List.length_map,pair,List.countP_cons,List.countP_nil,isProbe,isVerify,
      isFull,Bool.false_eq_true,↓reduceIte,List.length_cons,Nat.add_zero,Nat.zero_add,true_and]
    all_goals omega

/-! ## Absolute journal offsets

Invert a projected ordinal by scanning past non-memory records. A tag
is never used as a search key. -/

def index : Journal → Nat → Option Nat
  | [],_ => none
  | x :: tail,n =>
    if (note x).isSome then
      match n with
      | 0 => some 0
      | m+1 => (index tail m).map Nat.succ
    else (index tail n).map Nat.succ

theorem at_index {a : Mark} (pre post : Journal) (hit : note r = some a) :
    index (pre ++ r :: post) (forward pre).length = some pre.length := by
  induction pre with
  | nil =>
    change index (r :: post) 0 = _
    rw [index,hit,Option.isSome_some,ite_eq_left rfl]
    all_goals rfl
  | cons v vs ih =>
    unfold forward at ih ⊢
    cases h : note v <;>
      simp only [List.cons_append,List.filterMap_cons,h,List.length_cons,index,
        Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte,ih,Option.map_some]

/-- There is at most one absolute journal position for any projected
ordinal. The proof does not use equality of read values. -/
theorem unique_cut {a b c e : Journal} {v w : Record}
    (eq : a ++ v :: b = c ++ w :: e)
    (x : (note v).isSome = true) (y : (note w).isSome = true)
    (rank : (forward a).length = (forward c).length) : a.length = c.length := by
  obtain ⟨_,first⟩ := Option.isSome_iff_exists.mp x
  obtain ⟨_,last⟩ := Option.isSome_iff_exists.mp y
  have u := at_index a b first
  have z := at_index c e last
  rw [eq,rank] at u
  exact Option.some.inj (u.symm.trans z)

def At (log : Journal) (before : List Mark) (a : Mark) (pos : Nat) (v : Record) : Prop :=
  index log before.length = some pos ∧ log[pos]? = some v ∧
    forward (log.take pos) = before ∧ note v = some a

theorem locate_row {left right : List Mark} {a : Mark}
    (eq : forward rs = left ++ a :: right) :
    ∃ k v, At rs left a k v := by
  obtain ⟨pre,v,post,cut,first,hit,_⟩ := project_cut eq
  refine ⟨pre.length,v,?_,split_at cut,?_,hit⟩
  · rw [cut,← first]
    exact at_index pre post hit
  · rw [cut,List.take_left,first]

theorem rank_lt {left right : List Mark} {a b : Mark} {u v : Record}
    (first : At rs left a i u) (last : At rs right b j v)
    (lt : left.length < right.length) : i < j := by
  by_contra h
  have prefixEq : rs.take j = (rs.take i).take j := by
    rw [List.take_take]
    apply congrArg (fun k => rs.take k)
    omega
  have eq : forward (rs.take i) = right ++ forward ((rs.take i).drop j) := by
    rw [← last.2.2.1,prefixEq]
    unfold forward
    rw [← List.filterMap_append,List.take_append_drop]
  rw [first.2.2.1] at eq
  have sz := congrArg List.length eq
  rw [List.length_append] at sz
  omega

theorem host_cut (l u : List Block) (y : Block) :
    host (l ++ y :: u) =
      ((host l ++ issues y.message y.ps) ++ pair y.message y.number) ++ host u := by
  simp only [host,List.flatMap_append,List.flatMap_cons,Block.emitted,List.append_assoc]

/-- Exactly the two operations following the issue stream. There may
be other kinds of journal records between consecutive projected rows. -/
theorem pair_at {left right : List Mark} {w : Words}
    (eq : forward rs = (left ++ pair w n) ++ right)
    (audit : GuestPublication.auditAt sel prog rs = true) :
    ∃ i j u v, i < j ∧ At rs left (w,.verify n) i u ∧
      At rs (left ++ [(w,.verify n)]) (w,.full n) j v ∧
      verification u = true ∧ full v = true ∧
      u.read.key = v.read.key ∧ ReleaseDebits.readCode u.read.pair = none ∧
      ReleaseDebits.exposes rs v.read.key := by
  have first : forward rs = left ++ (w,.verify n) :: (w,.full n) :: right := by
    simp only [eq,List.append_assoc,pair,List.cons_append,List.nil_append]
  have second : forward rs = (left ++ [(w,.verify n)]) ++ (w,.full n) :: right := by
    simp only [first,List.append_assoc,List.singleton_append]
  obtain ⟨i,u,atU⟩ := locate_row first
  obtain ⟨j,v,atV⟩ := locate_row second
  have good := local_read audit (List.mem_of_getElem? atV.2.1)
  obtain ⟨verify,msg,nonce⟩ := verify_note.mp atU.2.2.2
  obtain ⟨draw,src,key⟩ := (full_note good).mp atV.2.2.2
  obtain ⟨req,valid,_⟩ := MemoryDecode.checked_iff.mp
    (local_read audit (List.mem_of_getElem? atU.2.1))
  obtain ⟨req',valid',_⟩ := MemoryDecode.checked_iff.mp good
  have seed : u.read.args.src.seed = v.read.args.src.seed :=
    congrArg Blake.hashes.hash (msg.trans src.symm)
  have same : u.read.key = v.read.key := by
    rw [req,req',HashRead.Args.request,HashRead.Args.request,valid.seed,valid'.seed,
      seed,UInt64.toNat_inj.mp (nonce.trans key.symm)]
  obtain ⟨_,_,read⟩ := MemoryDecode.full_iff.mp draw
  exact ⟨i,j,u,v,rank_lt atU atV (by simp),atU,atV,verify,draw,same,
    MemoryDecode.word_only verify,(MemoryDecode.debited atV.2.1 read).2.2⟩

/-- The two final reader positions are computed from the entire host
prefix, even if a preceding host has the very same request. -/
theorem terminal_at {buf : V33.Guest.Buf} {files : ReleaseStream.Files}
    {f : MemoryDecode.Files}
    (dec : MemoryDecode.decode buf files f d rs = some (o,z))
    (ok : bindRows s o z rs = some bs) (audit : GuestPublication.auditAt sel prog rs = true) :
    let w := (MemoryDecode.source (MemoryDecode.stream z)).message
    let u := z.memory.row.nonce.toNat
    ∃ i j a b, i < j ∧ At rs (host bs) (w,.verify u) i a ∧
      At rs (host bs ++ [(w,.verify u)]) (w,.full u) j b ∧
      a.read.key = MemoryDecode.terminalKey z ∧ b.read.key = MemoryDecode.terminalKey z ∧
      a.read.reading = z.memory.row.verify ∧
      b.read.reading = .memory (z.memory.row.blocks 5) ∧
      ReleaseDebits.readCode a.read.pair = none ∧
      MemoryDecode.cell (MemoryDecode.terminalKey z) (z.memory.row.blocks 5) ∈
        ReleaseDebits.names rs ∧
      ObservationWire.At d.wire (o.capture.obs.length-136+2*67)
        (.event (o.capture.events.length-68+67)) ∧
      ObservationWire.At d.wire (o.capture.obs.length-136+2*67+1)
        (.digest (o.capture.events.length-68+67) (List.ofFn z.memory.row.output)) := by
  intro w u
  have eq : forward rs = (host bs ++ pair w u) ++ [] := by
    rw [List.append_nil]
    exact emitted ok
  obtain ⟨i,j,a,b,lt,pa,pb,ver,draw,_,empty,_⟩ := pair_at eq audit
  have ca := local_read audit (List.mem_of_getElem? pa.2.1)
  have cb := local_read audit (List.mem_of_getElem? pb.2.1)
  obtain ⟨_,ma,na⟩ := verify_note.mp pa.2.2.2
  obtain ⟨_,mb,nb⟩ := (full_note cb).mp pb.2.2.2
  have va : MemoryDecode.terminalVerify z a = true := by
    rw [MemoryDecode.terminalVerify,MemoryDecode.candidate,ver,ca,Bool.true_and,Bool.true_and,
      MemoryDecode.sameInput,decide_eq_true_eq]
    exact ⟨ma,UInt64.toNat_inj.mp na⟩
  have vb : MemoryDecode.terminalFull z b = true := by
    rw [MemoryDecode.terminalFull,MemoryDecode.candidate,draw,cb,Bool.true_and,Bool.true_and,
      MemoryDecode.sameInput,decide_eq_true_eq]
    exact ⟨mb,UInt64.toNat_inj.mp nb⟩
  obtain ⟨_,_,ka,ra,_⟩ := MemoryDecode.verify_at dec pa.2.1 va
  obtain ⟨_,_,kb,rb,_,name,_⟩ := MemoryDecode.full_at dec pb.2.1 vb
  obtain ⟨_,_,event,digest,_⟩ := MemoryDecode.wire dec
  exact ⟨i,j,a,b,lt,pa,pb,ka,kb,ra,rb,empty,name,event,digest⟩

theorem host_pair {l u : List Block} (ok : bindRows s o z rs = some (l ++ x :: u))
    (audit : GuestPublication.auditAt sel prog rs = true) :
    let prefixRows := host l ++ issues x.message x.ps
    ∃ i j a v, i < j ∧ At rs prefixRows (x.message,.verify x.number) i a ∧
      At rs (prefixRows ++ [(x.message,.verify x.number)]) (x.message,.full x.number) j v ∧
      verification a = true ∧ full v = true ∧
      a.read.key = v.read.key ∧ ReleaseDebits.readCode a.read.pair = none ∧
      ReleaseDebits.exposes rs v.read.key := by
  have eq := emitted ok
  rw [host_cut,List.append_assoc _ (host u) (terminal z)] at eq
  exact pair_at eq audit


/-- Resolve the same packet ordinal in the worker start, the physical
issue subsequence and the independent labelled journal. -/
theorem journal_packet {l u : List Block} {pre post : List Packet}
    (run : MemoryLabels.run d rs = some o)
    (ok : bindRows s o z rs = some (l ++ x :: u))
    (cut : x.ps = pre ++ pkt :: post) :
    let before := host l ++ issues x.message pre
    ∃ k v, At rs before (x.message,.probe pkt.value) k v ∧
      o.rows[k]? = some (MemoryLabels.label o.entries (x.sid,pkt),v) ∧
      v.read.reading = .probe pkt.raw pkt.passed ∧
      v.read.args.lo = pkt.lo ∧ v.read.args.hi = pkt.hi ∧
      (k ∉ MemoryAttachment.outside o.rows ↔
        ∃ owner, d.owners[x.sid]? = some (some owner)) := by
  intro before
  have data := bound ok
  have shape := data.2.2.2.2.2.2
  have eq : forward rs = before ++ (x.message,.probe pkt.value) ::
      (issues x.message post ++ pair x.message x.number ++ host u ++ terminal z) := by
    rw [shape,host_cut,cut]
    simp only [before,issues,List.map_append,List.map_cons,List.append_assoc,List.cons_append]
  obtain ⟨p,v,r,splitAt,first,hit,_⟩ := project_cut eq
  have tag := (probe_note.mp hit).1
  have rank : observed p = (l.flatMap Block.slotsIn).length + pre.length := by
    rw [← probe_rank,first]
    unfold before
    rw [List.countP_append,(host_counts l).1,(issue_counts x.message pre).1]
  have loc : (slots (Chronology.events rs) o.capture.obs)[observed p]? = some (x.sid,pkt) := by
    rw [data.2.2.2.2.2.1,rank,List.flatMap_append,List.flatMap_cons]
    have part : x.slotsIn = (pre.map fun v => (x.sid,v)) ++
        (x.sid,pkt) :: (post.map fun v => (x.sid,v)) := by
      rw [Block.slotsIn,cut,List.map_append,List.map_cons]
    let prior := pre.map fun v => (x.sid,v)
    let later := post.map fun v => (x.sid,v)
    have cutSlots : l.flatMap Block.slotsIn ++ (x.slotsIn ++ u.flatMap Block.slotsIn) =
        (l.flatMap Block.slotsIn ++ prior) ++
          (x.sid,pkt) :: (later ++ u.flatMap Block.slotsIn) := by
      rw [part]
      simp only [prior,later,List.append_assoc,List.cons_append]
    have q := split_at cutSlots
    rw [List.length_append,show prior.length = pre.length by simp [prior]] at q
    exact q
  have abs : At rs before (x.message,.probe pkt.value) p.length v := by
    refine ⟨?_,split_at splitAt,?_,hit⟩
    · rw [splitAt,← first]
      exact at_index p r hit
    · rw [splitAt,List.take_left,first]
  rw [splitAt] at run loc
  obtain ⟨a,slot,row,agree,_,owner⟩ := MemoryLabels.journal_slot run tag
  have same := Option.some.inj (slot.symm.trans loc)
  subst a
  obtain ⟨⟨_,_,lo,hi,_,rd⟩,_⟩ := MemoryLabels.agrees_iff.mp agree
  exact ⟨p.length,v,abs,row,(MemoryLabels.read_probe rd).2,lo,hi,owner⟩

/-- One specific full read, its immediately preceding projected
verification, and the unique winning issue in that same worker body.
A losing or discarded issue is never removed by this identification. -/
theorem occurrence {l u : List Block}
    (run : MemoryLabels.run d rs = some o)
    (ok : bindRows s o z rs = some (l ++ x :: u))
    (audit : GuestPublication.auditAt sel prog rs = true) :
    let checks := host l ++ issues x.message x.ps
    ∃ (left : List Op) (p : Packet) (q k i j : Nat) (v a b : Record),
      k < i ∧ i < j ∧
      At rs (host l ++ issues x.message (packets left)) (x.message,.probe p.value) k v ∧
      At rs checks (x.message,.verify x.number) i a ∧
      At rs (checks ++ [(x.message,.verify x.number)]) (x.message,.full x.number) j b ∧
      o.rows[k]? = some (MemoryLabels.label o.entries (x.sid,p),v) ∧
      v.read.reading = .probe p.raw true ∧ verification a = true ∧ full b = true ∧
      v.read.key = b.read.key ∧ a.read.key = b.read.key ∧
      ReleaseDebits.readCode a.read.pair = none ∧ ReleaseDebits.exposes rs b.read.key ∧
      FinalizeRead.Winner x.job.l x.job.winner x.job.final p
        (ProbePacket.ordinal p.index (packets left)) ∧
      left.length < q ∧ q < x.ops.length ∧
      ObservationWire.At d.wire (x.base+1+left.length) (.work (.probe x.sid p)) ∧
      ObservationWire.At d.wire (x.base+1+q) (.work (.complete (x.base+1+left.length))) ∧
      (∀ t y, x.ops[t]? = some (.probe x.sid y) → y.value = x.number → t = left.length) ∧
      (k ∉ MemoryAttachment.outside o.rows ↔ ∃ owner, d.owners[x.sid]? = some (some owner)) := by
  intro checks
  have pass := ((bound ok).2.1 x (List.mem_append_right _ List.mem_cons_self)).1
  obtain ⟨left,p,right,q,_,ps,win,lt,small,issue,complete,_,uniq⟩ := winner run pass
  obtain ⟨k,v,atV,row,words,_,_,owner⟩ := journal_packet run ok ps
  obtain ⟨i,j,a,b,ij,atA,atB,ver,draw,key,empty,name⟩ := host_pair ok audit
  have ki := rank_lt atV atA (by
    simp only [issues,List.length_append,List.length_map,ps,List.length_cons]
    omega)
  obtain ⟨_,m,n⟩ := probe_note.mp atV.2.2.2
  have good := local_read audit (List.mem_of_getElem? atB.2.1)
  obtain ⟨_,mb,nb⟩ := (full_note good).mp atB.2.2.2
  obtain ⟨req,vv,_⟩ := MemoryDecode.checked_iff.mp
    (local_read audit (List.mem_of_getElem? atV.2.1))
  obtain ⟨req',vb,_⟩ := MemoryDecode.checked_iff.mp good
  have seed : v.read.args.src.seed = b.read.args.src.seed :=
    congrArg Blake.hashes.hash (m.trans mb.symm)
  have eq : v.read.key = b.read.key := by
    have same := UInt64.toNat_inj.mp ((n.trans win.nonce).trans nb.symm)
    rw [req,req',HashRead.Args.request,HashRead.Args.request,vv.seed,vb.seed,seed,same]
  rw [win.passed] at words
  exact ⟨left,p,q,k,i,j,v,a,b,ki,ij,atV,atA,atB,row,words,ver,draw,eq,key,empty,name,
    win,lt,small,issue,complete,uniq,owner⟩


/-! ## Exact old missing-issue term

Here "earlier" has exactly MemoryDecode's weak meaning. A verifier may
have an earlier equal key even though its own observation was a digest.
Only the terminal draw can be in missingIssue for this grammar.
-/

theorem side {α : Type} {l r a b : List α} {y : α}
    (e : l ++ r = a ++ y :: b) :
    (∃ tail, l = a ++ y :: tail) ∨ (∃ pre, a = l ++ pre ∧ r = pre ++ y :: b) := by
  induction l generalizing a with
  | nil => exact Or.inr ⟨a,rfl,e⟩
  | cons z zs ih =>
    cases a with
    | nil =>
      have h : z = y := (List.cons.inj e).1
      subst z
      exact Or.inl ⟨zs,rfl⟩
    | cons w ws =>
      obtain ⟨h,t⟩ := List.cons.inj e
      subst w
      rcases ih t with ⟨tail,eq⟩ | ⟨pre,eq,rest⟩
      · exact Or.inl ⟨tail,congrArg (List.cons z) eq⟩
      · exact Or.inr ⟨pre,congrArg (List.cons z) eq,rest⟩

theorem only_second {w m : Words} {a b : List Mark} {u v : Nat}
    (eq : pair w u = a ++ (m,Operation.full v) :: b) :
    a = [(w,Operation.verify u)] ∧ m = w ∧ v = u ∧ b = [] := by
  cases a with
  | nil => simp [pair] at eq
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [pair,List.cons_append,List.nil_append,List.cons.injEq,Prod.mk.injEq,
        Operation.full.injEq] at eq
      obtain ⟨first,⟨src,num⟩,last⟩ := eq
      exact ⟨congrArg (fun z => [z]) first.symm,src.symm,num.symm,last.symm⟩
    | cons y ys => simp [pair] at eq

theorem seen_host {before after : List Mark} {w : Words}
    (all : ∀ y ∈ bs, y.accept t det = true)
    (hit : host bs = before ++ (w,Operation.full n) :: after) :
    (w,Operation.probe n) ∈ before := by
  induction bs generalizing before with
  | nil => simp [host] at hit
  | cons y ys ih =>
    change y.emitted ++ host ys = _ at hit
    rcases side hit with ⟨tail,here⟩ | ⟨pre,cut,there⟩
    · unfold Block.emitted at here
      rcases side here with ⟨u,no⟩ | ⟨pre,cut,last⟩
      · have m : (w,Operation.full n) ∈ issues y.message y.ps := by
          rw [no]
          exact List.mem_append_right _ List.mem_cons_self
        obtain ⟨p,_,wrong⟩ := List.mem_map.mp m
        cases wrong
      · obtain ⟨_,msg,nonce,_⟩ := only_second last
        obtain ⟨_,_,_,_,l,p,r,atP,win⟩ := search (all y List.mem_cons_self)
        rw [cut,msg,nonce]
        apply List.mem_append.mpr
        apply Or.inl
        apply List.mem_map.mpr
        refine ⟨p,?_,?_⟩
        · rw [atP]
          exact List.mem_append_right _ List.mem_cons_self
        · rw [win.nonce]
          all_goals rfl
    · rw [cut]
      exact List.mem_append_right _ (ih (fun v hv => all v (List.mem_cons_of_mem _ hv)) there)

theorem only_terminal (ok : bindRows s o z rs = some bs)
    (audit : GuestPublication.auditAt sel prog rs = true)
    (miss : k ∈ missingIssue rs) : index rs ((host bs).length+1) = some k := by
  obtain ⟨mem,no⟩ := List.mem_filter.mp miss
  obtain ⟨v,pos,draw⟩ := MemoryDecode.position_iff.mp mem
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp pos
  have cut := List.take_append_drop k rs
  rw [List.drop_eq_getElem_cons lt,eq] at cut
  have hit : note v = some (v.read.args.src.message,.full v.read.args.nonce.toNat) :=
    (full_note (local_read audit (List.mem_of_getElem? pos))).mpr ⟨draw,rfl,rfl⟩
  have splitLog : host bs ++ terminal z =
      forward (rs.take k) ++ (v.read.args.src.message,.full v.read.args.nonce.toNat) ::
        forward (rs.drop (k+1)) := by
    rw [← emitted ok]
    calc
      _ = forward (rs.take k ++ v :: rs.drop (k+1)) := congrArg forward cut.symm
      _ = _ := by simp only [forward,List.filterMap_append,List.filterMap_cons,hit]
  rcases side splitLog with ⟨tail,inside⟩ | ⟨pre,atEnd,hitEnd⟩
  · have all : ∀ y ∈ bs, y.accept o.capture s.deterministic = true :=
      fun y hy => ((bound ok).2.1 y hy).1
    have seen := earlier_of_mem (pre := rs.take k) audit
      (fun y h => by
        have t : y ∈ rs.take k ++ rs.drop k := List.mem_append.mpr (.inl h)
        rw [List.take_append_drop] at t
        exact t) (List.mem_of_getElem? pos) (seen_host all inside)
    change (!priorAt rs k) = true at no
    rw [priorAt,pos] at no
    change (!earlier (rs.take k) v) = true at no
    rw [seen] at no
    contradiction
  · have preEq := (only_second hitEnd).1
    have rank : (forward (rs.take k)).length = (host bs).length+1 := by
      rw [atEnd,preEq,List.length_append]
      all_goals rfl
    have here := at_index (rs.take k) (rs.drop (k+1)) hit
    rw [cut,rank,List.length_take,Nat.min_eq_left lt.le] at here
    exact here

theorem singleton_of {l : List Nat} (nd : l.Nodup) (m : j ∈ l)
    (only : ∀ k ∈ l, k = j) : l = [j] := by
  cases l with
  | nil => contradiction
  | cons a tail =>
    have eq := only a List.mem_cons_self
    subst a
    cases tail with
    | nil => rfl
    | cons b bs =>
      have same := only b (List.mem_cons_of_mem _ List.mem_cons_self)
      subst b
      exact ((List.nodup_cons.mp nd).1 List.mem_cons_self).elim

theorem exact_tickets (ok : bindRows s o z rs = some bs)
    (audit : GuestPublication.auditAt sel prog rs = true) :
    ∃ j, index rs ((host bs).length+1) = some j ∧
      j ∈ positions full rs ∧
      missingIssue rs = (if priorAt rs j then [] else [j]) ∧
      (withIssue rs).length = bs.length + (if priorAt rs j then 1 else 0) ∧
      (positions verification rs).length = bs.length + 1 ∧
      (codes rs).length = bs.length + 1 := by
  have eq : forward rs = (host bs ++ pair (MemoryDecode.source (MemoryDecode.stream z)).message
      z.memory.row.nonce.toNat) ++ [] := by
    rw [List.append_nil]
    exact emitted ok
  obtain ⟨_,j,_,v,_,_,pos,_,draw,_⟩ := pair_at eq audit
  have ix := pos.1
  rw [List.length_append,List.length_cons,List.length_nil] at ix
  have atJ : j ∈ positions full rs := MemoryDecode.position_iff.mpr ⟨v,pos.2.1,draw⟩
  have only : ∀ k ∈ missingIssue rs, k = j := by
    intro k hk
    exact Option.some.inj ((only_terminal ok audit hk).symm.trans ix)
  have exactList : missingIssue rs = if priorAt rs j then [] else [j] := by
    split
    · rename_i yes
      cases h : missingIssue rs with
      | nil => rfl
      | cons k rest =>
        have hk : k ∈ missingIssue rs := by rw [h]; exact List.mem_cons_self
        have same := only k hk
        subst k
        have no : (!priorAt rs j) = true := (List.mem_filter.mp hk).2
        rw [yes] at no
        contradiction
    · rename_i no
      have nd : (missingIssue rs).Nodup := by
        unfold missingIssue positions
        exact (List.nodup_range.filter _).filter _
      have h : (!priorAt rs j) = true := by rw [Bool.eq_false_iff.mpr no]; rfl
      exact singleton_of nd (List.mem_filter.mpr ⟨atJ,h⟩) only
  obtain ⟨a,b⟩ := counts audit
  obtain ⟨_,num,last⟩ := host_counts bs
  have two : rs.countP verification = bs.length+1 ∧ rs.countP full = bs.length+1 := by
    rw [← a,← b,emitted ok,List.countP_append,List.countP_append,num,last]
    exact ⟨rfl,rfl⟩
  have count : (codes rs).length = bs.length+1 := by
    have test := audit
    rw [GuestPublication.audit_exact] at test
    exact (MemoryDecode.code_count ((ReadCheck.audit_iff _ _ _).mp test).2.1).1.trans two.2
  refine ⟨j,ix,atJ,exactList,?_,(MemoryDecode.length_positions _ _).trans two.1,count⟩
  have total := MemoryDecode.ticket_count audit
  rw [count,exactList] at total
  cases h : priorAt rs j <;> rw [h] at total <;>
    simp only [Bool.false_eq_true,↓reduceIte,List.length_nil,List.length_cons] at total ⊢ <;> omega


/-! ## Actual digest, work debit and booked geometry -/

theorem host_input (pass : x.accept t det = true)
    (good : MemoryDecode.checkedRead r = true) (mem : memory r = true)
    (msg : r.read.args.src.message = x.message) (n : r.read.args.nonce.toNat = x.number) :
    let args := x.job.final.args x.job.l
    r.read.key = args.request ∧ r.read.args.root = args.root ∧
      r.read.args.bits = x.job.final.bits.toNat := by
  intro args
  obtain ⟨_,rc,_⟩ := search pass
  obtain ⟨req,v,_⟩ := MemoryDecode.checked_iff.mp good
  have seed : r.read.args.src.seed = args.src.seed := congrArg Blake.hashes.hash msg
  change r.read.args.nonce.toNat = x.job.winner.toNat at n
  have valid : args.Valid := rc.args
  have key : r.read.args.request = args.request := by
    have nonce : r.read.args.nonce = args.nonce := (UInt64.toNat_inj.mp n).trans rc.nonce.symm
    unfold HashRead.Args.request
    rw [v.seed,valid.seed,seed,nonce]
  have words := (HashRead.encoding v).2.1
  rw [key,(HashRead.encoding valid).2.1] at words
  have kind := (worker pass).2.2.2.2.2.1
  have width : r.read.args.src.width = x.job.l.src.width := by
    change r.read.args.src.isMemory = true at mem
    cases hr : r.read.args.src <;> cases hx : x.job.l.src <;>
      simp [hr,hx,HashRead.Source.isMemory,HashRead.Source.width] at mem kind ⊢
  exact ⟨req.trans key,congrArg Blake.hashes.hash words.symm,
    v.width.trans (width.trans valid.width.symm)⟩

theorem host_value {l u : List Block}
    (ok : bindRows s o z rs = some (l ++ x :: u))
    (audit : GuestPublication.auditAt sel prog rs = true) :
    let start := (host l ++ issues x.message x.ps).length
    let key := (x.job.final.args x.job.l).request
    ∃ i j a b, index rs start = some i ∧ index rs (start+1) = some j ∧
      rs[i]? = some a ∧ rs[j]? = some b ∧ i < j ∧
      a.read.key = key ∧ b.read.key = key ∧
      a.read.reading = x.job.final.verify ∧
      b.read.reading = .memory (x.job.final.blocks 5) ∧
      ReleaseDebits.readCode a.read.pair = none ∧
      MemoryDecode.cell key (x.job.final.blocks 5) ∈ codes rs ∧
      MemoryDecode.cell key (x.job.final.blocks 5) ∈ ReleaseDebits.names rs := by
  intro start key
  have pass := ((bound ok).2.1 x (List.mem_append_right _ List.mem_cons_self)).1
  obtain ⟨_,rc,paid,_⟩ := search pass
  obtain ⟨i,j,a,b,lt,pa,pb,ver,draw,_,empty,_⟩ := host_pair ok audit
  have ca := local_read audit (List.mem_of_getElem? pa.2.1)
  have cb := local_read audit (List.mem_of_getElem? pb.2.1)
  obtain ⟨_,ma,na⟩ := verify_note.mp pa.2.2.2
  obtain ⟨_,mb,nb⟩ := (full_note cb).mp pb.2.2.2
  obtain ⟨va,digest,flag,ra⟩ := MemoryDecode.verification_iff.mp ver
  obtain ⟨vb,blocks,rb⟩ := MemoryDecode.full_iff.mp draw
  obtain ⟨ka,root,bits⟩ := host_input pass ca va ma na
  obtain ⟨kb,root',_⟩ := host_input pass cb vb mb nb
  have words := (MemoryDecode.checked_iff.mp ca).2.2
  rw [ra,HashRead.Reading.Checked] at words
  have out : digest = x.job.final.output := by
    rw [words.1,root]
    exact rc.verify.1.symm
  have check : a.read.reading = x.job.final.verify := by
    rw [ra,words.2,out,bits,FinalizeRead.Row.verify,FinalizeRead.Row.passed]
  obtain ⟨_,valid,links⟩ := MemoryDecode.checked_iff.mp cb
  rw [rb,HashRead.Reading.Checked] at links
  have truth := rc.projection.1
  rw [FinalizeRead.Row.project,ite_eq_left paid,ite_eq_left (worker pass).2.2.2.2.2.1,
    HashRead.Reading.Checked] at truth
  have same : blocks = x.job.final.blocks 5 := by
    funext j
    rw [HashRead.chain_words valid links.2 j,HashRead.chain_words rc.args truth.2 j,
      ← (HashRead.encoding valid).2.2.2,← (HashRead.encoding rc.args).2.2.2,root']
  rw [same] at rb
  have debit := MemoryDecode.debited pb.2.1 rb
  rw [kb] at debit
  have ix := pb.1
  rw [List.length_append,List.length_cons,List.length_nil] at ix
  exact ⟨i,j,a,b,pa.1,ix,pa.2.1,pb.2.1,lt,ka,kb,check,rb,empty,debit.1,debit.2.1⟩

/-- The worker's own registered start gives geometry for both later
rows. This is stronger than finding some equal preimage in the book. -/
theorem booked {l u : List Block} (i : Selection W) (p : Program S Z Words)
    (run : MemoryLabels.run d rs = some o)
    (ok : bindRows s o z rs = some (l ++ x :: u))
    (audit : GuestPublication.auditAt sel prog rs = true)
    (own : ∃ owner, d.owners[x.sid]? = some (some owner)) :
    let rank := (host l ++ issues x.message x.ps).length
    let sc := MemoryAttachment.model i p o.entries
    ∃ y ∈ o.entries, y.use.anchor.start = x.sid ∧
      ∃ a b j k, index rs rank = some j ∧ index rs (rank+1) = some k ∧
        rs[j]? = some a ∧ rs[k]? = some b ∧
        MemoryAttachment.Tested sc y a ∧ MemoryAttachment.Tested sc y b ∧
        MemoryDecode.pending o.entries b = false := by
  intro rank sc
  obtain ⟨_,pkt,_,idx,j,k,v,a,b,_,_,iv,ia,ib,row,_,ver,draw,_,_,_,_,_,_,_,_,_,_,owner⟩ :=
    occurrence run ok audit
  have data := MemoryLabels.decoded run
  have active := (MemoryLabels.owner_iff data.reg data.book x.sid).mpr own
  have tag : MemoryLabels.label o.entries (x.sid,pkt) = some x.sid := by
    simp [MemoryLabels.label,active]
  rw [tag] at row
  have mv := (note_eq.mp iv.2.2.2).1
  obtain ⟨y,hy,key,test⟩ := MemoryLabels.prefix_cover i p data.book data.labels idx _ row mv
    (owner.mpr own)
  have origin : x.message = y.use.launch.src.message :=
    (probe_note.mp iv.2.2.2).2.1.symm.trans
      (test.source.trans (MemoryAttachment.recovered data.book hy).2.2.2.2.1.symm)
  have ca := local_read audit (List.mem_of_getElem? ia.2.1)
  have cb := local_read audit (List.mem_of_getElem? ib.2.1)
  have srcA := (verify_note.mp ia.2.2.2).2.1.trans origin
  have srcB := ((full_note cb).mp ib.2.2.2).2.1.trans origin
  have ix := ib.1
  rw [List.length_append,List.length_cons,List.length_nil] at ix
  refine ⟨y,hy,(Option.some.inj key).symm,a,b,j,k,ia.1,ix,ia.2.1,ib.2.1,
    MemoryDecode.local_geometry i p run hy (MemoryDecode.verification_iff.mp ver).1 ca srcA,
    MemoryDecode.local_geometry i p run hy (MemoryDecode.full_iff.mp draw).1 cb srcB,?_⟩
  apply Bool.eq_false_iff.mpr
  intro pending
  exact ((MemoryDecode.pending_iff audit ib.2.1).mp pending).2 y hy srcB

/-! ## Source to occurrence and exact debit

Use the independent release entry, even if the guest command fails to
replay. There is no requirement of a successful external submission. -/

structure Bundle where
  labels : MemoryLabels.Export
  files : MemoryDecode.Files
  saved : Saved

structure Output where
  labels : MemoryLabels.Output
  reader : Recording
  blocks : List Block

def check (bits : Nat) (bad : Adapter.Reader) (reg : SourceReadback.Log)
    (qs : List (GuestPublication.Command U)) (b : FixedExecution.Bound U)
    (m : FixedExecution.Engine B Z A) (ev : Evidence D) (src : SubmissionBinding.Source)
    (raw : Bundle) : Option Output := do
  let a ← ev.capture
  let _ ← SourceReadback.released bits bad reg qs b m ev src a
  let (out,reader) ← MemoryDecode.decode src.wire a.files raw.files raw.labels ev.journal
  let blocks ← bindRows raw.saved out reader ev.journal
  some ⟨out,reader,blocks⟩

variable {bits : Nat} {bad : Adapter.Reader} {reg : SourceReadback.Log}
  {qs : List (GuestPublication.Command U)} {b : FixedExecution.Bound U}
  {m : FixedExecution.Engine B Z A} {ev : Evidence D} {src : SubmissionBinding.Source}
  {raw : Bundle} {out : Output}

theorem checked (ok : check bits bad reg qs b m ev src raw = some out) :
    ∃ a t h, ev.capture = some a ∧
      SourceReadback.released bits bad reg qs b m ev src a =
        some (t,h,out.reader.terminal.cert.report) ∧
      MemoryDecode.decode src.wire a.files raw.files raw.labels ev.journal =
        some (out.labels,out.reader) ∧
      bindRows raw.saved out.labels out.reader ev.journal = some out.blocks := by
  unfold check at ok
  obtain ⟨a,cap,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨t,h,d⟩,paid,next⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨o,z⟩,dec,more⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨ys,hit,eq⟩ := Option.bind_eq_some_iff.mp more
  cases Option.some.inj eq
  have p := SourceReadback.released_iff.mp paid
  have rel := (OuterSource.inspect_iff.mp (OuterSource.entry_parts p.entry).1).1
  have same := Option.some.inj (rel.symm.trans (MemoryDecode.registered_reader dec).1)
  subst d
  exact ⟨a,t,h,cap,paid,dec,hit⟩

theorem debit (ok : check bits bad reg qs b m ev src raw = some out) :
    let log := ev.journal
    let rep := out.reader.terminal.cert.report
    let launchesPaid := rep.rounds+3
    let fullCount := launchesPaid+1
    let gaps := MemoryDecode.gaps out.labels log
    (SubmissionBinding.positions qs b.app.scope).length = 1 ∧
    out.blocks.length = launchesPaid ∧
    (positions verification log).length = fullCount ∧
    (positions full log).length = fullCount ∧
    (codes log).length = fullCount ∧
    MemoryLabels.remainder out.labels.capture out.labels.entries log =
      gaps + fullCount + fullCount ∧
    gaps + fullCount + fullCount + MemoryLabels.total out.labels.capture out.labels.entries =
      log.countP memory ∧
    ReleaseDebits.journalCost log ≤ ReleaseDebits.cpuLimit ∧
    ∃ j, index log ((host out.blocks).length+1) = some j ∧
      j ∈ positions full log ∧
      missingIssue log = (if priorAt log j then [] else [j]) ∧
      (withIssue log).length = launchesPaid + (if priorAt log j then 1 else 0) := by
  intro log rep launchesPaid fullCount gaps
  obtain ⟨_,_,_,_,paid,dec,matchRows⟩ := checked ok
  obtain ⟨one,audit,_,_,count,_,limit⟩ := registration paid
  have run := (MemoryDecode.decoded dec).1
  have size : out.blocks.length = launchesPaid := by
    have len := congrArg List.length (bound matchRows).1
    rw [List.length_map] at len
    exact len.trans count
  obtain ⟨j,ix,mem,miss,withPrior,ver,fulls⟩ := exact_tickets matchRows audit
  rw [size] at withPrior ver fulls
  obtain ⟨fullCounted,rem,total⟩ := MemoryDecode.counted run audit
  rw [ver,fulls] at rem
  have data := MemoryLabels.decoded run
  rw [← MemoryLabels.remainder_eq data.book data.labels,rem] at total
  exact ⟨one,size,ver,fullCounted.trans fulls,fulls,rem,total,limit,j,ix,mem,miss,withPrior⟩


/-! ## Keep the original population, including missing causes

Each position is still in its old class. A successful comparison
separates the two operations per call from the original remainder.
For a missing or rejected bundle the *entire* original memory journal
stays outstanding. No reduction of reservation or tag prices is made.
-/

def tally (bits : Nat) (bad : Adapter.Reader) (reg : SourceReadback.Log)
    (qs : List (GuestPublication.Command U)) (b : FixedExecution.Bound U)
    (m : FixedExecution.Engine B Z A) (ev : Evidence D) (src : SubmissionBinding.Source)
    (input : Option Bundle) : Nat × Nat × Nat :=
  match input.bind (check bits bad reg qs b m ev src) with
  | none => (ev.journal.countP memory,0,0)
  | some result =>
    (MemoryDecode.gaps result.labels ev.journal,
      result.blocks.length+1 + (result.blocks.length+1),
      MemoryLabels.total result.labels.capture result.labels.entries)

theorem conserved (input : Option Bundle) :
    let totals := tally bits bad reg qs b m ev src input
    totals.1 + totals.2.1 + totals.2.2 = ev.journal.countP memory := by
  intro totals
  unfold totals tally
  cases h : input.bind (check bits bad reg qs b m ev src) with
  | none => rfl
  | some result =>
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,size,_,_,_,_,sum,_⟩ := debit hit
    change MemoryDecode.gaps result.labels ev.journal +
      (result.blocks.length+1 + (result.blocks.length+1)) +
      MemoryLabels.total result.labels.capture result.labels.entries = _
    rw [size,← Nat.add_assoc]
    exact sum

theorem stopped (input : Option Bundle)
    (missing : ev.capture = none ∨
      ∃ a, ev.capture = some a ∧ CPU.Reservation.returned a.attempts = []) :
    tally bits bad reg qs b m ev src input = (ev.journal.countP memory,0,0) := by
  unfold tally
  cases h : input.bind (check bits bad reg qs b m ev src) with
  | none => rfl
  | some result =>
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,t,_,cap,paid,_⟩ := checked hit
    rcases missing with no | ⟨x,present,empty⟩
    · rw [no] at cap
      contradiction
    · cases Option.some.inj (present.symm.trans cap)
      have returned := (SourceReadback.registered_slot paid).2.1
      rw [empty] at returned
      contradiction

theorem population (cs : Finset C) (evs : C → Evidence D)
    (scope : C → FixedExecution.Bound U) (source : C → SubmissionBinding.Source)
    (input : C → Option Bundle) (bits : Nat) (bad : Adapter.Reader)
    (reg : SourceReadback.Log) (qs : List (GuestPublication.Command U))
    (engine : FixedExecution.Engine B Z A) :
    let totals := fun c => tally bits bad reg qs (scope c) engine (evs c) (source c) (input c)
    (∑ c ∈ cs, (totals c).1) + (∑ c ∈ cs, (totals c).2.1) +
      (∑ c ∈ cs, (totals c).2.2) = ∑ c ∈ cs, (evs c).journal.countP memory := by
  intro totals
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  exact conserved (bits := bits) (bad := bad) (reg := reg) (qs := qs) (b := scope c)
    (m := engine) (ev := evs c) (src := source c) (input c)


/-! ## Inverse routing

Start with any verification or full position from the old accounting.
Recover the start by counting preceding worker operations, or point to
the verifier suffix. No decision below tests equality of source words
between different calls. -/

def request (draw : Bool) (n : Nat) : Operation :=
  if draw then .full n else .verify n

def shift (draw : Bool) : Nat := if draw then 1 else 0

theorem pair_offset {w m : Words} {a b : List Mark} {u : Nat} {draw : Bool}
    (hit : pair w u = a ++ (m,request draw n) :: b) :
    a.length = shift draw ∧ m = w ∧ n = u := by
  cases draw with
  | true =>
    obtain ⟨eq,msg,num,_⟩ := only_second hit
    rw [eq]
    exact ⟨rfl,msg,num⟩
  | false =>
    cases a with
    | nil =>
      have eq : (w,Operation.verify u) = (m,Operation.verify n) := (List.cons.inj hit).1
      cases eq
      exact ⟨rfl,rfl,rfl⟩
    | cons x xs =>
      have bad : [(w,Operation.full u)] = xs ++ (m,Operation.verify n) :: b :=
        (List.cons.inj hit).2
      cases xs <;> simp at bad

def rank (l : List Block) (y : Block) := (host l ++ issues y.message y.ps).length

theorem find_host {a b : List Mark} {w : Words} {draw : Bool}
    (hit : host bs = a ++ (w,request draw n) :: b) :
    ∃ l y u, bs = l ++ y :: u ∧ a.length = rank l y + shift draw ∧
      w = y.message ∧ n = y.number := by
  induction bs generalizing a with
  | nil => simp [host] at hit
  | cons y ys ih =>
    change y.emitted ++ host ys = _ at hit
    rcases side hit with ⟨tail,here⟩ | ⟨pre,cut,there⟩
    · unfold Block.emitted at here
      rcases side here with ⟨suffix,no⟩ | ⟨pre,cut,last⟩
      · have mem : (w,request draw n) ∈ issues y.message y.ps := by
          rw [no]
          exact List.mem_append.mpr (.inr List.mem_cons_self)
        obtain ⟨p,_,wrong⟩ := List.mem_map.mp mem
        cases draw <;> cases wrong
      · obtain ⟨offset,src,num⟩ := pair_offset last
        refine ⟨[],y,ys,rfl,?_,src,num⟩
        rw [cut,List.length_append,offset]
        all_goals rfl
    · obtain ⟨l,x,u,splitAt,atX,src,num⟩ := ih there
      refine ⟨y :: l,x,u,by rw [splitAt,List.cons_append],?_,src,num⟩
      rw [cut,List.length_append,atX]
      have eq : host (y :: l) = y.emitted ++ host l := rfl
      unfold rank
      rw [eq]
      simp only [List.length_append,Nat.add_assoc]

theorem route (ok : bindRows s o z rs = some bs)
    (audit : GuestPublication.auditAt sel prog rs = true)
    (pos : rs[k]? = some r) (draw : Bool)
    (kind : (if draw then full r else verification r) = true) :
    (index rs ((host bs).length + shift draw) = some k ∧
      r.read.args.src.message = (MemoryDecode.source (MemoryDecode.stream z)).message ∧
      r.read.args.nonce = z.memory.row.nonce) ∨
    ∃ l y u, bs = l ++ y :: u ∧ index rs (rank l y + shift draw) = some k ∧
      r.read.args.src.message = y.message ∧ r.read.args.nonce = y.job.winner := by
  have hit : note r = some (r.read.args.src.message,request draw r.read.args.nonce.toNat) := by
    cases draw with
    | false => exact verify_note.mpr ⟨kind,rfl,rfl⟩
    | true =>
      exact (full_note (local_read audit (List.mem_of_getElem? pos))).mpr ⟨kind,rfl,rfl⟩
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp pos
  have cut := List.take_append_drop k rs
  rw [List.drop_eq_getElem_cons lt,eq] at cut
  have ix := at_index (rs.take k) (rs.drop (k+1)) hit
  rw [cut,List.length_take,Nat.min_eq_left lt.le] at ix
  have shape : host bs ++ terminal z = forward (rs.take k) ++
      (r.read.args.src.message,request draw r.read.args.nonce.toNat) ::
        forward (rs.drop (k+1)) := by
    rw [← emitted ok]
    calc
      _ = forward (rs.take k ++ r :: rs.drop (k+1)) := congrArg forward cut.symm
      _ = _ := by simp only [forward,List.filterMap_append,List.filterMap_cons,hit]
  rcases side shape with ⟨tail,here⟩ | ⟨pre,atEnd,there⟩
  · obtain ⟨l,y,u,h,off,msg,nonce⟩ := find_host here
    rw [off] at ix
    exact .inr ⟨l,y,u,h,ix,msg,UInt64.toNat_inj.mp nonce⟩
  · obtain ⟨len,msg,num⟩ := pair_offset there
    rw [atEnd,List.length_append,len] at ix
    exact .inl ⟨ix,msg,UInt64.toNat_inj.mp num⟩

/-- Even for an equal input a host occurrence strictly precedes the
terminal occurrence. Compare the two absolute journal positions. -/
theorem separated {l u : List Block}
    (ok : bindRows s o z rs = some (l ++ x :: u))
    (audit : GuestPublication.auditAt sel prog rs = true) :
    ∃ i j, index rs (rank l x + 1) = some i ∧
      index rs (host (l ++ x :: u)).length = some j ∧ i < j := by
  obtain ⟨_,i,_,_,_,_,last,_⟩ := host_pair ok audit
  have term : forward rs = host (l ++ x :: u) ++
      ((MemoryDecode.source (MemoryDecode.stream z)).message,
        Operation.verify z.memory.row.nonce.toNat) ::
      [((MemoryDecode.source (MemoryDecode.stream z)).message,
        Operation.full z.memory.row.nonce.toNat)] := emitted ok
  obtain ⟨j,_,first⟩ := locate_row term
  have ix := last.1
  rw [List.length_append,List.length_cons,List.length_nil] at ix
  refine ⟨i,j,ix,first.1,rank_lt last first ?_⟩
  rw [host_cut]
  simp only [pair,List.length_append,List.length_cons,List.length_nil]
  omega


/-! ## Distinct names on the old bill

Only an earlier *full code* avoids a new name. In particular neither an
earlier word nor a positive priorAt test licenses a subtraction. This
decomposes the memory part of names for the same coin. The outside
budget and maxima over stopped tables stay unchanged.
-/

def memoryNames (log : Journal) :=
  (ReleaseDebits.names log).filter fun c => c.2.1 = true

theorem paid_names (log : Journal) :
    memoryNames log = (codes log).toFinset := by
  apply Finset.ext
  intro c
  simp only [memoryNames,ReleaseDebits.names,Finset.mem_filter,List.mem_toFinset,
    codes,List.mem_filter]

theorem append_codes (l u : Journal) :
    codes (l ++ u) = codes u ++ codes l := by
  induction l with
  | nil => simp [show codes [] = [] from rfl]
  | cons x l ih =>
    rw [List.cons_append,MemoryDecode.codes_cons,ih,MemoryDecode.codes_cons x l,List.append_assoc]

theorem empty_tail (audit : GuestPublication.auditAt sel prog rs = true)
    {tail : Journal} (sub : ∀ v ∈ tail, v ∈ rs)
    (noneLeft : forward tail = []) : codes tail = [] := by
  rw [GuestPublication.audit_exact] at audit
  have reads := ((ReadCheck.audit_iff _ _ _).mp audit).2.1
  have zero (l : Journal) (empty : forward l = []) : l.countP full = 0 := by
    unfold forward at empty
    induction l with
    | nil => rfl
    | cons v vs ih =>
      rw [List.filterMap_cons] at empty
      cases e : note v with
      | some a => rw [e] at empty; contradiction
      | none =>
        rw [e] at empty
        have no : full v = false := by
          apply Bool.eq_false_iff.mpr
          intro f
          rw [note,ite_eq_left (MemoryDecode.full_iff.mp f).1] at e
          contradiction
        have rest := ih empty
        rw [List.countP_cons,no,rest]
        all_goals rfl
  apply List.length_eq_zero_iff.mp
  exact (MemoryDecode.code_count (rs := tail)
    (fun x hx => reads x (sub x hx))).1.trans (zero tail noneLeft)

def lastCode (a : Recording) :=
  MemoryDecode.cell (MemoryDecode.terminalKey a) (a.memory.row.blocks 5)

/-- The registered terminal full is the head of the newest-first memory
debit list. Retain the exact earlier list, including duplicate names. -/
theorem head_code {buf : V33.Guest.Buf} {files : ReleaseStream.Files}
    {f : MemoryDecode.Files}
    (dec : MemoryDecode.decode buf files f d rs = some (o,z))
    (ok : bindRows s o z rs = some bs)
    (audit : GuestPublication.auditAt sel prog rs = true) :
    ∃ j, index rs ((host bs).length+1) = some j ∧
      codes rs = lastCode z :: codes (rs.take j) ∧
      (codes (rs.take j)).length = bs.length ∧
      memoryNames rs = insert (lastCode z) (memoryNames (rs.take j)) := by
  obtain ⟨_,j,_,v,_,_,atV,_,key,_,words,_⟩ := terminal_at dec ok audit
  have ix := atV.1
  rw [List.length_append,List.length_cons,List.length_nil] at ix
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atV.2.1
  have cut := List.take_append_drop j rs
  rw [List.drop_eq_getElem_cons lt,eq] at cut
  have tail : forward (rs.drop (j+1)) = [] := by
    have shape := congrArg forward cut
    rw [emitted ok] at shape
    have step : forward (rs.take j ++ v :: rs.drop (j+1)) =
        (forward (rs.take j) ++ [((MemoryDecode.source (MemoryDecode.stream z)).message,
          Operation.full z.memory.row.nonce.toNat)]) ++
          forward (rs.drop (j+1)) := by
      simp only [forward,List.filterMap_append,List.filterMap_cons,atV.2.2.2,
        List.append_assoc,List.singleton_append]
    rw [step,atV.2.2.1] at shape
    have lengths := congrArg List.length shape
    simp only [terminal,pair,List.length_append,List.length_cons,List.length_nil]
      at lengths
    exact List.length_eq_zero_iff.mp (by omega)
  have empty : codes (rs.drop (j+1)) = [] := by
    refine empty_tail audit ?_ tail
    intro x hx
    have h : x ∈ rs.take j ++ v :: rs.drop (j+1) :=
      List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hx))
    rw [cut] at h
    exact h
  have one : codes [v] = [lastCode z] := by
    change (([v.read.pair].filterMap ReleaseDebits.readCode).filter
      fun c => c.2.1) = [lastCode z]
    rw [List.filterMap_cons,MemoryDecode.cell_eq words,key]
    all_goals rfl
  have order : codes rs = lastCode z :: codes (rs.take j) := by
    have a := append_codes (rs.take j) (v :: rs.drop (j+1))
    rw [cut,MemoryDecode.codes_cons,empty,one] at a
    exact a
  obtain ⟨_,_,_,_,_,_,count⟩ := exact_tickets ok audit
  rw [order,List.length_cons] at count
  refine ⟨j,ix,order,Nat.succ.inj count,?_⟩
  simp only [paid_names,order,List.toFinset_cons]

theorem distinct_debit (ok : check bits bad reg qs b m ev src raw = some out) :
    let log := ev.journal
    let c := lastCode out.reader
    ∃ j, index log ((host out.blocks).length+1) = some j ∧
      (codes (log.take j)).length = out.reader.terminal.cert.report.rounds+3 ∧
      (memoryNames log).card = (memoryNames (log.take j)).card +
        (if c ∈ memoryNames (log.take j) then 0 else 1) ∧
      (memoryNames log).card ≤ out.reader.terminal.cert.report.rounds+4 := by
  intro log c
  obtain ⟨_,_,_,_,paid,dec,compareRows⟩ := checked ok
  have audit := (registration paid).2.1
  obtain ⟨j,ix,_,len,ins⟩ := head_code dec compareRows audit
  have size := (debit ok).2.1
  have price : (memoryNames log).card = (memoryNames (log.take j)).card +
      (if c ∈ memoryNames (log.take j) then 0 else 1) := by
    have names : memoryNames log = insert c (memoryNames (log.take j)) := ins
    rw [names]
    by_cases hit : c ∈ memoryNames (log.take j)
    · rw [ite_eq_left hit,Finset.insert_eq_of_mem hit,Nat.add_zero]
    · rw [ite_eq_right hit,Finset.card_insert_of_notMem hit]
  refine ⟨j,ix,len.trans size,price,?_⟩
  have h : (memoryNames (log.take j)).card ≤ out.reader.terminal.cert.report.rounds+3 := by
    rw [paid_names]
    exact (List.toFinset_card_le _).trans (le_of_eq (len.trans size))
  rw [price]
  split <;> omega

#print axioms memoryStart
#print axioms launches
#print axioms after_first
#print axioms one_stage
#print axioms ordered_starts
#print axioms registration
#print axioms completed
#print axioms packet_split
#print axioms split_at
#print axioms packet_at
#print axioms unique_tick
#print axioms Job
#print axioms Saved
#print axioms Block
#print axioms Block.spec
#print axioms Block.ps
#print axioms Block.message
#print axioms Block.number
#print axioms Block.chunk
#print axioms locate
#print axioms Block.accept
#print axioms worker
#print axioms work_offset
#print axioms search
#print axioms winner
#print axioms collect
#print axioms collected
#print axioms Mark
#print axioms note
#print axioms forward
#print axioms issues
#print axioms pair
#print axioms Block.emitted
#print axioms host
#print axioms terminal
#print axioms Block.slotsIn
#print axioms startId
#print axioms bindRows
#print axioms bound
#print axioms emitted
#print axioms project_cut
#print axioms local_read
#print axioms note_eq
#print axioms probe_note
#print axioms verify_note
#print axioms full_note
#print axioms earlier_of_mem
#print axioms isProbe
#print axioms isVerify
#print axioms isFull
#print axioms probe_rank
#print axioms counts
#print axioms issue_counts
#print axioms host_counts
#print axioms index
#print axioms at_index
#print axioms unique_cut
#print axioms At
#print axioms locate_row
#print axioms rank_lt
#print axioms host_cut
#print axioms pair_at
#print axioms terminal_at
#print axioms host_pair
#print axioms journal_packet
#print axioms occurrence
#print axioms side
#print axioms only_second
#print axioms seen_host
#print axioms only_terminal
#print axioms singleton_of
#print axioms exact_tickets
#print axioms host_input
#print axioms host_value
#print axioms booked
#print axioms Bundle
#print axioms Output
#print axioms check
#print axioms checked
#print axioms debit
#print axioms tally
#print axioms conserved
#print axioms stopped
#print axioms population
#print axioms request
#print axioms shift
#print axioms pair_offset
#print axioms rank
#print axioms find_host
#print axioms route
#print axioms separated
#print axioms memoryNames
#print axioms paid_names
#print axioms append_codes
#print axioms empty_tail
#print axioms lastCode
#print axioms head_code
#print axioms distinct_debit

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryOccurrence
