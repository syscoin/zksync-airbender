import NativeWorkFirstAdaptive
import NativeWorkFirstExternal
import NativeWorkFirstAdmission
import NativeWorkFirstAgreement
import NativeWorkFirstJoint
import NativeWorkFirstChronology
import NativeWorkFirstCoverage
import NativeWorkMemoryAttribution
import NativeWorkMemoryReservation
import NativeWorkMemoryOccurrence
import NativeWorkFixedInputs
import NativeWorkFixedExecution
import NativeWorkLaunchSequence
import NativeWorkWorkerEvents
import NativeWorkRecordedRun
import NativeWorkRecordedPackets
import NativeWorkAppReplay
import NativeWorkOuterSource
import NativeWorkSourceReadback
import NativeWorkSubmissionBinding
import NativeWorkAppDenseDispatcher
import NativeWorkAppDensePhysicalPrefix
import NativeWorkAppDensePriorSource
import NativeWorkAppDensePriorReadback
import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDenseFoldResidual
import NativeWorkAppDenseFirstPopulation
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseRetainedPrior
import NativeWorkAppCommitment
import NativeWorkAppWorkers
import NativeWorkActionReadback
import NativeWorkAppDenseReceived
import NativeWorkAppDenseVisitFresh
import NativeWorkAppDenseVisitLabels
import NativeWorkAppDenseVisitChain
import NativeWorkAppDenseProduct
import NativeWorkAppDensePrefixCommon
import NativeWorkAppDensePrefixEvents
import NativeWorkAppDensePrefixSamples
import NativeWorkAppDensePrefixFold
import NativeWorkAppDensePrefixRead
import NativeWorkAppDensePrefixOnly
import NativeWorkAppDensePrefixSets
import NativeWorkAppDenseSignal
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseFirstRound
import NativeWorkAppDenseKeptTransfer
import NativeWorkAppDenseJournal
import NativeWorkAppDenseDomain
import NativeWorkAppDenseLinks
import NativeWorkAppDenseEightKeys
import NativeWorkAppDenseLaneBounds
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDensePhysicalStream
import NativeWorkAppDenseDriver
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseSixCells
import NativeWorkFirstCached
import NativeWorkProbePacket
import NativeWorkFinalizeRead
import NativeWorkObservedSequence
import NativeWorkWorkerProgress
import NativeWorkMemoryAttachment
import NativeWorkDispatchRecord
import NativeWorkGuestPublication
import NativeWorkHistoryRead

/-!
FF09, 1991ff2281131105c7f8952a2c202a675b9cd5bc. Lean 4.35.0.

The engine at empty history supplies the memory schedule. The policy
uses that schedule even on a different digest. Neither the winning nonce
nor a saved search trace is a parameter of the policy. The physical
readers are used to prove implications about its behavior. The submitted
stream is a separate input. No identification of a sample with a release,
or of concrete hashing with an ideal table, is made here.

Use fromRelease for the physical intersection, causal and loggedDraw
for the ideal execution, observation for the independently received
wire, and withLedger and registeredResidual for the population split.
Neither a schedule exposure allowance nor a GKR root bound is derived.
The separate tick 7829 rejection is preserved in separateControl.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 550000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstSelection

open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf)
open Blocks.Concrete
open Blocks (Request)
open Blocks.WorkView (Seen Visible)
open CPU.Bridge.Sequence
open CPU.Bridge.Worker (Config)
open CPU.Bridge.Worker.Events (Schedule Machine demand boundary unlock settle initial)
open CPU.Bridge.Worker.RecordedRun (Input feed onlyIssues packetInput)
open DenseDispatch (Oracle concrete)
open DenseDomain (oracle)
open DenseFirstChronology (Source Selection clearing)
open DenseFirstExternal (Commitment)
open DenseFirstJoint (Population chance sample)
open DenseFirstPopulation (Receipt label)
open DenseKeptTransfer (clears)
open BudgetProjection (Journal Evidence)
open MemoryReservation (Active)
open MemoryOccurrence (Block)
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Fintype.card
attribute [local irreducible] DenseWhir.replay DenseWhir.front DenseContest.search DenseLaunch.gkr
attribute [local irreducible] DenseMix.run DenseSerialFFT.columns DenseDepot.build DenseOutside.run

variable {U B K A D : Type} {m : Nat}

def owner (d : MemoryAttribution.ProducerFiles) : Commitment := ⟨d.owner,d.witness⟩

theorem ownerOK {d : MemoryAttribution.ProducerFiles} {v : App.View}
    (ok : MemoryAttribution.producer d = some v) :
    (owner d).view = v ∧ (owner d).valid = true := by
  obtain ⟨dec,check,_⟩ := MemoryAttribution.parsed ok
  have eq : (owner d).view = v := (App.canonical_owner dec).2.2.2.2
  exact ⟨eq,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (dec.trans (congrArg some eq.symm)),check⟩⟩

def clock (b : FixedExecution.Bound U) (eng : FixedExecution.Engine B K Word) : Schedule :=
  match (OuterSource.program b eng).select [] with
  | some (.search _ _ _ s) => s
  | _ => fun _ => .abort

def fifth (cal : DenseDispatcher.Calendar) : DenseBatchPosting.Selector :=
  DensePhysicalPrefix.pick (DenseDispatcher.arbiter cal)

def policy (s : Schedule) (cal : DenseDispatcher.Calendar) (jobs : Masks.Jobs) :
    DenseFirstAdaptive.Policy :=
  DenseFirstAdaptive.linked (fun _ => jobs) (fun _ => s) (fun _ _ => some (fifth cal))

def source (v : App.View) (jobs : Masks.Jobs) (cal : DenseDispatcher.Calendar)
    (e : Words) (top : v.tops.length = 8) (w : e.length = 42) : Source :=
  ⟨jobs,v,e,fifth cal,DenseFirstCoverage.retained jobs v e,top,w⟩

/-- Every earlier closed stage would contribute at least one key. -/
theorem noPast {d : FixedExecution.Driver B K A} {p : FixedExecution.Past}
    (reach : FixedExecution.Reached d p) (keys : pastKeys p = []) : p = [] := by
  cases reach with
  | start => rfl
  | @next pre st u _ pick halt =>
    change u.map Prod.fst ++ pastKeys pre = [] at keys
    have hu : u = [] := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp keys).1
    subst u
    rw [FixedExecution.nextStage,Physical.policy,FixedInputs.Issuing.erase] at pick
    obtain ⟨choice,sel,rfl⟩ := Option.map_eq_some_iff.mp pick
    obtain ⟨step,_,rfl⟩ := Option.map_eq_some_iff.mp sel
    exact (step.first halt).elim

section Registration
variable {b : FixedExecution.Bound U} {eng : FixedExecution.Engine B K Word}
  {rs : Journal} {f : MemoryAttribution.Files} {t : MemoryAttribution.Trace} {x : Active}

theorem firstStage (ok : MemoryAttribution.join b eng rs f = some (t,x)) :
    x.part.past = [] ∧
    (OuterSource.program b eng).select [] = some (.search x.seed x.width x.det x.sched) ∧
    clock b eng = x.sched ∧
    FixedInputs.policy (OuterSource.program b eng) [] =
      some (.search (App.config (App.seed t.base)) x.sched) := by
  obtain ⟨_,cut,_,n,_⟩ := MemoryAttribution.joined ok
  have c := MemoryAttribution.cut_spec cut
  obtain ⟨reach,pick,_,_,_,_,_,_,_,prior,_,len,keys⟩ := MemoryReservation.selected c.found
  have z : prior = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [z] at keys
  have empty := noPast reach keys
  rw [empty] at pick
  have cfg : x.cfg eng = App.config (App.seed t.base) := (MemoryAttribution.configured cut).1
  have choice : (OuterSource.program b eng).select [] =
      some (.search x.seed x.width x.det x.sched) := pick
  have pol : FixedInputs.policy (OuterSource.program b eng) [] =
      some (.search (x.cfg eng) x.sched) := by
    rw [FixedInputs.policy,Physical.policy,choice]
    all_goals rfl
  rw [cfg] at pol
  exact ⟨empty,choice,by rw [clock,choice],pol⟩

theorem guest (ok : MemoryAttribution.join b eng rs f = some (t,x)) (tape : List Byte) :
    let req := FixedExecution.request b.app eng.fsv .app
    req.id = b.site.pending.number ∧ req.nd = b.guest.tape ∧ bytesOf req.nd = b.guest.raw ∧
    (∃ step, eng.work (.issue req) [] = some step ∧
      step.choice = .search x.seed x.width x.det (clock b eng)) ∧
    (MemoryAttribution.dispatchGuard b f.src tape = true ↔
      b.site.pending.number.toNat = 0x1020304050607080 ∧
      tape = b.guest.raw ∧ b.guest.tape.length = 3886) := by
  intro req
  have c := MemoryAttribution.cut_spec (MemoryAttribution.joined ok).2.1
  obtain ⟨_,id,_,_,_,nd,raw,steps⟩ := MemoryAttribution.selected_app c.found c.first
  rw [(firstStage ok).1] at steps
  rw [(firstStage ok).2.2.1]
  exact ⟨id,nd,raw,steps,MemoryAttribution.guard_iff b tape c.owner⟩

variable {bits : Nat} {bad : Adapter.Reader} {reg : SourceReadback.Log}
  {qs : List (GuestPublication.Command U)} {ev : Evidence D}
  {src : SubmissionBinding.Source} {raw : MemoryOccurrence.Bundle}
  {out : MemoryOccurrence.Output}

/-- The unique acquisition command and the actual Core copy. This does
not by itself identify an arbitrary independent dense submission. -/
theorem coreScope (ok : MemoryOccurrence.check bits bad reg qs b eng ev src raw = some out) :
    let rep := out.reader.terminal.cert.report
    ∃ (o : HistoryRead.Observation D) (t : CPU.Reservation.Output D)
        (h : ReleaseStream.History) (j : Nat) (q : GuestPublication.Command U),
      ev.capture = some o ∧
      SourceReadback.released bits bad reg qs b eng ev src o = some (t,h,rep) ∧
      o.used = false ∧ CPU.Reservation.returned o.attempts = [t] ∧
      SubmissionBinding.index qs b.app.scope = some j ∧ qs[j]? = some q ∧
      q.scope = b.app.scope ∧
      (∀ i a, qs[i]? = some a → a.scope = b.app.scope → i = j) ∧
      SubmissionBinding.commandAt qs b = ReleaseIndependent.read q ∧
      o.call.core = rep.value ∧
      o.call.core = o.files.registers.drop 32 ++ o.files.registers.take 32 ∧
      HistoryRead.fromCore o.call.core = some rep.pair := by
  intro rep
  obtain ⟨o,t,h,cap,paid,_,_⟩ := MemoryOccurrence.checked ok
  obtain ⟨fresh,only,j,q,idx,row,scope,unique,cmd⟩ := SourceReadback.registered_slot paid
  have p := SourceReadback.released_iff.mp paid
  obtain ⟨rel,up,copy⟩ := OuterSource.inspect_iff.mp (OuterSource.entry_parts p.entry).1
  exact ⟨o,t,h,j,q,cap,paid,fresh,only,idx,row,scope,unique,cmd,
    OuterSource.copy_bytes (OuterSource.bind_bytes rel up) copy⟩

structure Certified (a : Commitment) (s : Schedule) (z : Block) : Prop where
  valid : a.valid = true
  msg : z.message = a.msg
  passed : ∃ obs : Observed.Capture, z.accept obs true = true
  cores : z.job.l.cores = 2
  follows : DenseFirstExternal.policyCheck s z = true
  finish : DenseFirstExternal.finishCheck s z = true

/-- Use the first ticket even if the acquisition has several tickets.
The screen checks turns of an already chosen engine, including both joins. -/
theorem firstBlock
    (joined : MemoryAttribution.join b eng ev.journal f = some (t,x))
    (ok : MemoryOccurrence.check bits bad reg qs b eng ev src raw = some out)
    (head : DenseFirstExternal.headCheck b eng [] (owner f.src) raw out = true) :
    ∃ (z : Block) (zs : List Block) (o : HistoryRead.Observation D) (u : CPU.Reservation.Output D)
        (c : CPU.Matches.Capture D), ∃ cs,
      ev.capture = some o ∧ u ∈ CPU.Reservation.returned o.attempts ∧ u.runs = c :: cs ∧
      out.blocks = z :: zs ∧ z.job.winner = c.memory ∧
      z.job.reduced = DenseFirstExternal.produce (owner f.src).msg c.memory ∧
      Certified (owner f.src) (clock b eng) z := by
  obtain ⟨o,u,c,cs,z,zs,obs,_,mem,runs,blocks,_,_,loc,red,_⟩ :=
    DenseFirstExternal.first_ticket ok
  rw [DenseFirstExternal.headCheck,blocks] at head
  obtain ⟨w,s,choice,test,finish⟩ := DenseFirstExternal.screened head
  obtain ⟨_,pick,ck,_⟩ := firstStage joined
  have cut := MemoryAttribution.cut_spec (MemoryAttribution.joined joined).2.1
  obtain ⟨_,we,det,se⟩ := Physical.Choice.search.inj (Option.some.inj (pick.symm.trans choice))
  simp only [DenseFirstExternal.matchSource,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨valid,msg,cores⟩,turn⟩ := test
  have pass := loc.passed
  rw [← det,cut.det] at pass
  rw [← we] at cores
  rw [ck,se]
  rw [msg] at red
  exact ⟨z,zs,o,u,c,cs,obs,mem,runs,blocks,loc.nonce,red,
    valid,msg,⟨_,pass⟩,cores.trans cut.cores,turn,finish⟩

end Registration

/- Replay is by the input list, preserving every occurrence. Quiet steps
still advance the machine. Only issues consume probe reads. -/
open CPU.Bridge.Worker.Events (Final)
open CPU.Bridge.Worker.RecordedRun (extends_history)

open DenseDriver (Exposure)

def probeAt (c : Config Request) (H : Oracle) (n : Nat) : Exposure :=
  let k := DenseFirstAdaptive.address (c.header.key n)
  .partialWord k (H k 0)

def included (es log : List Exposure) := ∀ e, e ∈ es → e ∈ log

def Reads (c : Config Request) (H : Oracle) (log : List Exposure) (xs : List Input) : Prop :=
  ∀ w n v, Input.issue w n v ∈ xs → probeAt c H n ∈ log →
    (H (DenseFirstAdaptive.address (c.header.key n)) 0).toNat = v

/-- The trace on the right is only a suffix. Each issue is checked
against an entry already known to occur on the left. -/
theorem consume (c : Config Request) (s : Schedule) (H : Oracle) (tail : Nat)
    {q r : Machine} {xs : List Input} {v : Seen Request} {log : List Exposure}
    (turn : DenseFirstExternal.follows s q.history xs = true)
    (ok : CPU.Bridge.Worker.RecordedRun.run c q.history.length q xs = some r)
    (past : boundary c s v = some (settle c s q)) (reads : Reads c H log xs)
    (prefixLog : included (DenseFirstAdaptive.run c s ((onlyIssues xs).length + tail) v H).log log) :
    (DenseFirstAdaptive.run c s ((onlyIssues xs).length + tail) v H).value =
      (DenseFirstAdaptive.run c s tail (feed c v xs) H).value ∧
    included (DenseFirstAdaptive.run c s tail (feed c v xs) H).log log := by
  induction xs generalizing q v with
  | nil =>
    simp only [onlyIssues,List.filter_nil,List.length_nil,Nat.zero_add,feed] at prefixLog ⊢
    exact ⟨trivial,prefixLog⟩
  | cons a xs ih =>
    rw [DenseFirstExternal.follows,Bool.and_eq_true,decide_eq_true_eq] at turn
    simp only [CPU.Bridge.Worker.RecordedRun.run,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨z,st,sub⟩ := ok
    have e := extends_history c st
    have len : z.history.length = q.history.length + 1 := by rw [e,List.length_cons]
    obtain ⟨p,ask⟩ := CPU.Bridge.Worker.RecordedRun.advance c turn.1 st past
    have rest : Reads c H log xs := fun w n u mem => reads w n u (List.mem_cons_of_mem _ mem)
    have step := ih (q := z) (by rw [e]; exact turn.2) (by rw [len]; exact sub) p rest
    rw [feed]
    cases a with
    | quiet => exact step prefixLog
    | issue w n u =>
      let k := c.header.key n
      let y := (H (DenseFirstAdaptive.address k) 0).toNat
      let nleft := (onlyIssues xs).length + tail
      have readStep :
          (DenseFirstAdaptive.run c s ((onlyIssues xs).length.succ+tail) v H).log =
            probeAt c H n :: (DenseFirstAdaptive.run c s nleft ((k,.word y)::v) H).log := by
        rw [Nat.succ_add,DenseFirstAdaptive.run,ask w n u rfl]
        all_goals rfl
      change included (DenseFirstAdaptive.run c s ((onlyIssues xs).length.succ+tail) v H).log log
        at prefixLog
      rw [readStep] at prefixLog
      have found := prefixLog (probeAt c H n) List.mem_cons_self
      have value : y = u := reads w n u List.mem_cons_self found
      rw [value] at prefixLog
      have next := step (fun item mem => prefixLog item (List.mem_cons_of_mem _ mem))
      refine ⟨Eq.trans ?_ next.1,next.2⟩
      change (DenseFirstAdaptive.run c s ((onlyIssues xs).length.succ+tail) v H).value = _
      rw [Nat.succ_add,DenseFirstAdaptive.run,ask w n u rfl]
      change (DenseFirstAdaptive.run c s nleft ((k,.word y)::v) H).value =
        (DenseFirstAdaptive.run c s nleft ((k,.word u)::v) H).value
      rw [value]

def Drift (c : Config Request) (H : Oracle) (z : Block) : Prop :=
  ∃ p ∈ z.ps, H (DenseFirstAdaptive.address (c.header.key p.value)) 0 ≠ p.raw

def Clash (c : Config Request) (H : Oracle) (z : Block) (log : List Exposure) : Prop :=
  ∃ p ∈ z.ps, probeAt c H p.value ∈ log ∧
    H (DenseFirstAdaptive.address (c.header.key p.value)) 0 ≠ p.raw

theorem driftOf {c : Config Request} {H : Oracle} {z : Block} {log : List Exposure}
    (h : Clash c H z log) : Drift c H z := by
  obtain ⟨p,mem,_,ne⟩ := h
  exact ⟨p,mem,ne⟩

theorem issueReads {c : Config Request} {H : Oracle} {z : Block} {xs : List Input}
    {log : List Exposure}
    (order : onlyIssues xs = z.ps.map packetInput) (same : ¬ Clash c H z log) :
    Reads c H log xs := by
  intro w n v mem logged
  have issue : Input.issue w n v ∈ onlyIssues xs := List.mem_filter.mpr ⟨mem,rfl⟩
  rw [order] at issue
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp issue
  unfold packetInput at eq
  cases eq
  have good : H (DenseFirstAdaptive.address (c.header.key p.value)) 0 = p.raw :=
    Classical.byContradiction fun ne => same ⟨p,hp,logged,ne⟩
  rw [good]

/-- The host check reuses the winning issue. It is not a second
independent draw or an additional exception. -/
theorem winnerRead {c : Config Request} {H : Oracle} {z : Block} {obs : Observed.Capture}
    {log : List Exposure}
    (ok : z.accept obs true = true) (same : ¬ Clash c H z log)
    (seen : probeAt c H z.job.winner.toNat ∈ log) :
    H (DenseFirstAdaptive.address (c.header.key z.job.winner.toNat)) 0 =
      z.job.final.output 0 := by
  obtain ⟨_,_,_,_,pre,p,post,atP,win⟩ := MemoryOccurrence.search ok
  have mem : p ∈ z.ps := by rw [atP]; simp
  rw [← win.nonce] at seen
  rw [← win.nonce,← win.agreement.2.2.1]
  exact Classical.byContradiction fun ne => same ⟨p,mem,seen,ne⟩

variable {a : Commitment} {s : Schedule} {z : Block}

def current (a : Commitment) (H : Oracle) : Seed := (DenseJournal.read a.msg H).value

def draw (u : Seed) (n : UInt64) (H : Oracle) : Words :=
  DenseFirstAdaptive.words (DenseFirstAdaptive.collect ((App.config u).header.key n.toNat) H).value

theorem drawWidth (u : Seed) (n : UInt64) (H : Oracle) :
    (draw u n H).length = 42 :=
  DenseFirstAdaptive.width (DenseFirstAdaptive.collect ((App.config u).header.key n.toNat) H).value

/-- Reconstruct the prefix from the checked CPU inputs for any digest.
The slot, core count and deterministic mode suffice for replay. -/
theorem prefixRun (cert : Certified a s z) (u : Seed) :
    let c := App.config u
    ∃ (xs : List Input) (q : Machine),
      Observed.scan z.sid z.base 1 [] z.ops = some xs ∧
      DenseFirstExternal.follows s [.start] xs = true ∧
      CPU.Bridge.Worker.RecordedRun.run c 1 (initial c) xs = some q ∧
      (onlyIssues xs).length ≤ c.size * c.cap ∧
      demand c (fun _ => .join) q = .check z.job.winner.toNat := by
  intro c
  obtain ⟨obs,ok⟩ := cert.passed
  obtain ⟨_,_,_,_,src⟩ := DenseFirstExternal.from_memory ok
  obtain ⟨mode,_,size,tag⟩ := DenseFirstExternal.worker_config ok
  have slot : c.header.slot = z.job.l.src.slot := by rw [src]; rfl
  have mem : c.header.slot = z.job.c.header.slot := by
    rw [src] at tag
    cases h : z.job.c.header.slot with
    | memory => rfl
    | lookup k => rw [h] at tag; contradiction
  have cores : c.cores = z.job.l.cores := cert.cores.symm
  have clocked := cert.follows
  unfold DenseFirstExternal.policyCheck at clocked
  cases scan : Observed.scan z.sid z.base 1 [] z.ops with
  | none => rw [scan] at clocked; contradiction
  | some xs =>
    rw [scan] at clocked
    have order : onlyIssues xs = z.ps.map packetInput := (Observed.projection scan).balance.1
    have len := CPU.Bridge.Worker.RecordedRun.prefix_bound c slot cores
      (MemoryOccurrence.search ok).1 order
    rw [CPU.Bridge.Worker.RecordedRun.feed_length,List.length_nil,Nat.zero_add] at len
    unfold MemoryOccurrence.Block.accept at ok
    obtain ⟨_,check⟩ := Bool.and_eq_true_iff.mp ok
    rw [scan] at check
    have acc : CPU.Bridge.Worker.RecordedRun.accept c xs z.job.winner.toNat = true := by
      rw [DenseFirstExternal.transfer c z.job.c mem (cores.trans size.symm) mode.symm]
      exact Observed.Job.accepted (j := z.job) (os := z.ops) check
    unfold CPU.Bridge.Worker.RecordedRun.accept at acc
    split at acc
    · contradiction
    next q ran => exact ⟨xs,q,rfl,clocked,ran,len,of_decide_eq_true acc⟩

theorem delivery (cert : Certified a s z) (u : Seed) (H : Oracle) {log : List Exposure}
    (same : ¬ Clash (App.config u) H z log)
    (logged : let c := App.config u
              included (DenseFirstAdaptive.run c s (c.fuel+1) [] H).log log) :
    let c := App.config u
    (DenseFirstAdaptive.closed c s (DenseFirstAdaptive.run c s (c.fuel+1) [] H).value).bind
      DenseFirstExternal.delivered = some (draw u z.job.winner H) := by
  intro c
  obtain ⟨xs,q,scan,turn,ran,len,check⟩ := prefixRun cert u
  have start : boundary c s [] = some (settle c s (initial c)) := rfl
  obtain ⟨state,hist,join⟩ :=
    DenseFirstExternal.replay_prefix c s (q := initial c) (xs := xs) turn ran start
  have win : demand c s q = .check z.job.winner.toNat := by
    unfold demand at check ⊢
    rw [join]
    exact check
  have order : onlyIssues xs = z.ps.map packetInput := (Observed.projection scan).balance.1
  let left := c.size * c.cap - (onlyIssues xs).length
  have fuel : c.fuel + 1 = (onlyIssues xs).length + (left+2) := by
    change (onlyIssues xs).length ≤ c.size * c.cap at len
    unfold Config.fuel left
    omega
  change included (DenseFirstAdaptive.run c s (c.fuel+1) [] H).log log at logged
  rw [fuel] at logged
  obtain ⟨replay,suffix⟩ := consume c s H (left+2) (q := initial c) (xs := xs) turn ran start
    (issueReads order same) logged
  obtain ⟨obs,ok⟩ := cert.passed
  have pass : c.pass (z.job.final.output 0).toNat = true := by
    have slot : c.header.slot = .memory := rfl
    rw [Config.pass,slot,decide_eq_true_eq]
    exact (DenseFirstExternal.block_words ok).2.2.2.2.1
  have go : unlock c s ⟨z.job.winner.toNat,(z.job.final.output 0).toNat,q.history⟩ = true := by
    have last := cert.finish
    simp only [DenseFirstExternal.finishCheck,scan,decide_eq_true_eq] at last
    simp only [unlock,Final.requested,hist,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨last.1,pass⟩,last.2⟩
  have eq := DenseFirstAdaptive.checkDelivery c s state win left H
  dsimp only at eq
  have seen : probeAt c H z.job.winner.toNat ∈ log := by
    apply suffix
    rw [(DenseFirstAdaptive.atCheck c s state win left H).2.2.2]
    exact List.mem_cons_self
  have word := winnerRead (c := c) ok same seen
  rw [word,ite_eq_left go] at eq
  rw [fuel,replay]
  exact eq

def route (a : Commitment) (s : Schedule) (cal : DenseDispatcher.Calendar) (jobs : Masks.Jobs) :=
  DenseFirstAdaptive.admitted (policy s cal jobs) a

theorem dispatch (valid : a.valid = true) (cal : DenseDispatcher.Calendar) (jobs : Masks.Jobs)
    (H : Oracle) {e : Words} (width : e.length = 42)
    (sent : let c := App.config (current a H)
            (DenseFirstAdaptive.closed c s (DenseFirstAdaptive.run c s (c.fuel+1) [] H).value).bind
              DenseFirstExternal.delivered = some e) :
    (route a s cal jobs H).value =
      some (source a.view jobs cal e (DenseFirstExternal.committed valid).2.1 width) := by
  let g := policy s cal jobs
  let u := current a H
  let h := (DenseFirstAdaptive.search g u H).value
  change (DenseFirstAdaptive.closed (App.config u) (g.clock u) h).bind
    DenseFirstExternal.delivered = some e at sent
  obtain ⟨stage,close,del⟩ := Option.bind_eq_some_iff.mp sent
  have launch : g.dispatch u stage = some (jobs,fifth cal) := rfl
  rw [route,DenseFirstAdaptive.admitted,ite_eq_left valid]
  change DenseFirstAdaptive.adapt g a.view u h = _
  simp only [DenseFirstAdaptive.adapt,close,del,launch,Option.bind_eq_bind,Option.bind]
  split
  · rfl
  next bad => exact (bad ⟨(DenseFirstExternal.committed valid).2.1,width⟩).elim

theorem loggedDraw (cert : Certified a s z) (cal : DenseDispatcher.Calendar)
    (jobs : Masks.Jobs) (H : Oracle)
    (same : ¬ Clash (App.config (current a H)) H z (route a s cal jobs H).log) :
    (route a s cal jobs H).value =
      some (source a.view jobs cal (draw (current a H) z.job.winner H)
        (DenseFirstExternal.committed cert.valid).2.1 (drawWidth (current a H) z.job.winner H)) := by
  refine dispatch (s := s) cert.valid cal jobs H (e := draw (current a H) z.job.winner H)
    (drawWidth (current a H) z.job.winner H) ?_
  refine delivery cert (current a H) H same ?_
  rw [route,DenseFirstAdaptive.admitted,ite_eq_left cert.valid,DenseFirstAdaptive.ownerLog]
  exact fun _ mem => List.mem_cons_of_mem _ mem

theorem selectedDraw (cert : Certified a s z) (cal : DenseDispatcher.Calendar)
    (jobs : Masks.Jobs) (H : Oracle) (same : ¬ Drift (App.config (current a H)) H z) :
    (route a s cal jobs H).value =
      some (source a.view jobs cal (draw (current a H) z.job.winner H)
        (DenseFirstExternal.committed cert.valid).2.1 (drawWidth (current a H) z.job.winner H)) :=
  loggedDraw cert cal jobs H (fun clash => same (driftOf clash))

/-- Check the concrete endpoint separately. This proof never substitutes
a concrete digest for an ideal word in the population bound. -/
theorem physicalWord (a : Commitment) (n : UInt64) :
    concrete (DenseFirstAdaptive.address
      ((App.config (current a concrete)).header.key n.toNat)) 0 =
      DenseFirstExternal.root a.msg n 0 := by
  have seed : current a concrete = a.seed := (DenseFirstAdaptive.ownerConcrete a n).1
  rw [seed,DenseFirstAdaptive.ticket]
  exact congrFun (DenseLinks.physical a.seed (DenseFirstExternal.low n)
    (DenseFirstExternal.high n) 0) 0

theorem physicalReads (cert : Certified a s z) :
    ¬ Drift (App.config (current a concrete)) concrete z := by
  rintro ⟨p,mem,ne⟩
  obtain ⟨obs,pass⟩ := cert.passed
  obtain ⟨before,after,atP⟩ := List.mem_iff_append.mp mem
  have word := ((DenseFirstExternal.all_probes pass).2.2 before p after atP).2.2.1
  rw [cert.msg] at word
  exact ne ((physicalWord a (p.args z.job.l).nonce).trans word.symm)

theorem physicalRoute (cert : Certified a s z) (cal : DenseDispatcher.Calendar)
    (jobs : Masks.Jobs) :
    ∃ b, (route a s cal jobs concrete).value = some b ∧ b.jobs = jobs ∧
      b.base = a.view ∧ b.select = fifth cal ∧ b.extra = z.job.reduced := by
  obtain ⟨obs,pass⟩ := cert.passed
  obtain ⟨_,_,_,_,_,_,_,reduced,_⟩ := DenseFirstExternal.block_words pass
  rw [cert.msg] at reduced
  refine ⟨_,selectedDraw cert cal jobs concrete (physicalReads cert),rfl,rfl,rfl,?_⟩
  exact (DenseFirstAdaptive.ownerConcrete a z.job.winner).2.trans reduced.symm

/- The job and policy input below deliberately has no field for
external words. Resolve and release_slots are observation checks only.
The registered table, engine and calendar codebook must precede reads. -/
open DenseFirstAdmission (Opening JobTable jobBook orderAt standaloneKey layoutOf)
open DenseFirstCoverage (Recipe)

structure Plan where
  input : Commitment
  jobs : Masks.Jobs
  code : Nat

def prepare (o : Opening) : Option Plan :=
  if n : o.columns.length = 11 then
    some ⟨⟨o.owner,o.witness⟩,o.jobs n,o.scheduler⟩
  else none

theorem ignoresExtra (o : Opening) (e : Words) :
    prepare {o with external := e} = prepare o := by
  rfl

def register (qs : List (GuestPublication.Command U)) (scope : Nat) (table : JobTable) :
    Option Plan := do
  let stages ← orderAt qs scope table
  let cell ← ((jobBook stages).choices[0]?).join
  prepare cell

theorem atIndex {qs : List (GuestPublication.Command U)} {scope : Nat}
    {f : MemoryAttribution.Files} {table : JobTable} {ticket : CPU.Reservation.Output Word}
    {o : Opening} {r : Recipe}
    (resolved : MemoryAttribution.resolve f qs scope table ticket = some o)
    (read : o.read = some r) :
    register qs scope table = some ⟨owner f.src,r.fields.jobs,o.scheduler⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,own,wit,_⟩ := MemoryAttribution.resolved resolved
  obtain ⟨n,_,fields⟩ := (DenseFirstAdmission.opening_iff o r).mp read
  have jobs : o.jobs n = r.fields.jobs := congrArg DenseFirstCoverage.Fields.jobs fields
  unfold MemoryAttribution.resolve at resolved
  obtain ⟨stages,ord,more⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨c,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨item,pos,test⟩ := Option.bind_eq_some_iff.mp more
  rw [Option.ite_none_right_eq_some,Option.some.injEq] at test
  have eq := test.2
  subst item
  simp only [register,ord,Option.bind_eq_bind,Option.bind,pos,prepare,dite_eq_left n,jobs,own,wit]
  all_goals rfl

abbrev Calendars := Nat → DenseDispatcher.Calendar

def choose (b : FixedExecution.Bound U) (eng : FixedExecution.Engine B K Word)
    (cal : Calendars) (p : Plan) : DenseFirstAdaptive.Route :=
  route p.input (clock b eng) (cal p.code) p.jobs

def execute (qs : List (GuestPublication.Command U)) (table : JobTable)
    (b : FixedExecution.Bound U) (eng : FixedExecution.Engine B K Word)
    (cal : Calendars) : DenseFirstAdaptive.Route :=
  match register qs b.app.scope table with
  | none => DenseJournal.fixed none
  | some p => choose b eng cal p

section Release
variable {bits : Nat} {bad : Adapter.Reader} {reg : SourceReadback.Log}
  {qs : List (GuestPublication.Command U)} {b : FixedExecution.Bound U}
  {eng : FixedExecution.Engine B K Word} {ev : Evidence Word}
  {src : SubmissionBinding.Source} {row : SubmissionBinding.Row U Word}
  {snaps : List DispatchRecord.Snapshot} {table : JobTable} {o : Opening}
  {f : MemoryAttribution.Files} {t : MemoryAttribution.Trace} {x : Active}
  {raw : MemoryOccurrence.Bundle} {out : MemoryOccurrence.Output}

theorem releasePlan [DecidableEq U]
    (cert : SourceReadback.Certificate bits bad reg qs b eng ev src row)
    (snap : DispatchRecord.check b eng (Chronology.seen ev.journal) row.observed.frames snaps = true)
    (ord : MemoryAttribution.resolve f qs b.app.scope table row.ticket = some o)
    (joined : MemoryAttribution.join b eng ev.journal f = some (t,x)) :
    ∃ (r : Recipe) (j i : Nat) (st : DenseFirstAdmission.Stage), ∃ ss c,
      register qs b.app.scope table = some ⟨owner f.src,r.fields.jobs,o.scheduler⟩ ∧
      SubmissionBinding.index qs b.app.scope = some j ∧ qs[j]? = some row.command.cmd ∧
      table[j]? = some (some (st :: ss)) ∧
      (st.cached ++ st.replay)[i]? = some (standaloneKey,some o) ∧
      (jobBook (st :: ss)).choices.length = 1 ∧
      row.ticket.runs[0]? = some c ∧ (layoutOf c.dispatch).queue[i]? = some standaloneKey ∧
      o.read = some r ∧ r.fields.base = t.base ∧ r.fields.extra = f.external ∧
      (∀ k : Fin 11, o.columns[k.val]? = some (r.fields.jobs k) ∧
        (r.fields.jobs k).header = Masks.header f.src.witness t.base.tops k
          (r.fields.jobs k).used) := by
  have rd := (MemoryAttribution.compared (MemoryAttribution.joined joined).1).header
  obtain ⟨j,st,ss,_,_,i,r,idx,cmd,tbl,_,_,_,cell,size,read,base,extra,headers,c,first,_,_,key,_⟩ :=
    MemoryAttribution.release_slots cert snap ord rd
  exact ⟨r,j,i,st,ss,c,atIndex ord read,idx,cmd,tbl,cell,size,first,key,read,base,extra,headers⟩

theorem ticketIdentity
    (cert : SourceReadback.Certificate bits bad reg qs b eng ev src row)
    (ord : MemoryAttribution.resolve f qs b.app.scope table row.ticket = some o)
    (joined : MemoryAttribution.join b eng ev.journal f = some (t,x))
    (ok : MemoryOccurrence.check bits bad reg qs b eng ev src raw = some out)
    (head : DenseFirstExternal.headCheck b eng [] (owner f.src) raw out = true) :
    ∃ z zs, out.blocks = z :: zs ∧ z.job.winner = t.report.winner ∧
      z.job.reduced = f.external ∧ Certified (owner f.src) (clock b eng) z := by
  obtain ⟨z,zs,obs,ticket,cap,cs,capture,hit,runs,blocks,nonce,reduced,checked⟩ :=
    firstBlock joined ok head
  have rd := (MemoryAttribution.compared (MemoryAttribution.joined joined).1).header
  obtain ⟨c,tail,_,first,_,winner,_⟩ := MemoryAttribution.release_start cert ord rd
  have eq := Option.some.inj (capture.symm.trans cert.capture)
  subst obs
  have sole := (SourceReadback.registered_slot (SourceReadback.released_iff.mpr cert.source)).2.1
  rw [sole,List.mem_singleton] at hit
  subst ticket
  have hc := (List.cons.inj (runs.symm.trans first)).1
  subst cap
  have run := MemoryAttribution.read_spec rd
  have view := (ownerOK run.1).1
  have ext : f.external = DenseFirstExternal.produce (owner f.src).msg t.report.winner := by
    have words := run.2.2
    simp only [App.checkedDraw,decide_eq_true_eq] at words
    change f.external = DenseFirstExternal.produce (App.message (owner f.src).view) _
    rw [view]
    exact words.2.2.2.2.2
  rw [winner] at nonce reduced
  exact ⟨z,zs,blocks,nonce,reduced.trans ext.symm,checked⟩

end Release

/- Independent submission. The decision to return an observation is the
actual byte unpacker followed by DenseWhir.registered. A proof witness
only supplies projections of the verified run. In particular it cannot
change whether the observed round clears. -/
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open DenseReceived (Verified Session)
open DenseWhir (Fold)
open DenseFoldResidual (Submission)
attribute [local irreducible] DenseWhir.foldOne DenseWhir.begin? DenseWhir.update
attribute [local irreducible] DenseWhir.registered DenseBatch.gamma DenseFirstRound.targetTable

def submission (jobs : Masks.Jobs) (y : ActionReadback.Data) : Submission :=
  let d := DensePriorReadback.capture y []
  ⟨d.owner,d.e,d.ref,d.tape,d.calls,d.reads,d.actions,d.sm,d.em,d.st,d.ev,jobs⟩

structure Parsed (d : Submission) where
  session : Session
  finalFold : Fold
  sites : List DenseFoldResidual.Site
  check : DenseFoldResidual.Checked d session finalFold sites

def parse (d : Submission) (ok : d.ok = true) : Parsed d :=
  Classical.choice (show Nonempty (Parsed d) by
    obtain ⟨s,u,xs,h⟩ := DenseFoldResidual.registered ok
    exact ⟨⟨s,u,xs,h⟩⟩)

def observed (cal : DenseDispatcher.Calendar) (d : Submission) (r : Parsed d) :
    Source × Receipt :=
  let room := DenseGkrPosted.front_room r.check.verified.front
  (source d.view d.jobs cal d.e room.1 room.2.1,DenseFirstAgreement.receiptOf r.check.verified)

def receive (cal : DenseDispatcher.Calendar) (d : Submission) : Option (Source × Receipt) :=
  if ok : d.ok = true then some (observed cal d (parse d ok)) else none

def select (cal : Calendars) (p : Plan) (raw : Population m → Option ActionReadback.Raw) :
    Selection m := fun x => do
  let bytes ← raw x
  let y ← ActionReadback.unpack bytes
  receive (cal p.code) (submission p.jobs y)

theorem observedAt {cal : Calendars} {p : Plan} {raw : Population m → Option ActionReadback.Raw}
    {x : Population m} {b : Source} {r : Receipt} (hit : select cal p raw x = some (b,r)) :
    ∃ bytes y, ∃ q : Parsed (submission p.jobs y),
      raw x = some bytes ∧ ActionReadback.unpack bytes = some y ∧
      observed (cal p.code) (submission p.jobs y) q = (b,r) ∧
      b.jobs = p.jobs ∧ b.select = fifth (cal p.code) ∧
      b.base = App.parse y.owner ∧ b.extra = y.challenges ∧
      r.words = y.proof ∧ r.external = y.challenges ∧ r.view = App.parse y.owner := by
  unfold select at hit
  obtain ⟨bytes,file,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨y,unpacked,rd⟩ := Option.bind_eq_some_iff.mp rest
  unfold receive at rd
  split at rd
  next ok =>
    obtain ⟨beq,req⟩ := Prod.mk.inj (Option.some.inj rd)
    subst b
    subst r
    exact ⟨bytes,y,parse (submission p.jobs y) ok,file,unpacked,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · contradiction

/-- Even if there are several evidence objects for a submission, the
two states and both seeds used by clears are forced by the record. -/
theorem sameClear {v : App.View} {e ref tape calls reads actions : Words}
    {u w : Fold} {r t : Session}
    (h : Verified v e ref tape calls reads actions u r)
    (g : Verified v e ref tape calls reads actions w t) (jobs : Masks.Jobs) :
    clears r jobs ↔ clears t jobs := by
  have front := Option.some.inj (h.front.symm.trans g.front)
  have lo := Option.some.inj (h.low.symm.trans g.low)
  have hi := Option.some.inj (h.high.symm.trans g.high)
  have entry := h.begin_
  rw [front,lo,hi] at entry
  have start := Option.some.inj (entry.symm.trans g.begin_)
  have round := h.fold
  rw [start] at round
  have nxt := (Prod.mk.inj (Option.some.inj (round.symm.trans g.fold))).1
  have batch := (DensePrefixFold.batch_at h).1.trans (DensePrefixFold.batch_at g).1.symm
  have seed := (DensePrefixFold.folded h).2.1.trans (DensePrefixFold.folded g).2.1.symm
  have up := h.update
  rw [nxt,seed] at up
  have post := Option.some.inj (up.symm.trans g.update)
  unfold clears DenseFirstRound.targetTable
  rw [batch,seed,nxt,post]

theorem registeredClear {cal : Calendars} {p : Plan}
    {raw : Population m → Option ActionReadback.Raw} {x : Population m}
    {bytes : ActionReadback.Raw} {y : ActionReadback.Data}
    (atFile : raw x = some bytes) (read : ActionReadback.unpack bytes = some y)
    (ok : (submission p.jobs y).ok = true) {u : Fold} {r : Session}
    (h : Verified (App.parse y.owner) y.challenges (ActionReadback.reference y) y.proof
      y.requests y.reads y.actions u r) :
    clearing (select cal p raw) x ↔ clears r p.jobs := by
  let d := submission p.jobs y
  let q := parse d ok
  have eq : select cal p raw x = some (observed (cal p.code) d q) := by
    simp only [select,atFile,read,Option.bind_eq_bind,Option.bind,receive,dite_eq_left ok]
    all_goals rfl
  constructor
  · rintro ⟨b,z,hit,c⟩
    have pair := Option.some.inj (eq.symm.trans hit)
    obtain ⟨beq,zeq⟩ := Prod.mk.inj pair
    subst b
    subst z
    exact (sameClear q.check.verified h p.jobs).mp c
  · intro c
    exact ⟨_,_,eq,(sameClear q.check.verified h p.jobs).mpr c⟩

/- The first 18-word proposal can be computed using the slot-6
producer and only the preceding 9296 words. No worker calendar or
completion of later slots enters this comparison. -/
def firstPayload (jobs : Masks.Jobs) (v : App.View) (e pre : Words) : Words :=
  let l := DensePrefixOnly.recover v e pre
  let d := DensePrefixFold.batch v e pre
  DensePriorSource.message l (DensePriorSource.foldRecord (jobs 6) l d)

theorem firstPayload_eq (jobs : Masks.Jobs) (v : App.View) (e pre : Words) :
    firstPayload jobs v e pre = DenseFirstAgreement.proposal jobs v e pre := by
  let l := DensePrefixOnly.recover v e pre
  let d := DensePrefixFold.batch v e pre
  let n := (pre[9294]?.getD 0).toNat + 2^32 * (pre[9295]?.getD 0).toNat
  let z : DenseSignal.Result := ⟨l,n,d,0,d,0,d⟩
  exact DensePriorSource.fold_message jobs v e z

def difference (jobs : Masks.Jobs) (r : Receipt) : Prop :=
  DensePrefixRead.chunk r.words 9296 18 ≠
    firstPayload jobs r.view r.external (r.words.take 9296)

theorem originalFault {jobs : Masks.Jobs} (r : Receipt) (c : clears r.session jobs) :
    difference jobs r := by
  intro eq
  rw [firstPayload_eq] at eq
  exact DenseFirstAgreement.proposal_excludes ((DenseFirstAgreement.proposal_iff jobs r).mpr
    ((DensePrefixFold.folded r.verified).1.trans eq)) c

/-- A registered clearing observation forces a genuine discrepancy on
the supplied tape, even when its memory record differs from our ticket. -/
theorem registeredFault {cal : Calendars} {p : Plan}
    {raw : Population m → Option ActionReadback.Raw} {x : Population m}
    (clear : clearing (select cal p raw) x) :
    ∃ bytes y, raw x = some bytes ∧ ActionReadback.unpack bytes = some y ∧
      (submission p.jobs y).ok = true ∧
      DensePrefixRead.chunk y.proof 9296 18 ≠
        firstPayload p.jobs (App.parse y.owner) y.challenges (y.proof.take 9296) := by
  obtain ⟨b,r,hit,c⟩ := clear
  obtain ⟨bytes,y,q,file,rd,_,jobs,_,_,_,tape,extra,view⟩ := observedAt hit
  have ne := originalFault r c
  unfold difference at ne
  rw [jobs,tape,extra,view] at ne
  exact ⟨bytes,y,file,rd,q.check.registration,ne⟩

open DenseFirstAdaptive (Route Spec whole idleAt)
open DenseJournal (Call)
open DenseVisitLabels (Offer values)
open DenseVisitChain (pause)
open DenseEightKeys (keys)
open Finset

attribute [local irreducible] DenseVisitChain.root DenseLinks.path DenseEightKeys.keys
attribute [local irreducible] DenseSixCells.value DensePrefixSets.atQuery DenseWorkerCharge.losses
attribute [local irreducible] DenseBaseError.conflict DenseBaseError.capOf
attribute [local irreducible] DenseVisitReceipt.compatible DenseExposure.seen

theorem routeSpec (a : Commitment) (s : Schedule) (cal : DenseDispatcher.Calendar)
    (jobs : Masks.Jobs) (room : 1712 ≤ m+10) :
    Spec m 5 (route a s cal jobs) := by
  unfold route DenseFirstAdaptive.admitted
  split
  next valid => exact DenseFirstAdaptive.ownerSpec _ valid room
  next => exact DenseFirstAdaptive.constSpec _ _ _

theorem executionSpec (qs : List (GuestPublication.Command U)) (table : JobTable)
    (b : FixedExecution.Bound U) (eng : FixedExecution.Engine B K Word)
    (cal : Calendars) (room : 1712 ≤ m+10) :
    Spec m 5 (execute qs table b eng cal) := by
  unfold execute
  split
  · exact DenseFirstAdaptive.constSpec _ _ _
  · exact routeSpec _ _ _ _ room

/-- Same answers at the depths actually requested imply exactly the same
choice and log, including a failed run. This also covers a missing slot. -/
theorem causal (qs : List (GuestPublication.Command U)) (table : JobTable)
    (b : FixedExecution.Bound U) (eng : FixedExecution.Engine B K Word)
    (cal : Calendars) (room : 1712 ≤ m+10) (H G : Oracle) :
    let r := execute qs table b eng cal
    DenseDriver.Fits G (r H).log → r H = r G :=
  (executionSpec qs table b eng cal room).ok.replay H G

theorem routedFields {cal : DenseDispatcher.Calendar} {jobs : Masks.Jobs}
    {H : Oracle} {b : Source} (on : (route a s cal jobs H).value = some b) :
    let u := current a H
    let c := App.config u
    a.valid = true ∧ b.jobs = jobs ∧ b.base = a.view ∧ b.select = fifth cal ∧
      b.choose = DenseFirstCoverage.retained jobs a.view b.extra ∧
      ∃ stage, DenseFirstAdaptive.closed c s
        (DenseFirstAdaptive.run c s (c.fuel+1) [] H).value = some stage ∧
        DenseFirstExternal.delivered stage = some b.extra := by
  intro u c
  let g := policy s cal jobs
  unfold route DenseFirstAdaptive.admitted at on
  split at on
  next valid =>
    change DenseFirstAdaptive.adapt g a.view u (DenseFirstAdaptive.search g u H).value =
      some b at on
    obtain ⟨st,done,del,sent,base,pick⟩ := DenseFirstAdaptive.adaptFields on
    change some (jobs,fifth cal) = some (b.jobs,b.select) at sent
    obtain ⟨je,se⟩ := Prod.mk.inj (Option.some.inj sent)
    rw [← je] at pick
    exact ⟨valid,je.symm,base,se.symm,pick,st,done,del⟩
  next => cases on

/-- The exact two limbs come from the retained caller on this table,
including its behavior when readFour returns none. -/
theorem liveOffer {cal : DenseDispatcher.Calendar} {jobs : Masks.Jobs}
    {H : Oracle} {b : Source} (on : (route a s cal jobs H).value = some b)
    (m : Nat) (idle : Offer) :
    let setup := DenseBatchPosting.config jobs a.view b.extra false H
    (whole m idle (route a s cal jobs) H).value =
      DenseFirstCoverage.pairOffer jobs setup.v b.extra
        (DenseFirstCoverage.retainedPair m setup H (fifth cal)) := by
  intro setup
  obtain ⟨_,j,v,sel,pick,_⟩ := routedFields on
  rw [(DenseFirstAdaptive.executed on m idle).1,DenseFirstChronology.Source.caller,j,v,sel,pick]
  exact DenseFirstCoverage.caller_pair m jobs a.view b.extra (fifth cal) H

/- A larger paid event for the same price. The previous proof already
bounds the entire union. No second draw or additive allocation is used. -/
def paid (m : Nat) (p : Call Offer) : Finset (Blocks.Table m) :=
  DenseVisitFresh.group m p 30 ∪ DenseFirstCached.terminalOld m p

theorem paidPrice {p : Call Offer} (spec : Spec m 29 p) :
    (paid m p).card * 2^256 ≤ (729 * 2^64 + 1770) * Fintype.card (Blocks.Table m) := by
  have sub := card_union_le (DenseVisitFresh.group m p 30) (DenseFirstCached.terminalOld m p)
  refine (Nat.mul_le_mul_right _ sub).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  have fresh := Nat.mul_le_mul_right (2^64) (DenseVisitFresh.price spec.ok 30)
  rw [Nat.mul_assoc _ (2^192),← pow_add,Nat.mul_right_comm 729] at fresh
  exact Nat.add_le_add fresh
    (DenseFirstAdaptive.repeatPrice (DenseFirstCached.initialChecked spec.ok)
      (DenseFirstCached.initialCuts spec.cuts) (DenseFirstCached.initialBound spec.bound))

def old (p : Call Offer) (H : Oracle) : Prop :=
  (pause p 31 H).value.2 ∈ keys (pause p 31 H).log

theorem paid_iff (p : Call Offer) (t : Blocks.Table m) :
    t ∈ paid m p ↔ old p (oracle t) ∨ DenseVisitFresh.success p (oracle t) := by
  constructor
  · intro hit
    rcases mem_union.mp hit with fresh | cached
    · right
      rw [DenseVisitFresh.success,DenseVisitFresh.key]
      exact (mem_filter.mp fresh).2.2
    · exact Or.inl ((DenseFirstCached.finalOld p _).mp (mem_filter.mp cached).2)
  · intro hit
    by_cases cached : old p (oracle t)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,(DenseFirstCached.finalOld p _).mpr cached⟩)
    · have good := hit.resolve_left cached
      rw [DenseVisitFresh.success,DenseVisitFresh.key] at good
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,cached,good⟩)

def cells (p : Call Offer) (H : Oracle) :=
  DenseSixCells.value H (DenseVisitFresh.key p H)

def query (r : Receipt) := DensePrefixSamples.third r.view r.external r.words

def roots (jobs : Masks.Jobs) (r : Receipt) :=
  DensePrefixSets.atQuery jobs r.view r.external r.words

def queryHit (jobs : Masks.Jobs) (r : Receipt) := query r ∈ roots jobs r

theorem earlierEvent {jobs : Masks.Jobs} {r : Receipt} (c : clears r.session jobs) :
    DenseFirstPopulation.differentCap jobs r ∨ DenseFirstPopulation.authentication jobs r ∨
      queryHit jobs r := by
  rcases DensePrefixCommon.transfer r.verified jobs with cap | auth | ok
  · exact Or.inl cap
  · exact Or.inr (.inl auth)
  · right
    right
    unfold queryHit query
    rw [(DensePrefixSamples.lanes r.verified).2.2.2]
    exact ok.2.2.2 c

theorem previous {jobs : Masks.Jobs} {r : Receipt} (h : queryHit jobs r) :
    DensePrefixEvents.selected jobs r.view r.external r.words :=
  Or.inr (Or.inr h)

/-- Matching the terminal sample and the one received test is enough.
This permits different nonce limbs, different intermediate blocks and
even unequal prefix sets with a common exceptional sample. -/
theorem shared {p : Call Offer} {t : Blocks.Table m} {r : Receipt}
    (test : query r ∈ values (p (oracle t)).value)
    (last : cells p (oracle t) = query r) :
    t ∈ paid m p := by
  apply (paid_iff p t).mpr
  right
  change cells p (oracle t) ∈ values (p (oracle t)).value
  rw [last]
  exact test

def short (o : Offer) (jobs : Masks.Jobs) (r : Receipt) :=
  o.jobs = jobs ∧ o.view = r.view ∧ o.external = r.external ∧
    o.words.take 9452 = r.words.take 9452

theorem onPrefix {o : Offer} {jobs : Masks.Jobs} {r : Receipt} (fit : short o jobs r) :
    values o = roots jobs r := by
  rcases o with ⟨j,v,e,xs⟩
  obtain ⟨rfl,vEq,eEq,cut⟩ := fit
  change v = r.view at vEq
  change e = r.external at eEq
  change xs.take 9452 = r.words.take 9452 at cut
  subst v
  subst e
  exact DenseVisitLabels.same_prefix cut

/-- The remaining test is prioritized. A query outside the actual offer
requires a mismatch by 9452 or in the offer inputs. An included query
requires a differing terminal six-cell vector. -/
def exception (p : Call Offer) (H : Oracle) (jobs : Masks.Jobs) (r : Receipt) :=
  DenseFirstPopulation.differentCap jobs r ∨
    (¬ DenseFirstPopulation.differentCap jobs r ∧
      (DenseFirstPopulation.authentication jobs r ∨
        (¬ DenseFirstPopulation.authentication jobs r ∧
         queryHit jobs r ∧ DensePrefixEvents.selected jobs r.view r.external r.words ∧
          ((query r ∉ values (p H).value ∧ ¬ short (p H).value jobs r) ∨
           (query r ∈ values (p H).value ∧ cells p H ≠ query r)))))

theorem unpaid {jobs : Masks.Jobs} {r : Receipt} {p : Call Offer} {t : Blocks.Table m}
    (c : clears r.session jobs) (no : t ∉ paid m p) :
    ¬ old p (oracle t) ∧ ¬ DenseVisitFresh.success p (oracle t) ∧
      exception p (oracle t) jobs r := by
  have neg := mt (paid_iff p t).mpr no
  refine ⟨fun h => neg (.inl h),fun h => neg (.inr h),?_⟩
  by_cases cap : DenseFirstPopulation.differentCap jobs r
  · exact Or.inl cap
  refine Or.inr ⟨cap,?_⟩
  by_cases auth : DenseFirstPopulation.authentication jobs r
  · exact Or.inl auth
  have bad := ((earlierEvent (r := r) c).resolve_left cap).resolve_left auth
  refine Or.inr ⟨auth,bad,previous bad,?_⟩
  by_cases hit : query r ∈ values (p (oracle t)).value
  · exact Or.inr ⟨hit,fun same => no (shared hit same)⟩
  · left
    refine ⟨hit,fun fit => hit ?_⟩
    rw [onPrefix fit]
    exact bad

/- Total classification on the original pair. "stopped" means that
there is no clearing observation. If a receipt clears despite a failed
CPU route, that pair is missed, never stopped. -/
inductive Outcome where
  | stopped | missed | selected | remainder
  deriving DecidableEq

def result (idle : Offer) (r : Route) (pick : Selection m) (x : Population m) : Outcome :=
  if clearing pick x then
    if (r (oracle (sample x))).value = none then .missed
    else if sample x ∈ paid m (whole m idle r) then .selected else .remainder
  else .stopped

def event (idle : Offer) (r : Route) (pick : Selection m) (o : Outcome) (x : Population m) :=
  result idle r pick x = o

variable {idle : Offer} {r : Route} {pick : Selection m} {x : Population m}

theorem disjoint {i j : Outcome} (ne : i ≠ j)
    (left : event idle r pick i x) (right : event idle r pick j x) : False :=
  ne (Eq.trans (Eq.symm left) right)

theorem stopped_iff :
    event idle r pick .stopped x ↔ ¬ clearing pick x := by
  unfold event result
  split_ifs <;> simp_all

theorem missed_iff :
    event idle r pick .missed x ↔ DenseFirstAdaptive.missed r pick x := by
  unfold event result DenseFirstAdaptive.missed
  split_ifs <;> simp_all

theorem selected_iff :
    event idle r pick .selected x ↔ clearing pick x ∧
      (r (oracle (sample x))).value ≠ none ∧ sample x ∈ paid m (whole m idle r) := by
  unfold event result
  split_ifs <;> simp_all

theorem remainder_iff :
    event idle r pick .remainder x ↔ clearing pick x ∧
      (r (oracle (sample x))).value ≠ none ∧ sample x ∉ paid m (whole m idle r) := by
  unfold event result
  split_ifs <;> simp_all

theorem previouslyFunded (h : DenseFirstAdaptive.funded r pick x) :
    event idle r pick .selected x := by
  have mem := (DenseFirstCached.splitLoss m (whole m idle r)).1
    (DenseFirstAdaptive.inLoss r idle pick x h)
  obtain ⟨b,q,d,hit,on,c,_⟩ := h
  exact selected_iff.mpr ⟨⟨b,q,hit,c⟩,by rw [on]; simp,mem⟩

theorem missedProbe {cal : DenseDispatcher.Calendar} {jobs : Masks.Jobs}
    (cert : Certified a s z) (h : event idle (route a s cal jobs) pick .missed x) :
    let H := oracle (sample x)
    Clash (App.config (current a H)) H z (route a s cal jobs H).log ∧
    (whole m idle (route a s cal jobs) H).log = (route a s cal jobs H).log ∧
    ∃ b q, pick x = some (b,q) ∧ clears q.session b.jobs ∧ difference b.jobs q ∧
      (DenseFirstPopulation.differentCap b.jobs q ∨
       DenseFirstPopulation.authentication b.jobs q ∨
       DensePrefixEvents.selected b.jobs q.view q.external q.words) := by
  intro H
  obtain ⟨⟨b,q,hit,c⟩,off⟩ := missed_iff.mp h
  refine ⟨?_,DenseFirstAdaptive.stopped off m idle,b,q,hit,c,originalFault q c,?_⟩
  · by_contra same
    have sent := loggedDraw cert cal jobs H same
    cases off.symm.trans sent
  · rcases earlierEvent (r := q) c with cap | auth | hitQ
    · exact Or.inl cap
    · exact Or.inr (Or.inl auth)
    · exact Or.inr (Or.inr (previous hitQ))

theorem remainderFields (h : event idle r pick .remainder x) :
    let p := whole m idle r
    let t := sample x
    ¬ old p (oracle t) ∧ ¬ DenseVisitFresh.success p (oracle t) ∧
    ∃ b q d, pick x = some (b,q) ∧ (r (oracle t)).value = some d ∧ clears q.session b.jobs ∧
      DenseFirstAgreement.route b.jobs (d.caller m) t q ≠ .sample ∧
      difference b.jobs q ∧ exception p (oracle t) b.jobs q := by
  intro p t
  obtain ⟨⟨b,q,hit,c⟩,live,no⟩ := remainder_iff.mp h
  have present : ∃ d, (r (oracle t)).value = some d := by
    cases eq : (r (oracle t)).value with
    | none => exact (live eq).elim
    | some d => exact ⟨d,rfl⟩
  obtain ⟨d,on⟩ := present
  obtain ⟨fresh,miss,ex⟩ := unpaid (r := q) c no
  refine ⟨fresh,miss,b,q,d,hit,on,c,?_,originalFault q c,ex⟩
  rw [DenseFirstAgreement.route_eq]
  intro ok
  exact disjoint (by decide : Outcome.remainder ≠ Outcome.selected) h
    (previouslyFunded ⟨b,q,d,hit,on,c,ok⟩)

theorem wasRemaining (h : event idle r pick .remainder x) :
    DenseFirstAdaptive.remaining r pick x := by
  obtain ⟨_,_,b,q,d,hit,on,c,tag,_⟩ := remainderFields h
  rw [DenseFirstAgreement.route_eq] at tag
  exact ⟨b,q,d,hit,on,c,tag⟩

theorem reduced (h : DenseFirstAdaptive.remaining r pick x) :
    event idle r pick .selected x ∨ event idle r pick .remainder x := by
  obtain ⟨b,q,d,hit,on,c,_⟩ := h
  have live : (r (oracle (sample x))).value ≠ none := by rw [on]; simp
  by_cases mem : sample x ∈ paid m (whole m idle r)
  · exact Or.inl (selected_iff.mpr ⟨⟨b,q,hit,c⟩,live,mem⟩)
  · exact Or.inr (remainder_iff.mpr ⟨⟨b,q,hit,c⟩,live,mem⟩)

attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite

theorem partition (idle : Offer) (r : Route) (pick : Selection m) :
    chance (clearing pick) =
      chance (event idle r pick .missed) + chance (event idle r pick .remainder) +
      chance (event idle r pick .selected) := by
  unfold chance Blocks.WorkQuantum.Bounded.Poly.avg
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib]
  refine congrArg (fun q : ℚ => q / (Fintype.card (Population m) : ℚ)) ?_
  apply sum_congr rfl
  intro x _
  have cut : clearing pick x ↔ result idle r pick x ≠ .stopped := by
    change clearing pick x ↔ ¬ event idle r pick .stopped x
    rw [stopped_iff,not_not]
  have split (o : Outcome) :
      o = .stopped ∨ o = .missed ∨ o = .remainder ∨ o = .selected := by
    cases o <;> simp
  rcases split (result idle r pick x) with h|h|h|h <;> simp [event,cut,h]

theorem oneCharge (spec : Spec m 5 r) (space : 192 ≤ m+10)
    (idle : Offer) (pick : Selection m) :
    chance (event idle r pick .selected) ≤ (((729 * 2^64 + 1770 : Nat) : ℚ) + 2) / 2^256 :=
  DenseFirstJoint.transfer (paid m (whole m idle r)) (event idle r pick .selected)
    (fun _ h => (selected_iff.mp h).2.2) _
    (paidPrice (DenseFirstAdaptive.combinedSpec spec idle space))

theorem withLedger (qs : List (GuestPublication.Command U)) (table : JobTable)
    (b : FixedExecution.Bound U) (eng : FixedExecution.Engine B K Word)
    (cal : Calendars) (room : 1712 ≤ m+10) (idle : Offer) (pick : Selection m) :
    let r := execute qs table b eng cal
    (∀ t : Blocks.Table m, (DenseFirstAdaptive.unionAt m idle r (oracle t)).card ≤ 729) ∧
    chance (clearing pick) ≤ chance (event idle r pick .missed) +
      chance (event idle r pick .remainder) + (DenseFirstJoint.units 1 : ℚ) / 2^209 := by
  intro r
  have spec := executionSpec qs table b eng cal room
  have space : 192 ≤ m+10 := by omega
  refine ⟨DenseFirstAdaptive.unionBound spec idle space,?_⟩
  rw [partition idle r pick]
  exact add_le_add le_rfl ((oneCharge spec space idle pick).trans DenseFirstAdaptive.round209)

/-- The memory cut itself. A valid registered owner that fails to route
has no delivered memory reply. There is no filter on probe results. -/
theorem off_iff (valid : a.valid = true) (s : Schedule)
    (cal : DenseDispatcher.Calendar) (jobs : Masks.Jobs) (H : Oracle) :
    let c := App.config (current a H)
    (route a s cal jobs H).value = none ↔
      (DenseFirstAdaptive.closed c s (DenseFirstAdaptive.run c s (c.fuel+1) [] H).value).bind
        DenseFirstExternal.delivered = none := by
  intro c
  constructor
  · intro off
    cases h : (DenseFirstAdaptive.closed c s
        (DenseFirstAdaptive.run c s (c.fuel+1) [] H).value).bind DenseFirstExternal.delivered with
    | none => rfl
    | some e =>
      have w : e.length = 42 := by
        obtain ⟨st,_,rd⟩ := Option.bind_eq_some_iff.mp h
        unfold DenseFirstExternal.delivered at rd
        split at rd
        · cases Option.some.inj rd
          rw [MemoryAttachment.external,List.length_ofFn]
        · contradiction
      have got := dispatch (s := s) valid cal jobs H w h
      cases off.symm.trans got
  · intro stopped
    cases on : (route a s cal jobs H).value with
    | none => rfl
    | some b =>
      obtain ⟨_,_,_,_,_,st,closed,rd⟩ := routedFields on
      change DenseFirstAdaptive.closed c s (DenseFirstAdaptive.run c s (c.fuel+1) [] H).value =
        some st at closed
      rw [closed,Option.bind_some,rd] at stopped
      contradiction

/-- Additional real worker evidence gives a file-level rejection. No
policy is chosen to make this independent comparison pass. -/
theorem reviewFalse {y : ActionReadback.Data} {bs : ActionReadback.Bytes}
    {u : Fold} {q : Session} {js : List DenseWorkers.Job}
    {os : List Observed.Observation} {stop : DenseWorkers.State} {jobs : Masks.Jobs}
    (checked : DenseRegisteredPrior.Checked (DensePriorReadback.capture y bs) u q js os stop)
    (c : clears q jobs) (t : Nat) (pol : DenseCaller.Policy) :
    DensePriorSource.review (jobs 6) y = some false := by
  rw [DensePriorSource.files (jobs := jobs) checked t pol]
  apply congrArg some
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨view,tape,large⟩ := DenseRegisteredPrior.source_fields checked.verified ok
  have eight := (DenseGkrPosted.front_room checked.verified.front).1
  obtain ⟨_,hit⟩ := (DenseRegisteredPrior.issued_iff checked.top eight).mpr large
  have read := checked.verified
  rw [view,tape] at read
  exact (DenseFirstAgreement.generated checked.top eight hit _ read).2.2.2.2.2.2 c

/-- Join the pre-work index and schedule to the first returned memory
job. In particular the recorded 42 words are an output at concrete
evaluation. They never enter execute. The alternate-table conclusion
only constrains its actual probe coordinates. -/
theorem fromRelease [DecidableEq U]
    {bits : Nat} {bad : Adapter.Reader} {reg : SourceReadback.Log}
    {qs : List (GuestPublication.Command U)} {b : FixedExecution.Bound U}
    {eng : FixedExecution.Engine B K Word} {ev : Evidence Word}
    {src : SubmissionBinding.Source} {row : SubmissionBinding.Row U Word}
    {snaps : List DispatchRecord.Snapshot} {table : JobTable} {o : Opening}
    {f : MemoryAttribution.Files} {t : MemoryAttribution.Trace} {active : Active}
    {raw : MemoryOccurrence.Bundle} {out : MemoryOccurrence.Output}
    (registration : SourceReadback.certify bits bad reg qs b eng ev src = some row)
    (snap : DispatchRecord.check b eng (Chronology.seen ev.journal) row.observed.frames snaps = true)
    (ord : MemoryAttribution.resolve f qs b.app.scope table row.ticket = some o)
    (joined : MemoryAttribution.join b eng ev.journal f = some (t,active))
    (ok : MemoryOccurrence.check bits bad reg qs b eng ev src raw = some out)
    (head : DenseFirstExternal.headCheck b eng [] (owner f.src) raw out = true)
    (cal : Calendars) :
    let run := execute qs table b eng cal
    ∃ (w : Recipe) (z : Block) (zs : List Block),
      o.read = some w ∧
      register qs b.app.scope table = some ⟨owner f.src,w.fields.jobs,o.scheduler⟩ ∧
      active.part.past = [] ∧ clock b eng = active.sched ∧
      out.blocks = z :: zs ∧ z.job.winner = t.report.winner ∧
      Certified (owner f.src) (clock b eng) z ∧
      run = route (owner f.src) (clock b eng) (cal o.scheduler) w.fields.jobs ∧
      (∃ d, (run concrete).value = some d ∧ d.jobs = w.fields.jobs ∧
        d.base = w.fields.base ∧ d.select = fifth (cal o.scheduler) ∧ d.extra = w.fields.extra) ∧
      (∀ H : Oracle, (run H).value = none →
        Clash (App.config (current (owner f.src) H)) H z (run H).log) := by
  intro run
  have cert := SourceReadback.certify_iff.mp registration
  obtain ⟨w,_,_,_,_,_,idx,_,_,_,_,_,_,_,read,base,extra,_⟩ :=
    releasePlan cert snap ord joined
  obtain ⟨z,zs,blocks,win,red,h⟩ := ticketIdentity cert ord joined ok head
  have stage := firstStage joined
  have eq : run = route (owner f.src) (clock b eng) (cal o.scheduler) w.fields.jobs := by
    unfold run execute
    rw [idx]
    all_goals rfl
  refine ⟨w,z,zs,read,idx,stage.1,stage.2.2.1,blocks,win,h,eq,?_,?_⟩
  · obtain ⟨d,on,j,v,sel,e⟩ := physicalRoute h (cal o.scheduler) w.fields.jobs
    have origin := (ownerOK (MemoryAttribution.cut_spec
      (MemoryAttribution.joined joined).2.1).owner).1
    rw [eq]
    exact ⟨d,on,j,v.trans (origin.trans base.symm),sel,e.trans (red.trans extra.symm)⟩
  · intro H off
    rw [eq] at off ⊢
    by_contra same
    have on := loggedDraw h (cal o.scheduler) w.fields.jobs H same
    cases off.symm.trans on

/-- End-to-end observation rule. "idx" and "cert" are outputs of
fromRelease. The submitted bytes may be any function of the original
pair. The rule does not obtain the producer's jobs from those bytes. -/
theorem observation
    {qs : List (GuestPublication.Command U)} {table : JobTable}
    {b : FixedExecution.Bound U} {eng : FixedExecution.Engine B K Word} {p : Plan}
    (idx : register qs b.app.scope table = some p)
    (cert : Certified p.input (clock b eng) z) (cal : Calendars)
    (files : Population m → Option ActionReadback.Raw)
    {bytes : ActionReadback.Raw} {y : ActionReadback.Data}
    (file : files x = some bytes) (rd : ActionReadback.unpack bytes = some y)
    (ok : (submission p.jobs y).ok = true) {u : Fold} {q : Session}
    (verified : Verified (App.parse y.owner) y.challenges (ActionReadback.reference y) y.proof
      y.requests y.reads y.actions u q)
    (c : clears q p.jobs) :
    let r := execute qs table b eng cal
    let H := oracle (sample x)
    let pick := select cal p files
    let call := whole m (idleAt p.input.view) r
    let tag := result (idleAt p.input.view) r pick x
    DensePrefixRead.chunk y.proof 9296 18 ≠
      firstPayload p.jobs (App.parse y.owner) y.challenges (y.proof.take 9296) ∧
    tag ≠ .stopped ∧
    ((tag = .missed ∧ (r H).value = none ∧
      Clash (App.config (current p.input H)) H z (r H).log ∧
      (DenseFirstPopulation.differentCap p.jobs (DenseFirstAgreement.receiptOf verified) ∨
       DenseFirstPopulation.authentication p.jobs (DenseFirstAgreement.receiptOf verified) ∨
       DensePrefixEvents.selected p.jobs (App.parse y.owner) y.challenges y.proof)) ∨
     (∃ d, (r H).value = some d ∧ d.jobs = p.jobs ∧ d.base = p.input.view ∧
       d.select = fifth (cal p.code) ∧
       d.choose = DenseFirstCoverage.retained p.jobs p.input.view d.extra ∧
       ((tag = .selected ∧ (old call H ∨ DenseVisitFresh.success call H)) ∨
        (tag = .remainder ∧ ¬ old call H ∧ ¬ DenseVisitFresh.success call H ∧
          exception call H p.jobs (DenseFirstAgreement.receiptOf verified))))) := by
  intro r H pick call tag
  let idle := idleAt p.input.view
  have clear : clearing pick x := (registeredClear (cal := cal) (p := p) (raw := files) (x := x) file rd ok verified).mpr c
  have active : tag ≠ .stopped := fun no => (stopped_iff (idle := idle) (r := r)
    (pick := pick) (x := x)).mp no clear
  have eq : r = route p.input (clock b eng) (cal p.code) p.jobs := by
    unfold r execute
    rw [idx]
    all_goals rfl
  let receipt := DenseFirstAgreement.receiptOf verified
  have gap : clears receipt.session p.jobs := c
  refine ⟨originalFault receipt gap,active,?_⟩
  cases on : (r H).value with
  | none =>
    have miss : event idle r pick .missed x := missed_iff.mpr ⟨clear,on⟩
    left
    refine ⟨miss,rfl,?_,?_⟩
    · rw [eq] at miss ⊢
      exact (missedProbe cert miss).1
    · rcases earlierEvent (r := receipt) gap with cap | auth | qhit
      · exact Or.inl cap
      · exact Or.inr (Or.inl auth)
      · exact Or.inr (Or.inr (previous (r := receipt) (jobs := p.jobs) qhit))
  | some d =>
    have live : (r H).value ≠ none := by rw [on]; simp
    have routed := on
    rw [eq] at routed
    obtain ⟨_,jobs,view,sel,retained,_⟩ := routedFields routed
    right
    refine ⟨d,rfl,jobs,view,sel,retained,?_⟩
    by_cases charge : sample x ∈ paid m call
    · exact Or.inl ⟨(selected_iff (idle := idle) (r := r) (pick := pick) (x := x)).mpr
        ⟨clear,live,charge⟩,(paid_iff call _).mp charge⟩
    · exact Or.inr ⟨(remainder_iff (idle := idle) (r := r) (pick := pick) (x := x)).mpr
        ⟨clear,live,charge⟩,unpaid (r := receipt) gap charge⟩

theorem separateControl :
    let d := DenseLaneBounds.Dense67a.firstDecision
    d.tick = 7829 ∧ d.actual = .poll 1 ∧
    DenseParallelFifth.turn none d.menu = .worker (.poll 0) ∧
    DensePhysicalStream.agrees (fun _ _ => none) d = false :=
  DenseFirstAdaptive.tick7829

/-- The existing residual ledger has the actual product and standard
executions as fields. Clearing suffices for these three branches without
a claim about the reference, a sixth loss or a bound on a GKR root. -/
theorem ledgerEvent {jobs : Masks.Jobs} (q : Receipt) (c : clears q.session jobs)
    (rows : List DenseFoldResidual.Site) :
    DenseFoldResidual.LedgerEvent q.view q.external q.reference q.words q.calls q.reads
      q.actions q.session q.fold jobs rows := by
  obtain ⟨a,b,_,_,start,_,_,_,prod,_,_,_,steps⟩ := DenseProduct.execution q.verified.front
  refine ⟨a,b,start,prod,steps,?_⟩
  rcases earlierEvent (r := q) c with cap | auth | hit
  · exact Or.inr (Or.inr (Or.inl cap))
  · exact Or.inr (Or.inr (Or.inr (Or.inl auth)))
  · exact Or.inl (previous hit)

/-- Use the site's own checked rows, including when the CPU route went
missing. A remaining case cannot silently turn into a funded event. -/
theorem registeredResidual {p : Plan} {cal : Calendars}
    {raw : Population m → Option ActionReadback.Raw}
    (h : event idle r (select cal p raw) .missed x ∨
      event idle r (select cal p raw) .remainder x) :
    ∃ bytes y, ∃ q : Parsed (submission p.jobs y),
      raw x = some bytes ∧ ActionReadback.unpack bytes = some y ∧
      DenseFoldResidual.Classified q.sites ∧
      DenseFoldResidual.LedgerEvent (App.parse y.owner) y.challenges (ActionReadback.reference y)
        y.proof y.requests y.reads y.actions q.session q.finalFold p.jobs q.sites ∧
      DensePrefixRead.chunk y.proof 9296 18 ≠
        firstPayload p.jobs (App.parse y.owner) y.challenges (y.proof.take 9296) := by
  have clear : clearing (select cal p raw) x := by
    rcases h with off | rem
    · exact (missed_iff.mp off).1
    · exact (remainder_iff.mp rem).1
  have submitted := clear
  obtain ⟨_,_,hit,_⟩ := submitted
  obtain ⟨bytes,y,q,file,rd,_⟩ := observedAt hit
  have valid : clears q.session p.jobs :=
    (registeredClear (cal := cal) (p := p) (raw := raw) (x := x)
      file rd q.check.registration q.check.verified).mp clear
  let receipt := DenseFirstAgreement.receiptOf q.check.verified
  exact ⟨bytes,y,q,file,rd,q.check.classification,ledgerEvent receipt valid q.sites,
    originalFault receipt valid⟩

#print axioms ownerOK
#print axioms noPast
#print axioms firstStage
#print axioms guest
#print axioms coreScope
#print axioms firstBlock
#print axioms consume
#print axioms driftOf
#print axioms issueReads
#print axioms winnerRead
#print axioms drawWidth
#print axioms prefixRun
#print axioms delivery
#print axioms dispatch
#print axioms loggedDraw
#print axioms selectedDraw
#print axioms physicalWord
#print axioms physicalReads
#print axioms physicalRoute
#print axioms ignoresExtra
#print axioms atIndex
#print axioms releasePlan
#print axioms ticketIdentity
#print axioms observedAt
#print axioms sameClear
#print axioms registeredClear
#print axioms firstPayload_eq
#print axioms originalFault
#print axioms registeredFault
#print axioms routeSpec
#print axioms executionSpec
#print axioms causal
#print axioms routedFields
#print axioms liveOffer
#print axioms paidPrice
#print axioms paid_iff
#print axioms earlierEvent
#print axioms previous
#print axioms shared
#print axioms onPrefix
#print axioms unpaid
#print axioms disjoint
#print axioms stopped_iff
#print axioms missed_iff
#print axioms selected_iff
#print axioms remainder_iff
#print axioms previouslyFunded
#print axioms missedProbe
#print axioms remainderFields
#print axioms wasRemaining
#print axioms reduced
#print axioms partition
#print axioms oneCharge
#print axioms withLedger
#print axioms off_iff
#print axioms reviewFalse
#print axioms fromRelease
#print axioms observation
#print axioms separateControl
#print axioms ledgerEvent
#print axioms registeredResidual

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstSelection
end
