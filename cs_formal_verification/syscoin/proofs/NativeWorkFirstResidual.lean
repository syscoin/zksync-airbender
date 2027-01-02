import NativeWorkFirstSelection
import NativeWorkFirstAdaptive
import NativeWorkFirstChronology
import NativeWorkFirstJoint
import NativeWorkFirstCoverage
import NativeWorkFirstAdmission
import NativeWorkFirstAgreement
import NativeWorkFirstCached
import NativeWorkFirstExternal
import NativeWorkAppDenseSpill
import NativeWorkAppDenseCallerCharge
import NativeWorkAppDenseCausalSchedule
import NativeWorkAppDenseFirstPopulation
import NativeWorkAppDenseLinks
import NativeWorkAppDensePrefixRead
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseDispatch
import NativeWorkAppDensePhysicalPrefix
import NativeWorkAppDenseMixChoice
import NativeWorkAppDenseWorkerOffer
import NativeWorkAppDenseVisitLabels
import NativeWorkAppDenseVisitFresh
import NativeWorkAppDenseVisitChain
import NativeWorkAppDenseEightKeys
import NativeWorkAppDenseJournal
import NativeWorkAppDenseDomain
import NativeWorkAppDenseDriver
import NativeWorkAppDenseMix
import NativeWorkAppDenseDispatcher
import NativeWorkAppDenseFoldResidual
import NativeWorkAppDenseKeptTransfer
import NativeWorkAppDensePhysicalStream
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseLaneBounds
import NativeWorkMemoryAttribution
import NativeWorkMemoryOccurrence
import NativeWorkMemoryReservation
import NativeWorkWorkerEvents
import NativeWorkWorkerProgress
import NativeWorkRecordedRun
import NativeWorkRecordedPackets
import NativeWorkObservedSequence
import NativeWorkProbePacket
import NativeWorkAppWorkers
import NativeWorkActionReadback
import NativeWorkSourceReadback
import NativeWorkSubmissionBinding
import NativeWorkDispatchRecord
import NativeWorkFixedExecution
import NativeWorkGuestPublication

/-!
FF09 v33. Source pin 849000e6aa2cfeea783efa1341db2192197ca420.
Lean 4.35.0. The sample is always the original family/table pair.

A captured two-worker block is a comparator, never an oracle program.
The comparison ends at the number of issues, before verification.
The live registered route takes the place of one archived offer in
the price. An external-word difference can change the test itself.
No probability estimate is made for copying a concrete trace onto an
ideal table. The worker envelope and the memory tail are separate.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4200000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstResidual

open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open Blocks (Request)
open Blocks.WorkView (Seen Visible)
open CPU.Bridge.Sequence
open CPU.Bridge.Worker (Config)
open CPU.Bridge.Worker.Events (Schedule initial boundary settle)
open CPU.Bridge.Worker.RecordedRun (Input feed onlyIssues packetInput)
open DenseDispatch (Oracle concrete)
open DenseDomain (oracle)
open DenseJournal (Call)
open DenseVisitLabels (Offer)
open DenseFirstChronology (Source clearing)
open DenseFirstJoint (Population chance sample)
open DenseFirstPopulation (Receipt label)
open DenseKeptTransfer (clears)
open DenseFirstExternal (Commitment)
open DenseFirstAdaptive (Route Spec whole idleAt address)
open DenseFirstSelection (Certified current Clash Drift included Calendars)
open MemoryOccurrence (Block)
open BudgetProjection (Evidence)
open GuestPublication (Command)
open DenseFirstAdmission (JobTable Opening)
open DenseFirstCoverage (History Recipe)
open DenseCausalSchedule.Budget (Registry compile)
open DenseCallerCharge.Admission (overrun spill overflow)
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open Finset
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Fintype.card
attribute [local irreducible] DenseWhir.replay DenseWhir.front DenseWhir.registered
attribute [local irreducible] DenseMix.run DenseDepot.build DenseSerialFFT.columns DenseLaunch.gkr
attribute [local irreducible] DenseOutside.run DenseContest.search DenseJournal.search
attribute [local irreducible] DenseFirstSelection.paid DenseSpill.Window.rare
attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite

variable {m : Nat} {U B K A : Type}

/-! ## The same oracle, at the issued prefix -/
section Replay
open DenseFirstAdaptive (run readAt)
variable {a : Commitment} {s : Schedule} {z : Block}

def correct (H : Oracle) (v : Seen Request) :=
  ∀ k n, (k,Visible.word n) ∈ v → (H (address k) 0).toNat = n

theorem reads (c : Config Request) (s : Schedule) (H : Oracle) (t : Nat) (v : Seen Request)
    (h : correct H v) : correct H (run c s t v H).value := by
  induction t generalizing v with
  | zero => exact h
  | succ t ih =>
    rw [run]
    cases CPU.Bridge.Worker.Events.next c s v with
    | none => exact h
    | some pair =>
      obtain ⟨j,d⟩ := pair
      cases d with
      | probe =>
        apply ih ((j,.word (H (address j) 0).toNat)::v)
        intro k n mem
        rcases List.mem_cons.mp mem with eq | prev
        · obtain ⟨rfl,raw⟩ := Prod.mk.inj eq
          exact (Visible.word.inj raw).symm
        · exact h k n prev
      | full =>
        intro k n mem
        change (k,Visible.word n) ∈ (j,Visible.memory (DenseFirstAdaptive.result
          (DenseFirstAdaptive.collect j H).value))::v at mem
        rcases List.mem_cons.mp mem with eq | prev
        · cases (Prod.mk.inj eq).2
        · exact h k n prev

theorem playReads (c : Config Request) (s : Schedule) (f : Blocks.Table m) (t : Nat) :
    correct (oracle f)
      (Blocks.WorkView.play (CPU.Bridge.Worker.Events.next c s) (readAt f) t []) := by
  rw [← DenseFirstAdaptive.runPlay]
  exact reads c s _ t [] (by intro k n h; cases h)

/-- Every cut of the interpreter keeps its ordered log, including
repeated reads, failed tests, and a terminal full memory read. -/
theorem prefixLog (c : Config Request) (s : Schedule) (H : Oracle) (n t : Nat)
    (v : Seen Request) :
    ∃ tail, (run c s (n+t) v H).log = (run c s n v H).log ++ tail := by
  induction n generalizing v with
  | zero => exact ⟨(run c s (0+t) v H).log,rfl⟩
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases CPU.Bridge.Worker.Events.next c s v with
    | none => exact ⟨[],rfl⟩
    | some pair =>
      obtain ⟨k,d⟩ := pair
      cases d with
      | full => exact ⟨[],(List.append_nil _).symm⟩
      | probe =>
        let next := (k,Visible.word (H (address k) 0).toNat)::v
        obtain ⟨tail,eq⟩ := ih next
        exact ⟨tail,congrArg
          (List.cons (DenseDriver.Exposure.partialWord (address k) (H (address k) 0))) eq⟩

theorem feed_mem (c : Config Request) (xs : List Input) (v : Seen Request) (w n u : Nat)
    (h : (c.header.key n,Visible.word u) ∈ v ∨ Input.issue w n u ∈ xs) :
    (c.header.key n,Visible.word u) ∈ feed c v xs := by
  induction xs generalizing v with
  | nil => exact h.resolve_right (by simp)
  | cons a xs ih =>
    rw [feed]
    apply ih
    rcases h with prev | mem
    · left
      cases a with
      | quiet => exact prev
      | issue => exact List.mem_cons_of_mem _ prev
    · rcases List.mem_cons.mp mem with eq | later
      · subst a
        exact Or.inl List.mem_cons_self
      · exact Or.inr later

theorem noDrift {c : Config Request} {xs : List Input} {H : Oracle}
    (order : onlyIssues xs = z.ps.map packetInput) (good : correct H (feed c [] xs)) :
    ¬ Drift c H z := by
  rintro ⟨p,mem,ne⟩
  have hit : packetInput p ∈ onlyIssues xs := by
    rw [order]
    exact List.mem_map.mpr ⟨p,mem,rfl⟩
  have seen := feed_mem c xs [] p.index p.value p.raw.toNat (Or.inr (List.mem_filter.mp hit).1)
  exact ne (BitVec.eq_of_toNat_eq (good _ _ seen))

def agreesAt (a : Commitment) (s : Schedule) (z : Block) (f : Blocks.Table m) :=
  let c := App.config (current a (oracle f))
  ∃ xs, Observed.scan z.sid z.base 1 [] z.ops = some xs ∧
    Blocks.WorkView.play (CPU.Bridge.Worker.Events.next c s) (readAt f)
      (onlyIssues xs).length [] = feed c [] xs

theorem agrees_noDrift {f : Blocks.Table m} (h : agreesAt a s z f) :
    ¬ Drift (App.config (current a (oracle f))) (oracle f) z := by
  obtain ⟨xs,scan,eq⟩ := h
  have ok := playReads (App.config (current a (oracle f))) s f (onlyIssues xs).length
  rw [eq] at ok
  exact noDrift (Observed.projection scan).balance.1 ok

/-- Missing evidence is precisely an ordered same-table replay at the
issue count. No equivalence of final external vectors is required. -/
theorem prefix_iff (cert : Certified a s z) (f : Blocks.Table m)
    (cal : DenseDispatcher.Calendar) (jobs : Masks.Jobs) :
    let H := oracle f
    let c := App.config (current a H)
    let log := (DenseFirstSelection.route a s cal jobs H).log
    (agreesAt a s z f ↔ ¬ Clash c H z log) ∧ (Clash c H z log ↔ Drift c H z) := by
  intro H c log
  have back : ¬ Clash c H z log → agreesAt a s z f := by
    intro clean
    obtain ⟨xs,q,scan,turn,ran,len,_⟩ := DenseFirstSelection.prefixRun cert (current a H)
    have order : onlyIssues xs = z.ps.map packetInput := (Observed.projection scan).balance.1
    have start : boundary c s [] = some (settle c s (initial c)) := rfl
    have fuel : (onlyIssues xs).length ≤ c.fuel + 1 := by
      change (onlyIssues xs).length ≤ c.size * c.cap at len
      unfold Config.fuel
      omega
    obtain ⟨tail,eq⟩ := Nat.exists_eq_add_of_le fuel
    obtain ⟨_,splitLog⟩ := prefixLog c s H (onlyIssues xs).length tail []
    rw [← eq] at splitLog
    have part : included (run c s ((onlyIssues xs).length + 0) [] H).log log := by
      have full : included (run c s (c.fuel+1) [] H).log log := by
        unfold log DenseFirstSelection.route
        rw [DenseFirstAdaptive.admitted,ite_eq_left cert.valid,DenseFirstAdaptive.ownerLog]
        exact fun _ mem => List.mem_cons_of_mem _ mem
      intro item mem
      apply full
      rw [splitLog]
      exact List.mem_append.mpr (.inl mem)
    have same := (DenseFirstSelection.consume c s H 0 (q := initial c) (xs := xs)
      turn ran start (DenseFirstSelection.issueReads order clean) part).1
    refine ⟨xs,scan,?_⟩
    rw [← DenseFirstAdaptive.runPlay]
    exact same
  have forward : agreesAt a s z f → ¬ Clash c H z log :=
    fun h d => agrees_noDrift h (DenseFirstSelection.driftOf d)
  exact ⟨⟨forward,back⟩,DenseFirstSelection.driftOf,
    fun d => Classical.byContradiction fun neg => agrees_noDrift (back neg) d⟩

def capture (c : Config Request) (ps : List ProbePacket.Packet) :=
  ps.map fun p => DenseDriver.Exposure.partialWord (address (c.header.key p.value)) p.raw

/-- Reproduce the occurrence list in order. A quiet input changes the
machine but adds no read. Each issue adds one cell, even on reuse. -/
theorem issueLog (c : Config Request) (s : Schedule) (H : Oracle)
    {q r : CPU.Bridge.Worker.Events.Machine} {xs : List Input}
    {v : Seen Request} {ps : List ProbePacket.Packet}
    (turn : DenseFirstExternal.follows s q.history xs = true)
    (ok : CPU.Bridge.Worker.RecordedRun.run c q.history.length q xs = some r)
    (past : boundary c s v = some (settle c s q))
    (order : onlyIssues xs = ps.map packetInput)
    (good : correct H (feed c v xs)) :
    (run c s ps.length v H).log = capture c ps := by
  induction xs generalizing q v ps with
  | nil =>
    have empty : ps = [] := List.map_eq_nil_iff.mp order.symm
    subst ps
    rfl
  | cons a xs ih =>
    rw [DenseFirstExternal.follows,Bool.and_eq_true,decide_eq_true_eq] at turn
    simp only [CPU.Bridge.Worker.RecordedRun.run,Option.bind_eq_bind,
      Option.bind_eq_some_iff] at ok
    obtain ⟨z,st,sub⟩ := ok
    have e := CPU.Bridge.Worker.RecordedRun.extends_history c st
    have len : z.history.length = q.history.length + 1 := by rw [e,List.length_cons]
    obtain ⟨bdy,ask⟩ := CPU.Bridge.Worker.RecordedRun.advance c turn.1 st past
    have step {tail : List ProbePacket.Packet} (atTail : onlyIssues xs = tail.map packetInput) :
        (run c s tail.length (a.feed c v) H).log = capture c tail :=
      ih (q := z) (v := a.feed c v) (ps := tail) (by rw [e]; exact turn.2)
        (by rw [len]; exact sub) bdy atTail good
    cases a with
    | quiet => exact step order
    | issue w n u =>
      change Input.issue w n u :: onlyIssues xs = ps.map packetInput at order
      cases ps with
      | nil => contradiction
      | cons p ps =>
        rw [List.map_cons,List.cons.injEq] at order
        have pair : Input.issue w n u = Input.issue p.index p.value p.raw.toNat := order.1
        obtain ⟨_,nonce,word⟩ := Input.issue.inj pair
        have seen := feed_mem c (.issue w n u :: xs) v w n u (Or.inr List.mem_cons_self)
        have raw : H (address (c.header.key n)) 0 = p.raw :=
          BitVec.eq_of_toNat_eq ((good _ _ seen).trans word)
        have rest := step order.2
        change (run c s ps.length ((c.header.key n,.word u)::v) H).log = capture c ps at rest
        rw [List.length_cons,DenseFirstAdaptive.issued c s (ask w n u rfl) ps.length H]
        change DenseDriver.Exposure.partialWord (address (c.header.key n))
            (H (address (c.header.key n)) 0) ::
          (run c s ps.length
            ((c.header.key n,.word (H (address (c.header.key n)) 0).toNat)::v) H).log =
            DenseDriver.Exposure.partialWord (address (c.header.key p.value)) p.raw :: capture c ps
        rw [raw,← word,rest,nonce]

/-- An operational check at the actual chosen cut. Equivalently the
packet list is the output of the policy run up to this count. For the
reverse implication use the generated log's answer invariant alone. -/
theorem generated_iff (cert : Certified a s z) (f : Blocks.Table m)
    (cal : DenseDispatcher.Calendar) (jobs : Masks.Jobs) :
    let H := oracle f
    let c := App.config (current a H)
    let cut := run c s z.ps.length [] H
    (agreesAt a s z f ↔ cut.log = capture c z.ps) ∧
    (agreesAt a s z f → DenseFirstExternal.chosen c s cut.value = some z.job.winner.toNat) := by
  intro H c cut
  obtain ⟨xs,q,scan,turn,ran,_,check⟩ := DenseFirstSelection.prefixRun cert (current a H)
  have order : onlyIssues xs = z.ps.map packetInput := (Observed.projection scan).balance.1
  have start : boundary c s [] = some (settle c s (initial c)) := rfl
  have value (same : agreesAt a s z f) : cut.value = feed c [] xs := by
    obtain ⟨ys,read,eq⟩ := same
    have ident := Option.some.inj (read.symm.trans scan)
    subst ys
    rw [order,List.length_map,← DenseFirstAdaptive.runPlay] at eq
    exact eq
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro same
    have good : correct H cut.value := reads c s H z.ps.length [] (by intro k n h; cases h)
    rw [value same] at good
    exact issueLog c s H (q := initial c) (xs := xs) turn ran start order good
  · intro eq
    have fits : DenseDriver.Fits H cut.log :=
      (DenseFirstAdaptive.runSpec c s m z.ps.length []).ok.fits H
    rw [eq,capture] at fits
    have clean : ¬ Drift c H z := by
      rintro ⟨p,mem,ne⟩
      exact ne (fits (.partialWord (address (c.header.key p.value)) p.raw)
        (List.mem_map.mpr ⟨p,mem,rfl⟩))
    exact (prefix_iff cert f cal jobs).1.mpr
      (fun clash => clean (DenseFirstSelection.driftOf clash))
  · intro same
    obtain ⟨state,_,join⟩ := DenseFirstExternal.replay_prefix c s
      (q := initial c) (xs := xs) turn ran start
    have win : CPU.Bridge.Worker.Events.demand c s q = .check z.job.winner.toNat := by
      unfold CPU.Bridge.Worker.Events.demand at check ⊢
      rw [join]
      exact check
    rw [value same,DenseFirstExternal.chosen,state]
    simp only [Option.bind_eq_bind,Option.bind,win]

theorem prefixDispatch (cert : Certified a s z) (f : Blocks.Table m)
    (cal : DenseDispatcher.Calendar) (jobs : Masks.Jobs) (replay : agreesAt a s z f) :
    let H := oracle f
    ¬ Clash (App.config (current a H)) H z (DenseFirstSelection.route a s cal jobs H).log ∧
      ∃ d, (DenseFirstSelection.route a s cal jobs H).value = some d ∧
        d.extra = DenseFirstSelection.draw (current a H) z.job.winner H := by
  intro H
  have clean := (prefix_iff cert f cal jobs).1.mp replay
  exact ⟨clean,_,DenseFirstSelection.loggedDraw cert cal jobs H clean,rfl⟩

end Replay


/-! ## Derive the single occupied slot from the archive -/

def book (qs : List (Command U)) (scope : Nat) (table : JobTable) :=
  DenseFirstAdmission.plan qs scope (DenseFirstAdmission.register table)

def count (qs : List (Command U)) (scope : Nat) (table : JobTable) :=
  DenseFirstAdmission.volume qs scope (DenseFirstAdmission.register table)

/-- The program never invokes a named sender in a retained opening.
Retain the old codebook for every other command. -/
def calendars (cal : Calendars) (g : Registry) : Registry :=
  ⟨fun i => DenseCausalSchedule.ofCalendar (cal i),g.send⟩

def input (o : Opening) (w : Recipe) : DenseFirstSelection.Plan :=
  ⟨⟨o.owner,o.witness⟩,w.fields.jobs,o.scheduler⟩

def snapshot (g : Registry) (w : Recipe) :=
  DenseFirstCoverage.execute (compile g) w

structure Slot (qs : List (Command U)) (scope : Nat) (table : JobTable)
    (o : Opening) (w : Recipe) : Prop where
  valid : DenseFirstAdmission.preflight qs scope table = true
  number : count qs scope table = 1
  read : o.read = some w
  index : DenseFirstSelection.register qs scope table = some (input o w)
  menu : ∀ g : Registry, DenseFirstCoverage.declared (compile g) (book qs scope table) =
    [snapshot g w]

theorem uniqueRow {α : Type} {v : α} {xs : List α} (mem : v ∈ xs) (n : xs.length = 1) :
    xs = [v] := by
  cases xs with
  | nil => contradiction
  | cons a ys =>
    have z : ys = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at n; omega)
    subst ys
    rw [List.mem_singleton] at mem
    rw [mem]

section Registration
open DenseFirstAdmission (jobBook orderAt standaloneKey)
variable {qs : List (Command U)} {scope : Nat} {table : JobTable}
  {o : Opening} {w : Recipe} {st : DenseFirstAdmission.Stage} {ss : List DenseFirstAdmission.Stage}

/-- None of the arguments to this test needs an oracle, a return
or a winning ticket. In particular the one-slot count is derived. -/
theorem fromArchive {i : Nat}
    (ord : orderAt qs scope table = some (st :: ss))
    (shape : DenseFirstAdmission.admitted (jobBook (st :: ss)).work = true)
    (size : (jobBook (st :: ss)).choices.length = 1)
    (cell : (st.cached ++ st.replay)[i]? = some (standaloneKey,some o))
    (rd : o.read = some w) : Slot qs scope table o w := by
  obtain ⟨j,idx,atJ⟩ := (DenseFirstAdmission.order_iff ..).mp ord
  have pos := (SubmissionBinding.index_iff ..).mp idx
  obtain ⟨_,atQ,sc⟩ := (SubmissionBinding.positions_iff qs scope j).mp
    (by rw [pos]; exact List.mem_cons_self)
  have atBook := DenseFirstAdmission.book_at (DenseFirstAdmission.registered_at atJ)
  have entry := (DenseFirstAdmission.job_cell st ss (some o)).mpr ⟨i,cell⟩
  have first := uniqueRow entry size
  have volume : count qs scope table = 1 := by
    have present : w ∈ DenseFirstAdmission.recipes (jobBook (st :: ss)).choices :=
      List.mem_filterMap.mpr ⟨some o,entry,rd⟩
    obtain ⟨_,lt,_⟩ := List.mem_iff_getElem.mp present
    have total := DenseFirstAdmission.cells_count (jobBook (st :: ss)).choices
    rw [count,DenseFirstAdmission.single_volume idx,atBook,DenseFirstAdmission.Book.mass,
      ← DenseFirstAdmission.job_count,size,Nat.one_mul]
    omega
  refine ⟨?_,volume,rd,?_,?_⟩
  · rw [DenseFirstAdmission.preflight,pos]
    rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨Nat.le_refl 1,?_⟩
    intro k hk
    rw [List.mem_singleton.mp hk,atBook]
    exact shape
  · obtain ⟨n,_,fields⟩ := (DenseFirstAdmission.opening_iff o w).mp rd
    have jobs : o.jobs n = w.fields.jobs := congrArg DenseFirstCoverage.Fields.jobs fields
    have pos0 : ((jobBook (st :: ss)).choices[0]?).join = some o := by
      rw [first]
      all_goals rfl
    simp only [DenseFirstSelection.register,ord,Option.bind_eq_bind,Option.bind,pos0,
      DenseFirstSelection.prepare,dite_eq_left n,jobs]
    all_goals rfl
  · intro g
    have check := DenseFirstAdmission.job_registered atQ sc atJ cell rd
    apply uniqueRow (DenseFirstCoverage.checked_mem (compile g) _ _ w check)
    exact (DenseFirstAdmission.declared_count (compile g) qs scope
      (DenseFirstAdmission.register table)).trans volume

/-- The same input can also be located in the checked dispatch. This is
a deterministic identification of a fixed table, not a way to select an
archive after viewing a sample. -/
theorem fromReaders [DecidableEq U]
    {bits : Nat} {bad : Adapter.Reader} {reg : SourceReadback.Log}
    {b : FixedExecution.Bound U} {eng : FixedExecution.Engine B K Word}
    {ev : Evidence Word} {src : SubmissionBinding.Source} {row : SubmissionBinding.Row U Word}
    {snaps : List DispatchRecord.Snapshot} {f : MemoryAttribution.Files}
    {t : MemoryAttribution.Trace} {active : MemoryReservation.Active}
    {raw : MemoryOccurrence.Bundle} {out : MemoryOccurrence.Output}
    (cert : SourceReadback.Certificate bits bad reg qs b eng ev src row)
    (snap : DispatchRecord.check b eng (Chronology.seen ev.journal) row.observed.frames snaps = true)
    (ord : MemoryAttribution.resolve f qs b.app.scope table row.ticket = some o)
    (joined : MemoryAttribution.join b eng ev.journal f = some (t,active))
    (ok : MemoryOccurrence.check bits bad reg qs b eng ev src raw = some out)
    (head : DenseFirstExternal.headCheck b eng [] (DenseFirstSelection.owner f.src) raw out = true) :
    ∃ (w : Recipe) (z : Block) (zs : List Block),
      Slot qs b.app.scope table o w ∧ out.blocks = z :: zs ∧
      z.job.winner = t.report.winner ∧ z.job.reduced = w.fields.extra ∧
      Certified (input o w).input (DenseFirstSelection.clock b eng) z := by
  obtain ⟨w,j,_,st,ss,_,_,idx,_,atJ,cell,size,_,_,rd,_,ext,_⟩ :=
    DenseFirstSelection.releasePlan cert snap ord joined
  have atStage : orderAt qs b.app.scope table = some (st :: ss) :=
    (DenseFirstAdmission.order_iff ..).mpr ⟨j,idx,atJ⟩
  obtain ⟨_,_,_,_,_,atOther,_,_,sync,_,own,wit,_⟩ := MemoryAttribution.resolved ord
  have same := Option.some.inj (atOther.symm.trans atStage)
  rw [same] at sync
  obtain ⟨paid,hit,_⟩ := SourceReadback.recorded_cpu cert.source
  have admitted := DenseFirstAdmission.admitted_match (b := jobBook (st :: ss)) paid hit
    (decide_eq_true sync)
  obtain ⟨z,zs,blocks,nonce,red,valid⟩ := DenseFirstSelection.ticketIdentity cert ord joined ok head
  have identity : (input o w).input = DenseFirstSelection.owner f.src := by
    change (⟨o.owner,o.witness⟩ : Commitment) = _
    rw [own,wit]
    all_goals rfl
  rw [← identity] at valid
  exact ⟨w,z,zs,fromArchive atStage admitted size cell rd,blocks,nonce,
    red.trans ext.symm,valid⟩

end Registration

/-- A direct caller with the same raw data is represented exactly
when the retained offer's external field agrees. No completion needed. -/
theorem represented_iff {m : Nat} {H : Oracle} {a b : Source}
    (j : b.jobs = a.jobs) (v : b.base = a.base) (s : b.select = a.select)
    (l : a.choose = DenseFirstCoverage.retained a.jobs a.base a.extra)
    (r : b.choose = DenseFirstCoverage.retained b.jobs b.base b.extra) :
    DenseFirstCoverage.represented [b] m H a ↔ b.extra = a.extra := by
  have proj (d : Source)
      (h : d.choose = DenseFirstCoverage.retained d.jobs d.base d.extra) :
      (d.caller m H).value.external = d.extra := by
    rw [DenseFirstChronology.Source.caller,h]
    all_goals rfl
  constructor
  · rintro ⟨c,hc,_,hit⟩
    have cb := List.mem_singleton.mp hc
    subst c
    exact (proj b r).symm.trans ((congrArg DenseVisitLabels.Offer.external hit).trans (proj a l))
  · intro extra
    refine ⟨b,List.mem_cons_self,j,?_⟩
    rw [DenseFirstChronology.Source.caller,DenseFirstChronology.Source.caller,l,r,j,v,s,extra]

variable {qs : List (Command U)} {table : JobTable} {o : Opening} {w : Recipe}
  {b : FixedExecution.Bound U} {eng : FixedExecution.Engine B K Word}
  {cal : Calendars} {g : Registry} {x : Population m}

theorem live_eq (slot : Slot qs b.app.scope table o w) (eng : FixedExecution.Engine B K Word)
    (cal : Calendars) :
    DenseFirstSelection.execute qs table b eng cal =
      DenseFirstSelection.choose b eng cal (input o w) := by
  rw [DenseFirstSelection.execute,slot.index]

theorem seen_iff (slot : Slot qs b.app.scope table o w) (g : Registry) {d : Source}
    (live : (DenseFirstSelection.execute qs table b eng cal (oracle (sample x))).value = some d) :
    let prog := compile (calendars cal g)
    DenseFirstCoverage.seen (DenseFirstCoverage.declared prog (book qs b.app.scope table)) x d ↔
      w.fields.extra = d.extra := by
  intro prog
  rw [DenseFirstCoverage.seen,slot.menu (calendars cal g)]
  rw [live_eq (b := b) slot eng cal] at live
  change (DenseFirstSelection.route (input o w).input (DenseFirstSelection.clock b eng)
    (cal o.scheduler) w.fields.jobs (oracle (sample x))).value = some d at live
  obtain ⟨_,jobs,view,sel,ret,_⟩ := DenseFirstSelection.routedFields live
  obtain ⟨_,_,fields⟩ := (DenseFirstAdmission.opening_iff o w).mp slot.read
  have base : (input o w).input.view = w.fields.base :=
    congrArg DenseFirstCoverage.Fields.base fields
  have code : o.scheduler = w.fields.scheduler :=
    congrArg DenseFirstCoverage.Fields.scheduler fields
  have unnamed : w.fields.sender = none := (congrArg DenseFirstCoverage.Fields.sender fields).symm
  let a := snapshot (calendars cal g) w
  have chosen : a.choose = DenseFirstCoverage.retained a.jobs a.base a.extra := by
    simp only [a,snapshot,DenseFirstCoverage.execute,unnamed]
  have sched : a.select = d.select := by
    rw [sel,code]
    exact DenseCausalSchedule.calendar_eq (cal w.fields.scheduler)
  have pick : d.choose = DenseFirstCoverage.retained d.jobs d.base d.extra := by
    rw [jobs,view]
    exact ret
  exact represented_iff (a := d) (b := a) jobs.symm (view.trans base).symm sched pick chosen


/-! ## Reconciliation with the two preflight terms

Keep the original outcome in payload. The request bit only controls
attachment of work. The receipt reader runs independently, even in the
absence of a request. No stamp is manufactured. All list positions and
the original focus survive the projection. -/
structure Row (A : Type) where
  payload : A
  stamp : Option DenseFirstCoverage.Stamp
  requested : Bool
  file : Option ActionReadback.Raw

structure Logbook (A : Type) where
  rows : List (Row A)
  focus : Option Nat

abbrev Records (m : Nat) (A : Type) := Population m → Logbook A

def readRow (cal : Calendars) (p : DenseFirstSelection.Plan) (y : Row A) :
    DenseFirstChronology.Selection m :=
  DenseFirstSelection.select cal p (fun _ => y.file)

def attach (cal : Calendars) (p : DenseFirstSelection.Plan) (r : Route)
    (x : Population m) (y : Row A) : DenseFirstCoverage.Attempt (Row A) :=
  ⟨y,y.stamp,
    if y.requested then (r (oracle (sample x))).value.map DenseFirstCoverage.Invocation.direct
    else none,
    (readRow cal p y x).map Prod.snd⟩

def project (cal : Calendars) (p : DenseFirstSelection.Plan) (r : Route)
    (h : Records m A) : History m (Row A) := fun x =>
  ⟨(h x).rows.map (attach cal p r x),(h x).focus⟩

theorem census (cal : Calendars) (p : DenseFirstSelection.Plan) (r : Route)
    (h : Records m A) (x : Population m) :
    let output := project cal p r h x
    output.rows.map DenseFirstCoverage.Attempt.payload = (h x).rows ∧
    output.focus = (h x).focus ∧
    ∀ i : Nat, output.rows[i]? = (h x).rows[i]?.map (attach cal p r x) := by
  intro output
  refine ⟨?_,rfl,?_⟩
  · change ((h x).rows.map (attach cal p r x)).map DenseFirstCoverage.Attempt.payload = _
    rw [List.map_map]
    exact List.map_id _
  · intro i
    change ((h x).rows.map (attach cal p r x))[i]? = _
    rw [List.getElem?_map]

theorem actualRow {p : DenseFirstSelection.Plan} {r : Route} {y : Row A}
    {i : DenseFirstCoverage.Invocation} {q : Receipt}
    (work : (attach cal p r x y).work = some i)
    (receipt : (attach cal p r x y).receipt = some q) :
    y.requested = true ∧ ∃ d v, (r (oracle (sample x))).value = some d ∧
      i = .direct d ∧ readRow cal p y x = some (v,q) ∧ v.jobs = p.jobs := by
  unfold attach at work receipt
  change (if y.requested then (r (oracle (sample x))).value.map
    DenseFirstCoverage.Invocation.direct else none) = some i at work
  rw [Option.ite_none_right_eq_some] at work
  obtain ⟨yes,out⟩ := work
  obtain ⟨d,on,eq⟩ := Option.map_eq_some_iff.mp out
  obtain ⟨⟨v,z⟩,hit,hz⟩ := Option.map_eq_some_iff.mp receipt
  change z = q at hz
  subst z
  obtain ⟨_,_,_,_,_,_,jobs,_⟩ := DenseFirstSelection.observedAt (p := p) (cal := cal)
      (raw := fun _ => y.file) (x := x) hit
  exact ⟨yes,d,v,on,eq.symm,hit,jobs⟩

def observed (cal : Calendars) (p : DenseFirstSelection.Plan) (h : Records m A)
    (x : Population m) :=
  ∃ y ∈ (h x).rows, clearing (readRow cal p y) x

def requested (cal : Calendars) (p : DenseFirstSelection.Plan) (h : Records m A)
    (x : Population m) :=
  ∃ y ∈ (h x).rows, y.requested = true ∧ clearing (readRow cal p y) x

theorem actualJobs (slot : Slot qs b.app.scope table o w) {d : Source}
    (on : (DenseFirstSelection.execute qs table b eng cal (oracle (sample x))).value = some d) :
    d.jobs = (input o w).jobs := by
  rw [live_eq (b := b) slot eng cal] at on
  unfold DenseFirstSelection.choose at on
  exact (DenseFirstSelection.routedFields on).2.1

/-- Same predicate and same denominator as DenseSpill.preflight.
No Boolean test for a successful overall attempt appears here. -/
theorem anywhere_iff (slot : Slot qs b.app.scope table o w) (h : Records m A)
    (eng : FixedExecution.Engine B K Word) (cal : Calendars) (x : Population m) :
    let p := input o w
    let r := DenseFirstSelection.execute qs table b eng cal
    DenseCausalSchedule.Budget.anywhere (project cal p r h) x ↔
      requested cal p h x ∧ ∃ d, (r (oracle (sample x))).value = some d := by
  intro p r
  constructor
  · rintro ⟨j,a,i,q,atJ,work,receipt,c⟩
    rw [(census cal p r h x).2.2 j] at atJ
    obtain ⟨y,mem,eq⟩ := Option.map_eq_some_iff.mp atJ
    subst a
    obtain ⟨yes,d,v,on,eq,hit,jobs⟩ := actualRow work receipt
    subst i
    change clears q.session d.jobs at c
    have dj := actualJobs (b := b) (eng := eng) (cal := cal) (x := x) slot on
    refine ⟨⟨y,List.mem_of_getElem? mem,yes,v,q,hit,?_⟩,d,on⟩
    rw [jobs,← dj]
    exact c
  · rintro ⟨⟨y,mem,yes,v,q,hit,c⟩,d,on⟩
    obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,_,_,_,_,_,jobs,_⟩ := DenseFirstSelection.observedAt (p := p) (cal := cal)
      (raw := fun _ => y.file) (x := x) hit
    have dj := actualJobs (b := b) (eng := eng) (cal := cal) (x := x) slot on
    refine ⟨j,attach cal p r x y,.direct d,q,?_,?_,?_,?_⟩
    · rw [(census cal p r h x).2.2 j,atJ,Option.map_some]
    · simp only [attach,yes,ite_true,on,Option.map_some]
    · simp only [attach,hit,Option.map_some]
    · change clears q.session d.jobs
      rw [dj,← jobs]
      exact c

def legacy (m : Nat) (g : Registry) (mix : DenseMix.Policy m) (n : Nat)
    (p : DenseFirstCoverage.Plan U) :=
  DenseFirstChronology.combined m (DenseFirstCoverage.declared (compile g) p) ∪
    spill g mix n p (overflow (DenseSpill.threshold p n))

def left (g : Registry) (mix : DenseMix.Policy m) (n : Nat)
    (p : DenseFirstCoverage.Plan U) (h : History m A) (x : Population m) :=
  sample x ∉ legacy m g mix n p ∧ DenseFirstCoverage.anyMiss (compile g) p h x

def other (g : Registry) (mix : DenseMix.Policy m) (n : Nat)
    (p : DenseFirstCoverage.Plan U) (h : History m A) (x : Population m) :=
  sample x ∉ legacy m g mix n p ∧ ¬ DenseFirstCoverage.anyMiss (compile g) p h x ∧
    DenseFirstCoverage.anyOther (compile g) p h x

/-- For an arbitrary history, leaving the old union and clearing is
exactly the disjoint pair of exceptional terms, not just an upper bound. -/
theorem preflight_iff (g : Registry) (mix : DenseMix.Policy m) (n : Nat)
    (p : DenseFirstCoverage.Plan U) (h : History m A) (x : Population m) :
    left g mix n p h x ∨ other g mix n p h x ↔
      sample x ∉ legacy m g mix n p ∧ DenseCausalSchedule.Budget.anywhere h x := by
  let prog := compile g
  let xs := DenseFirstCoverage.declared prog p
  rw [DenseCausalSchedule.Budget.anywhere_eq prog h]
  constructor
  · rintro (⟨off,a,mem,i,q,work,receipt,c,_⟩ | ⟨off,_,a,mem,i,q,work,receipt,c,_⟩)
    · exact ⟨off,a,((DenseFirstCoverage.mem_unassigned ..).mp mem).1,
        i,q,work,receipt,c,trivial⟩
    · exact ⟨off,a,mem,i,q,work,receipt,c,trivial⟩
  · rintro ⟨off,a,mem,i,q,work,receipt,c,_⟩
    by_cases miss : DenseFirstCoverage.anyMiss prog p h x
    · exact Or.inl ⟨off,miss⟩
    have represented : DenseFirstCoverage.seen xs x (DenseFirstCoverage.actual prog i) := by
      by_contra no
      have bad : DenseFirstCoverage.assigned p a = false := by
        cases eq : DenseFirstCoverage.assigned p a with
        | false => rfl
        | true => exact (no (DenseFirstCoverage.listed
            (DenseFirstCoverage.dispatch_mem prog p work eq) m (oracle (sample x)))).elim
      exact miss ⟨a,(DenseFirstCoverage.mem_unassigned ..).mpr ⟨mem,bad⟩,i,q,work,receipt,c,no⟩
    refine Or.inr ⟨off,miss,a,mem,i,q,work,receipt,c,represented,?_⟩
    intro tag
    exact off (mem_union_left _ (DenseFirstCoverage.charge xs x
      (a := DenseFirstCoverage.actual prog i) (r := q) c represented tag))

theorem splitTerms (slot : Slot qs b.app.scope table o w) (eng : FixedExecution.Engine B K Word)
    (cal : Calendars) (g : Registry) (mix : DenseMix.Policy m) (n : Nat) (h : Records m A)
    (x : Population m) :
    let r := DenseFirstSelection.execute qs table b eng cal
    let p := book qs b.app.scope table
    let reg := calendars cal g
    let hist := project cal (input o w) r h
    let outside := sample x ∉ legacy m reg mix n p ∧ requested cal (input o w) h x
    (left reg mix n p hist x ↔ outside ∧
      ∃ d, (r (oracle (sample x))).value = some d ∧ w.fields.extra ≠ d.extra) ∧
    (other reg mix n p hist x ↔ outside ∧
      ∃ d, (r (oracle (sample x))).value = some d ∧ w.fields.extra = d.extra) := by
  intro r p reg hist outside
  have all := preflight_iff reg mix n p hist x
  have equiv := anywhere_iff (b := b) slot h eng cal x
  dsimp only at equiv
  rw [equiv] at all
  have agree {d : Source} (on : (r (oracle (sample x))).value = some d) :
      DenseFirstCoverage.seen (DenseFirstCoverage.declared (compile reg) p) x d ↔
        w.fields.extra = d.extra :=
    seen_iff (b := b) (eng := eng) (cal := cal) (x := x) slot g on
  have miss {d : Source} (on : (r (oracle (sample x))).value = some d)
      (bad : left reg mix n p hist x) : w.fields.extra ≠ d.extra := by
    obtain ⟨_,a,mem,i,q,work,receipt,_,ne⟩ := bad
    have row := ((DenseFirstCoverage.mem_unassigned ..).mp mem).1
    change a ∈ (h x).rows.map (attach cal (input o w) r x) at row
    obtain ⟨y,_,eq⟩ := List.mem_map.mp row
    subst a
    obtain ⟨_,d',_,on',eq,_,_⟩ := actualRow work receipt
    have same := Option.some.inj (on'.symm.trans on)
    subst d'
    subst i
    exact fun e => ne ((agree on).mpr e)
  have matched {d : Source} (on : (r (oracle (sample x))).value = some d)
      (bad : other reg mix n p hist x) : w.fields.extra = d.extra := by
    obtain ⟨_,_,a,mem,i,q,work,receipt,_,rep,_⟩ := bad
    change a ∈ (h x).rows.map (attach cal (input o w) r x) at mem
    obtain ⟨y,_,eq⟩ := List.mem_map.mp mem
    subst a
    obtain ⟨_,d',_,on',eq,_,_⟩ := actualRow work receipt
    have same := Option.some.inj (on'.symm.trans on)
    subst d'
    subst i
    exact (agree on).mp rep
  constructor
  · constructor
    · intro bad
      obtain ⟨off,req,d,on⟩ := all.mp (.inl bad)
      exact ⟨⟨off,req⟩,d,on,miss on bad⟩
    · rintro ⟨⟨off,req⟩,d,on,ne⟩
      exact (all.mpr ⟨off,req,d,on⟩).resolve_right fun h' => ne (matched on h')
  · constructor
    · intro bad
      obtain ⟨off,req,d,on⟩ := all.mp (.inr bad)
      exact ⟨⟨off,req⟩,d,on,matched on bad⟩
    · rintro ⟨⟨off,req⟩,d,on,eq⟩
      exact (all.mpr ⟨off,req,d,on⟩).resolve_left fun h' => miss on h' eq


/-! ## One charge. Only a real route can use the terminal test.

The table event for the fifth search is uniform in the seed and can
also cover a different registered caller. A schedule proof is not inferred
from this inclusion. The baseline and the additional Batch debit remain
in overrun exactly as in the spill module. -/
open DenseSpill (threshold physicalAlarm)
open DenseSpill.Window (rare)

def active (m : Nat) (idle : Offer) (r : Route) :=
  (DenseFirstSelection.paid m (whole m idle r)).filter fun t =>
    (r (oracle t)).value ≠ none

def pool (m : Nat) (idle : Offer) (r : Route) :=
  active m idle r ∪ rare m

theorem active_iff (idle : Offer) (r : Route) (t : Blocks.Table m) :
    t ∈ active m idle r ↔ (r (oracle t)).value ≠ none ∧
      (DenseFirstSelection.old (whole m idle r) (oracle t) ∨
        DenseVisitFresh.success (whole m idle r) (oracle t)) := by
  rw [active,mem_filter,DenseFirstSelection.paid_iff,and_comm]

/-- Either a cached terminal or an actual fresh hit is enough.
The auxiliary idle offer cannot pay any stopped route. -/
theorem selected_iff (idle : Offer) (r : Route) (pick : DenseFirstChronology.Selection m)
    (x : Population m) :
    DenseFirstSelection.event idle r pick .selected x ↔
      clearing pick x ∧ sample x ∈ active m idle r := by
  rw [DenseFirstSelection.selected_iff,active,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩,fun h => ⟨h.1,h.2.2,h.2.1⟩⟩

theorem rare_mass (m : Nat) :
    (rare m).card * 2^256 ≤ 2^46 * Fintype.card (Blocks.Table m) := by
  rw [show (256 : Nat) = 210 + 46 by rfl,Nat.pow_add,← Nat.mul_assoc,
    Nat.mul_comm (2^46) (Fintype.card (Blocks.Table m))]
  exact Nat.mul_le_mul_right _ (DenseSpill.Window.mass m)

def coefficient : Nat := (729 * 2^64 + 1770) + 2^46
def rate : ℚ := ((coefficient : ℚ) + 2) / 2^256

theorem rawPrice {r : Route} (spec : Spec m 5 r) (space : 192 ≤ m+10) (idle : Offer) :
    (pool m idle r).card * 2^256 ≤ coefficient * Fintype.card (Blocks.Table m) := by
  have sub : active m idle r ⊆ DenseFirstSelection.paid m (whole m idle r) :=
    fun _ h => (mem_filter.mp h).1
  have joint := DenseFirstSelection.paidPrice (DenseFirstAdaptive.combinedSpec spec idle space)
  have cap := (Nat.mul_le_mul_right (2^256) (card_le_card sub)).trans joint
  refine (Nat.mul_le_mul_right _ (card_union_le (active m idle r) (rare m))).trans ?_
  rw [coefficient,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add cap (rare_mass m)

/-- Single restricted transfer. The +2 applies once to the whole union. -/
theorem poolPrice {r : Route} (spec : Spec m 5 r) (space : 192 ≤ m+10) (idle : Offer) :
    chance (fun x : Population m => sample x ∈ pool m idle r) ≤ rate :=
  DenseFirstJoint.transfer (pool m idle r) _ (fun _ h => h) coefficient
    (rawPrice spec space idle)

theorem margin :
    coefficient + 2 + (2^46 - 1772) = DenseFirstJoint.units 1 * 2^47 ∧
    rate ≤ (DenseFirstJoint.units 1 : ℚ) / 2^209 := by
  constructor
  · decide
  · norm_num [rate,coefficient,DenseFirstJoint.units]

def alarm (g : Registry) (mix : DenseMix.Policy m) (n : Nat)
    (p : DenseFirstCoverage.Plan U) (t : Blocks.Table m) :=
  t ∈ spill g mix n p (overflow (threshold p n)) ∨
  overrun g mix n p (threshold p n) t ∨ physicalAlarm g m (oracle t)

theorem spillOnly {mix : DenseMix.Policy m} {n : Nat} {p : DenseFirstCoverage.Plan U}
    {t : Blocks.Table m} (space : 192 ≤ m+10) (hit : alarm g mix n p t) :
    t ∈ rare m := by
  rcases hit with extra | high | actual
  · exact DenseSpill.spill_sub g mix n p extra
  · exact DenseSpill.spill_sub g mix n p
      (DenseCallerCharge.Admission.overrun_paid space high)
  · exact DenseSpill.physical_sub g space t actual

/-- A raw ordinal carries the residual and its own verified ledger.
The absent-route case has no synthetic caller beyond the memory log. -/
def report (p : DenseFirstSelection.Plan) (y : Row A) :=
  ∃ bytes data, ∃ q : DenseFirstSelection.Parsed (DenseFirstSelection.submission p.jobs data),
    y.file = some bytes ∧ ActionReadback.unpack bytes = some data ∧
    DenseFoldResidual.Classified q.sites ∧
    DenseFoldResidual.LedgerEvent (App.parse data.owner) data.challenges
      (ActionReadback.reference data) data.proof data.requests data.reads data.actions
        q.session q.finalFold p.jobs q.sites ∧
    DensePrefixRead.chunk data.proof 9296 18 ≠ DenseFirstSelection.firstPayload
      p.jobs (App.parse data.owner) data.challenges (data.proof.take 9296)

def unpaidRow (idle : Offer) (r : Route) (cal : Calendars) (p : DenseFirstSelection.Plan)
    (y : Row A) (x : Population m) :=
  let H := oracle (sample x)
  let pick := readRow cal p y
  let call := whole m idle r
  report p y ∧
    ((DenseFirstSelection.event idle r pick .missed x ∧
      (r H).value = none ∧ (call H).log = (r H).log) ∨
     (DenseFirstSelection.event idle r pick .remainder x ∧
      ¬ DenseFirstSelection.old call H ∧ ¬ DenseVisitFresh.success call H ∧
      ∃ v q d, pick x = some (v,q) ∧ (r H).value = some d ∧ clears q.session v.jobs ∧
        DenseFirstAgreement.route v.jobs (d.caller m) (sample x) q ≠ .sample ∧
        DenseFirstSelection.difference v.jobs q ∧
        DenseFirstSelection.exception call H v.jobs q))

theorem uncovered {idle : Offer} {r : Route} {p : DenseFirstSelection.Plan} {y : Row A}
    (off : sample x ∉ active m idle r) (c : clearing (readRow cal p y) x) :
    unpaidRow idle r cal p y x := by
  let pick := readRow (m := m) cal p y
  have cases' : DenseFirstSelection.event idle r pick .missed x ∨
      DenseFirstSelection.event idle r pick .remainder x := by
    by_cases stop : (r (oracle (sample x))).value = none
    · exact Or.inl (DenseFirstSelection.missed_iff.mpr ⟨c,stop⟩)
    · exact Or.inr (DenseFirstSelection.remainder_iff.mpr
        ⟨c,stop,fun hit => off (mem_filter.mpr ⟨hit,stop⟩)⟩)
  have recorded : report p y :=
    DenseFirstSelection.registeredResidual (raw := fun _ => y.file) (p := p) (cal := cal)
      (idle := idle) (r := r) (x := x) cases'
  refine ⟨recorded,?_⟩
  rcases cases' with missed | otherCase
  · have stopped := (DenseFirstSelection.missed_iff.mp missed).2
    exact Or.inl ⟨missed,stopped,DenseFirstAdaptive.stopped stopped m idle⟩
  · exact Or.inr ⟨otherCase,DenseFirstSelection.remainderFields otherCase⟩

def residual (idle : Offer) (r : Route) (cal : Calendars) (p : DenseFirstSelection.Plan)
    (h : Records m A) (x : Population m) :=
  sample x ∉ rare m ∧ ∃ y ∈ (h x).rows, unpaidRow idle r cal p y x

theorem residual_iff (idle : Offer) (r : Route) (cal : Calendars)
    (p : DenseFirstSelection.Plan) (h : Records m A) (x : Population m) :
    residual idle r cal p h x ↔ observed cal p h x ∧ sample x ∉ pool m idle r := by
  constructor
  · rintro ⟨ordinary,y,mem,_,debt⟩
    have status : clearing (readRow cal p y) x ∧ sample x ∉ active m idle r := by
      rcases debt with ⟨miss,_,_⟩ | ⟨rem,_,_⟩
      · obtain ⟨c,stop⟩ := DenseFirstSelection.missed_iff.mp miss
        exact ⟨c,fun hit => (mem_filter.mp hit).2 stop⟩
      · obtain ⟨c,_,no⟩ := DenseFirstSelection.remainder_iff.mp rem
        exact ⟨c,fun hit => no (mem_filter.mp hit).1⟩
    exact ⟨⟨y,mem,status.1⟩,fun hit => (mem_union.mp hit).elim status.2 ordinary⟩
  · rintro ⟨⟨y,mem,c⟩,off⟩
    exact ⟨fun hit => off (mem_union_right _ hit),y,mem,
      uncovered (fun hit => off (mem_union_left _ hit)) c⟩

theorem noMiss (slot : Slot qs b.app.scope table o w)
    {z : Block} (cert : Certified (input o w).input (DenseFirstSelection.clock b eng) z)
    (same : agreesAt (input o w).input (DenseFirstSelection.clock b eng) z (sample x))
    (idle : Offer) (cal : Calendars) (y : Row A) :
    ¬ DenseFirstSelection.event idle (DenseFirstSelection.execute qs table b eng cal)
      (readRow cal (input o w) y) .missed x := by
  intro miss
  rw [live_eq (b := b) slot eng cal] at miss
  unfold DenseFirstSelection.choose at miss
  have clash := (DenseFirstSelection.missedProbe cert miss).1
  exact agrees_noDrift same (DenseFirstSelection.driftOf clash)


/-- The first dispatch reads six digest blocks. Even when all issues
agree, subsequent words may differ. The raw block comparison is a
sufficient test. Equality of the two reductions is the exact test. -/
def reply (a : Commitment) (nonce : UInt64) (H : Oracle) : DenseFirstAdaptive.Batch :=
  let k := (App.config (current a H)).header.key nonce.toNat
  fun i => DenseLinks.block H (address k) i.val

theorem reply_eq (a : Commitment) (nonce : UInt64) (H : Oracle) :
    DenseFirstAdaptive.words (reply a nonce H) =
      DenseFirstSelection.draw (current a H) nonce H := by
  unfold DenseFirstSelection.draw
  apply congrArg DenseFirstAdaptive.words
  funext i
  exact (DenseFirstAdaptive.collectAt
    ((App.config (current a H)).header.key nonce.toNat) H i).symm

theorem left_witness (slot : Slot qs b.app.scope table o w)
    {z : Block} (cert : Certified (input o w).input (DenseFirstSelection.clock b eng) z)
    (red : z.job.reduced = w.fields.extra)
    {mix : DenseMix.Policy m} {n : Nat} {h : Records m A}
    (bad : left (calendars cal g) mix n (book qs b.app.scope table)
      (project cal (input o w) (DenseFirstSelection.execute qs table b eng cal) h) x) :
    let a := (input o w).input
    let H := oracle (sample x)
    let s := DenseFirstSelection.clock b eng
    let r := DenseFirstSelection.execute qs table b eng cal
    Clash (App.config (current a H)) H z (r H).log ∨
      (agreesAt a s z (sample x) ∧
       DenseFirstAdaptive.words (reply a z.job.winner concrete) ≠
         DenseFirstAdaptive.words (reply a z.job.winner H) ∧
       ∃ i : Fin 6, reply a z.job.winner concrete i ≠ reply a z.job.winner H i) := by
  intro a H s r
  obtain ⟨_,d,on,diff⟩ := (splitTerms (b := b) slot eng cal g mix n h x).1.mp bad
  have eq : r = DenseFirstSelection.route a s (cal o.scheduler) w.fields.jobs :=
    live_eq (b := b) slot eng cal
  by_cases same : agreesAt a s z (sample x)
  · right
    obtain ⟨_,e,ran,value⟩ := prefixDispatch cert (sample x) (cal o.scheduler) w.fields.jobs same
    change (r H).value = some d at on
    rw [eq] at on
    have ed := Option.some.inj (ran.symm.trans on)
    subst e
    obtain ⟨obs,pass⟩ := cert.passed
    obtain ⟨_,_,_,_,_,_,_,saved,_⟩ := DenseFirstExternal.block_words pass
    rw [cert.msg] at saved
    have fixed : DenseFirstAdaptive.words (reply a z.job.winner concrete) = w.fields.extra :=
      (reply_eq a z.job.winner concrete).trans (((DenseFirstAdaptive.ownerConcrete a z.job.winner).2.trans
        saved.symm).trans red)
    have live : DenseFirstAdaptive.words (reply a z.job.winner H) = d.extra :=
      (reply_eq a z.job.winner H).trans value.symm
    have ne : DenseFirstAdaptive.words (reply a z.job.winner concrete) ≠
        DenseFirstAdaptive.words (reply a z.job.winner H) := by
      rw [fixed,live]
      exact diff
    refine ⟨same,ne,?_⟩
    by_contra none
    apply ne
    apply congrArg DenseFirstAdaptive.words
    funext i
    exact Classical.byContradiction fun h' => none ⟨i,h'⟩
  · left
    rw [eq]
    exact Classical.byContradiction fun neg =>
      same ((prefix_iff cert (sample x) (cal o.scheduler) w.fields.jobs).1.mpr neg)

/-- Both old exceptions become the very same live registered test.
No missing-route case can arise for one of these actual work rows. -/
theorem exceptional (slot : Slot qs b.app.scope table o w)
    (eng : FixedExecution.Engine B K Word) (cal : Calendars) (g : Registry)
    (mix : DenseMix.Policy m) (n : Nat) (h : Records m A) (x : Population m) :
    let p := input o w
    let b₀ := book qs b.app.scope table
    let r := DenseFirstSelection.execute qs table b eng cal
    let hist := project cal p r h
    let idle := idleAt p.input.view
    left (calendars cal g) mix n b₀ hist x ∨ other (calendars cal g) mix n b₀ hist x →
      sample x ∈ pool m idle r ∨
      (sample x ∉ pool m idle r ∧ ∃ y ∈ (h x).rows, y.requested = true ∧
        DenseFirstSelection.event idle r (readRow cal p y) .remainder x ∧
        unpaidRow idle r cal p y x) := by
  intro p b₀ r hist idle hit
  by_cases paid : sample x ∈ pool m idle r
  · exact Or.inl paid
  have real := ((preflight_iff (calendars cal g) mix n b₀ hist x).mp hit).2
  obtain ⟨⟨y,mem,request,c⟩,d,on⟩ := (anywhere_iff (b := b) slot h eng cal x).mp real
  have no : sample x ∉ active m idle r := fun e => paid (mem_union_left _ e)
  have debt := uncovered no c
  have rem : DenseFirstSelection.event idle r (readRow cal p y) .remainder x := by
    rcases debt.2 with ⟨_,stop,_⟩ | late
    · cases stop.symm.trans on
    · exact late.1
  exact Or.inr ⟨paid,y,mem,request,rem,debt⟩

/-- Exact partition off the paid pool. Quantify over the original list,
including files without a corresponding returned CPU job. -/
def charged (idle : Offer) (r : Route) (cal : Calendars) (p : DenseFirstSelection.Plan)
    (h : Records m A) (g : Registry) (mix : DenseMix.Policy m) (n : Nat)
    (b₀ : DenseFirstCoverage.Plan U) (x : Population m) :=
  (observed cal p h x ∧ sample x ∈ pool m idle r) ∨ alarm g mix n b₀ (sample x)

theorem partition (space : 192 ≤ m+10) (idle : Offer) (r : Route) (cal : Calendars)
    (p : DenseFirstSelection.Plan) (h : Records m A) (g : Registry) (mix : DenseMix.Policy m)
    (n : Nat) (b₀ : DenseFirstCoverage.Plan U) (x : Population m) :
    let rest := residual idle r cal p h x
    let debit := charged idle r cal p h g mix n b₀ x
    ((observed cal p h x ∨ alarm g mix n b₀ (sample x)) ↔ rest ∨ debit) ∧
    (debit → sample x ∈ pool m idle r) ∧ ¬ (rest ∧ debit) := by
  intro rest debit
  have sub : debit → sample x ∈ pool m idle r := by
    rintro (⟨_,mem⟩ | hit)
    · exact mem
    · exact mem_union_right _ (spillOnly space hit)
  have split := residual_iff idle r cal p h x
  refine ⟨?_,sub,fun both => (split.mp both.1).2 (sub both.2)⟩
  constructor
  · rintro (yes | high)
    · by_cases hit : sample x ∈ pool m idle r
      · exact Or.inr (Or.inl ⟨yes,hit⟩)
      · exact Or.inl (split.mpr ⟨yes,hit⟩)
    · exact Or.inr (Or.inr high)
  · rintro (outside | (⟨yes,_⟩ | high))
    · exact Or.inl (split.mp outside).1
    · exact Or.inl yes
    · exact Or.inr high

/-- One comparison on the complete pair population. This rate pays both
the memory-dependent first offer and the two kinds of fifth-search
overrun. It does not absorb the later caller debit or the memory tail. -/
theorem joint {r : Route} (spec : Spec m 5 r) (space : 192 ≤ m+10)
    (idle : Offer) (cal : Calendars) (p : DenseFirstSelection.Plan) (h : Records m A)
    (g : Registry) (mix : DenseMix.Policy m) (n : Nat) (b₀ : DenseFirstCoverage.Plan U)
    (event : Population m → Prop)
    (inc : ∀ x, event x → observed cal p h x ∨ alarm g mix n b₀ (sample x)) :
    chance event ≤ chance (residual idle r cal p h) + rate := by
  have sub (x : Population m) (e : event x) :
      residual idle r cal p h x ∨ sample x ∈ pool m idle r := by
    have cut := partition space idle r cal p h g mix n b₀ x
    exact (cut.1.mp (inc x e)).imp_right cut.2.1
  exact (DenseCallerCharge.Admission.subadd _ _ _ sub).trans
    (add_le_add le_rfl (poolPrice spec space idle))

/-- The attached work event has a smaller remainder than the event
including independent files. Its witness always has a live caller. -/
def due (idle : Offer) (r : Route) (cal : Calendars) (p : DenseFirstSelection.Plan)
    (h : Records m A) (x : Population m) :=
  sample x ∉ rare m ∧ ∃ y ∈ (h x).rows, y.requested = true ∧
    DenseFirstSelection.event idle r (readRow cal p y) .remainder x ∧ unpaidRow idle r cal p y x

theorem due_iff (slot : Slot qs b.app.scope table o w)
    (eng : FixedExecution.Engine B K Word) (cal : Calendars) (idle : Offer)
    (h : Records m A) (x : Population m) :
    let p := input o w
    let r := DenseFirstSelection.execute qs table b eng cal
    due idle r cal p h x ↔
      DenseCausalSchedule.Budget.anywhere (project cal p r h) x ∧ sample x ∉ pool m idle r := by
  intro p r
  have equiv := anywhere_iff (b := b) slot h eng cal x
  dsimp only at equiv
  rw [equiv]
  constructor
  · rintro ⟨ordinary,y,mem,yes,rem,u⟩
    have clear := (DenseFirstSelection.remainder_iff.mp rem).1
    obtain ⟨_,_,_,_,d,_,on,_⟩ := DenseFirstSelection.remainderFields rem
    exact ⟨⟨⟨y,mem,yes,clear⟩,d,on⟩,
      ((residual_iff idle r cal p h x).mp ⟨ordinary,y,mem,u⟩).2⟩
  · rintro ⟨⟨⟨y,mem,yes,clear⟩,d,on⟩,off⟩
    have no : sample x ∉ active m idle r := fun hit => off (mem_union_left _ hit)
    have u := uncovered no clear
    refine ⟨fun hit => off (mem_union_right _ hit),y,mem,yes,?_,u⟩
    rcases u.2 with ⟨_,stop,_⟩ | late
    · cases stop.symm.trans on
    · exact late.1

/-- Specializes to the exact preflight event and also covers independent
submissions and the physical alarm. No static first-offer charge is added
to this bound. -/
theorem preflight (slot : Slot qs b.app.scope table o w) (room : 1712 ≤ m+10)
    (eng : FixedExecution.Engine B K Word) (cal : Calendars) (g : Registry)
    (mix : DenseMix.Policy m) (n : Nat) (h : Records m A) :
    let r := DenseFirstSelection.execute qs table b eng cal
    let p := input o w
    let reg := calendars cal g
    let b₀ := book qs b.app.scope table
    let hist := project cal p r h
    let idle := idleAt p.input.view
    let rest := residual idle r cal p h
    let oldEvent := fun x => DenseCausalSchedule.Budget.anywhere hist x ∨
      overrun reg mix n b₀ (threshold b₀ n) (sample x)
    DenseFirstAdmission.preflight qs b.app.scope table = true ∧
    threshold b₀ n = DenseSpill.allowance n ∧
    (∀ t : Blocks.Table m, (DenseFirstAdaptive.unionAt m idle r (oracle t)).card ≤ 729) ∧
    chance (fun x => oldEvent x ∨ observed cal p h x ∨ alarm reg mix n b₀ (sample x)) ≤
      chance rest + rate ∧
    chance oldEvent ≤ chance (due idle r cal p h) + rate ∧
    chance oldEvent ≤ chance (due idle r cal p h) +
      (DenseFirstJoint.units (count qs b.app.scope table) : ℚ) / 2^209 := by
  intro r p reg b₀ hist idle rest oldEvent
  have spec : Spec m 5 r := DenseFirstSelection.executionSpec qs table b eng cal room
  have space : 192 ≤ m+10 := by omega
  have sub (x : Population m) (e : oldEvent x) : observed cal p h x ∨ alarm reg mix n b₀ (sample x) := by
    rcases e with anywhere | high
    · obtain ⟨⟨y,mem,_,yes⟩,_⟩ := (anywhere_iff (b := b) slot h eng cal x).mp anywhere
      exact Or.inl ⟨y,mem,yes⟩
    · exact Or.inr (Or.inr (Or.inl high))
  have exactPrice : chance oldEvent ≤ chance (due idle r cal p h) + rate := by
    have inc (x : Population m) (hit : oldEvent x) :
        due idle r cal p h x ∨ sample x ∈ pool m idle r := by
      by_cases paid : sample x ∈ pool m idle r
      · exact Or.inr paid
      rcases hit with any | high
      · exact Or.inl ((due_iff (b := b) slot eng cal idle h x).mpr ⟨any,paid⟩)
      · have over : alarm reg mix n b₀ (sample x) := Or.inr (Or.inl high)
        exact (paid (mem_union_right _ (spillOnly space over))).elim
    exact (DenseCallerCharge.Admission.subadd _ _ _ inc).trans
      (add_le_add le_rfl (poolPrice spec space idle))
  refine ⟨slot.valid,?_,DenseFirstAdaptive.unionBound spec idle space,?_,exactPrice,?_⟩
  · have len : (DenseFirstCoverage.entries b₀).length = 1 :=
      (DenseFirstAdmission.entry_count qs b.app.scope (DenseFirstAdmission.register table)).trans
        slot.number
    rw [threshold,len,Nat.one_mul]
  · exact joint spec space idle cal p h reg mix n b₀
      (fun x => oldEvent x ∨ observed cal p h x ∨ alarm reg mix n b₀ (sample x))
      (fun x e => Or.elim e (sub x) (fun hit => hit))
  · rw [slot.number]
    exact exactPrice.trans (add_le_add le_rfl margin.2)


/-! ## Histories obtained independently of the attachment

An existing coded or direct invocation can be used without identifying
its caller with the registered caller. Clearing only depends on the
session and jobs. Compare just those two projections at its ordinal.
A mismatch is not assigned a probability by this comparison. -/

section Independent
open DenseCausalSchedule.Budget (family anywhere)
variable {D : Type}

def unlinked (idle : Offer) (r : Route) (cal : Calendars) (p : DenseFirstSelection.Plan)
    (h : Records m A) (k : History m D) (x : Population m) :=
  sample x ∉ pool m idle r ∧ ¬ observed cal p h x ∧
  ∃ (j : Nat), ∃ a i q, (k x).rows[j]? = some a ∧ a.work = some i ∧ a.receipt = some q ∧
    clears q.session (family i) ∧
    (family i ≠ p.jobs ∨
      ¬ ∃ y v q', (h x).rows[j]? = some y ∧ readRow cal p y x = some (v,q') ∧
        q'.session = q.session) ∧
    DenseFirstSelection.difference (family i) q ∧
    (DenseFirstPopulation.differentCap (family i) q ∨
      DenseFirstPopulation.authentication (family i) q ∨
      DenseFirstSelection.queryHit (family i) q) ∧
    ∀ sites, DenseFoldResidual.LedgerEvent q.view q.external q.reference q.words
      q.calls q.reads q.actions q.session q.fold (family i) sites

theorem independent_iff (idle : Offer) (r : Route) (cal : Calendars)
    (p : DenseFirstSelection.Plan) (h : Records m A) (k : History m D) (x : Population m) :
    unlinked idle r cal p h k x ↔
      sample x ∉ pool m idle r ∧ ¬ observed cal p h x ∧ anywhere k x := by
  constructor
  · rintro ⟨off,absent,j,a,i,q,row,work,recpt,clear,_⟩
    exact ⟨off,absent,j,a,i,q,row,work,recpt,clear⟩
  · rintro ⟨off,absent,j,a,i,q,row,work,recpt,clear⟩
    refine ⟨off,absent,j,a,i,q,row,work,recpt,clear,?_,
      DenseFirstSelection.originalFault q clear,
      DenseFirstSelection.earlierEvent (r := q) clear,DenseFirstSelection.ledgerEvent q clear⟩
    by_cases eq : family i = p.jobs
    · right
      rintro ⟨y,v,q',atY,hit,same⟩
      obtain ⟨_,_,_,_,_,_,jobs,_⟩ := DenseFirstSelection.observedAt
        (p := p) (cal := cal) (raw := fun _ => y.file) (x := x) hit
      refine absent ⟨y,List.mem_of_getElem? atY,v,q',hit,?_⟩
      rw [same,jobs,← eq]
      exact clear
    · exact Or.inl eq

theorem independent_split (idle : Offer) (r : Route) (cal : Calendars)
    (p : DenseFirstSelection.Plan) (h : Records m A) (k : History m D) (x : Population m) :
    let rest := residual idle r cal p h x
    let gap := unlinked idle r cal p h k x
    (rest ∨ gap ↔ sample x ∉ pool m idle r ∧ (observed cal p h x ∨ anywhere k x)) ∧
    ¬ (rest ∧ gap) := by
  intro rest gap
  have first := residual_iff idle r cal p h x
  have second := independent_iff idle r cal p h k x
  refine ⟨⟨?_,?_⟩,fun both => (second.mp both.2).2.1 (first.mp both.1).1⟩
  · rintro (yes | no)
    · exact ⟨(first.mp yes).2,Or.inl (first.mp yes).1⟩
    · exact ⟨(second.mp no).1,Or.inr (second.mp no).2.2⟩
  · rintro ⟨off,hit⟩
    by_cases yes : observed cal p h x
    · exact Or.inl (first.mpr ⟨yes,off⟩)
    · exact Or.inr (second.mpr ⟨off,yes,hit.resolve_left yes⟩)

/-- This version accepts an independent preflight history. Neither a
work assignment nor the presence of a matching return is assumed. -/
theorem independent_price (qs : List (Command U)) (table : JobTable)
    (b : FixedExecution.Bound U) (eng : FixedExecution.Engine B K Word)
    (room : 1712 ≤ m+10) (cal : Calendars) (g : Registry) (mix : DenseMix.Policy m)
    (n : Nat) (h : Records m A) (k : History m D) (p : DenseFirstSelection.Plan)
    (idx : DenseFirstSelection.register qs b.app.scope table = some p) :
    let r := DenseFirstSelection.execute qs table b eng cal
    let idle := idleAt p.input.view
    let b₀ := book qs b.app.scope table
    let rest := fun x => residual idle r cal p h x ∨ unlinked idle r cal p h k x
    let oldCases := fun x => left g mix n b₀ k x ∨ other g mix n b₀ k x
    (∀ x, oldCases x → rest x ∨ sample x ∈ pool m idle r) ∧
    chance (fun x => anywhere k x ∨ observed cal p h x ∨ alarm g mix n b₀ (sample x)) ≤
      chance rest + rate := by
  intro r idle b₀ rest oldCases
  have space : 192 ≤ m+10 := by omega
  have same : r = DenseFirstSelection.choose b eng cal p := by
    unfold r DenseFirstSelection.execute
    rw [idx]
  have spec : Spec m 5 r := by
    rw [same]
    exact DenseFirstSelection.routeSpec p.input (DenseFirstSelection.clock b eng)
      (cal p.code) p.jobs room
  have inc (x : Population m)
      (hit : anywhere k x ∨ observed cal p h x ∨ alarm g mix n b₀ (sample x)) :
      rest x ∨ sample x ∈ pool m idle r := by
    by_cases paid : sample x ∈ pool m idle r
    · exact Or.inr paid
    left
    apply (independent_split idle r cal p h k x).1.mpr
    refine ⟨paid,?_⟩
    rcases hit with old | seen | high
    · exact Or.inr old
    · exact Or.inl seen
    · exact (paid (mem_union_right _ (spillOnly space high))).elim
  exact ⟨fun x hit => inc x (Or.inl ((preflight_iff g mix n b₀ k x).mp hit).2),
    (DenseCallerCharge.Admission.subadd _ _ _ inc).trans
      (add_le_add le_rfl (poolPrice spec space idle))⟩

end Independent

#print axioms reads
#print axioms playReads
#print axioms prefixLog
#print axioms feed_mem
#print axioms noDrift
#print axioms agrees_noDrift
#print axioms prefix_iff
#print axioms issueLog
#print axioms generated_iff
#print axioms prefixDispatch
#print axioms uniqueRow
#print axioms fromArchive
#print axioms fromReaders
#print axioms represented_iff
#print axioms live_eq
#print axioms seen_iff
#print axioms census
#print axioms actualRow
#print axioms actualJobs
#print axioms anywhere_iff
#print axioms preflight_iff
#print axioms splitTerms
#print axioms active_iff
#print axioms selected_iff
#print axioms rare_mass
#print axioms rawPrice
#print axioms poolPrice
#print axioms margin
#print axioms spillOnly
#print axioms uncovered
#print axioms residual_iff
#print axioms noMiss
#print axioms reply_eq
#print axioms left_witness
#print axioms exceptional
#print axioms partition
#print axioms joint
#print axioms due_iff
#print axioms preflight
#print axioms independent_iff
#print axioms independent_split
#print axioms independent_price

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstResidual
end
