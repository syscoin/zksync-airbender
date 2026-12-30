import NativeUnifiedExt
import NativeWorkGkrPoint
import NativeWorkGkrReceived
import NativeWorkFirstResidual
import NativeWorkFirstSelection
import NativeWorkFirstAdaptive
import NativeWorkFirstChronology
import NativeWorkFirstJoint
import NativeWorkFirstCoverage
import NativeWorkFirstAdmission
import NativeWorkFirstExternal
import NativeWorkMemoryAttribution
import NativeWorkMemoryOccurrence
import NativeWorkMemoryReservation
import NativeWorkSourceReadback
import NativeWorkSubmissionBinding
import NativeWorkDispatchRecord
import NativeWorkActionReadback
import NativeWorkFixedExecution
import NativeWorkGuestPublication
import NativeWorkAppCommitment
import NativeWorkAppWeighted
import NativeWorkAppReduction
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseMix
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseGkr
import NativeWorkAppDenseGenReturn
import NativeWorkAppDenseOrigin
import NativeWorkAppDenseWindow
import NativeWorkAppDenseCausal
import NativeWorkAppDenseDrawBoot
import NativeWorkAppDenseDrawPolicy
import NativeWorkAppDenseDrawTree
import NativeWorkAppDenseDrawPrefix
import NativeWorkAppDenseDepot
import NativeWorkAppDenseBaseCall
import NativeWorkAppDenseSavedCall
import NativeWorkAppDenseAffineBase
import NativeWorkAppDenseGather
import NativeWorkAppDenseSerialFFT
import NativeWorkAppDenseLookup
import NativeWorkAppDenseCascade
import NativeWorkAppDenseJournal
import NativeWorkAppDenseDriver
import NativeWorkAppDenseDomain
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseEightKeys
import NativeWorkAppDenseEightLog
import NativeWorkAppDenseEightTrees
import NativeWorkAppDenseFirstPopulation
import NativeWorkAppDenseFoldResidual
import NativeWorkAppDenseWhir
import NativeWorkAppDenseCallerCharge
import NativeWorkAppDenseWorkGate

/-!
FF09 v33, b594b94988c74a83bc7ace63175a302850c02f93, Lean 4.35.0.

Run the registered first search, the depot, the header and an interrupted
prefix of the routed controller on one ordinary table. The two entry
cuts have six worker commands and respectively zero or one regular reply.
A stream function is fixed before sampling and receives only the reached
state. The generated instance needs no reply. The supplied-file reader,
including selection on the whole shared sample, is a separate operation.

The verifier can reread an earlier address. Its comparison journal is
not a physical launch trace. The ordinary count retains the earlier log,
and in particular pays the known-lookup branch at the second cut.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4200000
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGkrEntry

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Blocks.Concrete
open CPU.Bridge.Sequence
open GuestPublication (Command)
open DenseFirstAdmission (JobTable Opening)
open DenseFirstCoverage (Recipe)
open DenseFirstChronology (Source priorKeys)
open DenseFirstSelection (Plan Calendars submission)
open DenseFirstJoint (Population sample chance)
open DenseDispatch (Oracle concrete)
open DenseDomain (oracle)
open DenseJournal (Call Checked nextCall)
open DenseEightKeys (keys)
open DenseFirstPopulation (keys_append)
open DenseFoldResidual (Submission)
open DenseGkrReceived (Head header pre erased wrongFrame pause bill)
open DenseGkrPoint (Frame330 sender receive snapshot begins volume before upper)
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open Blocks.WorkQuantum.Bounded.Poly (avg)
open Finset
open scoped Classical

attribute [local instance] pPrime quadFact cubicFact
attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite
attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Fintype.card
attribute [local irreducible] DenseWhir.front DenseWhir.registered DenseGkr.begin? Gkr.draw
attribute [local irreducible] DenseMix.run DenseDepot.build DenseSerialFFT.columns
attribute [local irreducible] DenseLaunch.gkr DenseJournal.search DenseContest.search
attribute [local irreducible] DenseDispatch.concrete DenseEightKeys.keys DenseWindow.column
attribute [local irreducible] DenseExposure.seen DenseDomain.domain DenseGkrPoint.volume

variable {U B K : Type} {m : Nat}

/-! The real registration and the memory transition. -/

structure Program (U B K : Type) where
  commands : List (Command U)
  table : JobTable
  bound : FixedExecution.Bound U
  engine : FixedExecution.Engine B K Word
  calendar : Calendars

def Program.plan (q : Program U B K) :=
  DenseFirstSelection.register q.commands q.bound.app.scope q.table

def Program.live (q : Program U B K) :=
  DenseFirstSelection.execute q.commands q.table q.bound q.engine q.calendar

variable (q : Program U B K)

theorem registry {o : Opening} {w : Recipe}
    (slot : DenseFirstResidual.Slot q.commands q.bound.app.scope q.table o w) :
    q.plan = some (DenseFirstResidual.input o w) ∧
    q.live = DenseFirstSelection.choose q.bound q.engine q.calendar
      (DenseFirstResidual.input o w) :=
  ⟨slot.index,DenseFirstResidual.live_eq (b := q.bound) slot q.engine q.calendar⟩

theorem live_spec (space : 1712 ≤ m+10) : DenseFirstAdaptive.Spec m 5 q.live :=
  DenseFirstSelection.executionSpec q.commands q.table q.bound q.engine q.calendar space

theorem missing {H : Oracle} (miss : q.plan = none) :
    q.live H = ⟨none,[]⟩ := by
  unfold Program.plan at miss
  rewrite [Program.live,DenseFirstSelection.execute,miss]
  rfl

theorem plan_route {p : Plan} (reg : q.plan = some p) :
    q.live = DenseFirstSelection.route p.input (DenseFirstSelection.clock q.bound q.engine)
      (q.calendar p.code) p.jobs := by
  unfold Program.plan at reg
  rewrite [Program.live,DenseFirstSelection.execute,reg]
  rfl

theorem delivered {p : Plan} {s : Source} {H : Oracle}
    (reg : q.plan = some p) (on : (q.live H).value = some s) :
    let seed := DenseFirstSelection.current p.input H
    let c := App.config seed
    let sched := DenseFirstSelection.clock q.bound q.engine
    p.input.valid = true ∧ s.jobs = p.jobs ∧ s.base = p.input.view ∧
    s.select = DenseFirstSelection.fifth (q.calendar p.code) ∧
    s.choose = DenseFirstCoverage.retained p.jobs p.input.view s.extra ∧
    ∃ stage, DenseFirstAdaptive.closed c sched
      (DenseFirstAdaptive.run c sched (c.fuel+1) [] H).value = some stage ∧
      DenseFirstExternal.delivered stage = some s.extra := by
  rw [plan_route q reg] at on
  exact DenseFirstSelection.routedFields on

/-! The prefix length n counts mixed commands after the depot and
header. Larger lengths saturate at the first regular reply. This is a
cut of the existing controller, with no change to its running budget. -/

def setupAt (s : Source) (H : Oracle) :=
  DenseBatchPosting.config s.jobs s.base s.extra false H

theorem setup_header (s : Source) (H : Oracle) :
    DenseBatchPosting.Header (setupAt s H) H :=
  ⟨rfl,DenseGkrPosted.lead_size s.jobs s.base H s.top⟩

def runAt (m n : Nat) (s : Source) :=
  DenseBatchPosting.publicWith (min n 7) m s.jobs s.base s.extra s.select

/-- A producer of the two reduced columns in wire order, possibly
truncated or absent. No oracle, later file or continuation is an input. -/
abbrev Feed := Source → View → Seed → List DenseMix.Notice → Option Words

def packet (s : Source) (v : View) (ws : Words) : Frame330 :=
  ⟨s.jobs,v,s.extra,DenseCausal.lead v ++ ws.take 192⟩

def output (n : Nat) (f : Feed) (s : Source) (v : View) (seed : Seed)
    (hs : List DenseMix.Notice) : Option Frame330 :=
  if 6 ≤ n then (f s v seed hs).map (packet s v) else none

def prior (m n : Nat) (f : Feed) (s : Source) : Call (Option Frame330) :=
  nextCall (DenseDepot.build (DenseAffineBase.leaves s.jobs)) fun img =>
    let v := DenseBaseCall.input s.base img
    nextCall (DenseJournal.read (DenseLookup.header v s.extra)) fun seed =>
      let b : DenseBatchPosting.Setup := ⟨s.jobs 6,v,s.extra,seed,false⟩
      nextCall (DenseMix.run (DenseBatchPosting.route m b s.select).policy
        (min n 7) DenseMix.boot) fun z =>
          DenseJournal.fixed (output n f s v seed z.history)

def follow (m n : Nat) (f : Feed) : Option Source → Call (Option Frame330)
  | none => DenseJournal.fixed none
  | some s => prior m n f s

def entry (m n : Nat) (f : Feed) := nextCall q.live (follow m n f)

theorem prior_checked (space : 1712 ≤ m+10) (n : Nat) (f : Feed) (s : Source) :
    Checked m (prior m n f s) := by
  have room : s.base.tops.length + s.extra.length + 128 ≤ m+10 := by
    rw [s.top,s.width]
    omega
  unfold prior
  apply DenseJournal.compose (DenseDepot.checked (m := m) (f := DenseAffineBase.leaves s.jobs)
    (DenseGather.width (DenseSerialFFT.columns s.jobs)) (by omega))
  intro img
  refine DenseJournal.compose (DenseJournal.ordinary ?_) ?_
  · simp only [DenseLookup.header,DenseBaseCall.input,List.length_append,List.length_take]
    omega
  · intro seed
    apply DenseJournal.compose (DenseMix.checked _ _ _)
    intro z
    exact DenseJournal.constant _ _

theorem checked (space : 1712 ≤ m+10) (n : Nat) (f : Feed) :
    Checked m (entry q m n f) := by
  unfold entry
  apply DenseJournal.compose (live_spec q space).ok
  intro x
  cases x with
  | none => exact DenseJournal.constant _ _
  | some s => exact prior_checked space n f s

theorem committed (space : 1712 ≤ m+10) (n : Nat) (f : Feed) (H G : Oracle)
    (fits : DenseDriver.Fits G (entry q m n f H).log) :
    entry q m n f H = entry q m n f G ∧
    DenseGkrReceived.pointTest (sender (entry q m n f)) H =
      DenseGkrReceived.pointTest (sender (entry q m n f)) G := by
  have ok := checked q space n f
  refine ⟨ok.replay H G fits,DenseGkrReceived.fixed_point
    (DenseGkrPoint.sender_checked ok) ?_⟩
  rw [DenseGkrPoint.sender_at]
  exact fits

theorem conserved (space : 1712 ≤ m+10) (n : Nat) (f : Feed) :
    (∑ a ∈ DenseJournal.paths m (entry q m n f), DenseJournal.weight m a) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (checked q space n f)

theorem no_source (m n : Nat) (f : Feed) {H : Oracle}
    (stop : (q.live H).value = none) :
    entry q m n f H = ⟨none,(q.live H).log⟩ := by
  simp only [entry,nextCall,stop,follow,DenseJournal.fixed,List.append_nil]

theorem continuing (m n : Nat) (f : Feed) {H : Oracle} {s : Source}
    (on : (q.live H).value = some s) :
    let b := setupAt s H
    let z := runAt m n s H
    entry q m n f H =
      ⟨output n f s b.v b.start z.value.history,(q.live H).log ++ z.log⟩ := by
  simp only [entry,nextCall,on,follow,prior,DenseJournal.fixed,List.append_nil]
  all_goals rfl

theorem interrupted (m n : Nat) (f : Feed) {H : Oracle} {s : Source}
    (on : (q.live H).value = some s) (short : n < 6) :
    entry q m n f H = ⟨none,(q.live H).log ++
      (DenseBatchPosting.publicWith n m s.jobs s.base s.extra s.select H).log⟩ := by
  rw [continuing q m n f on]
  simp only [output,ite_eq_right (Nat.not_le_of_lt short),runAt,
    Nat.min_eq_left (by omega : n ≤ 7)]

/-! Interruption at a memory-request boundary. A delivered full
response is terminal for Events.next. Its reads remain even if the
interruption comes before adapting the result to a sender. -/

def memoryStop (p : Plan) (t : Nat) : Call (Option Frame330) :=
  if p.input.valid then
    nextCall (DenseJournal.read p.input.msg) fun u =>
      let c := App.config u
      nextCall (DenseFirstAdaptive.run c (DenseFirstSelection.clock q.bound q.engine)
        (min t (c.fuel+1)) []) fun _ => DenseJournal.fixed none
  else DenseJournal.fixed none

theorem memory_checked (space : 1712 ≤ m+10) (p : Plan) (t : Nat) :
    Checked m (memoryStop q p t) := by
  unfold memoryStop
  split
  next ok =>
    have len : p.input.msg.length ≤ m+10 := by
      rw [(DenseFirstExternal.committed ok).2.2.2.2.1]
      exact space
    apply DenseJournal.compose (DenseJournal.ordinary len)
    intro u
    apply DenseJournal.compose (DenseFirstAdaptive.runSpec (App.config u)
      (DenseFirstSelection.clock q.bound q.engine) m (min t ((App.config u).fuel+1)) []).ok
    intro _
    exact DenseJournal.constant _ _
  next => exact DenseJournal.constant _ _

theorem memory_value (p : Plan) (t : Nat) (H : Oracle) :
    (memoryStop q p t H).value = none := by
  unfold memoryStop
  split <;> rfl

theorem memory_prefix {p : Plan} (reg : q.plan = some p) (t : Nat) (H : Oracle) :
    ∃ tail, (q.live H).log = (memoryStop q p t H).log ++ tail := by
  rw [plan_route q reg,DenseFirstSelection.route,DenseFirstAdaptive.admitted,memoryStop]
  by_cases ok : p.input.valid = true
  · simp only [ite_eq_left ok,DenseFirstAdaptive.ownerLog]
    let u := (DenseJournal.read p.input.msg H).value
    let c := App.config u
    let k := min t (c.fuel+1)
    let s := DenseFirstSelection.clock q.bound q.engine
    have small : k ≤ c.fuel+1 := Nat.min_le_right _ _
    obtain ⟨tail,eq⟩ := DenseFirstResidual.prefixLog c s H k (c.fuel+1-k) []
    rw [show k + (c.fuel+1-k) = c.fuel+1 by omega] at eq
    refine ⟨tail,?_⟩
    change DenseDriver.Exposure.full p.input.msg (H p.input.msg) ::
        (DenseFirstAdaptive.run c s (c.fuel+1) [] H).log =
      (DenseDriver.Exposure.full p.input.msg (H p.input.msg) ::
        ((DenseFirstAdaptive.run c s k [] H).log ++ [])) ++ tail
    rw [eq,List.append_nil,List.cons_append]
  · simp only [ite_eq_right ok]
    exact ⟨[],rfl⟩

theorem memory_before_entry {p : Plan} (reg : q.plan = some p) (t m n : Nat)
    (f : Feed) (H : Oracle) :
    ¬ erased m (sender (memoryStop q p t)) H ∧
    ∃ tail, (entry q m n f H).log = (memoryStop q p t H).log ++ tail := by
  constructor
  · rintro ⟨_,got,_⟩
    rw [DenseGkrPoint.sender_at,memory_value] at got
    cases got
  · obtain ⟨tail,eq⟩ := memory_prefix q reg t H
    change ∃ ys, (q.live H).log ++ (follow m n f (q.live H).value H).log =
      (memoryStop q p t H).log ++ ys
    rw [eq,List.append_assoc]
    exact ⟨_,rfl⟩

#print axioms registry
#print axioms live_spec
#print axioms missing
#print axioms plan_route
#print axioms delivered
#print axioms setup_header
#print axioms prior_checked
#print axioms checked
#print axioms committed
#print axioms conserved
#print axioms no_source
#print axioms continuing
#print axioms interrupted
#print axioms memory_checked
#print axioms memory_value
#print axioms memory_prefix
#print axioms memory_before_entry

/-! Identify the routed public transition, also on paths that later
stop in a product layer. The definition of priorKeys is used only for
proofs about the prefix, never as a source of stream choices. -/

open DenseBatchPosting (Setup Selector startRows startFrame startLog)
open DenseParallelFifth (tick reports)
open DenseDrawPolicy (signals trigger replies ledger)

theorem two_steps (b : Setup) (H : Oracle) : 1 < (priorKeys b H).length := by
  simp only [priorKeys,DenseBatchPosting.script,DenseGkrPosted.build,DenseGkrPosted.script,
    DenseGkrPosted.start,DenseGkrPosted.keys,List.length_cons]
  omega

theorem routed (m : Nat) (b : Setup) (sel : Selector) (H : Oracle)
    (h : DenseBatchPosting.Header b H) (n : Nat) (short : n ≤ 7) :
    DenseMix.run (DenseBatchPosting.route m b sel).policy n DenseMix.boot H =
      DenseMix.run (DenseGkrPosted.caller m b.start b.job b.v b.e) n DenseMix.boot H := by
  let p := DenseGkrPosted.caller m b.start b.job b.v b.e
  let c := (DenseBatchPosting.route m b sel).policy
  have same : ∀ hs, tick hs ≤ 6 → reports hs < 4 → c hs = p hs := by
    intro hs low few
    unfold c
    rw [DenseParallelFifth.Route.policy,ite_eq_right (Nat.ne_of_lt few)]
    change DenseBatchPosting.prior m b hs = p hs
    rw [DenseBatchPosting.prior,DenseGkrPosted.route,DenseBatchPosting.ticks,ite_eq_left low]
  have run : DenseMix.run p (startRows b H).length DenseMix.boot H =
      ⟨startFrame b H,startLog b H⟩ := by
    have a := DenseGkrPosted.execute m b.start b.job b.v b.e H h.2 0
    dsimp only at a
    rw [Nat.add_zero,DenseMix.run,DenseJournal.fixed,List.append_nil] at a
    rw [DenseBatchPosting.start_length]
    exact a
  have port := (DenseBatchPosting.start_port h).1
  have go : DenseMix.proceed (startFrame b H) = true := by
    rewrite [DenseMix.proceed,port.live,port.cur]
    rfl
  have len : n ≤ (startRows b H).length := by
    rw [DenseBatchPosting.start_length]
    change n ≤ (priorKeys b H).length + 6
    have two := two_steps b H
    omega
  exact DenseFirstChronology.earlyAgreement (H := H) (f := DenseMix.boot)
    (k := (startRows b H).length) same (by rw [run]; exact go)
    (by rw [run]; exact port.clock.le)
    (by rw [run]; exact Nat.lt_of_le_of_lt port.count.le (by decide : 1 < 4)) len

theorem visible (m : Nat) (s : Source) (H : Oracle) (i : Nat) (small : i ≤ 1) :
    let b := setupAt s H
    let z := runAt m (i+6) s H
    let k := DenseLookup.header b.v s.extra
    let past := (priorKeys b H).take i
    z.log = (DenseDepot.build (DenseAffineBase.leaves s.jobs) H).log ++
      (.full k (H k) :: (DenseDrawBoot.lookupLog b.start H ++ ledger H past)) ∧
    trigger (signals z.value.history) = some (DenseGkrPosted.publicKey b.start H) ∧
    replies z.value.history = DenseDrawTree.answers H past := by
  intro b z k past
  have h := setup_header s H
  have le : i ≤ (priorKeys b H).length := small.trans (two_steps b H).le
  have stop := DenseGkrPosted.pause m b.start b.job b.v b.e H h.2 i le
  have hi : i+6 ≤ 7 := by omega
  have eq : z =
      let a := DenseMix.run (DenseGkrPosted.caller m b.start b.job b.v b.e)
        (i+6) DenseMix.boot H
      ⟨a.value,(DenseDepot.build (DenseAffineBase.leaves s.jobs) H).log ++
        (.full k (H k) :: a.log)⟩ := by
    unfold z runAt
    rw [Nat.min_eq_left hi,DenseBatchPosting.ordered]
    rewrite [← routed m b s.select H h (i+6) hi]
    rfl
  rw [eq]
  refine ⟨?_,stop.2⟩
  exact congrArg (fun xs => (DenseDepot.build (DenseAffineBase.leaves s.jobs) H).log ++
    (DenseDriver.Exposure.full k (H k) :: xs)) stop.1

theorem public_keys (m n : Nat) (s : Source) (H : Oracle) :
    keys (runAt m n s H).log =
      (priorKeys (setupAt s H) H).take (min n 7 - 6) := by
  let b := setupAt s H
  have depot : keys (DenseDepot.build (DenseAffineBase.leaves s.jobs) H).log = [] :=
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      (DenseEightKeys.length (DenseEightTrees.depot
        (f := DenseAffineBase.leaves s.jobs) (DenseGather.width _) H)))
  have off : (DenseLookup.header b.v s.extra).length ≠ 8 := by
    simp only [DenseLookup.header,List.length_append,s.width]
    omega
  have head : keys (DenseJournal.read (DenseLookup.header b.v s.extra) H).log = [] :=
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      (DenseEightKeys.length (DenseEightLog.other _ off H)))
  rw [runAt,DenseBatchPosting.ordered]
  change keys ((DenseDepot.build (DenseAffineBase.leaves s.jobs) H).log ++
    ((DenseJournal.read (DenseLookup.header b.v s.extra) H).log ++
      (DenseMix.run (DenseBatchPosting.route m b s.select).policy (min n 7)
        DenseMix.boot H).log)) = _
  rw [keys_append,keys_append,depot,head,List.nil_append,List.nil_append]
  exact DenseFirstChronology.allFuel m b s.select H (setup_header s H) (min n 7)

theorem before_keys (m : Nat) (f : Feed) (H : Oracle) :
    keys (entry q m 6 f H).log = keys (q.live H).log := by
  cases on : (q.live H).value with
  | none => rw [no_source q m 6 f on]
  | some s =>
    rw [continuing q m 6 f on]
    change keys ((q.live H).log ++ (runAt m 6 s H).log) = _
    rw [keys_append,public_keys,show min 6 7 - 6 = 0 by decide,
      List.take_zero,List.append_nil]

theorem after_keys (m : Nat) (f : Feed) {H : Oracle} {s : Source}
    (on : (q.live H).value = some s) :
    keys (entry q m 7 f H).log =
      keys (q.live H).log ++ [DenseGkrPosted.publicKey (setupAt s H).start H] := by
  rw [continuing q m 7 f on]
  change keys ((q.live H).log ++ (runAt m 7 s H).log) = _
  rewrite [keys_append,public_keys]
  rfl

theorem earlier_limit (space : 1712 ≤ m+10) (f : Feed) (H : Oracle) :
    (keys (entry q m 6 f H).log).length ≤ 5 ∧
    (keys (entry q m 7 f H).log).length ≤ 6 := by
  have lim := DenseEightKeys.length ((live_spec q space).bound H)
  rw [before_keys]
  refine ⟨lim,?_⟩
  cases on : (q.live H).value with
  | none =>
    rw [no_source q m 7 f on]
    exact lim.trans (by decide)
  | some s =>
    rw [after_keys q m f on,List.length_append,List.length_singleton]
    exact Nat.add_le_add_right lim 1

#print axioms two_steps
#print axioms routed
#print axioms visible
#print axioms public_keys
#print axioms before_keys
#print axioms after_keys
#print axioms earlier_limit

/-! Production packet. The column order and depth are those of
DenseGkrPosted.build. No successful return from the script is needed. -/

def columns (s : Source) (v : View) :=
  DenseOrigin.frame (DenseWindow.column (s.jobs 6) v.tops s.extra false)
    (DenseWindow.column (s.jobs 6) v.tops s.extra true) 20

def produced : Feed := fun s v _ _ => some (columns s v)

theorem width (s : Source) (v : View) : (columns s v).length = 192 :=
  DenseOrigin.width _ _ 20

theorem six_reference (s : Source) (v : View) (wr : Bool) (j : Fin 16) :
    Reduction.table16 s.jobs v.tops s.extra wr 6 j =
      Reduction.foldRows (Weighted.leaf s.jobs v.tops s.extra 6 wr) 20 j.val := by
  have depth : Reduction.depth 6 = 20 := by decide +kernel
  rewrite [Reduction.table16,Reduction.reduced,depth]
  rfl

theorem columns_match (s : Source) (v : View) :
    Weighted.Matches s.jobs v.tops s.extra 6 (columns s v) := by
  intro wr j
  let x := DenseWindow.column (s.jobs 6) v.tops s.extra false
  let y := DenseWindow.column (s.jobs 6) v.tops s.extra true
  have raw : Host.Tower.decode (Reduction.element (columns s v) wr j) =
      Host.Tower.decode (Reduction.collapse (if wr then y else x) 20 j.val) :=
    congrArg (fun z => Native.point ((List.ofFn z).map BitVec.toNat))
      (DenseOrigin.initial_raw x y 20 wr j)
  rw [raw,Reduction.collapse_value,six_reference s v wr j]
  cases wr
  · change Reduction.foldRows (Host.Tower.decode ∘
      DenseWindow.column (s.jobs 6) v.tops s.extra false) 20 j.val = _
    exact congrArg (fun z => Reduction.foldRows z 20 j.val)
      (DenseWindow.values s.jobs v.tops s.extra false)
  · change Reduction.foldRows (Host.Tower.decode ∘
      DenseWindow.column (s.jobs 6) v.tops s.extra true) 20 j.val = _
    exact congrArg (fun z => Reduction.foldRows z 20 j.val)
      (DenseWindow.values s.jobs v.tops s.extra true)

theorem generated (m n : Nat) {H : Oracle} {s : Source}
    (on : (q.live H).value = some s) (enough : 6 ≤ n) :
    (entry q m n produced H).value =
      some (packet s (setupAt s H).v (columns s (setupAt s H).v)) := by
  rw [continuing q m n produced on]
  simp only [output,ite_eq_left enough,produced,Option.map_some]

theorem pending (s : Source) (v : View) (first : Words) (d : Seed) :
    DenseGkrPosted.postedWords (DenseGkrPosted.build (s.jobs 6) v s.extra first) [d] =
      (packet s v (columns s v)).words := by
  change DenseCausal.lead v ++ columns s v = DenseCausal.lead v ++ (columns s v).take 192
  rw [List.take_of_length_le (width s v).le]

theorem generated_wire (s : Source) (a : DenseContest.Policy) (H : Oracle) :
    let v := (setupAt s H).v
    (packet s v (columns s v)).words =
      (DenseGkrPosted.wire s.jobs a s.base s.extra H).take 330 := by
  intro v
  have t := DenseGkrPosted.actual_input s.jobs a s.base s.extra H s.top 1
    (two_steps (setupAt s H) H)
  have hb : DenseDrawPrefix.bound 1 = 330 :=
    (DenseGkrPosted.cuts_eq 1 (by decide)).symm.trans rfl
  have eq := t.2.2.1
  rw [hb] at eq
  let k := DenseGkrPosted.publicKey (setupAt s H).start H
  exact (pending s v k (DenseJournal.read k H).value).symm.trans eq

theorem posted (m : Nat) (s : Source) (H : Oracle) :
    let b := setupAt s H
    let hs := (runAt m 7 s H).value.history
    let k := DenseGkrPosted.publicKey b.start H
    DenseGkrPosted.provide b.job b.v b.e hs 330 =
      (packet s b.v (columns s b.v)).words ∧
    replies hs = [(DenseJournal.read k H).value] := by
  intro b hs k
  obtain ⟨_,act,ds⟩ := visible m s H 1 le_rfl
  change trigger (signals hs) = some k at act
  change replies hs = [(DenseJournal.read k H).value] at ds
  refine ⟨?_,ds⟩
  rewrite [DenseGkrPosted.provide,act,ds]
  exact pending s b.v k (DenseJournal.read k H).value

theorem through_post (m : Nat) (a : DenseContest.Policy) {H : Oracle} {s : Source}
    (on : (q.live H).value = some s) :
    let b := setupAt s H
    let hs := (runAt m 7 s H).value.history
    ∃ x, (entry q m 6 produced H).value = some x ∧
      (entry q m 7 produced H).value = some x ∧
      DenseGkrPosted.provide b.job b.v b.e hs 330 = x.words ∧
      x.words = (DenseGkrPosted.wire s.jobs a s.base s.extra H).take 330 :=
  ⟨_,generated q m 6 on le_rfl,generated q m 7 on (by decide),
    (posted m s H).1,generated_wire s a H⟩

/-! Recover the actual gate, including the worker's zero nonce and
the final 192 words. Rejected frames give no head. -/

def sentHead (s : Source) (v : View) (ws : Words) : Head :=
  header s.jobs v s.extra 0 0 (ws.take 192)

theorem read_packet {s : Source} {v : View} {ws : Words} {a : Head}
    (wide : (DenseCausal.lead v).length = 138)
    (got : receive (some (packet s v ws)) = some a) :
    a = sentHead s v ws ∧ a.initial.length = 178 := by
  rw [DenseGkrPoint.receive] at got
  split at got
  next ok =>
    have len : (DenseCausal.lead v ++ ws.take 192).length = 330 := ok.2.2.2.1
    rw [List.length_append,wide] at len
    have size : (ws.take 192).length = 192 := by omega
    have cat : DenseCausal.lead v ++ ws.take 192 =
        (DenseCausal.lead v ++ ws.take 192) ++ [] := (List.append_nil _).symm
    obtain ⟨lo,hi⟩ := DenseGenReturn.zeros wide cat
    have part := (DenseGenReturn.extract wide size cat).1
    change DenseGkrReceived.fromTape s.jobs v s.extra
      (DenseCausal.lead v ++ ws.take 192) = some a at got
    rw [DenseGkrReceived.fromTape,lo,hi,part] at got
    have eq : a = sentHead s v ws := (Option.some.inj got).symm
    refine ⟨eq,?_⟩
    rw [eq]
    change (v.tops ++ s.extra ++ v.init).length = 178
    have tops : v.tops.length = 8 := ok.2.1
    have cap : v.init.length = 128 := ok.2.2.1
    rw [List.length_append,List.length_append,tops,s.width,cap]
  next => contradiction

theorem identify (m n : Nat) (f : Feed) {H : Oracle} {a : Head}
    (got : (sender (entry q m n f) H).value = some a) :
    ∃ s ws, (q.live H).value = some s ∧ 6 ≤ n ∧
      f s (setupAt s H).v (setupAt s H).start (runAt m n s H).value.history = some ws ∧
      a = sentHead s (setupAt s H).v ws ∧ a.initial.length = 178 := by
  rw [DenseGkrPoint.sender_at] at got
  change receive (entry q m n f H).value = some a at got
  cases on : (q.live H).value with
  | none =>
    rw [no_source q m n f on] at got
    cases got
  | some s =>
    rw [continuing q m n f on] at got
    let b := setupAt s H
    let hs := (runAt m n s H).value.history
    change receive (output n f s b.v b.start hs) = some a at got
    rw [output] at got
    split at got
    next enough =>
      cases out : f s b.v b.start hs with
      | none => rw [out] at got; cases got
      | some ws =>
        rw [out,Option.map_some] at got
        exact ⟨s,ws,rfl,enough,out,read_packet (setup_header s H).2 got⟩
    next => cases got

theorem generated_clean (m n : Nat) (H : Oracle) :
    ¬ erased m (sender (entry q m n produced)) H := by
  rintro ⟨a,got,_,wrong,_⟩
  obtain ⟨s,ws,_,_,out,eq,_⟩ := identify q m n produced got
  have w : columns s (setupAt s H).v = ws := Option.some.inj out
  apply wrong
  rw [eq]
  change Weighted.Matches s.jobs (setupAt s H).v.tops s.extra 6 (ws.take 192)
  rw [← w,List.take_of_length_le (width s (setupAt s H).v).le]
  exact columns_match s (setupAt s H).v


/-! Canonical limbs follow from the final multiplication in each
reduction. This is independent of any receipt or later field test. -/

theorem last_product (x : Nat → Ext.Elem) (k j : Nat) (i : Fin 6) :
    (Reduction.collapse x (k+1) j i).toNat < RetainedEpilogue.Unified.prime := by
  rw [Reduction.collapse]
  exact Ext.mul_valid _ _ i

theorem valid_source (x y : Nat → Ext.Elem) (j : Nat) (i : Fin 6) :
    (DenseOrigin.source x y 20 j i).toNat < RetainedEpilogue.Unified.prime := by
  rw [DenseOrigin.source]
  split
  · exact last_product x 19 j i
  · exact last_product y 19 (j-16) i

theorem frame_valid (s : Source) (v : View) : Reduction.frame (columns s v) 6 = true := by
  rw [Reduction.frame,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  refine ⟨(width s v).trans (by decide),?_⟩
  intro w mem
  apply decide_eq_true
  unfold columns DenseOrigin.frame DenseOrigin.flattened at mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact valid_source _ _ (i.val / 6) ⟨i.val % 6,Nat.mod_lt _ (by decide)⟩

theorem exact_packet (s : Source) (H : Oracle) :
    let v := (setupAt s H).v
    let frame := columns s v
    let x := packet s v frame
    DenseGkrPoint.wellSized x ∧
      receive (some x) = some (header s.jobs v s.extra 0 0 frame) := by
  intro v frame x
  have top : v.tops.length = 8 := s.top
  have lead : (DenseCausal.lead v).length = 138 := (setup_header s H).2
  have cut : (v.tops ++ v.init).length = 136 := by
    rw [DenseCausal.lead,List.length_append] at lead
    change _ + 2 = 138 at lead
    omega
  have cap : v.init.length = 128 := by
    rw [List.length_append,top] at cut
    omega
  have len : frame.length = 192 := width s v
  have dataEq : x.words = DenseCausal.lead v ++ frame := by
    change DenseCausal.lead v ++ frame.take 192 = _
    rw [List.take_of_length_le len.le]
  have cat : x.words = (DenseCausal.lead v ++ frame) ++ [] := dataEq.trans (List.append_nil _).symm
  obtain ⟨lo,hi⟩ := DenseGenReturn.zeros lead cat
  have part := (DenseGenReturn.extract lead len cat).1
  have ok : DenseGkrPoint.wellSized x := by
    refine ⟨s.width,top,cap,?_,?_,?_⟩
    · rw [dataEq,List.length_append,lead,len]
    · change x.words.take 136 = v.tops ++ v.init
      rw [dataEq,DenseCausal.lead,List.append_assoc,← cut,List.take_left]
    · rw [part]
      exact frame_valid s v
  refine ⟨ok,?_⟩
  rw [DenseGkrPoint.receive,ite_eq_left ok]
  change DenseGkrReceived.fromTape s.jobs v s.extra x.words = _
  rewrite [DenseGkrReceived.fromTape,lo,hi,part]
  rfl

theorem generated_head (m n : Nat) {H : Oracle} {s : Source}
    (on : (q.live H).value = some s) (enough : 6 ≤ n) :
    let v := (setupAt s H).v
    (sender (entry q m n produced) H).value =
      some (header s.jobs v s.extra 0 0 (columns s v)) := by
  rw [DenseGkrPoint.sender_at,generated q m n on enough]
  exact (exact_packet s H).2

/-! The concrete endpoint uses the same registered slot. Its evidence
identifies a real memory block. It supplies no replay claim on any
other table and no equality to an independently selected file. -/

theorem physical {p : Plan} {z : MemoryOccurrence.Block}
    (reg : q.plan = some p)
    (cert : DenseFirstSelection.Certified p.input (DenseFirstSelection.clock q.bound q.engine) z)
    (m : Nat) :
    ∃ s, (q.live concrete).value = some s ∧ s.jobs = p.jobs ∧
      s.base = p.input.view ∧ s.extra = z.job.reduced ∧
      (entry q m 6 produced concrete).value =
        some (packet s (setupAt s concrete).v (columns s (setupAt s concrete).v)) := by
  obtain ⟨s,live,jobs,base,_,ext⟩ :=
    DenseFirstSelection.physicalRoute cert (q.calendar p.code) p.jobs
  have on : (q.live concrete).value = some s := by
    rw [plan_route q reg]
    exact live
  exact ⟨s,on,jobs,base,ext,generated q m 6 on le_rfl⟩

open BudgetProjection (Evidence)

theorem from_readers [DecidableEq U]
    {bits : Nat} {bad : Adapter.Reader} {reg : SourceReadback.Log}
    {ev : Evidence Word} {src : SubmissionBinding.Source} {row : SubmissionBinding.Row U Word}
    {snaps : List DispatchRecord.Snapshot} {f : MemoryAttribution.Files}
    {t : MemoryAttribution.Trace} {active : MemoryReservation.Active}
    {raw : MemoryOccurrence.Bundle} {out : MemoryOccurrence.Output} {o : Opening}
    (cert : SourceReadback.Certificate bits bad reg q.commands q.bound q.engine ev src row)
    (snap : DispatchRecord.check q.bound q.engine (Chronology.seen ev.journal)
      row.observed.frames snaps = true)
    (ord : MemoryAttribution.resolve f q.commands q.bound.app.scope q.table row.ticket = some o)
    (joined : MemoryAttribution.join q.bound q.engine ev.journal f = some (t,active))
    (ok : MemoryOccurrence.check bits bad reg q.commands q.bound q.engine ev src raw = some out)
    (head : DenseFirstExternal.headCheck q.bound q.engine [] (DenseFirstSelection.owner f.src)
      raw out = true) (m : Nat) :
    ∃ (w : Recipe) (z : MemoryOccurrence.Block) (zs : List MemoryOccurrence.Block) (s : Source),
      DenseFirstResidual.Slot q.commands q.bound.app.scope q.table o w ∧
      q.plan = some (DenseFirstResidual.input o w) ∧ out.blocks = z :: zs ∧
      z.job.winner = t.report.winner ∧ z.job.reduced = w.fields.extra ∧
      (q.live concrete).value = some s ∧ s.jobs = w.fields.jobs ∧
      s.base = (DenseFirstResidual.input o w).input.view ∧ s.extra = z.job.reduced ∧
      (entry q m 6 produced concrete).value =
        some (packet s (setupAt s concrete).v (columns s (setupAt s concrete).v)) := by
  obtain ⟨w,z,zs,slot,blocks,winner,extra,valid⟩ :=
    DenseFirstResidual.fromReaders cert snap ord joined ok head
  have index := (registry q slot).1
  obtain ⟨s,live,jobs,base,ext,post⟩ := physical q index valid m
  exact ⟨w,z,zs,s,slot,index,blocks,winner,extra,live,jobs,base,ext,post⟩

#print axioms width
#print axioms six_reference
#print axioms columns_match
#print axioms generated
#print axioms pending
#print axioms generated_wire
#print axioms posted
#print axioms through_post
#print axioms read_packet
#print axioms identify
#print axioms generated_clean
#print axioms last_product
#print axioms valid_source
#print axioms frame_valid
#print axioms exact_packet
#print axioms generated_head
#print axioms physical
#print axioms from_readers

/-! Distinguish a preselected frame from a frame selected using the
first reply. In the latter case, the key is necessarily old. -/

open DenseGkrPoint (sourceGate known afterCost estimate pool)

theorem same_key (s : Source) (H : Oracle) (ws : Words) :
    (sourceGate (sentHead s (setupAt s H).v ws) H).key =
      DenseGkrPosted.publicKey (setupAt s H).start H := by
  let k := DenseLookup.root (setupAt s H).start
  change List.ofFn ((DenseCascade.hashes H).hash k).get = List.ofFn (H k)
  rw [DenseCascade.lanes]

theorem six_cost (space : 1712 ≤ m+10) (f : Feed) (r : Nat) {H : Oracle} {a : Head}
    (got : (sender (entry q m 6 f) H).value = some a) :
    let g := sourceGate a H
    let p := before m (sender (entry q m 6 f))
    let ks := keys (q.live H).log
    pool (ks ++ [g.key]) ≤ 6 ∧
    upper r p H = if g.key ∈ ks then afterCost (known p H) * volume
      else estimate a (ks ++ [g.key]) r := by
  intro g p ks
  have width := (show a.initial.length = 178 from by
    obtain ⟨_,_,_,_,_,_,len⟩ := identify q m 6 f got
    exact len)
  have room : a.initial.length ≤ m+10 := by omega
  have keyEq : keys (p H).log = ks := by
    unfold p
    rw [DenseGkrPoint.gate_keys got room width,DenseGkrPoint.sender_at]
    exact before_keys q m f H
  have atG : (p H).value = some g := DenseGkrPoint.gate_value got room
  have le : ks.length ≤ 5 := DenseEightKeys.length ((live_spec q space).bound H)
  have lim : pool ks ≤ 5 := (List.toFinset_card_le ks).trans le
  refine ⟨(DenseGkrPoint.extend_pool ks g.key).trans (Nat.add_le_add_right lim 1),?_⟩
  rewrite [DenseGkrPoint.upper,atG,keyEq]
  rfl

theorem seven_cost (space : 1712 ≤ m+10) (f : Feed) (r : Nat) {H : Oracle} {a : Head}
    (got : (sender (entry q m 7 f) H).value = some a) :
    let p := before m (sender (entry q m 7 f))
    keys (p H).log = keys (q.live H).log ++ [(sourceGate a H).key] ∧
    upper r p H = afterCost (known p H) * volume := by
  intro p
  obtain ⟨s,ws,on,_,_,eq,width⟩ := identify q m 7 f got
  have room : a.initial.length ≤ m+10 := by omega
  have keyEq : keys (p H).log = keys (q.live H).log ++ [(sourceGate a H).key] := by
    unfold p
    rw [DenseGkrPoint.gate_keys got room width,DenseGkrPoint.sender_at]
    have k := after_keys q m f on
    rw [eq,same_key]
    exact k
  have old : (sourceGate a H).key ∈ keys (p H).log := by
    rw [keyEq]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  have atG : (p H).value = some (sourceGate a H) := DenseGkrPoint.gate_value got room
  refine ⟨keyEq,?_⟩
  rw [DenseGkrPoint.upper,atG]
  exact ite_eq_left old

theorem no_charge (m n r : Nat) (f : Feed) (H : Oracle)
    (halt : (sender (entry q m n f) H).value = none) :
    upper r (before m (sender (entry q m n f))) H = 0 ∧
    bill (pause m (sender (entry q m n f)) H) = 0 := by
  constructor
  · rewrite [DenseGkrPoint.upper,DenseGkrPoint.gate_stop (m := m)
      (p := sender (entry q m n f)) (H := H) (Or.inl halt)]
    rfl
  · rewrite [DenseGkrReceived.pause_stop m _ H halt]
    rfl

#print axioms same_key
#print axioms six_cost
#print axioms seven_cost
#print axioms no_charge

/-! The comparator is used only after selection. It checks two finite
lists. Job functions are recovered from the slot. The top words and cap
are forced by the leading 136 words. No other owner fields enter Head. -/

def agrees (z : Option Frame330) (d : Submission) : Prop :=
  match z with
  | none => False
  | some x => x.external = d.e ∧ x.words = d.tape.take 330

def compareWords (z : Option Frame330) (e tape : Words) : Bool :=
  match z with
  | none => false
  | some x => x.external == e && x.words == tape.take 330

theorem compare_iff (z : Option Frame330) (d : Submission) :
    compareWords z d.e d.tape = true ↔ agrees z d := by
  cases z with
  | none => simp [compareWords,agrees]
  | some x =>
    simp only [compareWords,agrees,Bool.and_eq_true,beq_iff_eq]

theorem owner_prefix {s : Source} {H : Oracle} {ws : Words}
    {d : Submission} {u : DenseGkr.State} (run : begins d u)
    (eq : (packet s (setupAt s H).v ws).words = d.tape.take 330) :
    (setupAt s H).v.tops = d.view.tops ∧ (setupAt s H).v.init = d.view.init := by
  let v := (setupAt s H).v
  have top : v.tops.length = 8 := s.top
  have wide : (DenseCausal.lead v).length = 138 := (setup_header s H).2
  have len : (v.tops ++ v.init).length = 136 := by
    rw [DenseCausal.lead,List.length_append] at wide
    change _ + 2 = 138 at wide
    omega
  have front : (d.tape.take 330).take 136 = d.view.tops ++ d.view.init :=
    (DenseGkrPoint.prefix_frame run).2.2.2.2.1
  change (v.tops ++ v.init ++ [0,0]) ++ ws.take 192 = d.tape.take 330 at eq
  rw [← eq,List.append_assoc,← len,List.take_left] at front
  have tt := (DenseGkrPoint.prefix_sizes run).2.1
  have t : v.tops = d.view.tops := by
    calc
      v.tops = (v.tops ++ v.init).take 8 := by rw [← top,List.take_left]
      _ = (d.view.tops ++ d.view.init).take 8 := by rw [front]
      _ = d.view.tops := by rw [← tt,List.take_left]
  rw [t] at front
  exact ⟨t,List.append_cancel_left front⟩

theorem same_read {x : Frame330} {d : Submission} {u : DenseGkr.State}
    (run : begins d u) (jobs : x.jobs = d.jobs) (tops : x.view.tops = d.view.tops)
    (cap : x.view.init = d.view.init) (ext : x.external = d.e)
    (tape : x.words = d.tape.take 330) :
    receive (some x) = receive (some (snapshot d)) := by
  have ok := DenseGkrPoint.prefix_frame run
  have good : DenseGkrPoint.wellSized x := by
    rw [DenseGkrPoint.wellSized,ext,tops,cap,tape]
    exact ok
  rw [DenseGkrPoint.receive,DenseGkrPoint.receive,ite_eq_left good,ite_eq_left ok]
  change DenseGkrReceived.fromTape x.jobs x.view x.external x.words =
    DenseGkrReceived.fromTape d.jobs d.view d.e (d.tape.take 330)
  rw [jobs,ext,tape]
  unfold DenseGkrPoint.begins at run
  obtain ⟨_,_,_,left,right,part,_⟩ := DenseGkr.checked_front run
  rewrite [DenseGkrReceived.opened (jobs := d.jobs) (v := x.view) (e := d.e) left right part,
    DenseGkrReceived.opened (jobs := d.jobs) (v := d.view) (e := d.e) left right part]
  simp only [header,tops,cap]

theorem projection (m n : Nat) (f : Feed) {H : Oracle} {p : Plan}
    (reg : q.plan = some p) {d : Submission} (jobs : d.jobs = p.jobs)
    {u : DenseGkr.State} (run : begins d u)
    (link : agrees (entry q m n f H).value d) :
    (sender (entry q m n f) H).value = receive (some (snapshot d)) := by
  rw [DenseGkrPoint.sender_at]
  cases on : (q.live H).value with
  | none =>
    rw [no_source q m n f on] at link
    exact False.elim link
  | some s =>
    have j := (delivered q reg on).2.1
    rw [continuing q m n f on] at link ⊢
    let b := setupAt s H
    let hs := (runAt m n s H).value.history
    change agrees (output n f s b.v b.start hs) d at link
    change receive (output n f s b.v b.start hs) = _
    rw [output] at link ⊢
    by_cases enough : 6 ≤ n
    · rw [ite_eq_left enough] at link ⊢
      cases out : f s b.v b.start hs with
      | none =>
        rw [out] at link
        exact False.elim link
      | some ws =>
        rw [out,Option.map_some] at link
        have e : s.extra = d.e := link.1
        have w : (packet s b.v ws).words = d.tape.take 330 := link.2
        have own := owner_prefix (s := s) (H := H) (ws := ws) run w
        exact same_read (x := packet s b.v ws) run (j.trans jobs.symm) own.1 own.2 e w
    · rw [ite_eq_right enough] at link
      exact False.elim link

/-- In particular the verifier projection is forced at an actual begin,
including the supplied reference and both nonce limbs. -/
theorem projected_head (m n : Nat) (f : Feed) {H : Oracle} {p : Plan}
    (reg : q.plan = some p) {d : Submission} (jobs : d.jobs = p.jobs)
    {u : DenseGkr.State} (run : begins d u)
    (link : agrees (entry q m n f H).value d) :
    let a := header d.jobs d.view d.e 0 0 d.ref
    d.tape[136]? = some 0 ∧ d.tape[137]? = some 0 ∧
    (d.tape.drop 138).take 192 = d.ref ∧
    (sender (entry q m n f) H).value = some a ∧ a.initial.length = 178 ∧
    (pre a concrete).value.layer concrete = u.layer := by
  have same := projection q m n f reg jobs run link
  have ok := DenseGkrPoint.prefix_frame run
  unfold DenseGkrPoint.begins at run
  obtain ⟨lo,hi,_,left,right,part,_,layer,_⟩ := DenseGkr.checked_front run
  have atHead : (sender (entry q m n f) H).value =
      some (header d.jobs d.view d.e lo hi d.ref) := by
    rw [same,DenseGkrPoint.receive,ite_eq_left ok]
    exact DenseGkrReceived.opened (jobs := d.jobs) (v := d.view) (e := d.e) left right part
  obtain ⟨_,_,_,_,_,eq,len⟩ := identify q m n f atHead
  have l : lo = 0 := congrArg Head.lo eq
  have h : hi = 0 := congrArg Head.hi eq
  subst lo
  subst hi
  exact ⟨left,right,part,atHead,len,
    (DenseGkrReceived.start_eq d.jobs d.view d.e 0 0 d.ref).trans layer.symm⟩

/-- The genuine sender can only encounter an incorrect received frame
on a file outside the two-list comparison, including absence. -/
theorem generated_gap (m n : Nat) {H : Oracle} {p : Plan} (reg : q.plan = some p)
    {d : Submission} (jobs : d.jobs = p.jobs) {u : DenseGkr.State} (run : begins d u)
    (wrong : ¬ Weighted.Matches d.jobs d.view.tops d.e 6 d.ref) :
    ¬ agrees (entry q m n produced H).value d := by
  intro link
  obtain ⟨_,_,_,got,_,_⟩ := projected_head q m n produced reg jobs run link
  obtain ⟨s,ws,_,_,out,eq,_⟩ := identify q m n produced got
  have w : columns s (setupAt s H).v = ws := Option.some.inj out
  have bad : wrongFrame (header d.jobs d.view d.e 0 0 d.ref) := wrong
  rw [eq] at bad
  apply bad
  change Weighted.Matches s.jobs (setupAt s H).v.tops s.extra 6 (ws.take 192)
  rw [← w,List.take_of_length_le (width s (setupAt s H).v).le]
  exact columns_match s (setupAt s H).v

#print axioms compare_iff
#print axioms owner_prefix
#print axioms same_read
#print axioms projection
#print axioms projected_head
#print axioms generated_gap

/-! The six ordinary calls at verifier entry, with the actual fixed
custom-IV step in between. Equality of their observed ordinary replies
suffices for deterministic transfer of the layer. -/

def readSix (a : Head) : Call Layer :=
  nextCall (pre a) fun c =>
    nextCall (DenseJournal.read c.key) fun last =>
      DenseJournal.fixed
        (DenseGkrPosted.enter c.src.frame c.lookupSeed c.second c.third last)

theorem readSix_checked (a : Head) (room : a.initial.length ≤ m+10) :
    Checked m (readSix a) := by
  unfold readSix
  apply DenseJournal.compose (DenseGkrReceived.pre_checked a room)
  intro c
  have len : c.key.length ≤ m+10 := by
    rw [DenseGkrReceived.key_len]
    omega
  apply DenseJournal.compose (DenseJournal.ordinary len)
  intro last
  exact DenseJournal.constant _ _

theorem readSix_log (a : Head) (H : Oracle) :
    let c := (pre a H).value
    let k := DenseGkrPoint.nonceKey a H
    let j := (sourceGate a H).key
    let u := List.ofFn c.firstBlock
    let v := List.ofFn c.second
    readSix a H = ⟨c.layer H,
      [.full a.initial (H a.initial),.full k (H k),.full j (H j),
        .full u (H u),.full v (H v),.full c.key (H c.key)]⟩ := rfl

def zeroHead (d : Submission) := header d.jobs d.view d.e 0 0 d.ref

def correctAt (d : Submission) (l : Layer) :=
  Local.correct (Weighted.batch d.jobs d.view.tops d.e 6 l.base) [] l.point l.request

/-- This event uses the actual checked initial state, before a first
product round can correct any remaining discrepancy. -/
def corrected (d : Submission) :=
  d.bad ∧ ∃ u, begins d u ∧ correctAt d u.layer

def replyGap (d : Submission) (H : Oracle) :=
  ¬ DenseDriver.Fits H (readSix (zeroHead d) concrete).log

/-- A failed transfer remains explicit. The comparison uses exactly
the six verifier addresses, and never the future acceptance bit. -/
theorem correction (space : 1712 ≤ m+10) (n : Nat) (f : Feed)
    {H : Oracle} {p : Plan} (reg : q.plan = some p)
    {d : Submission} (jobs : d.jobs = p.jobs) (ev : corrected d) :
    ¬ agrees (entry q m n f H).value d ∨ replyGap d H ∨
      erased m (sender (entry q m n f)) H := by
  obtain ⟨⟨_,bad⟩,u,run,yes⟩ := ev
  by_cases same : agrees (entry q m n f H).value d
  · right
    obtain ⟨_,_,_,got,len,layer⟩ := projected_head q m n f reg jobs run same
    have room : (zeroHead d).initial.length ≤ m+10 :=
      len.le.trans (by omega)
    by_cases fit : DenseDriver.Fits H (readSix (zeroHead d) concrete).log
    · right
      refine ⟨zeroHead d,got,room,bad,?_⟩
      have rep := (readSix_checked (zeroHead d) room).replay concrete H fit
      have atLayer : (readSix (zeroHead d) H).value = u.layer :=
        (congrArg DenseJournal.Entry.value rep.symm).trans layer
      change correctAt d (readSix (zeroHead d) H).value
      rw [atLayer]
      exact yes
    · exact Or.inl fit
  · exact Or.inl same

theorem mismatch_ledger {d : Submission} (bad : d.bad) :
    ∃ s u xs, DenseFoldResidual.Checked d s u xs ∧
      DenseGkrReceived.Located d s u xs ∧
      ∃ a, begins d a ∧ (corrected d ∨ ¬ correctAt d a.layer) := by
  obtain ⟨s,u,xs,h⟩ := DenseFoldResidual.registered (d := d) bad.1
  have front := h.verified.front
  simp only [DenseWhir.front,Bind.bind,Option.bind_eq_some_iff] at front
  obtain ⟨a,run,_⟩ := front
  refine ⟨s,u,xs,h,DenseGkrReceived.refine_ledger (d := d) (h.cover bad.2),a,run,?_⟩
  by_cases yes : correctAt d a.layer
  · exact Or.inl ⟨bad,a,run,yes⟩
  · exact Or.inr yes

/-! Reuse the registered row reader. The file map and index can be
chosen after the entire trial. Indexing occurrences preserves repetitions,
missing and discarded attempts, irrespective of focus or request bits. -/

variable {A : Type}
open DenseFirstResidual (Row Records readRow)

def fileAt (p : Plan) (row : DenseFirstResidual.Row A) (d : Submission) :=
  ∃ bytes y, row.file = some bytes ∧ ActionReadback.unpack bytes = some y ∧
    d = submission p.jobs y ∧ d.ok = true

theorem reader_iff (cal : Calendars) (p : Plan) (row : DenseFirstResidual.Row A) (x : Population m) :
    (∃ d, fileAt p row d) ↔ ∃ b r, readRow cal p row x = some (b,r) := by
  constructor
  · rintro ⟨d,bytes,y,file,rd,eq,ok⟩
    subst d
    let z := DenseFirstSelection.parse (submission p.jobs y) ok
    let pair := DenseFirstSelection.observed (cal p.code) (submission p.jobs y) z
    refine ⟨pair.1,pair.2,?_⟩
    simp only [readRow,DenseFirstSelection.select,file,rd,Option.bind_eq_bind,Option.bind,
      DenseFirstSelection.receive,dite_eq_left ok]
    all_goals rfl
  · rintro ⟨b,r,hit⟩
    obtain ⟨bytes,y,z,file,rd,_⟩ := DenseFirstSelection.observedAt (p := p) (cal := cal)
      (raw := fun _ => row.file) (x := x) hit
    exact ⟨submission p.jobs y,bytes,y,file,rd,rfl,z.check.registration⟩

theorem file_fields {p : Plan} {row : DenseFirstResidual.Row A} {d : Submission} (atFile : fileAt p row d) :
    d.jobs = p.jobs ∧
    ∃ y : ActionReadback.Data, row.file = some (y.map NC4.Sparse.bytesOf) ∧
      d.owner = y.owner ∧ d.e = y.challenges ∧ d.ref = ActionReadback.reference y ∧
      d.tape = y.proof ∧ d.view = App.parse y.owner ∧ d.owner = App.image d.view := by
  obtain ⟨bytes,y,file,rd,eq,ok⟩ := atFile
  have canon := (App.canonical_owner (DenseFirstSelection.parse d ok).check.decoded).2.2.2.1
  rw [ActionReadback.unpack_iff.mp rd] at file
  subst d
  exact ⟨rfl,y,file,rfl,rfl,rfl,rfl,rfl,canon⟩

def selected (p : Plan) (h : Records m A) (x : Population m) (d : Submission) :=
  ∃ (i : Nat) (row : DenseFirstResidual.Row A), (h x).rows[i]? = some row ∧ fileAt p row d

theorem selected_jobs {p : Plan} {h : Records m A} {x : Population m} {d : Submission}
    (hit : selected p h x d) : d.jobs = p.jobs := by
  obtain ⟨_,_,_,rd⟩ := hit
  exact (file_fields rd).1

theorem selected_position {p : Plan} {h : Records m A} {x : Population m} {d : Submission}
    (hit : selected p h x d) :
    let hist := DenseFirstResidual.project q.calendar p q.live h x
    hist.focus = (h x).focus ∧
    ∃ (i : Nat) (row : DenseFirstResidual.Row A), (h x).rows[i]? = some row ∧ fileAt p row d ∧
      hist.rows[i]? = some (DenseFirstResidual.attach q.calendar p q.live x row) ∧
      ∃ b r, readRow q.calendar p row x = some (b,r) := by
  intro hist
  obtain ⟨i,row,pos,file⟩ := hit
  have all := DenseFirstResidual.census q.calendar p q.live h x
  refine ⟨all.2.1,i,row,pos,file,?_,(reader_iff q.calendar p row x).mp ⟨d,file⟩⟩
  unfold hist
  rw [all.2.2 i,pos,Option.map_some]

#print axioms readSix_checked
#print axioms readSix_log
#print axioms correction
#print axioms mismatch_ledger
#print axioms reader_iff
#print axioms file_fields
#print axioms selected_jobs
#print axioms selected_position

/-! Ordinary count and one shared transfer. A caller may union its
other events into 'other' *before* applying the transfer. The cardinality
certificate itself uses no shared-experiment slack. -/

def tables (m n : Nat) (f : Feed) : Finset (Blocks.Table m) :=
  univ.filter fun t => erased m (sender (entry q m n f)) (oracle t)

def cost (m n : Nat) (f : Feed) (r : Nat) :=
  let p := sender (entry q m n f)
  (∑ t : Blocks.Table m, upper r (before m p) (oracle t)) * 2^209 +
    ((∑ t : Blocks.Table m, bill (pause m p (oracle t))) * 2^17) * volume^3

theorem ordinary (space : 1712 ≤ m+10) (n : Nat) (f : Feed) (r : Nat)
    (later : Blocks.Table m → Prop) :
    (univ.filter fun t : Blocks.Table m =>
      erased m (sender (entry q m n f)) (oracle t) ∧ later t).card * 2^209 * volume^3 ≤
        cost q m n f r :=
  DenseGkrPoint.from_330 (checked q space n f) r later

theorem counted (space : 1712 ≤ m+10) (n : Nat) (f : Feed) (r : Nat) :
    (tables q m n f).card * 2^209 * volume^3 ≤ cost q m n f r := by
  simpa only [tables,and_true] using ordinary q space n f r (fun _ => True)

theorem generated_empty (m n : Nat) : tables q m n produced = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t h
  exact generated_clean q m n (oracle t) (mem_filter.mp h).2

theorem union_count (space : 1712 ≤ m+10) (n : Nat) (f : Feed) (r : Nat)
    (other : Finset (Blocks.Table m)) :
    (other ∪ tables q m n f).card * 2^209 * volume^3 ≤
      other.card * 2^209 * volume^3 + cost q m n f r := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_union_le other
    (tables q m n f)))).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.le_refl _) (counted q space n f r)


/-- Test the received frame on the sampled table itself. The file can
be selected later. Both nonce words here are read from that file, before
any comparison to the worker. There is no equality to concrete replies. -/
def idealHit (d : Submission) (H : Oracle) :=
  d.bad ∧ ∃ lo hi, d.tape[136]? = some lo ∧ d.tape[137]? = some hi ∧
    correctAt d (readSix (header d.jobs d.view d.e lo hi d.ref) H).value

theorem ideal_inclusion (space : 1712 ≤ m+10) (n : Nat) (f : Feed)
    {p : Plan} (reg : q.plan = some p) {h : Records m A} {x : Population m}
    {d : Submission} (file : selected p h x d) (hit : idealHit d (oracle (sample x))) :
    compareWords (entry q m n f (oracle (sample x))).value d.e d.tape = false ∨
      sample x ∈ tables q m n f := by
  let H := oracle (sample x)
  obtain ⟨bad,lo,hi,left,right,yes⟩ := hit
  obtain ⟨_,_,_,_,_,a,run,_⟩ := mismatch_ledger bad
  by_cases link : agrees (entry q m n f H).value d
  · obtain ⟨l,h₀,_,got,len,_⟩ := projected_head q m n f reg (selected_jobs file) run link
    have leq : lo = 0 := Option.some.inj (left.symm.trans l)
    have heq : hi = 0 := Option.some.inj (right.symm.trans h₀)
    subst lo
    subst hi
    right
    apply mem_filter.mpr
    exact ⟨mem_univ _,zeroHead d,got,len.le.trans (by omega),bad.2,yes⟩
  · left
    exact Bool.eq_false_iff.mpr (fun ok => link ((compare_iff _ d).mp ok))

/-- One table set covers every matching occurrence, including arbitrary
joint choices of index, stopping condition and file. -/
theorem any_index (space : 1712 ≤ m+10) (n : Nat) (f : Feed)
    {p : Plan} (reg : q.plan = some p) (h : Records m A)
    (later : Population m → Prop) (x : Population m)
    (event : later x ∧ ∃ d, selected p h x d ∧ idealHit d (oracle (sample x)) ∧
      compareWords (entry q m n f (oracle (sample x))).value d.e d.tape = true) :
    sample x ∈ tables q m n f := by
  obtain ⟨_,d,file,hit,yes⟩ := event
  rcases ideal_inclusion q space n f reg file hit with no | paid
  · rw [yes] at no
    contradiction
  · exact paid

def discrepancy (p : Plan) (h : Records m A) (x : Population m) :=
  ∃ d, selected p h x d ∧ d.bad

/-- Distinguish a failed stream comparison, a failed ordinary-reply
comparison, and an incorrect request continuing to the product rounds. -/
def rest (n : Nat) (f : Feed) (p : Plan) (h : Records m A) (x : Population m) :=
  let H := oracle (sample x)
  ∃ d, selected p h x d ∧ d.bad ∧
    ((¬ agrees (entry q m n f H).value d) ∨ replyGap d H ∨
      ∃ a, begins d a ∧ ¬ correctAt d a.layer)

theorem inclusion (space : 1712 ≤ m+10) (n : Nat) (f : Feed) {p : Plan}
    (reg : q.plan = some p) (h : Records m A) (x : Population m)
    (event : discrepancy p h x) :
    rest q n f p h x ∨ sample x ∈ tables q m n f := by
  obtain ⟨d,hit,bad⟩ := event
  obtain ⟨_,_,_,_,_,a,run,part⟩ := mismatch_ledger bad
  rcases part with healed | later
  · rcases correction q space n f (H := oracle (sample x)) reg (selected_jobs hit) healed
      with miss | gap | paid
    · exact Or.inl ⟨d,hit,bad,Or.inl miss⟩
    · exact Or.inl ⟨d,hit,bad,Or.inr (Or.inl gap)⟩
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,paid⟩)
  · exact Or.inl ⟨d,hit,bad,Or.inr (Or.inr ⟨a,run,later⟩)⟩

theorem generated_discrepancy (n : Nat) {p : Plan} (reg : q.plan = some p)
    {h : Records m A} {x : Population m} (event : discrepancy p h x) :
    ∃ d, selected p h x d ∧ d.bad ∧
      compareWords (entry q m n produced (oracle (sample x))).value d.e d.tape = false := by
  obtain ⟨d,hit,bad⟩ := event
  obtain ⟨_,_,_,_,_,a,run,_⟩ := mismatch_ledger bad
  refine ⟨d,hit,bad,?_⟩
  apply Bool.eq_false_iff.mpr
  intro yes
  exact generated_gap q m n (H := oracle (sample x)) reg (selected_jobs hit) run bad.2
    ((compare_iff _ d).mp yes)

theorem density (b : Finset (Blocks.Table m)) :
    chance (fun x : Population m => sample x ∈ b) ≤
      (b.card : ℚ) / Fintype.card (Blocks.Table m) + 2 / (2 : ℚ)^256 := by
  let f : Blocks.Table m → ℚ := fun t => if t ∈ b then 1 else 0
  have price := DenseWorkGate.experiment f (by intro t; unfold f; split <;> norm_num)
  have avg_eq : avg f = (b.card : ℚ) / Fintype.card (Blocks.Table m) := by
    simp [avg,f]
  have mono : chance (fun x : Population m => sample x ∈ b) ≤
      avg (fun x => f (sample x)) := by
    unfold chance avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro x _
    by_cases mem : sample x ∈ b <;> simp [f,mem]
  have le : avg (fun x => f (sample x)) - avg f ≤ 2 / (2 : ℚ)^256 :=
    (abs_le.mp price).2
  rw [← avg_eq]
  exact mono.trans (by linarith)

/-- One comparison on the entire union, retaining all rows at their
original indices. For integration with an existing transfer use inclusion
and union_count directly, without adding a second transfer fee. -/
theorem population (space : 1712 ≤ m+10) (n : Nat) (f : Feed) {p : Plan}
    (reg : q.plan = some p) (h : Records m A) (other : Finset (Blocks.Table m)) :
    chance (fun x => discrepancy p h x ∨ sample x ∈ other) ≤
      chance (rest q n f p h) +
        (((other ∪ tables q m n f).card : ℚ) / Fintype.card (Blocks.Table m) +
          2 / (2 : ℚ)^256) := by
  have cover (x : Population m) (ev : discrepancy p h x ∨ sample x ∈ other) :
      rest q n f p h x ∨ sample x ∈ other ∪ tables q m n f := by
    rcases ev with received | priorEvent
    · exact (inclusion q space n f reg h x received).imp_right (mem_union_right other)
    · exact Or.inr (mem_union_left _ priorEvent)
  exact (DenseCallerCharge.Admission.subadd
    (fun x => discrepancy p h x ∨ sample x ∈ other) (rest q n f p h)
    (fun x => sample x ∈ other ∪ tables q m n f) cover).trans
    (add_le_add le_rfl (density (other ∪ tables q m n f)))

#print axioms ordinary
#print axioms counted
#print axioms generated_empty
#print axioms union_count
#print axioms ideal_inclusion
#print axioms any_index
#print axioms inclusion
#print axioms generated_discrepancy
#print axioms density
#print axioms population

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGkrEntry
end
