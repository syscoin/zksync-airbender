import NativeUnifiedExt
import NativeWorkQuantumPoly
import NativeWorkEntryBudget
import NativeWorkFirstJointResidual
import NativeWorkGkrEntry
import NativeWorkGkrPoint
import NativeWorkGkrReceived
import NativeWorkGkrPorts
import NativeWorkGkrLocal
import NativeWorkCompressionGate
import NativeWorkCompressionRounds
import NativeWorkCompressionCaller
import NativeWorkActionReadback
import NativeWorkFirstAdaptive
import NativeWorkFirstSelection
import NativeWorkFirstJoint
import NativeWorkFirstChronology
import NativeWorkFirstResidual
import NativeWorkFirstCoverage
import NativeWorkAppReduction
import NativeWorkAppWeighted
import NativeWorkAppDenseCausal
import NativeWorkAppDenseProduct
import NativeWorkAppDenseGkr
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseOrigin
import NativeWorkAppDenseSteps
import NativeWorkAppDenseStages
import NativeWorkAppDenseCubic
import NativeWorkAppDenseMoments
import NativeWorkAppDenseChildren
import NativeWorkAppDenseWindow
import NativeWorkAppDenseGenPoints
import NativeWorkAppDensePrefixOnly
import NativeWorkAppDenseFoldResidual
import NativeWorkAppDenseReceived
import NativeWorkAppDenseWhir
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseDrawPolicy
import NativeWorkAppDenseDrawTree
import NativeWorkAppDenseDrawBoot
import NativeWorkAppDenseMix
import NativeWorkAppDenseLookup
import NativeWorkAppDenseCascade
import NativeWorkAppDenseJournal
import NativeWorkAppDenseDomain
import NativeWorkAppDenseExposure
import NativeWorkAppDenseDriver
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseFirstPopulation
import NativeWorkAppDenseEightKeys
import NativeWorkAppDenseEightLog
import NativeWorkAppDenseEightTrees
import NativeWorkAppDenseCausalSchedule
import NativeWorkAppDenseAffineBase
import NativeWorkAppDenseBaseCall
import NativeWorkAppDenseDepot
import NativeWorkAppDenseGather
import NativeWorkAppDenseSerialFFT

/-!
FF09 v33. Lean 4.35.0. Source 12e8f88f387da63db797f27385ed2bfe0e4e361a.

First product layer of standalone slot six. The generated comparison is
cut at the four regular replies following the lookup worker. The received
path uses its own incoming layer and its own successive cubic answers.
An observation of a file is never substituted for a prior strategy.

The four cubics have fixed seeded transitions. The subsequent split
uses the seeded terminal result and one ordinary link. No distribution
of the seeded results or agreement of concrete and ideal replies is used.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4200000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGkrProduct

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open Syscoin.BabyBear6.E39610A6
open NC4.Sidecar (Word Words)
open Ext (Elem)
open Blocks.Concrete
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open Blocks.WorkQuantum.Bounded.Poly (avg)
open DenseDispatch (Oracle concrete)
open DenseJournal (Call Checked nextCall)
open DenseDomain (oracle)
open DenseFirstJoint (Population sample chance)
open DenseFirstSelection (Plan submission)
open DenseFirstResidual (Records)
open DenseFirstChronology (Source priorKeys)
open DenseFirstPopulation (keys_append)
open DenseEightKeys (keys)
open DenseGkrEntry (Program setupAt setup_header produced columns entry readSix zeroHead
  correctAt selected)
open DenseGkrReceived (Head header)
open DenseGkrPoint (begins)
open DenseFoldResidual (Submission)
open DenseChildren (Quad pack)
open Finset
open scoped Classical

attribute [local instance] pPrime quadFact cubicFact
attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite
attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Fintype.card
attribute [local irreducible] DenseWhir.front DenseWhir.registered DenseWhir.replay DenseGkr.begin?
attribute [local irreducible] DenseMix.run DenseDepot.build DenseSerialFFT.columns
attribute [local irreducible] DenseLaunch.gkr DenseJournal.search DenseContest.search
attribute [local irreducible] DenseDispatch.concrete DenseEightKeys.keys DenseWindow.column
attribute [local irreducible] DenseGkr.plan DenseGkr.runLayer DenseGkr.validRound
attribute [local irreducible] DenseSteps.generate DenseOrigin.frame
attribute [local irreducible] DenseGkrReceived.cubicSet DenseExposure.seen DenseDomain.domain
local notation "dec6" => Host.Tower.decode

variable {U B K A D : Type} {m : Nat}

/-! The same registered controller, now through command ten. These
prefix lemmas specialize the pinned GkrEntry argument to four replies.
The fifth regular request is excluded, also on an early return. -/

def runAt (m n : Nat) (s : Source) :=
  DenseBatchPosting.publicWith (min n 10) m s.jobs s.base s.extra s.select

open DenseBatchPosting (Setup Selector startRows startFrame startLog)
open DenseParallelFifth (tick reports)
open DenseDrawPolicy (signals trigger replies ledger)

theorem four_steps (b : Setup) (H : Oracle) : 4 ≤ (priorKeys b H).length := by
  simp only [priorKeys,DenseBatchPosting.script,DenseGkrPosted.build,DenseGkrPosted.script,
    DenseGkrPosted.start,DenseGkrPosted.keys,List.length_cons]
  omega

theorem routed (m : Nat) (b : Setup) (sel : Selector) (H : Oracle)
    (h : DenseBatchPosting.Header b H) (n : Nat) (short : n ≤ (priorKeys b H).length + 6) :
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
    exact short
  exact DenseFirstChronology.earlyAgreement (H := H) (f := DenseMix.boot)
    (k := (startRows b H).length) same (by rw [run]; exact go)
    (by rw [run]; exact port.clock.le)
    (by rw [run]; exact Nat.lt_of_le_of_lt port.count.le (by decide : 1 < 4)) len

theorem history (m : Nat) (s : Source) (H : Oracle) (i : Nat)
    (le : i ≤ (priorKeys (setupAt s H) H).length) :
    let b := setupAt s H
    let z := DenseBatchPosting.publicWith (i+6) m s.jobs s.base s.extra s.select H
    let k := DenseLookup.header b.v s.extra
    let past := (priorKeys b H).take i
    z.log = (DenseDepot.build (DenseAffineBase.leaves s.jobs) H).log ++
      (.full k (H k) :: (DenseDrawBoot.lookupLog b.start H ++ ledger H past)) ∧
    trigger (signals z.value.history) = some (DenseGkrPosted.publicKey b.start H) ∧
    replies z.value.history = DenseDrawTree.answers H past := by
  intro b z k past
  have h := setup_header s H
  have stop := DenseGkrPosted.pause m b.start b.job b.v b.e H h.2 i le
  have hi : i+6 ≤ (priorKeys b H).length + 6 := Nat.add_le_add_right le 6
  have eq : z =
      let a := DenseMix.run (DenseGkrPosted.caller m b.start b.job b.v b.e)
        (i+6) DenseMix.boot H
      ⟨a.value,(DenseDepot.build (DenseAffineBase.leaves s.jobs) H).log ++
        (.full k (H k) :: a.log)⟩ := by
    unfold z
    rw [DenseBatchPosting.ordered]
    rewrite [← routed m b s.select H h (i+6) hi]
    rfl
  rw [eq]
  refine ⟨?_,stop.2⟩
  exact congrArg (fun xs => (DenseDepot.build (DenseAffineBase.leaves s.jobs) H).log ++
    (DenseDriver.Exposure.full k (H k) :: xs)) stop.1

theorem visible (m : Nat) (s : Source) (H : Oracle) (i : Nat) (small : i ≤ 4) :
    let b := setupAt s H
    let z := runAt m (i+6) s H
    let k := DenseLookup.header b.v s.extra
    let past := (priorKeys b H).take i
    z.log = (DenseDepot.build (DenseAffineBase.leaves s.jobs) H).log ++
      (.full k (H k) :: (DenseDrawBoot.lookupLog b.start H ++ ledger H past)) ∧
    trigger (signals z.value.history) = some (DenseGkrPosted.publicKey b.start H) ∧
    replies z.value.history = DenseDrawTree.answers H past := by
  unfold runAt
  rw [Nat.min_eq_left (by omega : i+6 ≤ 10)]
  exact history m s H i (small.trans (four_steps (setupAt s H) H))

theorem public_keys (m n : Nat) (s : Source) (H : Oracle) :
    keys (runAt m n s H).log =
      (priorKeys (setupAt s H) H).take (min n 10 - 6) := by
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
      (DenseMix.run (DenseBatchPosting.route m b s.select).policy (min n 10)
        DenseMix.boot H).log)) = _
  rw [keys_append,keys_append,depot,head,List.nil_append,List.nil_append]
  exact DenseFirstChronology.allFuel m b s.select H (setup_header s H) (min n 10)

#print axioms four_steps
#print axioms routed
#print axioms history
#print axioms visible
#print axioms public_keys

structure Start where
  src : Head
  layer : Layer

def input (s : Source) (v : View) := header s.jobs v s.extra 0 0 (columns s v)

def ofReplies (s : Source) (v : View) : List Seed → Option Start
  | [d,u,w,z] => some ⟨input s v,DenseGkrPosted.enter (columns s v) d u w z⟩
  | _ => none

def output (n : Nat) (s : Source) (v : View) (hs : List DenseMix.Notice) :=
  if 10 ≤ n then ofReplies s v (replies hs) else none

variable (q : Program U B K)

def prior (m n : Nat) (s : Source) : Call (Option Start) :=
  nextCall (DenseDepot.build (DenseAffineBase.leaves s.jobs)) fun img =>
    let v := DenseBaseCall.input s.base img
    nextCall (DenseJournal.read (DenseLookup.header v s.extra)) fun seed =>
      let b : DenseBatchPosting.Setup := ⟨s.jobs 6,v,s.extra,seed,false⟩
      nextCall (DenseMix.run (DenseBatchPosting.route m b s.select).policy
        (min n 10) DenseMix.boot) fun z =>
          DenseJournal.fixed (output n s v z.history)

def follow (m n : Nat) : Option Source → Call (Option Start)
  | none => DenseJournal.fixed none
  | some s => prior m n s

def cut (m n : Nat) := nextCall q.live (follow m n)

theorem prior_checked (space : 1712 ≤ m+10) (n : Nat) (s : Source) :
    Checked m (prior m n s) := by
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

theorem checked (space : 1712 ≤ m+10) (n : Nat) :
    Checked m (cut q m n) := by
  unfold cut
  apply DenseJournal.compose (DenseGkrEntry.live_spec q space).ok
  intro x
  cases x with
  | none => exact DenseJournal.constant _ _
  | some s => exact prior_checked space n s

theorem conserved (space : 1712 ≤ m+10) (n : Nat) :
    (∑ a ∈ DenseJournal.paths m (cut q m n), DenseJournal.weight m a) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (checked q space n)

theorem no_source (m n : Nat) {H : Oracle}
    (stop : (q.live H).value = none) :
    cut q m n H = ⟨none,(q.live H).log⟩ := by
  simp only [cut,nextCall,stop,follow,DenseJournal.fixed,List.append_nil]

theorem continuing (m n : Nat) {H : Oracle} {s : Source}
    (on : (q.live H).value = some s) :
    let b := setupAt s H
    let z := runAt m n s H
    cut q m n H =
      ⟨output n s b.v z.value.history,(q.live H).log ++ z.log⟩ := by
  simp only [cut,nextCall,on,follow,prior,DenseJournal.fixed,List.append_nil]
  all_goals rfl

theorem interrupted (m n : Nat) {H : Oracle} {s : Source}
    (on : (q.live H).value = some s) (short : n < 10) :
    cut q m n H = ⟨none,(q.live H).log ++
      (DenseBatchPosting.publicWith n m s.jobs s.base s.extra s.select H).log⟩ := by
  rw [continuing q m n on]
  simp only [output,ite_eq_right (Nat.not_le_of_lt short),runAt,
    Nat.min_eq_left (by omega : n ≤ 10)]


theorem exposure (space : 1712 ≤ m+10) (n : Nat) (H : Oracle) :
    (keys (cut q m n H).log).length ≤ 9 := by
  have lim := DenseEightKeys.length ((DenseGkrEntry.live_spec q space).bound H)
  cases on : (q.live H).value with
  | none =>
    rw [no_source q m n on]
    exact lim.trans (by decide)
  | some s =>
    rw [continuing q m n on]
    change (keys ((q.live H).log ++ (runAt m n s H).log)).length ≤ 9
    rw [keys_append,public_keys,List.length_append,List.length_take]
    omega

def four (ws first : Words) (H : Oracle) : List Seed :=
  let d := (DenseJournal.read first H).value
  let u := (DenseJournal.read (List.ofFn (DenseGkrPosted.introSeed d ws)) H).value
  let w := (DenseJournal.read (List.ofFn u) H).value
  let z := (DenseJournal.read (List.ofFn w) H).value
  [d,u,w,z]

def atSource (s : Source) (H : Oracle) : Start :=
  let a := input s (setupAt s H).v
  ⟨a,(readSix a H).value⟩

theorem four_replies (m : Nat) (s : Source) (H : Oracle) :
    let b := setupAt s H
    let hs := (runAt m 10 s H).value.history
    let k := DenseGkrPosted.publicKey b.start H
    trigger (signals hs) = some k ∧ replies hs = four (columns s b.v) k H ∧
      ofReplies s b.v (replies hs) = some (atSource s H) := by
  intro b hs k
  obtain ⟨_,act,ds⟩ := visible m s H 4 le_rfl
  change replies hs = four (columns s b.v) k H at ds
  refine ⟨act,ds,?_⟩
  have key : (DenseGkrPoint.sourceGate (input s b.v) H).key = k :=
    DenseGkrEntry.same_key s H (columns s b.v)
  rewrite [ds,← key]
  rfl

theorem reached (m : Nat) {H : Oracle} {s : Source} (on : (q.live H).value = some s) :
    (cut q m 10 H).value = some (atSource s H) := by
  rw [continuing q m 10 on]
  exact (four_replies m s H).2.2

def col (a : Head) (wr : Bool) := DenseWindow.column (a.ctx.d 6) a.ctx.tops a.ctx.e wr

def Start.report (z : Start) :=
  DenseStages.stage (col z.src false) (col z.src true) 19 z.layer

def payload (r : DenseSteps.Report) :=
  match r.result with
  | .stopped _ => r.sent
  | .done v => r.sent ++ pack v

theorem fixed_report (space : 1712 ≤ m+10) (n : Nat) (H G : Oracle)
    (fits : DenseDriver.Fits G (cut q m n H).log) :
    cut q m n H = cut q m n G ∧
    (cut q m n H).value.map Start.report = (cut q m n G).value.map Start.report := by
  have eq := (checked q space n).replay H G fits
  exact ⟨eq,by rw [eq]⟩

theorem pending (s : Source) (v : View) (k : Words) (d u w z : Seed) :
    let a := DenseGkrPosted.enter (columns s v) d u w z
    let r := (Start.mk (input s v) a).report
    DenseGkrPosted.postedWords (DenseGkrPosted.build (s.jobs 6) v s.extra k) [d,u,w,z] =
      (DenseCausal.lead v ++ columns s v) ++ payload r := by
  intro a r
  let x := col (input s v) false
  let y := col (input s v) true
  change (DenseCausal.lead v ++ columns s v) ++
    DenseGkrPosted.postedWords (DenseGkrPosted.layers x y (19+1) a) [] = _
  apply congrArg (fun tail => (DenseCausal.lead v ++ columns s v) ++ tail)
  change _ = payload (DenseStages.stage x y 19 a)
  rw [DenseGkrPosted.layers,payload]

  cases (DenseStages.stage x y 19 a).result <;> rfl

theorem posted (m : Nat) (s : Source) (H : Oracle) :
    let b := setupAt s H
    let hs := (runAt m 10 s H).value.history
    DenseGkrPosted.provide b.job b.v b.e hs 450 =
      (DenseCausal.lead b.v ++ columns s b.v) ++ payload (atSource s H).report := by
  intro b hs
  let k := DenseGkrPosted.publicKey b.start H
  obtain ⟨act,ds,_⟩ := four_replies m s H
  change trigger (signals hs) = some k at act
  change replies hs = four (columns s b.v) k H at ds
  have key : (DenseGkrPoint.sourceGate (input s b.v) H).key = k :=
    DenseGkrEntry.same_key s H (columns s b.v)
  rewrite [DenseGkrPosted.provide,act,ds,← key]
  let d := (DenseJournal.read (DenseGkrPoint.sourceGate (input s b.v) H).key H).value
  let u := (DenseJournal.read (List.ofFn (DenseGkrPosted.introSeed d (columns s b.v))) H).value
  let w := (DenseJournal.read (List.ofFn u) H).value
  exact pending s b.v (DenseGkrPoint.sourceGate (input s b.v) H).key d u w (DenseJournal.read (List.ofFn w) H).value

def Sound (t : Start) : Prop :=
  let c := t.src.ctx
  let a := t.layer
  a.point.length = 4 ∧
  DenseSteps.Trace Blake.hashes a.base a.point a.seed a.request t.report ∧
  DenseSteps.Exact (DenseProduct.reads c.d c.tops c.e)
    (DenseProduct.writes c.d c.tops c.e) 19 [] t.report

def replayAt (src : Head) (H : Oracle) : Start := ⟨src,(readSix src H).value⟩

theorem replay_sound (s : Source) (v : View) (H : Oracle) : Sound (replayAt (input s v) H) := by
  let src := input s v
  let a := (readSix src H).value
  let x := col src false
  let y := col src true
  let c := (DenseGkrReceived.pre src H).value
  let z := (DenseJournal.read c.key H).value
  have init : a.point.length = 4 ∧ DenseStages.Ready x y 20 a :=
    DenseOrigin.initial x y 19
      (List.ofFn c.firstBlock ++ (List.ofFn c.second ++ (List.ofFn c.third ++ List.ofFn z)),z)
  obtain ⟨dim,ok⟩ := init
  unfold DenseStages.Ready at ok
  rw [DenseProduct.RightAt] at ok
  obtain ⟨tr,truth⟩ := DenseSteps.generated Blake.hashes a.seed
    (DenseChildren.initial x y 19) ok (Ext.horner_valid _ _)
  have lx : dec6 ∘ x = DenseProduct.reads src.ctx.d src.ctx.tops src.ctx.e :=
    DenseWindow.values src.ctx.d src.ctx.tops src.ctx.e false
  have ly : dec6 ∘ y = DenseProduct.writes src.ctx.d src.ctx.tops src.ctx.e :=
    DenseWindow.values src.ctx.d src.ctx.tops src.ctx.e true
  rw [lx,ly] at truth
  exact ⟨dim,tr,truth⟩

theorem sound (s : Source) (H : Oracle) : Sound (atSource s H) :=
  replay_sound s (setupAt s H).v H

theorem extent {t : Start} (ok : Sound t) :
    t.report.sent.length = 24 * t.report.draws.length ∧
    match t.report.result with
    | .stopped _ => t.report.draws.length < 4
    | .done _ => t.report.draws.length = 4 := by
  obtain ⟨sz,num⟩ := DenseSteps.extent ok.2.1
  rw [ok.1] at num
  refine ⟨sz,?_⟩
  cases h : t.report.result <;> rw [h] at num <;> exact num

/-! The fifth ordinary address is conditional on the generator finishing.
Relate it to the routed schedule before using a further table reply. -/

def linkKey (r : DenseSteps.Report) (v : Quad) :=
  List.ofFn (DenseGkrPosted.splitSeed r v)

theorem pending_keys (s : Source) (H : Oracle) :
    let a := atSource s H
    (priorKeys (setupAt s H) H).drop 4 =
      DenseGkrPosted.keys H (DenseGkrPosted.layers (col a.src false) (col a.src true)
        20 a.layer) := by
  intro a
  let b := setupAt s H
  have key : (DenseGkrPoint.sourceGate (input s b.v) H).key =
      DenseGkrPosted.publicKey b.start H := DenseGkrEntry.same_key s H (columns s b.v)
  change (priorKeys b H).drop 4 = _
  rewrite [priorKeys,DenseBatchPosting.script,← key]
  rfl

theorem no_link (s : Source) (H : Oracle) {why : DenseCubic.Halt}
    (halt : (atSource s H).report.result = .stopped why) :
    (priorKeys (setupAt s H) H).length = 4 := by
  let a := atSource s H
  have stop : (priorKeys (setupAt s H) H).drop 4 = [] := by
    rw [pending_keys,DenseGkrPosted.layers]

    change (DenseStages.stage (col a.src false) (col a.src true) 19 a.layer).result =
      .stopped why at halt
    rewrite [halt]
    rfl
  have len := congrArg List.length stop
  rw [List.length_drop,List.length_nil] at len
  have low := four_steps (setupAt s H) H
  omega

theorem next_link (s : Source) (H : Oracle) {v : Quad}
    (done : (atSource s H).report.result = .done v) :
    let ks := priorKeys (setupAt s H) H
    let k := linkKey (atSource s H).report v
    5 ≤ ks.length ∧ ks.take 5 = ks.take 4 ++ [k] := by
  intro ks k
  let a := atSource s H
  have tail : ∃ rest, ks.drop 4 = k :: rest := by
    unfold ks
    rw [pending_keys,DenseGkrPosted.layers]

    change (DenseStages.stage (col a.src false) (col a.src true) 19 a.layer).result =
      .done v at done
    rewrite [done]
    exact ⟨_,rfl⟩
  obtain ⟨rest,eq⟩ := tail
  have len := congrArg List.length eq
  rw [List.length_drop,List.length_cons] at len
  refine ⟨by omega,?_⟩
  have parts := List.take_append_drop 4 (ks.take 5)
  rw [List.take_take,List.drop_take,eq] at parts
  exact parts.symm

def after : Option Start → Call (Option Layer)
  | none => DenseJournal.fixed none
  | some a =>
    match a.report.result with
    | .stopped _ => DenseJournal.fixed none
    | .done v => nextCall (DenseJournal.read (linkKey a.report v)) fun d =>
        DenseJournal.fixed (some (DenseGkrPosted.liftedAt a.report v d))

def advance (m : Nat) := nextCall (cut q m 10) after

theorem advance_checked (space : 1712 ≤ m+10) : Checked m (advance q m) := by
  unfold advance
  apply DenseJournal.compose (checked q space 10)
  intro x
  cases x with
  | none => exact DenseJournal.constant _ _
  | some a =>
    rw [after]
    cases a.report.result with
    | stopped => exact DenseJournal.constant _ _
    | done v =>
      have len : (linkKey a.report v).length ≤ m+10 := by
        rw [linkKey,List.length_ofFn]
        omega
      apply DenseJournal.compose (DenseJournal.ordinary len)
      intro d
      exact DenseJournal.constant _ _

theorem stopped_log (m : Nat) {H : Oracle} {a : Start} {why : DenseCubic.Halt}
    (hit : (cut q m 10 H).value = some a) (halt : a.report.result = .stopped why) :
    advance q m H = ⟨none,(cut q m 10 H).log⟩ := by
  change DenseJournal.Entry.mk (after (cut q m 10 H).value H).value
    ((cut q m 10 H).log ++ (after (cut q m 10 H).value H).log) = _
  simp only [hit,after,halt,DenseJournal.fixed,List.append_nil]

theorem advanced (m : Nat) {H : Oracle} {a : Start} {v : Quad}
    (hit : (cut q m 10 H).value = some a) (done : a.report.result = .done v) :
    let k := linkKey a.report v
    advance q m H =
      ⟨some (DenseGkrPosted.liftedAt a.report v (DenseJournal.read k H).value),
        (cut q m 10 H).log ++ [.full k (H k)]⟩ := by
  intro k
  change DenseJournal.Entry.mk (after (cut q m 10 H).value H).value
    ((cut q m 10 H).log ++ (after (cut q m 10 H).value H).log) = _
  rewrite [hit,after,done]
  rfl

theorem eleventh (m : Nat) {H : Oracle} {s : Source} {v : Quad}
    (on : (q.live H).value = some s) (done : (atSource s H).report.result = .done v) :
    (advance q m H).log = (q.live H).log ++
      (DenseBatchPosting.publicWith 11 m s.jobs s.base s.extra s.select H).log := by
  obtain ⟨len,step⟩ := next_link s H done
  have first := (visible m s H 4 le_rfl).1
  have nextLog := (history m s H 5 len).1
  rw [step] at nextLog
  rw [advanced q m (reached q m on) done,continuing q m 10 on]
  change ((q.live H).log ++ (runAt m (4+6) s H).log) ++ _ = _
  rw [first,nextLog]
  simp only [ledger,List.map_append,List.append_assoc,List.cons_append]
  all_goals rfl

theorem repeated (space : 1712 ≤ m+10) {H G : Oracle} {a : Start} {v : Quad}
    (hit : (cut q m 10 H).value = some a) (done : a.report.result = .done v)
    (old : DenseExposure.slots (.full (linkKey a.report v) (H (linkKey a.report v))) ⊆
      DenseExposure.seen (cut q m 10 H).log)
    (fits : DenseDriver.Fits G (cut q m 10 H).log) :
    DenseExposure.seen (advance q m H).log = DenseExposure.seen (cut q m 10 H).log ∧
    advance q m H = advance q m G := by
  have seen : DenseExposure.seen (advance q m H).log =
      DenseExposure.seen (cut q m 10 H).log := by
    rw [advanced q m hit done]
    exact DenseExposure.already _ _ old
  refine ⟨seen,((DenseJournal.agrees (advance_checked q space) H G).mpr ?_).symm⟩
  rw [seen]
  exact (DenseExposure.fits_iff ((checked q space 10).fits H)).mp fits

theorem advance_mass (space : 1712 ≤ m+10) :
    (∑ a ∈ DenseJournal.paths m (advance q m), DenseJournal.weight m a) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (advance_checked q space)

theorem valid_log (space : 1712 ≤ m+10) (n : Nat) (H : Oracle) :
    DenseEightLog.Valid 9 (cut q m n H).log := by
  have few := exposure q space n H
  have left := (DenseGkrEntry.live_spec q space).bound H
  refine ⟨?_,?_⟩
  · cases on : (q.live H).value with
    | none =>
      rw [no_source q m n on]
      exact left.1
    | some s =>
      let b := setupAt s H
      have off : (DenseLookup.header b.v s.extra).length ≠ 8 := by
        simp only [DenseLookup.header,List.length_append,s.width]
        omega
      have dep := DenseEightTrees.depot (f := DenseAffineBase.leaves s.jobs)
        (DenseGather.width (DenseSerialFFT.columns s.jobs)) H
      have hdr := DenseEightLog.other _ off H
      have mix := DenseFirstChronology.mixedBound m b s.select (min n 10) H
      rw [continuing q m n on]
      exact (DenseEightLog.append left
        (DenseEightLog.append dep (DenseEightLog.append hdr mix))).1
  · rw [DenseEightKeys.keys,List.length_map] at few
    exact few

/-- The entire old log is used for the lookup. A width-eight key
cannot occur as an incomplete probe on the checked path. -/
theorem link_cases (space : 1712 ≤ m+10) (H : Oracle) (r : DenseSteps.Report) (v : Quad) :
    let k := linkKey r v
    let xs := (cut q m 10 H).log
    (k ∈ keys xs ∧ DenseDriver.Exposure.full k (H k) ∈ xs ∧
      DenseExposure.slots (.full k (H k)) ⊆ DenseExposure.seen xs) ∨
    (k ∉ keys xs ∧ Disjoint (DenseExposure.slots (.full k (H k))) (DenseExposure.seen xs)) := by
  intro k xs
  have valid : DenseEightLog.Valid 9 xs := valid_log q space 10 H
  have len : k.length = 8 := List.length_ofFn
  by_cases mem : k ∈ keys xs
  · obtain ⟨d,atKey⟩ := DenseEightKeys.recorded valid mem
    have eq : H k = d := (checked q space 10).fits H _ atKey
    refine .inl ⟨mem,by rw [eq]; exact atKey,?_⟩
    intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact DenseEightKeys.all valid mem i
  · refine .inr ⟨mem,disjoint_left.mpr ?_⟩
    intro c hc used
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact mem (DenseEightKeys.used len i used)

theorem link_replay (space : 1712 ≤ m+10) {H G : Oracle} {a : Start} {v : Quad}
    (hit : (cut q m 10 H).value = some a) (done : a.report.result = .done v)
    (fits : DenseDriver.Fits G (cut q m 10 H).log) :
    let k := linkKey a.report v
    let xs := (cut q m 10 H).log
    (k ∈ keys xs ∧ H k = G k ∧ advance q m H = advance q m G) ∨
    (k ∉ keys xs ∧ Disjoint (DenseExposure.slots (.full k (H k))) (DenseExposure.seen xs)) := by
  intro k xs
  rcases link_cases q space H a.report v with ⟨mem,atKey,old⟩ | freshKey
  · have eq : G k = H k := fits _ atKey
    exact .inl ⟨mem,eq.symm,(repeated q space hit done old fits).2⟩
  · exact .inr freshKey

#print axioms prior_checked
#print axioms checked
#print axioms conserved
#print axioms no_source
#print axioms continuing
#print axioms interrupted
#print axioms exposure
#print axioms four_replies
#print axioms reached
#print axioms fixed_report
#print axioms pending
#print axioms posted
#print axioms replay_sound
#print axioms sound
#print axioms extent
#print axioms pending_keys
#print axioms no_link
#print axioms next_link
#print axioms advance_checked
#print axioms stopped_log
#print axioms advanced
#print axioms eleventh
#print axioms repeated
#print axioms advance_mass
#print axioms valid_log
#print axioms link_cases
#print axioms link_replay

/-! Extract a complete first product transition from the independent
reader. The split consumes its own checked 24-word terminal packet. -/

structure Review where
  d : Submission
  a : DenseGkr.State
  last : DenseGkr.End
  b : DenseGkr.State
  ok : d.ok = true
  start : begins d a
  dim : a.layer.point.length = 4
  form : CompressionRounds.shape a.layer (.product 4) = true
  walk : DenseGkr.consume Blake.hashes a.layer.point a.layer.seed a.layer.request a.rest =
    some last
  full : DenseGkr.fields (last.rest.tape.take 24) 24 = true
  gate : DenseGkr.pairEnd a.layer.base last.req (last.rest.tape.take 24) = true
  step : DenseGkr.runLayer Blake.hashes a (.product 4) = some b
  nextLayer : b.layer = DenseGkr.splitPair Blake.hashes last (last.rest.tape.take 24)

theorem detail {a b : DenseGkr.State}
    (step : DenseGkr.runLayer Blake.hashes a (.product 4) = some b) :
    CompressionRounds.shape a.layer (.product 4) = true ∧
    ∃ last, DenseGkr.consume Blake.hashes a.layer.point a.layer.seed a.layer.request a.rest =
      some last ∧ DenseGkr.fields (last.rest.tape.take 24) 24 = true ∧
      DenseGkr.pairEnd a.layer.base last.req (last.rest.tape.take 24) = true ∧
      b.layer = DenseGkr.splitPair Blake.hashes last (last.rest.tape.take 24) := by
  simp only [DenseGkr.runLayer,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
  obtain ⟨_,form,last,walk,_,full,a',tr,_,_,eq⟩ := step
  split at form <;> try contradiction
  rename_i shape
  split at full <;> try contradiction
  rename_i fields
  simp only [DenseGkr.transition,Bind.bind,Option.bind_eq_some_iff,guard,pure] at tr
  obtain ⟨_,valid,out⟩ := tr
  split at valid <;> try contradiction
  rename_i gate
  cases out
  cases eq
  exact ⟨shape,last,walk,fields,gate,rfl⟩

theorem review {d : Submission} (ok : d.ok = true) : ∃ t : Review, t.d = d := by
  obtain ⟨s,u,xs,h⟩ := DenseFoldResidual.registered (d := d) ok
  obtain ⟨a,z,lo,hi,init,layer,_,_,prod,_⟩ := DenseProduct.execution h.verified.front
  have dim : a.layer.point.length = 4 := by
    rw [layer]
    exact (DenseGkr.first d.view d.e lo hi d.ref).1
  have lead : DenseProduct.products =
      DenseGkr.Kind.product 4 :: DenseProduct.products.tail := rfl
  rw [lead] at prod
  simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at prod
  obtain ⟨b,step,_⟩ := prod
  obtain ⟨form,last,walk,full,gate,next⟩ := detail step
  exact ⟨⟨d,a,last,b,ok,init,dim,form,walk,full,gate,step,next⟩,rfl⟩

theorem selected_review {p : Plan} {h : Records m A} {x : Population m} {d : Submission}
    (hit : selected p h x d) : ∃ t : Review, t.d = d ∧ selected p h x t.d := by
  have ok : d.ok = true := by
    obtain ⟨_,_,_,_,_,_,_,_,ok⟩ := hit
    exact ok
  obtain ⟨t,eq⟩ := review ok
  exact ⟨t,eq,eq.symm ▸ hit⟩

theorem unique_run (t u : Review) (same : t.d = u.d) :
    t.a = u.a ∧ t.last = u.last ∧ t.b = u.b := by
  have start := t.start
  rw [same] at start
  unfold DenseGkrPoint.begins at start
  have eq := Option.some.inj (start.symm.trans u.start)
  have walk := t.walk
  have step := t.step
  rw [eq] at walk step
  exact ⟨eq,Option.some.inj (walk.symm.trans u.walk),Option.some.inj (step.symm.trans u.step)⟩

theorem cursors (t : Review) :
    t.a.rest.pos = 330 ∧ t.a.rest.tape = t.d.tape.drop 330 ∧ t.a.rest.calls = t.d.calls ∧
    t.a.rest.prior = 7 ∧ t.last.rest.pos = 426 ∧
    t.last.rest.tape = t.d.tape.drop 426 ∧ t.last.rest.calls = t.d.calls.drop 56 ∧
    t.b.rest.pos = 450 ∧ t.b.rest.tape = t.d.tape.drop 450 ∧
    t.b.rest.calls = t.d.calls.drop 56 := by
  obtain ⟨_,_,_,_,_,_,_,_,pos,tape,calls,clock⟩ := DenseGkr.checked_front t.start
  obtain ⟨_,p,w,c⟩ := DenseGkr.consume_width t.walk
  obtain ⟨p',w',c'⟩ := DenseGkr.layer_width t.step
  rw [t.dim,pos] at p
  rw [t.dim,tape,List.drop_drop] at w
  rw [t.dim,calls] at c
  rw [pos] at p'
  rw [tape,List.drop_drop] at w'
  rw [calls] at c'
  exact ⟨pos,tape,calls,clock,p,w,c,p',w',c'⟩

/-- The same selected bytes pass through the checked caller to the
opening cursor. Neither the file nor its row is an input to cut. -/
theorem opening {p : Plan} {h : Records m A} {x : Population m} {d : Submission}
    (room : 178 ≤ m+10) (hit : selected p h x d) :
    ∃ (i : Nat) (row : DenseFirstResidual.Row A) (y : ActionReadback.Data),
      (h x).rows[i]? = some row ∧ row.file = some (y.map NC4.Sparse.bytesOf) ∧
      d = submission p.jobs y ∧ ∃ s u sites, DenseFoldResidual.Checked d s u sites ∧
      CompressionGate.result Blake.hashes
        (CompressionGate.suffix room (CompressionRounds.source y) Blake.hashes) =
          .ready (CompressionGate.received s) ∧
      9454 ≤ d.tape.length ∧
      s.opening.y.c = ⟨9454,d.tape.drop 9454,d.calls.drop 4802,89,
        d.reads.drop 1024,d.actions.drop 17148⟩ := by
  obtain ⟨i,row,pos,bytes,y,file,rd,eq,ok⟩ := hit
  rw [ActionReadback.unpack_iff.mp rd] at file
  subst d
  obtain ⟨s,u,sites,check⟩ := DenseFoldResidual.registered (d := submission p.jobs y) ok
  have owner : App.decode y.owner = some (submission p.jobs y).view := check.decoded
  have run : CompressionGate.SessionOK y (submission p.jobs y).view u s := check.verified
  have endAt := CompressionGate.next_cursor room owner run
  exact ⟨i,row,y,pos,file,rfl,s,u,sites,check,(CompressionGate.registered room owner run).1,
    endAt.1,endAt.2.1⟩

/-- No missing file, decoding failure or rejected registration gives an
accepted product run at that row. Other rows remain eligible. -/
theorem absent {p : Plan} {row : DenseFirstResidual.Row A}
    (fail : row.file = none ∨ ∀ bytes y, row.file = some bytes →
      ActionReadback.unpack bytes = some y → (submission p.jobs y).ok = false) :
    ¬ ∃ t : Review, DenseGkrEntry.fileAt p row t.d := by
  rintro ⟨t,bytes,y,file,rd,eq,ok⟩
  rcases fail with missingFile | reject
  · rw [missingFile] at file
    contradiction
  · rw [eq,reject bytes y file rd] at ok
    contradiction

#print axioms detail
#print axioms review
#print axioms selected_review
#print axioms unique_run
#print axioms cursors
#print axioms opening
#print axioms absent

def Review.f (t : Review) := DenseProduct.reads t.d.jobs t.d.view.tops t.d.e
def Review.g (t : Review) := DenseProduct.writes t.d.jobs t.d.view.tops t.d.e
def Review.ts (t : Review) := DenseGkr.terms t.f t.g 19 (dec6 t.a.layer.base)
def Review.scan (t : Review) :=
  Local.scan Blake.hashes t.ts t.a.layer.point t.a.layer.seed t.a.layer.request [] t.a.rest.tape
def Review.xs (t : Review) := t.last.rest.tape.take 24
def Review.truth (t : Review) := DenseGkr.expected t.f t.g 19 (t.last.point.map dec6)
def Review.right (t : Review) := DenseProduct.RightAt t.f t.g 19 t.b.layer
def Review.loss (t : Review) (i : Nat) := DenseProduct.RoundLoss Blake.hashes t.ts t.a i

theorem scan_size (t : Review) : t.scan.length = 4 := by
  rw [Review.scan,Local.scan_length,t.dim]

/-! Identify the literal caller prefix. Multiplicity and order matter.
This is an occurrence list, with no deduplication of earlier addresses. -/
section Journal
open CompressionRounds (Event Task Last Node events cubics bare strip erase one terminal)
variable {e : Nat}

def rows (e : Nat) : Nat → List Local.Sample → List (Event e)
  | _,[] => []
  | j,z::zs => .request j z.1.seed z.1.req :: .seeded .cubic z.1.seed z.1.msg ::
      rows e (j+24) zs

theorem row_count (e j : Nat) (zs : List Local.Sample) :
    (rows e j zs).length = 2*zs.length ∧
    (rows e j zs).flatMap CompressionRounds.keyList = [] := by
  induction zs generalizing j with
  | nil => exact ⟨rfl,rfl⟩
  | cons z zs ih =>
    obtain ⟨len,ks⟩ := ih (j+24)
    rw [rows,List.length_cons,List.length_cons,len,List.length_cons]
    exact ⟨by omega,ks⟩

theorem cubic_events (h : Hashes) (idx : Nat) (ts : Local.Terms)
    (ps : List Elem) (i : Nat) (s : Seed) (r : Gkr.Request) (c : DenseGkr.Cursor)
    (go : Last → Task e) (prior : List L) {out : DenseGkr.End}
    (ok : DenseGkr.consume h ps s r c = some out) :
    CompressionRounds.events h (cubics idx ps i s r (bare c) go) =
      rows e c.pos (Local.scan h ts ps s r prior c.tape) ++ CompressionRounds.events h (go (strip out)) := by
  induction ps generalizing i s r c go prior out with
  | nil =>
    rw [DenseGkr.consume] at ok
    cases ok
    rfl
  | cons p ps ih =>
    rw [DenseGkr.consume] at ok
    split at ok
    · rename_i valid
      obtain ⟨last,more,eq⟩ := Option.map_eq_some_iff.mp ok
      subst out
      obtain ⟨_,_,len,canon,ends,_⟩ := DenseGkr.checked_round valid
      have fields : DenseGkr.fields (c.tape.take 24) 24 = true :=
        Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr len,canon⟩
      let u := Gkr.step h s p (c.tape.take 24)
      have tail := ih (i+1) u.1 u.2.2 c.next
        (fun v => go (CompressionRounds.consPoint u.2.1 v)) (prior ++ [dec6 u.2.1])
        (out := last) more
      have same : (bare c).tape = c.tape := rfl
      simp only [cubics,same,fields,ends,↓reduceIte,CompressionRounds.events,Local.scan,rows,List.cons_append]
      exact congrArg (fun zs : List (Event e) =>
        Event.request c.pos s r :: Event.seeded .cubic s (c.tape.take 24) :: zs) tail
    · contradiction

def closing (t : Review) (e : Nat) : List (Event e) :=
  [.seeded (.terminal (.product 4)) t.last.seed t.xs,
   .ordinary (CompressionCaller.linkKey e (Blake.hashes.chain t.last.seed t.xs))]

theorem terminal_events (t : Review) (idx : Nat) (go : Node → Task e) :
    CompressionRounds.events Blake.hashes (CompressionRounds.terminal t.d.view.tops t.d.e idx (.product 4)
        t.a.layer.base go (strip t.last)) =
      closing t e ++ CompressionRounds.events Blake.hashes (go (erase t.b)) := by
  have after : (strip t.last).input.skip 24 = bare t.b.rest := by
    obtain ⟨_,_,_,_,lastPos,lastTape,_,endPos,endTape,_⟩ := cursors t
    change CompressionRounds.Slice.mk (t.last.rest.pos + 24) (t.last.rest.tape.drop 24) =
      ⟨t.b.rest.pos,t.b.rest.tape⟩
    rw [lastPos,lastTape,endPos,endTape,List.drop_drop]
  have next : t.b.layer = CompressionRounds.pairLayer (Blake.hashes.chain t.last.seed t.xs)
      (Blake.hashes.hash (List.ofFn (Blake.hashes.chain t.last.seed t.xs))) t.last.point t.xs :=
    t.nextLayer.trans (CompressionRounds.split_pair Blake.hashes t.last t.xs)
  have full : DenseGkr.fields ((strip t.last).input.tape.take 24) 24 = true := t.full
  have valid : DenseGkr.pairEnd t.a.layer.base (strip t.last).req
      ((strip t.last).input.tape.take 24) = true := t.gate
  simp only [CompressionRounds.terminal,DenseGkr.Kind.count,full,CompressionRounds.before,valid,↓reduceIte]
  rewrite [CompressionRounds.committed,CompressionRounds.events,CompressionRounds.events,
    CompressionCaller.link_words,after,CompressionRounds.erase,next]
  rfl

theorem transcript (t : Review) (idx : Nat) (go : Node → Task e) :
    CompressionRounds.events Blake.hashes (CompressionRounds.one t.d.view.tops t.d.e idx (.product 4) (erase t.a) go) =
      rows e 330 t.scan ++ (closing t e ++ CompressionRounds.events Blake.hashes (go (erase t.b))) := by
  have a := cubic_events Blake.hashes idx t.ts t.a.layer.point 0 t.a.layer.seed
    t.a.layer.request t.a.rest
    (CompressionRounds.terminal t.d.view.tops t.d.e idx (.product 4) t.a.layer.base go) [] t.walk
  rw [terminal_events,(cursors t).1] at a
  have shape : CompressionRounds.shape (erase t.a).layer (.product 4) = true := t.form
  rw [CompressionRounds.one,ite_eq_left shape]
  exact a

theorem audit_transition (t : Review) (idx : Nat) (go : Node → Task e) :
    CompressionRounds.audit Blake.hashes t.a.rest
      (CompressionRounds.one t.d.view.tops t.d.e idx (.product 4) (erase t.a) go) =
    CompressionRounds.audit Blake.hashes t.b.rest (go (erase t.b)) := by
  have run : CompressionRounds.model Blake.hashes t.d.view.tops t.d.e t.a (.product 4) =
      some t.b := CompressionRounds.model_iff.mpr ⟨rfl,t.step⟩
  rewrite [CompressionRounds.audit_one,run]
  rfl

theorem occurrences (t : Review) (e : Nat) :
    (rows e 330 t.scan ++ closing t e).length = 10 ∧
    (rows e 330 t.scan ++ closing t e).flatMap CompressionRounds.keyList =
      [CompressionCaller.linkKey e (Blake.hashes.chain t.last.seed t.xs)] := by
  obtain ⟨len,ks⟩ := row_count e 330 t.scan
  rw [List.length_append,len,scan_size,List.flatMap_append,ks]
  exact ⟨rfl,rfl⟩

/-- Caller rejection at a cubic still posts its request. A damaged
audit row can also fail with a successful caller transition. -/
theorem stopped (h : Hashes) (idx i : Nat) (p : Elem) (ps : List Elem) (s : Seed)
    (r : Gkr.Request) (c : DenseGkr.Cursor) (go : Last → Task e)
    (fail : DenseGkr.fields (c.tape.take 24) 24 = false ∨
      roundOK r (c.tape.take 24) = false) :
    DenseGkr.consume h (p::ps) s r c = none ∧
    CompressionRounds.events h (cubics idx (p::ps) i s r (bare c) go) = [.request c.pos s r] := by
  have no : ¬ DenseGkr.validRound h s c r = true := by
    intro valid
    obtain ⟨_,_,len,canon,ends,_⟩ := DenseGkr.checked_round valid
    have fields : DenseGkr.fields (c.tape.take 24) 24 = true :=
      Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr len,canon⟩
    rcases fail with bad | bad
    · rw [bad] at fields
      contradiction
    · rw [bad] at ends
      contradiction
  rw [DenseGkr.consume,ite_eq_right no]
  refine ⟨rfl,?_⟩
  have same : (bare c).tape = c.tape := rfl
  simp only [cubics,CompressionRounds.events,same]
  rcases fail with bad | bad
  · rewrite [bad]
    rfl
  · rewrite [bad]
    split <;> rfl
end Journal

#print axioms scan_size
#print axioms row_count
#print axioms cubic_events
#print axioms terminal_events
#print axioms transcript
#print axioms audit_transition
#print axioms occurrences
#print axioms stopped

/-! Independent reference at the actual received points. We only fold
the real columns at the challenges already used by this particular
walk. No future received block is an argument of the current proposal. -/

open NativeSampler.Layer (factor fixHead)

def honest (t : DenseChildren.Table) (b p : Elem) (ps : List Elem) :=
  DenseCubic.msg p (DenseMoments.collect (DenseMoments.leaf t b) ps)

theorem packet_correct {f g : Nat → L} {k : Nat} {t : DenseChildren.Table}
    {z : List L} {p b : Elem} {ps : List Elem} {r : Gkr.Request} {w : Words}
    (tab : DenseChildren.Holds t f g k z) (ends : roundOK r w = true)
    (same : Local.proposal w = Local.proposal (honest t b p ps)) :
    Local.correct (DenseCubic.Ts f g k b) z (p::ps) r := by
  have h (x : L) : fixHead (Local.remainingFn (DenseCubic.Ts f g k b) z) x =
      Local.remainingFn (DenseCubic.Ts f g k b) (z ++ [x]) := by
    funext ys
    simp [fixHead,Local.remainingFn]
  have v := DenseMoments.all_points tab ps b
  rw [Local.correct,List.map_cons,NativeSampler.Layer.weighted,h,h,← v,← v,
    ← Local.endpoints ends,same,honest,DenseCubic.polynomial,DenseCubic.polynomial]
  simp only [factor]
  ring

theorem packet_step {f g : Nat → L} {k : Nat} {t : DenseChildren.Table}
    {z : List L} {p b : Elem} {ps : List Elem} {w : Words}
    (h : Hashes) (s : Seed) (tab : DenseChildren.Holds t f g k z)
    (same : Local.proposal w = Local.proposal (honest t b p ps)) :
    let u := Gkr.step h s p w
    Local.correct (DenseCubic.Ts f g k b) (z ++ [dec6 u.2.1]) ps u.2.2 := by
  have tr := Local.transition h s p w
  dsimp only [Local.correct]
  rw [tr.2.1,tr.2.2.1,tr.2.2.2,same,honest,DenseCubic.polynomial,DenseMoments.all_points tab]
  exact mul_comm _ _

theorem table_at {f g : Nat → L} {k : Nat} {b : Elem} (h : Hashes)
    (ps : List Elem) (s : Seed) (r : Gkr.Request) (xs : Words) {z : List L}
    {t : DenseChildren.Table} {i : Nat} {v : Local.Sample}
    (tab : DenseChildren.Holds t f g k z)
    (pos : (Local.scan h (DenseCubic.Ts f g k b) ps s r z xs)[i]? = some v) :
    v.1.terms = DenseCubic.Ts f g k b ∧ ∃ w, DenseChildren.Holds w f g k v.1.prior := by
  induction ps generalizing s r xs z t i with
  | nil => simp [Local.scan] at pos
  | cons p ps ih =>
    rw [Local.scan] at pos
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at pos
      subst v
      exact ⟨rfl,t,tab⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at pos
      let u := Gkr.step h s p (xs.take 24)
      exact ih (s := u.1) (r := u.2.2) (xs := xs.drop 24) (z := z ++ [dec6 u.2.1])
        (t := DenseChildren.plug t u.2.1) (i := i) (DenseChildren.fold tab u.2.1) pos

def Review.rebuild (t : Review) (i : Nat) :=
  Local.preFrame Blake.hashes t.ts i t.a.layer.point t.a.layer.seed t.a.layer.request []
    (t.a.rest.tape.take (24*i)) ((t.a.rest.tape.drop (24*i)).take 24)

def Compared (t : Review) (i : Nat) (v : Local.Sample) : Prop :=
  t.rebuild i = some v.1 ∧ DenseGkrReceived.Rows Blake.hashes t.a.rest i v.1 ∧
  v.2 = v.1.draw Blake.hashes ∧ v.1.terms = t.ts ∧
  ∃ w, DenseChildren.Holds w t.f t.g 19 v.1.prior ∧
    (v.1.ready → Local.proposal v.1.msg ≠
      Local.proposal (honest w t.a.layer.base v.1.p v.1.tail))

theorem comparison (t : Review) {i : Nat} {v : Local.Sample}
    (pos : t.scan[i]? = some v) : Compared t i v := by
  unfold Review.scan at pos
  obtain ⟨row,draw⟩ := DenseGkrReceived.scan_rows t.ts [] t.walk pos
  have tab := DenseChildren.initial
    (DenseWindow.column (t.d.jobs 6) t.d.view.tops t.d.e false)
    (DenseWindow.column (t.d.jobs 6) t.d.view.tops t.d.e true) 19
  rw [DenseWindow.values t.d.jobs t.d.view.tops t.d.e false,
    DenseWindow.values t.d.jobs t.d.view.tops t.d.e true] at tab
  obtain ⟨ts,w,holds⟩ := table_at (b := t.a.layer.base) Blake.hashes t.a.layer.point
    t.a.layer.seed t.a.layer.request t.a.rest.tape tab pos
  refine ⟨?_,row,draw,ts,w,holds,?_⟩
  · rw [Review.rebuild,Local.preFrame_spec,List.getElem?_map,pos,Option.map_some]
  · intro ready eq
    apply ready.2.2
    rw [ts]
    exact packet_correct holds ready.2.1 eq

theorem prefix_only (t : Review) {i : Nat} {v : Local.Sample} {ys : Words}
    (pos : t.scan[i]? = some v)
    (same : t.a.rest.tape.take (24*i+24) = ys.take (24*i+24)) :
    Local.preFrame Blake.hashes t.ts i t.a.layer.point t.a.layer.seed t.a.layer.request []
      (ys.take (24*i)) ((ys.drop (24*i)).take 24) = some v.1 := by
  unfold Review.scan at pos
  rw [Local.preFrame_spec,← Local.same_prefix Blake.hashes t.ts i t.a.layer.point
    t.a.layer.seed t.a.layer.request [] same,List.getElem?_map,pos,Option.map_some]

/-- Propagate to every round up to and including the first loss.
Earlier zero-weight resets are counted as losses. -/
theorem before_loss {h : Hashes} {s : Seed} {r : Gkr.Request} {c : DenseGkr.Cursor}
    {out : DenseGkr.End} (ts : Local.Terms) (z : List L) (ps : List Elem)
    {i : Nat} {v : Local.Sample}
    (run : DenseGkr.consume h ps s r c = some out)
    (wrong : ¬ Local.correct ts z ps r)
    (pos : (Local.scan h ts ps s r z c.tape)[i]? = some v)
    (earlier : ∀ j, j < i → ∀ u, (Local.scan h ts ps s r z c.tape)[j]? = some u →
      ¬ Local.loss u.1 u.2) : v.1.ready := by
  induction ps generalizing s r c out z i with
  | nil => simp [Local.scan] at pos
  | cons p ps ih =>
    rw [DenseGkr.consume] at run
    split at run
    · rename_i valid
      obtain ⟨last,more,_⟩ := Option.map_eq_some_iff.mp run
      let b : Local.Frame := ⟨ts,z,r,s,p,ps,c.tape.take 24⟩
      let u := Gkr.step h s p b.msg
      have live : b.ready := (DenseGkrReceived.round_step ts z p ps valid wrong).1
      rw [Local.scan] at pos
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero,Option.some.injEq] at pos
        subst v
        exact live
      | succ i =>
        have miss : ¬ Local.loss b (b.draw h) :=
          earlier 0 (Nat.zero_lt_succ i) (b,b.draw h) (by rewrite [Local.scan]; rfl)
        have nextWrong : ¬ Local.correct ts (z ++ [dec6 u.2.1]) ps u.2.2 :=
          fun yes => miss ((Local.step_loss b h).mpr ⟨live,.inl yes⟩)
        rw [List.getElem?_cons_succ] at pos
        refine ih (s := u.1) (r := u.2.2) (c := c.next) (out := last)
          (z := z ++ [dec6 u.2.1]) (i := i) more nextWrong pos ?_
        intro j lt w got
        apply earlier (j+1) (Nat.succ_lt_succ lt) w
        rw [Local.scan,List.getElem?_cons_succ]
        exact got
    · contradiction

theorem initial_iff (t : Review) :
    Local.correct t.ts [] t.a.layer.point t.a.layer.request ↔ correctAt t.d t.a.layer :=
  DenseProduct.start_iff t.d.jobs t.d.view.tops t.d.e t.a.layer

theorem initial_match (t : Review)
    (matchesFrame : Weighted.Matches t.d.jobs t.d.view.tops t.d.e 6 t.d.ref) :
    correctAt t.d t.a.layer := by
  obtain ⟨lo,hi,_,_,_,_,_,layer,_⟩ := DenseGkr.checked_front t.start
  have link : t.a.layer.request = Weighted.request t.d.ref t.a.layer.point t.a.layer.base := by
    rw [layer]
    exact (DenseGkr.first t.d.view t.d.e lo hi t.d.ref).2
  unfold correctAt
  rw [link]
  exact Weighted.pair_of_match matchesFrame _ t.dim _

theorem all_prior (t : Review) (wrong : ¬ correctAt t.d t.a.layer)
    (i : Nat) (lt : i < 4) (clear : ∀ j, j < i → ¬ t.loss j) :
    ∃ v, t.scan[i]? = some v ∧ Compared t i v ∧ v.1.ready ∧ dec6 v.1.req.weight ≠ 0 := by
  have size : i < t.scan.length := by rw [scan_size]; exact lt
  let v := t.scan[i]
  have pos : t.scan[i]? = some v := List.getElem?_eq_some_iff.mpr ⟨size,rfl⟩
  have live := before_loss t.ts [] t.a.layer.point t.walk
    (fun yes => wrong ((initial_iff t).mp yes)) (i := i) (v := v) pos
    (fun j hj u got bad => clear j hj ⟨u,got,bad⟩)
  exact ⟨v,pos,comparison t pos,live,(DenseGkrReceived.cubic_roots v.1 live).1⟩

theorem first_loss (t : Review) (hit : ∃ i, t.loss i) :
    ∃ (i : Fin 4) (v : Local.Sample), t.scan[i.val]? = some v ∧
      (∀ j, j < i.val → ¬ t.loss j) ∧ Compared t i.val v ∧ v.1.ready ∧
      v.2 ∈ DenseGkrReceived.cubicSet v.1 ∧
      (DenseGkrReceived.cubicSet v.1).card ≤ 729 * 4 := by
  obtain ⟨v,pos,bad⟩ := Nat.find_spec hit
  change t.scan[Nat.find hit]? = some v at pos
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  rw [scan_size] at lt
  have data := comparison t pos
  have draw := data.2.2.1
  rw [draw] at bad
  have yes := (Local.step_loss v.1 Blake.hashes).mp bad
  refine ⟨⟨Nat.find hit,lt⟩,v,pos,fun _ h => Nat.find_min hit h,data,yes.1,?_,
    DenseGkrReceived.cubic_card v.1⟩
  rw [draw]
  exact (DenseGkrReceived.cubic_iff v.1 Blake.hashes).mpr yes

#print axioms packet_correct
#print axioms packet_step
#print axioms table_at
#print axioms comparison
#print axioms prefix_only
#print axioms before_loss
#print axioms initial_iff
#print axioms initial_match
#print axioms all_prior
#print axioms first_loss

/-- Coordinate zero is wholly seeded. Coordinate one starts at word
six and straddles the boundary. The complete link digest remains the
next seed even when just its first four words enter the batch scalar. -/
theorem twelve (xs ys : Words) (len : xs.length = 8) :
    (xs ++ ys).take 12 = xs ++ ys.take 4 ∧
    Ext.get (((xs ++ ys).take 12).map reduceRaw) 0 = Ext.get (xs.map reduceRaw) 0 := by
  constructor
  · have parts := List.take_append_drop 8 ((xs ++ ys).take 12)
    rw [List.take_take,List.drop_take,show min 8 12 = 8 by decide,
      show 12-8 = 4 by decide,← len,List.take_left,List.drop_left] at parts
    exact parts.symm
  · unfold Ext.get
    apply congrArg Ext.packed
    funext i
    have small : 6*0+i.val < xs.length := by omega
    unfold RetainedEpilogue.atWord
    rw [List.getElem?_map,List.getElem?_take_of_lt (by omega),
      List.getElem?_append_left small,List.getElem?_map]

theorem terminal_lanes (t : Review) :
    let d := Blake.hashes.chain t.last.seed t.xs
    let xs := List.ofFn d
    let u := Blake.hashes.hash xs
    let ys := List.ofFn u
    dec6 (DenseGkr.splitCoord Blake.hashes t.last t.xs) =
      Native.point (NativeSampler.words (DenseGkrReceived.coord xs 0)) ∧
    dec6 t.b.layer.base =
      Native.point (NativeSampler.words (DenseGkrReceived.coord (xs ++ ys.take 4) 1)) ∧
    t.b.layer.seed = u := by
  intro d xs u ys
  have pair : DenseGkr.splitPair Blake.hashes t.last t.xs =
      CompressionRounds.pairLayer d u t.last.point t.xs :=
    CompressionRounds.split_pair Blake.hashes t.last t.xs
  have point : DenseGkr.splitCoord Blake.hashes t.last t.xs :: t.last.point =
      Ext.get (((xs ++ ys).take 12).map reduceRaw) 0 :: t.last.point :=
    congrArg Layer.point pair
  have base : t.b.layer.base = Ext.get (((xs ++ ys).take 12).map reduceRaw) 1 :=
    congrArg Layer.base (t.nextLayer.trans pair)
  obtain ⟨short,first⟩ := twelve xs ys List.length_ofFn
  refine ⟨?_,?_,congrArg Layer.seed (t.nextLayer.trans pair)⟩
  · rw [(List.cons.inj point).1,first,DenseGkrReceived.coord_decode]
  · rw [base,short,DenseGkrReceived.coord_decode]

/-! The received split and batch are two different checks. The following
equivalence uses their actual decoded coordinates, including repetitions. -/

def Review.split (t : Review) :=
  DenseGkr.splitAt (dec6 (DenseGkr.splitCoord Blake.hashes t.last t.xs))

def Review.total (t : Review) (u : DenseGkr.Four) :=
  DenseGkr.combine (dec6 t.b.layer.base) (t.split u)

theorem right_iff (t : Review) :
    t.right ↔ t.total (DenseGkr.received t.xs) = t.total t.truth := by
  unfold Review.right Review.total Review.split Review.truth
  have layer : t.b.layer = DenseGkr.splitPair Blake.hashes t.last t.xs := t.nextLayer
  have nxt := DenseProduct.next_iff Blake.hashes t.last t.xs t.f t.g 19
  have val := DenseGkr.split_value Blake.hashes t.last t.xs
  dsimp only at nxt val
  rw [layer,nxt,val]

theorem persistent (t : Review) (wrong : ¬ t.right) :
    DenseGkr.received t.xs ≠ t.truth ∧
    t.split (DenseGkr.received t.xs) ≠ t.split t.truth ∧
    t.total (DenseGkr.received t.xs) ≠ t.total t.truth := by
  have ne := mt (right_iff t).mpr wrong
  exact ⟨fun eq => ne (congrArg t.total eq),
    fun eq => ne (congrArg (DenseGkr.combine (dec6 t.b.layer.base)) eq),ne⟩

theorem split_cases (t : Review) (wrong : ¬ correctAt t.d t.a.layer)
    (clear : ¬ ∃ i, t.loss i) :
    DenseGkr.received t.xs ≠ t.truth ∧
    ((t.right ∧ DenseProduct.SplitLoss t.f t.g 19 Blake.hashes t.last t.xs 0) ∨
     (t.right ∧ DenseProduct.SplitLoss t.f t.g 19 Blake.hashes t.last t.xs 1) ∨
     ¬ t.right) := by
  have err := mt (initial_iff t).mp wrong
  have diff : DenseGkr.received t.xs ≠ t.truth := by
    rcases DenseGkr.child_loss t.f t.g 19 (s := t.a.layer) t.walk (xs := t.xs) t.gate err
        with hit | ne
    · obtain ⟨v,mem,loss⟩ := hit
      obtain ⟨i,lt,get⟩ := List.mem_iff_getElem.mp mem
      exact (clear ⟨i,v,List.getElem?_eq_some_iff.mpr ⟨lt,get⟩,loss⟩).elim
    · exact ne
  refine ⟨diff,?_⟩
  by_cases yes : t.right
  · by_cases same : t.split (DenseGkr.received t.xs) = t.split t.truth
    · exact .inl ⟨yes,.inl ⟨rfl,diff,same⟩⟩
    · have eq := (right_iff t).mp yes
      unfold Review.total at eq
      rw [t.nextLayer] at eq
      exact .inr (.inl ⟨yes,.inr ⟨rfl,same,eq⟩⟩)
  · exact .inr (.inr yes)

theorem split_exclusive (t : Review) :
    ¬ (DenseProduct.SplitLoss t.f t.g 19 Blake.hashes t.last t.xs 0 ∧
       DenseProduct.SplitLoss t.f t.g 19 Blake.hashes t.last t.xs 1) := by
  rintro ⟨⟨_,_,same⟩ | ⟨bad,_⟩,⟨bad',_⟩ | ⟨_,diff,_⟩⟩
  · cases bad'
  · exact diff same
  · cases bad
  · cases bad

/-! Two distinct replays. 'fixed' uses the actual public deterministic
hash on the already chosen entry. It has its own six-read concrete log.
'cut' uses the table replies of the controller itself. Only a replay fit
identifies these computations. The first comparison needs no such fit. -/

def frame (m : Nat) (H : Oracle) := (DenseGkrEntry.entry q m 6 produced H).value

def fixed (m : Nat) : Call (Option Start) :=
  nextCall (DenseGkrPoint.sender (DenseGkrEntry.entry q m 6 produced)) fun x =>
    DenseJournal.fixed (x.map fun src => replayAt src concrete)

theorem fixed_checked (space : 1712 ≤ m+10) : Checked m (fixed q m) := by
  unfold fixed
  apply DenseJournal.compose (DenseGkrPoint.sender_checked
    (DenseGkrEntry.checked q space 6 produced))
  intro x
  exact DenseJournal.constant m (x.map fun src => replayAt src concrete)

theorem fixed_prefix (space : 1712 ≤ m+10) (H G : Oracle)
    (fit : DenseDriver.Fits G (DenseGkrEntry.entry q m 6 produced H).log) :
    (fixed q m H).log = (DenseGkrEntry.entry q m 6 produced H).log ∧
    (fixed q m H).value.map Start.report = (fixed q m G).value.map Start.report := by
  have log : (fixed q m H).log = (DenseGkrEntry.entry q m 6 produced H).log := by
    simp only [fixed,nextCall,DenseGkrPoint.sender_at,DenseJournal.fixed,List.append_nil]
  have same := (fixed_checked q space).replay H G (by rw [log]; exact fit)
  exact ⟨log,by rw [same]⟩

def Review.test (t : Review) : Start := ⟨zeroHead t.d,t.a.layer⟩
def Review.r (t : Review) := t.test.report

theorem linked (m : Nat) {p : Plan} {H : Oracle} (reg : q.plan = some p)
    (t : Review) (jobs : t.d.jobs = p.jobs)
    (link : DenseGkrEntry.agrees (frame q m H) t.d) :
    (fixed q m H).value = some t.test ∧ Sound t.test ∧ correctAt t.d t.a.layer ∧
    ∃ s, (q.live H).value = some s ∧ input s (setupAt s H).v = zeroHead t.d ∧
      (readSix (zeroHead t.d) concrete).value = t.a.layer ∧
      (zeroHead t.d).initial.length = 178 := by
  obtain ⟨_,_,_,got,len,layer⟩ :=
    DenseGkrEntry.projected_head q m 6 produced (H := H) reg jobs t.start link
  obtain ⟨s,_,on,_⟩ := DenseGkrEntry.identify q m 6 produced got
  have src : input s (setupAt s H).v = zeroHead t.d :=
    Option.some.inj ((DenseGkrEntry.generated_head q m 6 on le_rfl).symm.trans got)
  have val : (readSix (zeroHead t.d) concrete).value = t.a.layer := layer
  have eq : replayAt (zeroHead t.d) concrete = t.test := by
    unfold replayAt Review.test
    rw [val]
  refine ⟨?_,?_,?_,s,on,src,val,len⟩
  · change ((DenseGkrPoint.sender (DenseGkrEntry.entry q m 6 produced) H).value.map
      (fun a => replayAt a concrete)) = _
    rw [got,Option.map_some]
    exact congrArg some eq
  · have yes := replay_sound s (setupAt s H).v concrete
    rw [src,eq] at yes
    exact yes
  · apply initial_match t
    by_contra bad
    exact DenseGkrEntry.generated_gap q m 6 (H := H) reg jobs t.start bad link

theorem controller_or_gap (space : 1712 ≤ m+10) {p : Plan} {H : Oracle}
    (reg : q.plan = some p) (t : Review) (jobs : t.d.jobs = p.jobs)
    (link : DenseGkrEntry.agrees (frame q m H) t.d) :
    DenseGkrEntry.replyGap t.d H ∨
    (¬ DenseGkrEntry.replyGap t.d H ∧ (cut q m 10 H).value = some t.test) := by
  obtain ⟨_,_,_,s,on,src,val,len⟩ := linked q m (H := H) reg t jobs link
  by_cases fit : DenseDriver.Fits H (readSix (zeroHead t.d) concrete).log
  · have room : (zeroHead t.d).initial.length ≤ m+10 := len.le.trans (by omega)
    have rep := (DenseGkrEntry.readSix_checked (zeroHead t.d) room).replay concrete H fit
    have eq : (readSix (zeroHead t.d) H).value = t.a.layer :=
      (congrArg DenseJournal.Entry.value rep.symm).trans val
    refine .inr ⟨fun no => no fit,?_⟩
    rw [reached q m on]
    change some (replayAt (input s (setupAt s H).v) H) = _
    rw [src,replayAt,eq]
    all_goals rfl
  · exact .inl fit

theorem same_cubics (t : Review) (ok : Sound t.test) {v : Quad}
    (done : t.r.result = .done v) (same : t.a.rest.tape.take 96 = t.r.sent) :
    t.r.seed = t.last.seed ∧ t.r.draws = t.last.point ∧
    DenseGkr.received (pack v) = t.truth := by
  have tr : DenseSteps.Trace Blake.hashes t.a.layer.base t.a.layer.point t.a.layer.seed
      t.a.layer.request t.r := ok.2.1
  have walk := DensePrefixOnly.walk t.walk
  have gen := DenseGenPoints.product tr done
  rw [t.dim] at walk gen
  change DensePrefixOnly.points Blake.hashes 4 t.a.layer.seed (t.a.rest.tape.take 96) =
    (t.last.seed,t.last.point) at walk
  rw [same,gen] at walk
  obtain ⟨seed,pt⟩ := Prod.mk.inj walk
  have truth : DenseGkr.received (pack v) =
      DenseGkr.expected t.f t.g 19 ([] ++ t.r.draws.map dec6) := ok.2.2 v done
  rw [List.nil_append,pt] at truth
  exact ⟨seed,pt,truth⟩

/-- A mismatch may precede a stopped generator. The stopping class
here requires equality of every block it actually emitted. -/
def Review.changed (t : Review) := t.a.rest.tape.take t.r.sent.length ≠ t.r.sent
def Review.halted (t : Review) := ∃ why, t.r.result = .stopped why
def Review.children (t : Review) :=
  ∃ v, t.r.result = .done v ∧ t.a.rest.tape.take 96 = t.r.sent ∧
    t.r.seed = t.last.seed ∧ t.r.draws = t.last.point ∧
    DenseGkr.received (pack v) = t.truth ∧ DenseGkr.received t.xs ≠ DenseGkr.received (pack v)

theorem later (t : Review) (ok : Sound t.test) (wrong : ¬ t.right) :
    t.changed ∨ (¬ t.changed ∧ t.halted) ∨ (¬ t.changed ∧ ¬ t.halted ∧ t.children) := by
  by_cases different : t.changed
  · exact .inl different
  have sent : t.a.rest.tape.take t.r.sent.length = t.r.sent := not_not.mp different
  cases done : t.r.result with
  | stopped why => exact .inr (.inl ⟨different,why,done⟩)
  | done v =>
    obtain ⟨sz,num⟩ := extent ok
    change t.r.sent.length = 24 * t.r.draws.length at sz
    change t.test.report.result = .done v at done
    rw [done] at num
    have count : t.r.draws.length = 4 := num
    rw [sz,count] at sent
    obtain ⟨seed,pt,truth⟩ := same_cubics t ok done sent
    have good : ¬ t.halted := by
      rintro ⟨why,halt⟩
      change t.test.report.result = .stopped why at halt
      rw [done] at halt
      contradiction
    exact .inr (.inr ⟨different,good,v,done,sent,seed,pt,truth,
      fun eq => (persistent t wrong).1 (eq.trans truth)⟩)

/-- At equal raw packets the received transition uses this very link,
with the fixed hash applied to the raw serialized terminal seed. -/
theorem terminal_agreement (t : Review) (ok : Sound t.test) {v : Quad}
    (done : t.r.result = .done v) (same : t.a.rest.tape.take 96 = t.r.sent)
    (raw : t.xs = pack v) :
    t.right ∧ linkKey t.r v = List.ofFn (Blake.hashes.chain t.last.seed t.xs) ∧
    t.b.layer = DenseGkrPosted.liftedAt t.r v
      (DenseJournal.read (linkKey t.r v) concrete).value := by
  obtain ⟨seed,pt,truth⟩ := same_cubics t ok done same
  have correct : t.right := by
    apply (right_iff t).mpr
    rw [raw,truth]
  have key : linkKey t.r v = List.ofFn (Blake.hashes.chain t.last.seed t.xs) := by
    rw [linkKey,DenseGkrPosted.splitSeed,seed,raw]
  refine ⟨correct,key,?_⟩
  have pair := t.nextLayer.trans (CompressionRounds.split_pair Blake.hashes t.last t.xs)
  have read : (DenseJournal.read (linkKey t.r v) concrete).value =
      Blake.hashes.hash (linkKey t.r v) := by
    change (DenseCascade.hashes concrete).hash _ = _
    rw [DenseCascade.honest]
  rewrite [pair,read,key,DenseGkrPosted.liftedAt,DenseGkrPosted.splitSeed,seed,pt,raw]
  rfl

theorem end_to_end (space : 1712 ≤ m+10) {p : Plan} {H : Oracle}
    (reg : q.plan = some p) (t : Review) (jobs : t.d.jobs = p.jobs)
    (link : DenseGkrEntry.agrees (frame q m H) t.d) {v : Quad}
    (done : t.r.result = .done v) (same : t.a.rest.tape.take 96 = t.r.sent)
    (raw : t.xs = pack v) :
    let k := linkKey t.r v
    t.right ∧ (DenseGkrEntry.replyGap t.d H ∨
      (¬ DenseGkrEntry.replyGap t.d H ∧
        (advance q m H).log = (cut q m 10 H).log ++ [.full k (H k)] ∧
        (H k ≠ concrete k ∨ (H k = concrete k ∧ (advance q m H).value = some t.b.layer)))) := by
  intro k
  have ok := (linked q m (H := H) reg t jobs link).2.1
  obtain ⟨right,_,eq⟩ := terminal_agreement t ok done same raw
  refine ⟨right,?_⟩
  rcases controller_or_gap q space (H := H) reg t jobs link with gap | ⟨clear,hit⟩
  · exact .inl gap
  have adv := advanced q m hit (v := v) done
  refine .inr ⟨clear,congrArg DenseJournal.Entry.log adv,?_⟩
  by_cases agree : H k = concrete k
  · refine .inr ⟨agree,?_⟩
    rw [adv,eq]
    change some (DenseGkrPosted.liftedAt t.r v ⟨Array.ofFn (H k)⟩) =
      some (DenseGkrPosted.liftedAt t.r v ⟨Array.ofFn (concrete k)⟩)
    rw [agree]
  · exact .inl agree

theorem take_step (xs : Words) (j : Nat) :
    xs.take (24*(j+1)) = xs.take (24*j) ++ (xs.drop (24*j)).take 24 := by
  have parts := List.take_append_drop (24*j) (xs.take (24*(j+1)))
  rw [List.take_take,List.drop_take,Nat.min_eq_left (by omega),
    show 24*(j+1)-24*j = 24 by omega] at parts
  exact parts.symm

theorem first_block (xs ys : Words) (n : Nat)
    (diff : xs.take (24*n) ≠ ys.take (24*n)) :
    ∃ i, i < n ∧ xs.take (24*i) = ys.take (24*i) ∧
      (xs.drop (24*i)).take 24 ≠ (ys.drop (24*i)).take 24 := by
  induction n with
  | zero => exact (diff (by simp)).elim
  | succ n ih =>
    by_cases same : xs.take (24*n) = ys.take (24*n)
    · refine ⟨n,Nat.lt_succ_self n,same,?_⟩
      intro eq
      apply diff
      rw [take_step xs n,take_step ys n,same,eq]
    · obtain ⟨i,lt,prev,ne⟩ := ih same
      exact ⟨i,Nat.lt_succ_of_lt lt,prev,ne⟩

theorem report_width (t : Review) (ok : Sound t.test) :
    t.r.sent.length = 24*t.r.draws.length ∧ t.r.draws.length ≤ 4 := by
  obtain ⟨sz,num⟩ := extent ok
  refine ⟨sz,?_⟩
  change t.test.report.draws.length ≤ 4
  cases e : t.test.report.result with
  | stopped why =>
    rw [e] at num
    exact Nat.le_of_lt num
  | done v =>
    rw [e] at num
    exact Nat.le_of_eq num

theorem changed_row (t : Review) (ok : Sound t.test) (diff : t.changed) :
    ∃ (i : Fin 4) (v : Local.Sample), i.val < t.r.draws.length ∧
      t.scan[i.val]? = some v ∧ Compared t i.val v ∧
      t.a.rest.tape.take (24*i.val) = t.r.sent.take (24*i.val) ∧
      v.1.msg ≠ (t.r.sent.drop (24*i.val)).take 24 := by
  obtain ⟨size,le⟩ := report_width t ok
  have fail : t.a.rest.tape.take (24*t.r.draws.length) ≠
      t.r.sent.take (24*t.r.draws.length) := by
    rw [← size,List.take_length]
    exact diff
  obtain ⟨i,lt,prev,ne⟩ := first_block _ _ _ fail
  have small := lt_of_lt_of_le lt le
  have bound : i < t.scan.length := by rw [scan_size]; exact small
  let v := t.scan[i]
  have pos : t.scan[i]? = some v := List.getElem?_eq_some_iff.mpr ⟨bound,rfl⟩
  have comp := comparison t pos
  exact ⟨⟨i,small⟩,v,lt,pos,comp,prev,fun eq => ne (comp.2.1.1.symm.trans eq)⟩

#print axioms twelve
#print axioms terminal_lanes
#print axioms right_iff
#print axioms persistent
#print axioms split_cases
#print axioms split_exclusive
#print axioms fixed_checked
#print axioms fixed_prefix
#print axioms linked
#print axioms controller_or_gap
#print axioms same_cubics
#print axioms later
#print axioms terminal_agreement
#print axioms end_to_end
#print axioms take_step
#print axioms first_block
#print axioms report_width
#print axioms changed_row

/-! Population accounting. On the complement of the original carrier
give older debt and independent history gaps priority. Split on existence
over all eligible rows. These predicates classify whole samples after
observation. They never determine which message to send. -/

open DenseFirstCoverage (History)
open DenseCausalSchedule.Budget (Registry)
open DenseFirstAdaptive (idleAt)
open DenseGkrEntry (agrees compareWords discrepancy)
open EntryBudget (owners)

def keep (E P : Population m → Prop) (x : Population m) := E x ∧ P x
def omitIf (E P : Population m → Prop) (x : Population m) := E x ∧ ¬ P x

theorem partition_at (E P : Population m → Prop) (x : Population m) :
    (E x ↔ keep E P x ∨ omitIf E P x) ∧ ¬ (keep E P x ∧ omitIf E P x) := by
  unfold keep omitIf
  exact ⟨⟨fun a => (Classical.em (P x)).imp (And.intro a) (And.intro a),
    fun h => h.elim And.left And.left⟩,fun h => h.2.2 h.1.2⟩

theorem mass_split (E P : Population m → Prop) :
    chance E = chance (keep E P) + chance (omitIf E P) := by
  unfold chance avg
  rw [← add_div,← sum_add_distrib]
  apply congrArg (fun a : ℚ => a / (Fintype.card (Population m) : ℚ))
  apply sum_congr rfl
  intro x _
  by_cases a : E x
  · by_cases b : P x <;> simp [keep,omitIf,a,b]
  · simp [keep,omitIf,a]

variable (p : Plan) (h : Records m A) (k : History m D)

def earlier (x : Population m) :=
  DenseFirstJointResidual.debt (idleAt p.input.view) q.live (owners q) q.calendar p h x ∨
  DenseFirstJointResidual.gap (idleAt p.input.view) q.live (owners q) q.calendar p h k x

def further (x : Population m) := ∃ t : Review, selected p h x t.d ∧ ¬ t.right

def issue (x : Population m) (t : Review) :=
  selected p h x t.d ∧ (t.d.bad ∨ ¬ t.right)

def residual (x : Population m) :=
  sample x ∉ EntryBudget.first q p m ∧ (earlier q p h k x ∨ ∃ t, issue p h x t)

def missing (x : Population m) := frame q m (oracle (sample x)) = none

def different (x : Population m) :=
  ∃ t, issue p h x t ∧
    compareWords (frame q m (oracle (sample x))) t.d.e t.d.tape = false

def changed (x : Population m) := ∃ t, issue p h x t ∧ t.changed
def stoppedAt (x : Population m) := ∃ t, issue p h x t ∧ t.halted

def old := keep (residual q p h k) (earlier q p h k)
def unassigned := omitIf (residual q p h k) (earlier q p h k)
def absentPacket := keep (unassigned q p h k) (missing q)
def present := omitIf (unassigned q p h k) (missing q)
def otherPacket := keep (present q p h k) (different q p h)
def matched := omitIf (present q p h k) (different q p h)
def cubicChange := keep (matched q p h k) (changed p h)
def afterCubic := omitIf (matched q p h k) (changed p h)
def shortReport := keep (afterCubic q p h k) (stoppedAt p h)
def childChange := omitIf (afterCubic q p h k) (stoppedAt p h)

theorem issue_iff (x : Population m) :
    (∃ t, issue p h x t) ↔ discrepancy p h x ∨ further p h x := by
  constructor
  · rintro ⟨t,sel,bad | wrong⟩
    · exact .inl ⟨t.d,sel,bad⟩
    · exact .inr ⟨t,sel,wrong⟩
  · rintro (⟨d,sel,bad⟩ | ⟨t,sel,wrong⟩)
    · obtain ⟨t,eq,file⟩ := selected_review sel
      rw [← eq] at bad
      exact ⟨t,file,.inl bad⟩
    · exact ⟨t,sel,.inr wrong⟩

theorem remaining_issue {x : Population m} (hit : unassigned q p h k x) :
    ∃ t, issue p h x t := hit.1.2.resolve_left hit.2

theorem absent_packet {x : Population m} (hit : absentPacket q p h k x) :
    (q.live (oracle (sample x))).value = none ∧
    (cut q m 10 (oracle (sample x))).value = none ∧
    ∃ t, issue p h x t := by
  let H := oracle (sample x)
  have no : (q.live H).value = none := by
    cases on : (q.live H).value with
    | none => rfl
    | some s =>
      have miss : (DenseGkrEntry.entry q m 6 produced H).value = none := hit.2
      rw [DenseGkrEntry.generated q m 6 on le_rfl] at miss
      contradiction
  refine ⟨no,?_,remaining_issue q p h k hit.1⟩
  rw [no_source q m 10 no]

theorem different_packet {x : Population m} (hit : otherPacket q p h k x) :
    ∃ (a : DenseGkrPoint.Frame330) (t : Review),
      frame q m (oracle (sample x)) = some a ∧ issue p h x t ∧
      (a.external ≠ t.d.e ∨ a.words ≠ t.d.tape.take 330) := by
  obtain ⟨t,prob,fail⟩ := hit.2
  cases eq : frame q m (oracle (sample x)) with
  | none => exact (hit.1.2 eq).elim
  | some a =>
    refine ⟨a,t,rfl,prob,?_⟩
    by_cases ext : a.external = t.d.e
    · right
      intro same
      have ok : agrees (frame q m (oracle (sample x))) t.d := by
        rw [eq]
        exact ⟨ext,same⟩
      rw [(DenseGkrEntry.compare_iff _ t.d).mpr ok] at fail
      contradiction
    · exact .inl ext

/-- Other rows can be present on the same sample. The packet
comparison below applies to every row witnessing an issue. -/
theorem matched_row (reg : q.plan = some p) {x : Population m}
    (hit : matched q p h k x) {t : Review} (prob : issue p h x t) :
    let H := oracle (sample x)
    agrees (frame q m H) t.d ∧ (fixed q m H).value = some t.test ∧
    Sound t.test ∧ correctAt t.d t.a.layer ∧ ¬ t.d.bad ∧ ¬ t.right ∧
    DenseGkr.received t.xs ≠ t.truth := by
  intro H
  have link : agrees (frame q m H) t.d := by
    apply (DenseGkrEntry.compare_iff _ t.d).mp
    by_contra no
    exact hit.2 ⟨t,prob,Bool.eq_false_iff.mpr no⟩
  have jobs := DenseGkrEntry.selected_jobs prob.1
  obtain ⟨fix,ok,initial,_⟩ := linked q m (H := H) reg t jobs link
  have clean : ¬ t.d.bad := fun bad =>
    DenseGkrEntry.generated_gap q m 6 (H := H) reg jobs t.start bad.2 link
  have wrong := prob.2.resolve_left clean
  exact ⟨link,fix,ok,initial,clean,wrong,(persistent t wrong).1⟩

theorem matched_clear (reg : q.plan = some p) {x : Population m}
    (hit : matched q p h k x) :
    (∀ d, selected p h x d → Weighted.Matches d.jobs d.view.tops d.e 6 d.ref) ∧
    further p h x := by
  constructor
  · intro d sel
    obtain ⟨t,eq,file⟩ := selected_review sel
    rw [← eq]
    by_contra bad
    have err : t.d.bad := ⟨t.ok,bad⟩
    exact (matched_row q p h k reg hit (t := t) ⟨file,.inl err⟩).2.2.2.2.1 err
  · obtain ⟨t,prob⟩ := remaining_issue q p h k hit.1.1
    exact ⟨t,prob.1,(matched_row q p h k reg hit prob).2.2.2.2.2.1⟩

theorem changed_packet (reg : q.plan = some p) {x : Population m}
    (hit : cubicChange q p h k x) :
    ∃ (t : Review) (i : Fin 4) (v : Local.Sample), selected p h x t.d ∧ ¬ t.right ∧
      i.val < t.r.draws.length ∧ t.scan[i.val]? = some v ∧ Compared t i.val v ∧
      t.a.rest.tape.take (24*i.val) = t.r.sent.take (24*i.val) ∧
      v.1.msg ≠ (t.r.sent.drop (24*i.val)).take 24 := by
  obtain ⟨t,prob,diff⟩ := hit.2
  obtain ⟨_,_,ok,_,_,wrong,_⟩ := matched_row q p h k reg hit.1 prob
  obtain ⟨i,v,evidence⟩ := changed_row t ok diff
  exact ⟨t,i,v,prob.1,wrong,evidence⟩

theorem short_packet (reg : q.plan = some p) {x : Population m}
    (hit : shortReport q p h k x) :
    ∃ t : Review, selected p h x t.d ∧ ¬ t.right ∧ t.halted ∧ t.r.draws.length < 4 ∧
      t.a.rest.tape.take (24*t.r.draws.length) = t.r.sent := by
  obtain ⟨t,prob,why,stop⟩ := hit.2
  obtain ⟨_,_,ok,_,_,wrong,_⟩ := matched_row q p h k reg hit.1.1 prob
  have eq : t.a.rest.tape.take t.r.sent.length = t.r.sent :=
    not_not.mp (fun diff => hit.1.2 ⟨t,prob,diff⟩)
  obtain ⟨len,num⟩ := extent ok
  change t.test.report.result = .stopped why at stop
  rw [stop] at num
  refine ⟨t,prob.1,wrong,⟨why,stop⟩,num,?_⟩
  change t.r.sent.length = 24*t.r.draws.length at len
  rw [← len]
  exact eq

theorem children_only (reg : q.plan = some p) {x : Population m}
    (hit : childChange q p h k x) :
    ∃ t : Review, selected p h x t.d ∧ ¬ t.right ∧ t.children := by
  have matchHit := hit.1.1
  obtain ⟨t,prob⟩ := remaining_issue q p h k matchHit.1.1
  obtain ⟨_,_,ok,_,_,wrong,_⟩ := matched_row q p h k reg matchHit prob
  refine ⟨t,prob.1,wrong,?_⟩
  rcases later t ok wrong with diff | ⟨_,halt⟩ | ⟨_,_,child⟩
  · exact (hit.1.2 ⟨t,prob,diff⟩).elim
  · exact (hit.2 ⟨t,prob,halt⟩).elim
  · exact child

theorem existing_due (space : 1712 ≤ m+10) (reg : q.plan = some p) (x : Population m) :
    EntryBudget.due q p 6 produced h k x ↔
      sample x ∉ EntryBudget.first q p m ∧ (earlier q p h k x ∨ discrepancy p h x) := by
  rw [EntryBudget.generated_due q p 6 h k space reg x]
  apply and_congr_right
  intro _
  constructor
  · rintro (debt | gap | ⟨d,sel,bad,_⟩)
    · exact .inl (.inl debt)
    · exact .inl (.inr gap)
    · exact .inr ⟨d,sel,bad⟩
  · rintro ((debt | gap) | err)
    · exact .inl debt
    · exact .inr (.inl gap)
    · exact .inr (.inr (DenseGkrEntry.generated_discrepancy q 6 reg err))

theorem residual_iff (space : 1712 ≤ m+10) (reg : q.plan = some p) (x : Population m) :
    residual q p h k x ↔ EntryBudget.due q p 6 produced h k x ∨
      (sample x ∉ EntryBudget.first q p m ∧ ¬ EntryBudget.due q p 6 produced h k x ∧
        further p h x) := by
  rw [residual,issue_iff p h x,existing_due q p h k space reg x]
  constructor
  · rintro ⟨off,ear | err | more⟩
    · exact .inl ⟨off,.inl ear⟩
    · exact .inl ⟨off,.inr err⟩
    · by_cases prev : earlier q p h k x ∨ discrepancy p h x
      · exact .inl ⟨off,prev⟩
      · exact .inr ⟨off,fun a => prev a.2,more⟩
  · rintro (⟨off,ear | err⟩ | ⟨off,_,more⟩)
    · exact ⟨off,.inl ear⟩
    · exact ⟨off,.inr (.inl err)⟩
    · exact ⟨off,.inr (.inr more)⟩

theorem added_term (space : 1712 ≤ m+10) (reg : q.plan = some p) {x : Population m}
    (off : sample x ∉ EntryBudget.first q p m)
    (clear : ¬ EntryBudget.due q p 6 produced h k x) (more : further p h x) :
    ∃ t : Review, selected p h x t.d ∧
      Weighted.Matches t.d.jobs t.d.view.tops t.d.e 6 t.d.ref ∧
      correctAt t.d t.a.layer ∧ ¬ t.right ∧
      DenseGkr.received t.xs ≠ t.truth ∧
      t.split (DenseGkr.received t.xs) ≠ t.split t.truth ∧
      t.total (DenseGkr.received t.xs) ≠ t.total t.truth := by
  obtain ⟨t,sel,wrong⟩ := more
  have clean : Weighted.Matches t.d.jobs t.d.view.tops t.d.e 6 t.d.ref := by
    by_contra bad
    exact clear ((existing_due q p h k space reg x).mpr
      ⟨off,.inr ⟨t.d,sel,t.ok,bad⟩⟩)
  exact ⟨t,sel,clean,initial_match t clean,wrong,persistent t wrong⟩

theorem accounting :
    chance (residual q p h k) =
      chance (old q p h k) + (chance (absentPacket q p h k) +
        (chance (otherPacket q p h k) + (chance (cubicChange q p h k) +
          (chance (shortReport q p h k) + chance (childChange q p h k))))) := by
  rw [mass_split (residual q p h k) (earlier q p h k)]
  apply congrArg (fun a : ℚ => chance (old q p h k) + a)
  change chance (unassigned q p h k) = _
  rw [mass_split (unassigned q p h k) (missing q)]
  apply congrArg (fun a : ℚ => chance (absentPacket q p h k) + a)
  change chance (present q p h k) = _
  rw [mass_split (present q p h k) (different q p h)]
  apply congrArg (fun a : ℚ => chance (otherPacket q p h k) + a)
  change chance (matched q p h k) = _
  rw [mass_split (matched q p h k) (changed p h)]
  apply congrArg (fun a : ℚ => chance (cubicChange q p h k) + a)
  exact mass_split (afterCubic q p h k) (stoppedAt p h)

variable (g : Registry) (mix : DenseMix.Policy m) (limit : Nat)

def event (x : Population m) := EntryBudget.event q p h k g mix limit x ∨ further p h x

theorem off_carrier (space : 1712 ≤ m+10) (reg : q.plan = some p) (x : Population m) :
    residual q p h k x ↔ event q p h k g mix limit x ∧ sample x ∉ EntryBudget.first q p m := by
  have base := EntryBudget.split_iff q p 6 produced h k g mix limit space reg x
  rw [EntryBudget.carrier,DenseGkrEntry.generated_empty,Finset.union_empty] at base
  rw [residual_iff q p h k space reg x]
  constructor
  · rintro (prev | ⟨off,_,more⟩)
    · obtain ⟨yes,off⟩ := base.mp prev
      exact ⟨.inl yes,off⟩
    · exact ⟨.inr more,off⟩
  · rintro ⟨yes,off⟩
    by_cases prev : EntryBudget.due q p 6 produced h k x
    · exact .inl prev
    · unfold event at yes
      exact .inr ⟨off,prev,yes.resolve_left (fun oldHit => prev (base.mpr ⟨oldHit,off⟩))⟩

/-- One invoice on the original population. Only the original carrier
has been priced. The independent-file remainder is explicit. -/
theorem joint (space : 1712 ≤ m+10) (reg : q.plan = some p) :
    chance (event q p h k g mix limit) ≤ chance (residual q p h k) +
      (DenseFirstJoint.units 1 : ℚ) / 2^209 := by
  have cap := EntryBudget.generated_fits q p space reg 6
  rw [EntryBudget.fits,EntryBudget.carrier,DenseGkrEntry.generated_empty,
    Finset.union_empty] at cap
  have cover (x : Population m) (yes : event q p h k g mix limit x) :
      residual q p h k x ∨ sample x ∈ EntryBudget.first q p m := by
    by_cases inside : sample x ∈ EntryBudget.first q p m
    · exact .inr inside
    · exact .inl ((off_carrier q p h k g mix limit space reg x).mpr ⟨yes,inside⟩)
  have charge := (DenseFirstJointResidual.invoice _ EntryBudget.allowance cap _ _ cover).2.2
  rw [EntryBudget.scale_units _ _ EntryBudget.arithmetic.2] at charge
  exact charge

#print axioms partition_at
#print axioms mass_split
#print axioms issue_iff
#print axioms remaining_issue
#print axioms absent_packet
#print axioms different_packet
#print axioms matched_row
#print axioms matched_clear
#print axioms changed_packet
#print axioms short_packet
#print axioms children_only
#print axioms existing_due
#print axioms residual_iff
#print axioms added_term
#print axioms accounting
#print axioms off_carrier
#print axioms joint

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGkrProduct
end
