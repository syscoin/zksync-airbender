import NativeWorkFirstExternal
import NativeWorkAppReplay
import NativeWorkAppDenseLaneBounds
import NativeWorkAppDensePhysicalStream
import NativeWorkAppDenseParallelFifth
import NativeWorkMemoryStops
import NativeWorkReleaseDebits
import NativeWorkAppDenseDriver
import NativeWorkAppDenseExposure
import NativeWorkAppFactors
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDensePrefixSets
import NativeWorkAppDenseEightKeys
import NativeWorkAppDenseDomain
import NativeWorkAppDenseHop
import NativeMemoryTrials
import JointMenu
import NativeWorkFirstCached
import NativeWorkFirstChronology
import NativeWorkFirstJoint
import NativeWorkFirstCoverage
import NativeWorkAppDenseFirstPopulation
import NativeWorkAppDenseVisitFresh
import NativeWorkAppDenseVisitReceipt
import NativeWorkAppDenseVisitChain
import NativeWorkAppDenseVisitLabels
import NativeWorkAppDenseEightLog
import NativeWorkAppDenseJournal
import NativeWorkAppDenseLinks
import NativeWorkAppDenseCascade
import NativeWorkAppDenseWorkerCharge
import NativeWorkAppDenseChainPrice
import NativeWorkAppDenseWorkGate
import NativeWorkAppWorkers
import NativeWorkMemoryAttachment
import NativeWorkWorkerEvents
import NativeWorkLaunchSequence
import NativeWorkView
import MemoryProjection

/-!
FF09 v33, 31b0a5e9bc7bbee30471c99920ee6b36a929ab5b.
One registered memory search followed by the existing mixed public caller.
The worker sees word zero at probes. A full memory request reuses the
root and takes five links. The post-stage program can change with the
answers. No deployment-wide list of completed sources is enumerated.

The unit of pricing is a single routed first offer. A stopped route has
an empty continuation and no eligible receipt. Previously visited cells
are charged separately. No scheduling or production equivalence claim.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4200000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstAdaptive

open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open Blocks (Request)
open Blocks.WorkView (Seen Visible)
open CPU.Bridge.Sequence (Stage Finished)
open CPU.Bridge.Worker (Config)
open CPU.Bridge.Worker.Events (Schedule Machine demand boundary unlock)
open DenseDispatch (Oracle concrete)
open DenseDomain (oracle)
open DenseJournal (Call Checked nextCall)
open DenseEightLog (Bound)
open DenseEightKeys (keys)
open DenseFirstCached (Cuts)
open DenseVisitLabels (Offer)
open DenseWorkerCharge (losses)
open DenseFirstChronology (Source)
open DenseFirstExternal (Commitment)
open DenseFirstJoint (Population chance sample)
open NativeSampler.DrawLayout.Paired (tableHash)
open Finset
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Fintype.card
attribute [local irreducible] DenseMix.run DenseLaunch.gkr DenseDepot.build DenseSerialFFT.columns
attribute [local irreducible] DenseWhir.replay DenseWhir.front DenseContest.search
attribute [local irreducible] DenseWorkerCharge.losses DenseVisitReceipt.compatible DenseJournal.search
attribute [local irreducible] DenseFramePath.request DensePrefixSets.atQuery DenseExposure.seen

variable {α β : Type} {m n i j : Nat}

structure Spec (m n : Nat) (p : Call α) : Prop where
  ok : Checked m p
  cuts : Cuts m p
  bound : Bound n p

theorem bindSpec {p : Call α} {q : α → Call β}
    (a : Spec m i p) (b : ∀ x, Spec m j (q x)) : Spec m (i+j) (nextCall p q) :=
  ⟨DenseJournal.compose a.ok (fun x => (b x).ok),
   DenseFirstCached.bindCuts a.cuts (fun x => (b x).cuts),
   DenseEightLog.bind a.bound (fun x => (b x).bound)⟩

theorem constSpec (m n : Nat) (x : α) : Spec m n (DenseJournal.fixed x) :=
  ⟨DenseJournal.constant ..,DenseFirstCached.pureCuts m x,DenseEightLog.fixed n x⟩

theorem otherSpec {k : Words} (room : k.length ≤ m+10) (away : k.length ≠ 8) :
    Spec m 0 (DenseJournal.read k) :=
  ⟨DenseJournal.ordinary room,DenseFirstCached.readCuts room,DenseEightLog.other k away⟩

def address (k : Request) : Words :=
  (NativeSampler.DrawLayout.input k.1 k.2).map Statement.asWord

theorem ten (k : Request) : (address k).length = 10 := by
  rw [address,List.length_map]
  exact (NativeSampler.DrawLayout.input_lengths k.1 k.1 k.2).1

def probe (k : Request) : Call Word := fun H =>
  ⟨H (address k) 0,[.partialWord (address k) (H (address k) 0)]⟩

theorem probeSpec (m : Nat) (k : Request) : Spec m 0 (probe k) := by
  have ok : Checked m (probe k) := by
    constructor
    · intro H
      simp [probe,DenseDriver.Fits,DenseDriver.Answers]
    · intro H G h
      have d : G (address k) 0 = H (address k) 0 := h _ List.mem_cons_self
      simp only [probe,d]
    · intro H c h
      rw [probe,DenseExposure.cons,DenseExposure.empty,Finset.union_empty,
        DenseExposure.slots,mem_singleton] at h
      subst c
      apply DenseDomain.mem_iff.mpr
      rw [ten]
      omega
  have b : Bound 0 (probe k) := by
    intro H
    apply DenseEightLog.roots
    intro e mem
    change e ∈ [DenseDriver.Exposure.partialWord (address k) (H (address k) 0)] at mem
    rw [List.mem_singleton] at mem
    subst e
    exact ten k
  exact ⟨ok,DenseFirstCached.silent ok b,b⟩

def readRaw (k : Words) : Call HashRead.Block :=
  nextCall (DenseJournal.read k) fun d => DenseJournal.fixed d.get

theorem rawValue (k : Words) (H : Oracle) : (readRaw k H).value = H k :=
  DenseCascade.lanes H k

theorem rawLog (k : Words) (H : Oracle) : (readRaw k H).log = [.full k (H k)] := rfl

theorem startSpec (m : Nat) (k : Request) : Spec m 0 (readRaw (address k)) := by
  unfold readRaw
  refine bindSpec (i := 0) (j := 0) (otherSpec ?_ ?_) fun d => constSpec m 0 d.get
  · rw [ten]; omega
  · rw [ten]; decide

theorem linkSpec (m : Nat) (a : HashRead.Block) : Spec m 1 (readRaw (List.ofFn a)) := by
  unfold readRaw
  have room : (List.ofFn a).length ≤ m+10 := by rw [List.length_ofFn]; omega
  exact bindSpec (i := 1) (j := 0)
    ⟨DenseJournal.ordinary room,DenseFirstCached.readCuts room,DenseEightLog.read _⟩
    (fun d => constSpec m 0 d.get)

abbrev Batch := Fin 6 → HashRead.Block

def collect (k : Request) : Call Batch :=
  nextCall (readRaw (address k)) fun a =>
  nextCall (readRaw (List.ofFn a)) fun b =>
  nextCall (readRaw (List.ofFn b)) fun c =>
  nextCall (readRaw (List.ofFn c)) fun d =>
  nextCall (readRaw (List.ofFn d)) fun e =>
  nextCall (readRaw (List.ofFn e)) fun f =>
  DenseJournal.fixed ![a,b,c,d,e,f]

theorem collectSpec (m : Nat) (k : Request) : Spec m 5 (collect k) := by
  unfold collect
  refine bindSpec (i := 0) (j := 5) (startSpec m k) fun a => ?_
  refine bindSpec (i := 1) (j := 4) (linkSpec m a) fun b => ?_
  refine bindSpec (i := 1) (j := 3) (linkSpec m b) fun c => ?_
  refine bindSpec (i := 1) (j := 2) (linkSpec m c) fun d => ?_
  refine bindSpec (i := 1) (j := 1) (linkSpec m d) fun e => ?_
  refine bindSpec (i := 1) (j := 0) (linkSpec m e) fun f => ?_
  exact constSpec m 0 _

theorem collectAt (k : Request) (H : Oracle) (i : Fin 6) :
    (collect k H).value i = DenseLinks.block H (address k) i.val := by
  simp only [collect,nextCall,rawValue,DenseJournal.fixed]
  fin_cases i <;> rfl

theorem collectLog (k : Request) (H : Oracle) :
    (collect k H).log = DenseLinks.reads H (address k) 6 := by
  simp only [collect,nextCall,rawValue,rawLog,DenseJournal.fixed]
  rfl

theorem five (k : Request) (H : Oracle) :
    (DenseEightLog.keep (collect k H).log).length = 5 := by
  simp [collect,nextCall,rawLog,DenseJournal.fixed,DenseEightLog.keep,DenseDriver.partialKey,ten]

/- A single table answers both modes, including a repeated root.
The projection is the existing memory view, with no spare words
passed to the dispatch function. -/
def batch (xs : Batch) : NativeSampler.Memory.Batch :=
  fun i j => Statement.encode (xs i j)

def result (xs : Batch) : Nat × NativeMemoryTrials.Draw :=
  (NativeSampler.Memory.view (batch xs)).1

def words (xs : Batch) : Words := MemoryAttachment.external (result xs).2

theorem width (xs : Batch) : (words xs).length = 42 := by
  rw [words,MemoryAttachment.external,List.length_ofFn]

theorem firstWord (k : Request) (H : Oracle) :
    (result (collect k H).value).1 = (probe k H).value.toNat := by
  change ((collect k H).value 0 0).toNat = _
  rw [collectAt]
  all_goals rfl

theorem tableBlock (f : Blocks.Table m) (k : Request) (n : Nat) :
    DenseLinks.block (oracle f) (address k) n =
      fun j => Statement.asWord (NativeSampler.DrawLayout.stream (tableHash f) k.1 k.2 n j) := by
  induction n with
  | zero =>
    have eq : (address k).map Statement.encode = NativeSampler.DrawLayout.input k.1 k.2 := by
      rw [address,List.map_map]
      exact List.map_id _
    funext j
    rw [DenseLinks.block,DenseLinks.path,oracle,eq]
    all_goals rfl
  | succ n ih =>
    let d := NativeSampler.DrawLayout.stream (tableHash f) k.1 k.2 n
    change oracle f (List.ofFn (DenseLinks.block (oracle f) (address k) n)) = _
    rw [ih,← DenseLinks.child m d]
    funext j
    rw [DenseDomain.read,(NativeSampler.DrawLayout.recurrence _ _ _ n).2]
    conv_rhs => rw [tableHash,dite_eq_left (by simp)]
    rfl

theorem modes (f : Blocks.Table m) (k : Request) :
    let d := NativeSampler.DrawLayout.stream (tableHash f) k.1 k.2
    Blocks.WorkView.active true .probe d = .word (probe k (oracle f)).value.toNat ∧
    Blocks.WorkView.active true .full d = .memory (result (collect k (oracle f)).value) := by
  intro d
  have b : batch (collect k (oracle f)).value = fun i => d i.val := by
    funext i j
    rw [batch,collectAt,tableBlock]
    all_goals rfl
  constructor
  · rw [← firstWord,result,b]
    all_goals rfl
  · rw [result,b]
    all_goals rfl

theorem ticket (s : Seed) (n : UInt64) :
    address ((App.config s).header.key n.toNat) =
      DenseLinks.rootInput s (DenseFirstExternal.low n) (DenseFirstExternal.high n) := by
  change address (Statement.digest s,CPU.Bridge.Worker.encode n.toNat) = _
  rw [← (DenseFirstExternal.limbs n).2.2,App.nonce_key]
  exact Statement.input _ _ _

theorem concreteWords (msg : Words) (n : UInt64) :
    words (collect ((App.config (Blake.hashes.hash msg)).header.key n.toNat)
      concrete).value = DenseFirstExternal.produce msg n := by
  let s := Blake.hashes.hash msg
  let l := DenseFirstExternal.low n
  let h := DenseFirstExternal.high n
  have same : batch (collect ((App.config s).header.key n.toNat) concrete).value =
      NativeMemoryStream.batch s l h := by
    funext i j
    rw [batch,collectAt,ticket,DenseLinks.physical]
    exact congrFun (NativeMemoryStream.digest_at s l h i).symm j
  change words (collect ((App.config s).header.key n.toNat) concrete).value = _
  rw [words,result,same]
  exact MemoryAttachment.native_words s l h

/- The read-depth interpreter is the existing Events.next. The fuel
counts requests. A full answer is terminal even with unused fuel. -/
abbrev History := Seen Request

def run (c : Config Request) (s : Schedule) : Nat → History → Call History
  | 0,v => DenseJournal.fixed v
  | t+1,v =>
    match CPU.Bridge.Worker.Events.next c s v with
    | none => DenseJournal.fixed v
    | some (k,.probe) =>
      nextCall (probe k) fun w => run c s t ((k,.word w.toNat) :: v)
    | some (k,.full) =>
      nextCall (collect k) fun xs => DenseJournal.fixed ((k,.memory (result xs)) :: v)

variable (c : Config Request) (s : Schedule)

theorem runSpec (m t : Nat) (v : History) : Spec m 5 (run c s t v) := by
  induction t generalizing v with
  | zero => rw [run]; exact constSpec _ _ _
  | succ t ih =>
    rw [run]
    split
    · exact constSpec _ _ _
    · exact bindSpec (i := 0) (j := 5) (probeSpec m _) (fun _ => ih _)
    · exact bindSpec (i := 5) (j := 0) (collectSpec m _) (fun _ => constSpec m 0 _)

def readAt (f : Blocks.Table m) (k : Request) (d : Blocks.WorkView.Read) :=
  Blocks.WorkView.active true d (NativeSampler.DrawLayout.stream (tableHash f) k.1 k.2)

theorem afterFull (f : Blocks.Table m) (t : Nat) (k : Request)
    (p : Nat × NativeMemoryTrials.Draw) (v : History) :
    Blocks.WorkView.play (CPU.Bridge.Worker.Events.next c s) (readAt f) t
      ((k,.memory p) :: v) = (k,.memory p) :: v := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [Blocks.WorkView.play]
    all_goals rfl

theorem runPlay (f : Blocks.Table m) (t : Nat) (v : History) :
    (run c s t v (oracle f)).value =
      Blocks.WorkView.play (CPU.Bridge.Worker.Events.next c s) (readAt f) t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [run,Blocks.WorkView.play]
    cases CPU.Bridge.Worker.Events.next c s v with
    | none => rfl
    | some a =>
      rcases a with ⟨k,d⟩
      cases d with
      | probe =>
        have eq : readAt f k .probe = .word (probe k (oracle f)).value.toNat := (modes f k).1
        simp only [eq]
        exact ih _
      | full =>
        have eq : readAt f k .full =
            .memory (result (collect k (oracle f)).value) := (modes f k).2
        simp only [eq,afterFull,nextCall,DenseJournal.fixed]

/-- One extra chronological log occurrence for every requested word,
even if the same ticket is probed again or never completes. -/
theorem issued {v : History} {k : Request}
    (ask : CPU.Bridge.Worker.Events.next c s v = some (k,.probe)) (t : Nat) (H : Oracle) :
    let w := H (address k) 0
    (run c s (t+1) v H).log =
      .partialWord (address k) w :: (run c s t ((k,.word w.toNat) :: v) H).log := by
  intro w
  rw [run,ask]
  all_goals rfl

theorem cancelled {v : History} {q : Machine} (state : boundary c s v = some q)
    (abort : s q.history = .abort) (t : Nat) (H : Oracle) :
    (run c s t v H).value = v ∧ (run c s t v H).log = [] ∧
    q.history.countP MemoryStops.ended + q.rows.countP MemoryStops.busy = v.length ∧
    DenseFirstExternal.chosen c s v = none := by
  obtain ⟨held,_,_,stop⟩ := DenseFirstExternal.any_cut c s state
  obtain ⟨miss,halt⟩ := stop abort
  cases t with
  | zero => exact ⟨rfl,rfl,held,miss⟩
  | succ t =>
    rw [run,halt]
    exact ⟨rfl,rfl,held,miss⟩

/-- Failed verification and either withheld join leave the probe in
the log. A winning check is selected by the machine before the read. -/
theorem atCheck {v : History} {q : Machine} {n : Nat} (state : boundary c s v = some q)
    (win : demand c s q = .check n) (t : Nat) (H : Oracle) :
    let k := c.header.key n
    let w := H (address k) 0
    let tail : History := (k,.word w.toNat) :: v
    let go := unlock c s ⟨n,w.toNat,q.history⟩
    DenseFirstExternal.chosen c s v = some n ∧
    (go = true ↔ (s (.verify n :: q.history) = .join ∧ c.pass w.toNat = true) ∧
      s (.digest w.toNat :: .verify n :: q.history) = .join) ∧
    (run c s (t+2) v H).value =
      (if go then (k,.memory (result (collect k H).value)) :: tail else tail) ∧
    (run c s (t+2) v H).log = .partialWord (address k) w ::
      (if go then DenseLinks.reads H (address k) 6 else []) := by
  intro k w tail go
  obtain ⟨ask,_,_,_,again,gate⟩ := DenseFirstExternal.final_gate c s state win w.toNat
  refine ⟨?_,gate,?_⟩
  · simp only [DenseFirstExternal.chosen,state,Option.bind_eq_bind,Option.bind,win]
  · change CPU.Bridge.Worker.Events.next c s tail =
      (if go then some (k,.full) else none) at again
    rw [run,ask]
    change (run c s (t+1) tail H).value = _ ∧
      DenseDriver.Exposure.partialWord (address k) w :: (run c s (t+1) tail H).log = _
    rw [run,again]
    by_cases h : go = true
    · simp [h,nextCall,DenseJournal.fixed,collectLog]
    · simp [h,DenseJournal.fixed]

/-- Only a real check can dispatch. Unmatched and truncated runs keep
their observations in run, including any sentinel full read. -/
def closed : History → Option (Finished Request)
  | (k,.memory p) :: (j,.word u) :: v =>
    if (DenseFirstExternal.chosen c s v).isSome then
      some ((Stage.search c s).close ((k,.memory p) :: (j,.word u) :: v))
    else none
  | _ => none

theorem noReplies {v : History} (clean : v.filterMap ReleaseDebits.readCode = []) :
    v.filter DenseFirstExternal.keep = [] := by
  induction v with
  | nil => rfl
  | cons x vs ih =>
    rcases x with ⟨j,d⟩
    cases d with
    | word u => exact ih clean
    | lookup | memory => contradiction

theorem checkDelivery {v : History} {q : Machine} {n : Nat}
    (state : boundary c s v = some q) (win : demand c s q = .check n)
    (t : Nat) (H : Oracle) :
    let k := c.header.key n
    let u := (H (address k) 0).toNat
    (closed c s (run c s (t+2) v H).value).bind DenseFirstExternal.delivered =
      if unlock c s ⟨n,u,q.history⟩ then some (words (collect k H).value) else none := by
  intro k u
  obtain ⟨pick,_,out,_⟩ := atCheck c s state win t H
  rw [out]
  by_cases h : unlock c s ⟨n,u,q.history⟩ = true
  · rw [ite_eq_left h,ite_eq_left h,closed,pick]
    let p := result (collect k H).value
    let stage := (Stage.search c s).close ((k,.memory p) :: (k,.word u) :: v)
    have noneBefore := noReplies (DenseFirstExternal.any_cut c s state).2.1
    have replies : stage.replies = [(k,.memory p)] := by
      change ((k,Visible.memory p) :: (k,Visible.word u) :: v).filter DenseFirstExternal.keep = _
      rw [List.filter_cons,ite_eq_left (show DenseFirstExternal.keep (k,.memory p) = true from rfl),
        List.filter_cons,ite_eq_right (show ¬ DenseFirstExternal.keep (k,.word u) = true by simp [DenseFirstExternal.keep]),
        noneBefore]
    change DenseFirstExternal.delivered stage = some (MemoryAttachment.external p.2)
    rw [DenseFirstExternal.delivered,replies]
  · rw [ite_eq_right h,ite_eq_right h]
    all_goals rfl

/- Registration fixes the code and any coins before execution. The
clock sees only events. Dispatch sees the closed stage including the
reported replies. The prefix calls have no access to the receipt. -/
structure Policy where
  clock : Seed → Schedule
  dispatch : Seed → Finished Request → Option (Masks.Jobs × DenseBatchPosting.Selector)

def search (g : Policy) (u : Seed) : Call History :=
  run (App.config u) (g.clock u) ((App.config u).fuel + 1) []

theorem worker (g : Policy) (u : Seed) (f : Blocks.Table m) :
    (App.config u).size = 2 ∧
    CPU.Bridge.Worker.bits (App.config u).header.slot = 19 ∧
    (search g u (oracle f)).value =
      Blocks.WorkView.play (CPU.Bridge.Worker.Events.next (App.config u) (g.clock u))
        (readAt f) ((App.config u).fuel + 1) [] :=
  ⟨rfl,rfl,runPlay _ _ f _ _⟩

def adapt (g : Policy) (v : App.View) (u : Seed) (h : History) : Option Source := do
  let stage ← closed (App.config u) (g.clock u) h
  let e ← DenseFirstExternal.delivered stage
  let (jobs,sel) ← g.dispatch u stage
  if good : v.tops.length = 8 ∧ e.length = 42 then
    some ⟨jobs,v,e,sel,DenseFirstCoverage.retained jobs v e,good.1,good.2⟩
  else none

theorem adaptFields {g : Policy} {v : App.View} {u : Seed} {h : History} {a : Source}
    (out : adapt g v u h = some a) :
    ∃ z, closed (App.config u) (g.clock u) h = some z ∧
      DenseFirstExternal.delivered z = some a.extra ∧
      g.dispatch u z = some (a.jobs,a.select) ∧ a.base = v ∧
      a.choose = DenseFirstCoverage.retained a.jobs v a.extra := by
  cases h₀ : closed (App.config u) (g.clock u) h with
  | none => simp [adapt,h₀] at out
  | some z =>
    cases h₁ : DenseFirstExternal.delivered z with
    | none => simp [adapt,h₀,h₁] at out
    | some e =>
      cases h₂ : g.dispatch u z with
      | none => simp [adapt,h₀,h₁,h₂] at out
      | some pair =>
        rcases pair with ⟨jobs,sel⟩
        simp only [adapt,h₀,h₁,h₂,Option.bind_eq_bind,Option.bind] at out
        split at out
        · cases Option.some.inj out
          exact ⟨z,rfl,h₁,h₂,rfl,rfl⟩
        · contradiction

def routed (g : Policy) (v : App.View) (u : Seed) : Call (Option Source) :=
  nextCall (search g u) fun h => DenseJournal.fixed (adapt g v u h)

theorem routedSpec (m : Nat) (g : Policy) (v : App.View) (u : Seed) :
    Spec m 5 (routed g v u) := by
  unfold routed search
  exact bindSpec (i := 5) (j := 0) (runSpec (App.config u) (g.clock u) m ((App.config u).fuel + 1) [])
    (fun _ => constSpec m 0 _)

def ownerRoute (g : Policy) (a : Commitment) : Call (Option Source) :=
  nextCall (DenseJournal.read a.msg) (routed g a.view)

theorem ownerSpec (g : Policy) {a : Commitment} (ok : a.valid = true)
    (room : 1712 ≤ m+10) : Spec m 5 (ownerRoute g a) := by
  have len := (DenseFirstExternal.committed ok).2.2.2.2.1
  unfold ownerRoute
  refine bindSpec (i := 0) (j := 5) (otherSpec ?_ ?_) (routedSpec m g a.view)
  · rw [len]; exact room
  · rw [len]; decide

theorem ownerLog (g : Policy) (a : Commitment) (H : Oracle) :
    (ownerRoute g a H).log = .full a.msg (H a.msg) ::
      (search g (DenseJournal.read a.msg H).value H).log := by
  simp [ownerRoute,routed,nextCall,DenseJournal.read,DenseJournal.fixed]

/-- No choice of a winning nonce is supplied to this program. -/
theorem dispatchAt (g : Policy) (a : Commitment) (f : Blocks.Table m) :
    let u := (DenseJournal.read a.msg (oracle f)).value
    (ownerRoute g a (oracle f)).value =
      adapt g a.view u (Blocks.WorkView.play
        (CPU.Bridge.Worker.Events.next (App.config u) (g.clock u))
        (readAt f) ((App.config u).fuel + 1) []) := by
  intro u
  change adapt g a.view u (search g u (oracle f)).value = _
  rw [(worker g u f).2.2]

/- One registered eleven-component memory test per seed. A selection
after seeing the answers can drop it. Its use on a later branch cannot
change which rows are tested. The general dispatch above need not use
these jobs. A different early trace needs its own cover. -/
abbrev Prepare := Seed → Masks.Jobs

def traceAt (d : Prepare) (a : Commitment) (u : Seed) :=
  App.trace11 (Factors.table (d u) a.view.tops)

def startSeed (a : Commitment) (f : Blocks.Table m) :=
  (DenseJournal.read a.msg (oracle f)).value

def ready (a : Commitment) (f : Blocks.Table m) :=
  DenseJournal.tables m (DenseJournal.read a.msg) (oracle f)

/-- The entire seed fiber is used, including continuations on which
a ticket may never be issued. A first probe prefix refines this fiber. -/
def early (d : Prepare) (a : Commitment) (f : Blocks.Table m)
    (keep : Blocks.Table m → Bool) : Finset NativeSampler.Memory.Trace :=
  ((ready a f).filter fun t => keep t = true).image fun t => traceAt d a (startSeed a t)

theorem earlyExact (d : Prepare) (a : Commitment) (f : Blocks.Table m)
    (keep : Blocks.Table m → Bool) :
    early d a f keep =
      if ∃ t ∈ ready a f, keep t = true then {traceAt d a (startSeed a f)} else ∅ := by
  have same {t : Blocks.Table m} (ht : t ∈ ready a f) : startSeed a t = startSeed a f :=
    congrArg DenseJournal.Entry.value (mem_filter.mp ht).2
  split
  next yes =>
    obtain ⟨t,ht,k⟩ := yes
    ext x
    constructor
    · intro hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      rw [same (mem_filter.mp hb).1]
      exact mem_singleton_self _
    · intro hx
      rw [mem_singleton] at hx
      subst x
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,k⟩,by rw [same ht]⟩
  next no =>
    ext x
    constructor
    · intro hx
      obtain ⟨b,hb,_⟩ := mem_image.mp hx
      exact (no ⟨b,mem_filter.mp hb⟩).elim
    · simp

attribute [local irreducible] NativeSampler.Joint.long NativeSampler.Memory.paid NativeSampler.limit NativeMemoryTrials.space NativeSampler.support

theorem empty_bound {a b n c d : Nat} (h : a = 0) (hs : b ≤ n) :
    a * c + b * d ≤ n * d := by
  rw [h,Nat.zero_mul,Nat.zero_add]
  exact Nat.mul_le_mul_right _ hs

theorem price_memories (menu : NativeSampler.Joint.Menu) {n : Nat}
    (zero : NativeSampler.Joint.amount menu = 0)
    (size : menu.memories.card ≤ n) :
    (NativeSampler.Joint.long menu).card ≤
      (n * (Ledger.program * 2^46)) * Fintype.card NativeSampler.DrawLayout.Digest ^ 5 := by
  have base : NativeSampler.Joint.base menu ≤ n * (Ledger.program * 2^46) :=
    empty_bound (c := 2^47) (d := Ledger.program * 2^46) zero size
  exact Nat.le_trans (NativeSampler.Joint.long_price menu) (Nat.mul_le_mul_right _ base)

theorem earlyPrice (d : Prepare) (a : Commitment) (f : Blocks.Table m)
    (keep : Blocks.Table m → Bool) :
    let menu : NativeSampler.Joint.Menu := ⟨∅,early d a f keep⟩
    menu.memories.card ≤ 1 ∧
    (NativeSampler.Joint.long menu).card ≤
      (Ledger.program * 2^46) * Fintype.card NativeSampler.DrawLayout.Digest ^ 5 := by
  intro menu
  have size : menu.memories.card ≤ 1 := by
    change (early d a f keep).card ≤ 1
    rw [earlyExact]
    split <;> simp
  have zero : NativeSampler.Joint.amount menu = 0 := by
    change (∑ x ∈ (∅ : Finset NativeSampler.Joint.Lookup), NativeSampler.LookupWork.charge x.kind) = 0
    rw [sum_empty]
  have bound := price_memories menu zero size
  rw [Nat.one_mul] at bound
  exact ⟨size,bound⟩

theorem earlyHit (d : Prepare) (a : Commitment) (f : Blocks.Table m)
    (keep : Blocks.Table m → Bool) {t : Blocks.Table m} (ht : t ∈ ready a f)
    (take : keep t = true) (n : Nat)
    {left : Nat × NativeSampler.LookupWork.Pair} (live : left ∈ NativeSampler.LookupWork.all) :
    let u := startSeed a t
    let k := (App.config u).header.key n
    let xs := (collect k (oracle t)).value
    (left,result xs) ∈ FreshTrials.hits (NativeMemoryTrials.action (traceAt d a u)).choice →
      batch xs ∈ NativeSampler.Joint.long ⟨∅,early d a f keep⟩ := by
  intro u k xs hit
  apply (NativeSampler.Joint.long_event _ _).mpr
  exact Or.inr ⟨traceAt d a u,mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,take⟩,rfl⟩,
    (NativeMemoryTrials.projected_hit (traceAt d a u) (batch xs) live).mp hit⟩

def requested (g : Policy) (a : Commitment) (k : Request) (t : Blocks.Table m) : Bool :=
  let u := startSeed a t
  decide (k ∈ (search g u (oracle t)).value.map Prod.fst)

/-- The all-issue envelope ignores final status. Membership follows
even for a probe that did not trigger delivery. -/
theorem atIssue (g : Policy) (d : Prepare) (a : Commitment) (f : Blocks.Table m)
    (k : Request) (read : k ∈ (search g (startSeed a f) (oracle f)).value.map Prod.fst) :
    early d a f (requested g a k) = {traceAt d a (startSeed a f)} := by
  have h : f ∈ ready a f := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have yes : requested g a k f = true := decide_eq_true read
  rw [earlyExact,ite_eq_left ⟨f,h,yes⟩]

/-- A concrete specialization. Schedule and later selector can both be
adaptive. The same pre-search rows are used for the memory test and
for the sender whenever this policy dispatches. -/
def linked (d : Prepare) (clock : Seed → Schedule)
    (later : Seed → Finished Request → Option DenseBatchPosting.Selector) : Policy :=
  ⟨clock,fun u z => (later u z).map (fun sel => (d u,sel))⟩

theorem linkedRows (d : Prepare) (clock : Seed → Schedule)
    (later : Seed → Finished Request → Option DenseBatchPosting.Selector)
    (a : Commitment) (f : Blocks.Table m) {b : Source}
    (out : (ownerRoute (linked d clock later) a (oracle f)).value = some b) :
    b.jobs = d (startSeed a f) ∧ b.base = a.view ∧
      App.trace11 (Factors.table b.jobs b.base.tops) = traceAt d a (startSeed a f) := by
  let g := linked d clock later
  let u := startSeed a f
  change adapt g a.view u (search g u (oracle f)).value = some b at out
  obtain ⟨z,_,_,selected,base,_⟩ := adaptFields out
  change (later u z).map (fun sel => (d u,sel)) = some (b.jobs,b.select) at selected
  have jobs : b.jobs = d u := by
    cases h : later u z with
    | none => rw [h] at selected; contradiction
    | some sel =>
      rw [h,Option.map_some] at selected
      exact (Prod.mk.inj (Option.some.inj selected)).1.symm
  exact ⟨jobs,base,by rw [jobs,base]; all_goals rfl⟩

/- For a general dispatch, use the mixed journal itself, with its
actual stop behavior. The dummy offer totalizes only the value type.
The event below requires a real source. -/
abbrev Route := Call (Option Source)

def follow (m : Nat) (idle : Offer) : Option Source → Call Offer
  | none => DenseJournal.fixed idle
  | some a => a.caller m

def whole (m : Nat) (idle : Offer) (r : Route) := nextCall r (follow m idle)

theorem followSpec (idle : Offer) (space : 192 ≤ m+10) (o : Option Source) :
    Spec m 24 (follow m idle o) := by
  cases o with
  | none => exact constSpec m 24 idle
  | some a =>
    have room : a.base.tops.length + a.extra.length + 128 ≤ m+10 := by
      rw [a.top,a.width]
      omega
    obtain ⟨ok,cuts,b⟩ := DenseFirstChronology.publicSpec
      a.jobs a.base a.extra a.select a.choose a.width room
    exact ⟨ok,cuts,b⟩

theorem combinedSpec {r : Route} (reg : Spec m 5 r) (idle : Offer) (space : 192 ≤ m+10) :
    Spec m 29 (whole m idle r) :=
  bindSpec (i := 5) (j := 24) reg (followSpec idle space)

theorem stopped {r : Route} {H : Oracle} (off : (r H).value = none)
    (m : Nat) (idle : Offer) : (whole m idle r H).log = (r H).log := by
  simp [whole,nextCall,off,follow,DenseJournal.fixed]

theorem executed {r : Route} {H : Oracle} {a : Source} (on : (r H).value = some a)
    (m : Nat) (idle : Offer) :
    (whole m idle r H).value = (a.caller m H).value ∧
    (whole m idle r H).log = (r H).log ++
      (DenseBatchPosting.publicRun m a.jobs a.base a.extra a.select H).log := by
  simp only [whole,nextCall,on,follow]
  exact ⟨True.intro,congrArg ((r H).log ++ ·)
    (DenseFirstChronology.publicLog m a.jobs a.base a.extra a.select a.choose H)⟩

open DenseVisitChain (pause)
open DenseVisitLabels (values)

/-- A continuation is any completion of the cells already exposed.
The test digest itself is absent on the fresh branch. -/
def completions (m : Nat) (p : Call Offer) (H : Oracle) :=
  DenseJournal.tables m (pause p 31) H

theorem prefixIff {p : Call Offer} (ok : Checked m p) (H : Oracle) (t : Blocks.Table m) :
    t ∈ completions m p H ↔
      DenseExposure.Same H (oracle t) (DenseExposure.seen (pause p 31 H).log) := by
  rw [completions,DenseJournal.tables,mem_filter,and_iff_right (mem_univ t)]
  exact DenseJournal.agrees (DenseVisitChain.checked ok 31) H (oracle t)

theorem stable {p : Call Offer} {H : Oracle} {t : Blocks.Table m}
    (ht : t ∈ completions m p H) :
    (p (oracle t)).value = (p H).value ∧
    (pause p 31 (oracle t)).value.2 = (pause p 31 H).value.2 := by
  have eq : pause p 31 (oracle t) = pause p 31 H := (mem_filter.mp ht).2
  exact ⟨congrArg (fun z : DenseJournal.Entry (Offer × Words) => z.value.1) eq,
    congrArg (fun z : DenseJournal.Entry (Offer × Words) => z.value.2) eq⟩

theorem routeStable {r : Route} (reg : Spec m 5 r) (idle : Offer) (space : 192 ≤ m+10)
    {H : Oracle} {t : Blocks.Table m} (ht : t ∈ completions m (whole m idle r) H) :
    r (oracle t) = r H := by
  have ok := (combinedSpec reg idle space).ok
  have fit := (DenseVisitChain.checked ok 31).fits (oracle t)
  have eq : pause (whole m idle r) 31 (oracle t) = pause (whole m idle r) 31 H :=
    (mem_filter.mp ht).2
  rw [eq] at fit
  have old : DenseDriver.Fits (oracle t) (whole m idle r H).log :=
    ((DenseDriver.appended (oracle t) (whole m idle r H).log
      (DenseLinks.reads H (DenseVisitChain.root (whole m idle r H).value) 31)).mp fit).1
  have past : DenseDriver.Fits (oracle t) (r H).log :=
    ((DenseDriver.appended (oracle t) (r H).log (follow m idle (r H).value H).log).mp old).1
  exact (reg.ok.replay H (oracle t) past).symm

def tests (m : Nat) (idle : Offer) (r : Route) (H : Oracle) : Finset (List Nat) :=
  if (r H).value.isSome then values (whole m idle r H).value else ∅

def unionAt (m : Nat) (idle : Offer) (r : Route) (H : Oracle) :=
  (completions m (whole m idle r) H).biUnion fun t => tests m idle r (oracle t)

/-- Exact union on every realized prefix. It is empty on a stopped
route. No factor for the number of possible challenge vectors. -/
theorem unionExact {r : Route} (reg : Spec m 5 r) (idle : Offer) (space : 192 ≤ m+10)
    (f : Blocks.Table m) :
    unionAt m idle r (oracle f) = tests m idle r (oracle f) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨t,ht,hit⟩ := mem_biUnion.mp hx
    unfold tests at hit
    rw [routeStable reg idle space ht,(stable ht).1] at hit
    exact hit
  · intro x hx
    exact mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,rfl⟩,hx⟩

theorem unionBound {r : Route} (reg : Spec m 5 r) (idle : Offer) (space : 192 ≤ m+10)
    (f : Blocks.Table m) :
    (unionAt m idle r (oracle f)).card ≤ 729 := by
  rw [unionExact reg idle space,tests]
  split
  · let o := (whole m idle r (oracle f)).value
    exact (DensePrefixSets.sizes o.jobs o.view o.external o.words).2.2
  · simp

attribute [local irreducible] whole DenseVisitChain.root DenseVisitReceipt.Matches

/-- A continuation can choose the entire suffix of the tape and its
receipt after the read. Every matching prefix gives the same test. -/
theorem suffix {r : Route} (reg : Spec m 5 r) (idle : Offer) (space : 192 ≤ m+10)
    {f t : Blocks.Table m} (ht : t ∈ completions m (whole m idle r) (oracle f))
    {a : Source} (on : (r (oracle t)).value = some a)
    {jobs : Masks.Jobs} {v : App.View} {e tape : Words}
    (matchAt : DenseVisitReceipt.Matches (a.caller m (oracle t)).value jobs v e tape) :
    DenseVisitChain.root (whole m idle r (oracle f)).value = DenseFramePath.request v e tape ∧
    unionAt m idle r (oracle f) = DensePrefixSets.atQuery jobs v e tape := by
  have eq := (stable ht).1.symm.trans (executed on m idle).1
  have active := (congrArg DenseJournal.Entry.value (routeStable reg idle space ht)).symm.trans on
  have matched := DenseVisitReceipt.project matchAt
  have pos : tests m idle r (oracle f) = values (whole m idle r (oracle f)).value := by
    unfold tests
    exact ite_eq_left (by rw [active]; rfl)
  exact ⟨(congrArg DenseVisitChain.root eq).trans matched.1,
    ((unionExact reg idle space f).trans pos).trans ((congrArg values eq).trans matched.2)⟩

theorem freshCells {p : Call Offer} {H : Oracle}
    (newKey : (pause p 31 H).value.2 ∉ keys (pause p 31 H).log) (i : Fin 8) :
    ((pause p 31 H).value.2,i) ∉ DenseExposure.seen (pause p 31 H).log := by
  have len : (pause p 31 H).value.2.length = 8 :=
    DenseVisitChain.key_size H _ 30
  exact fun used => newKey (DenseEightKeys.used len i used)

/-- The representative's submitted test can also cover a different
fifth schedule on the retained return branch. Only the offer moves. -/
theorem retainedOffer {g : Policy} {a : Commitment} {H : Oracle} {b : Source}
    (on : (ownerRoute g a H).value = some b) (idle : Offer)
    {z : DenseBatchPosting.Receipt}
    (w : DenseBatchPosting.Returns
      (DenseBatchPosting.config b.jobs a.view b.extra false H) H z)
    (space : 192 ≤ m+10) (other : DenseBatchPosting.Selector) :
    (whole m idle (ownerRoute g a) H).value =
      (DenseFirstChronology.publicOffer m b.jobs a.view b.extra other
        (DenseFirstCoverage.retained b.jobs a.view b.extra) H).value := by
  let u := (DenseJournal.read a.msg H).value
  have picked : adapt g a.view u (search g u H).value = some b := on
  obtain ⟨_,_,_,_,base,kept⟩ := adaptFields picked
  have top := b.top
  rw [base] at top
  rw [(executed on m idle).1,DenseFirstChronology.Source.caller,base,kept]
  exact DenseFirstCoverage.same_offer top w space b.select other

/- A key that was exposed before the terminal test is never treated
as a fresh sample. For a fully cached path the first 30 positions
cannot be strictly ordered in 29 prior occurrences. -/
open DenseFirstCached (stored returnsToPrefix contained allTurns backwards splitLoss
  initialChecked initialCuts initialBound)
open DenseChainPrice (extend)

theorem old29 {p : DenseHop.Path} (cuts : Cuts m p) (bound : Bound 29 p) :
    (stored m p 30).card * (2^32)^8 ≤ 435 * Fintype.card (Blocks.Table m) := by
  have sub : stored m p 30 ⊆ returnsToPrefix m p 29 := by
    intro t ht
    obtain ⟨s,_,all⟩ := (mem_filter.mp ht).2
    exact contained (k := List.ofFn s) (DenseEightKeys.length (bound (oracle t)))
      (fun i hi => all i (by omega))
  have total : (∑ i ∈ range 29, (i+1)) = 435 := by
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
    have h := DenseFirstPopulation.triangular 29
    omega
  rw [← total]
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (allTurns cuts 29)

theorem repeatPrice {p : DenseHop.Path} (ok : Checked m p) (cuts : Cuts m p)
    (bound : Bound 29 p) :
    DenseHop.cost m (extend p 30) * 2^256 ≤ 1770 * Fintype.card (Blocks.Table m) := by
  have count : DenseChainPrice.visits 29 30 = 1335 := by decide
  rw [show (2:Nat)^256 = (2^32)^8 by decide]
  refine (backwards ok bound 30).trans ?_
  rw [count,show 1770 = 435 + 1335 by rfl,Nat.add_mul]
  exact Nat.add_le_add_right (old29 cuts bound) _

theorem price {p : Call Offer} (spec : Spec m 29 p) :
    (losses m p).card * 2^256 ≤ (729 * 2^64 + 1770) * Fintype.card (Blocks.Table m) := by
  have sub := (card_le_card (splitLoss m p).1).trans (card_union_le ..)
  refine (Nat.mul_le_mul_right _ sub).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  have fresh := Nat.mul_le_mul_right (2^64) (DenseVisitFresh.price spec.ok 30)
  rw [Nat.mul_assoc _ (2^192),← pow_add,Nat.mul_right_comm 729] at fresh
  exact Nat.add_le_add fresh
    (repeatPrice (initialChecked spec.ok) (initialCuts spec.cuts) (initialBound spec.bound))

/-- Owner, probes, links and the public mixed path share the one
bounded table. Paths that stop remain in the conservation identity. -/
theorem ownerPrice (g : Policy) {a : Commitment} (ok : a.valid = true)
    (room : 1712 ≤ m+10) (idle : Offer) :
    let p := whole m idle (ownerRoute g a)
    (∑ y ∈ DenseJournal.paths m p, DenseJournal.weight m y) =
      Fintype.card (Blocks.Table m) ∧
    (losses m p).card * 2^256 ≤ (729 * 2^64 + 1770) * Fintype.card (Blocks.Table m) := by
  intro p
  have spec := combinedSpec (ownerSpec g ok room) idle (by omega)
  exact ⟨DenseJournal.conservation spec.ok,price spec⟩

open DenseFirstPopulation (label)
open DenseFirstChronology (Selection clearing)

attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite

/-- The selection is unrestricted on the original pair. It can even
nominate a different source. Test the actual receipt against the routed
offer. No sample, including a routing failure, is removed. -/
def funded (r : Route) (pick : Selection m) (x : Population m) :=
  ∃ b z a, pick x = some (b,z) ∧ (r (oracle (sample x))).value = some a ∧
    DenseKeptTransfer.clears z.session b.jobs ∧
    label b.jobs (a.caller m) (sample x) z = .sample

def missed (r : Route) (pick : Selection m) (x : Population m) :=
  clearing pick x ∧ (r (oracle (sample x))).value = none

def remaining (r : Route) (pick : Selection m) (x : Population m) :=
  ∃ b z a, pick x = some (b,z) ∧ (r (oracle (sample x))).value = some a ∧
    DenseKeptTransfer.clears z.session b.jobs ∧
    label b.jobs (a.caller m) (sample x) z ≠ .sample

theorem partition (r : Route) (pick : Selection m) :
    chance (clearing pick) =
      chance (missed r pick) + chance (remaining r pick) + chance (funded r pick) := by
  unfold chance Blocks.WorkQuantum.Bounded.Poly.avg
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib]
  refine congrArg (fun q : ℚ => q / (Fintype.card (Population m) : ℚ)) ?_
  apply sum_congr rfl
  intro x _
  by_cases yes : clearing pick x
  · obtain ⟨b,z,eq,_⟩ := yes
    simp only [missed,remaining,funded,clearing,eq,Option.some.injEq,Prod.mk.injEq]
    simp only [and_assoc]
    cases (r (oracle (sample x))).value with
    | none => simp
    | some a =>
      by_cases good : label b.jobs (a.caller m) (sample x) z = .sample <;>
        simp [good]
  · have off : ¬ missed r pick x := fun h => yes h.1
    have no : ¬ remaining r pick x := fun ⟨b,z,_,eq,_,clear,_⟩ => yes ⟨b,z,eq,clear⟩
    have stop : ¬ funded r pick x := fun ⟨b,z,_,eq,_,clear,_⟩ => yes ⟨b,z,eq,clear⟩
    simp [yes,off,no,stop]

theorem inLoss (r : Route) (idle : Offer) (pick : Selection m) (x : Population m)
    (paid : funded r pick x) :
    sample x ∈ losses m (whole m idle r) := by
  obtain ⟨b,z,a,_,on,clear,tag⟩ := paid
  have agrees : DenseFirstPopulation.aligned b.jobs (whole m idle r) (sample x) z =
      DenseFirstPopulation.aligned b.jobs (a.caller m) (sample x) z := by
    unfold DenseFirstPopulation.aligned
    rw [(executed on m idle).1]
  have same : label b.jobs (whole m idle r) (sample x) z = .sample := by
    unfold label at tag ⊢
    rw [agrees]
    exact tag
  apply DenseFirstPopulation.sample_sub b.jobs (whole m idle r) (fun _ => some z)
  exact DenseFirstPopulation.member (out := fun _ => some z) rfl clear same

theorem joint {r : Route} (reg : Spec m 5 r) (space : 192 ≤ m+10)
    (idle : Offer) (pick : Selection m) :
    chance (funded r pick) ≤ (((729 * 2^64 + 1770 : Nat) : ℚ) + 2) / 2^256 :=
  DenseFirstJoint.transfer (losses m (whole m idle r)) (funded r pick)
    (inLoss r idle pick) _ (price (combinedSpec reg idle space))

theorem round209 :
    (((729 * 2^64 + 1770 : Nat) : ℚ) + 2) / 2^256 ≤
      (DenseFirstJoint.units 1 : ℚ) / 2^209 := by
  norm_num [DenseFirstJoint.units]

theorem ledger {r : Route} (reg : Spec m 5 r) (space : 192 ≤ m+10)
    (idle : Offer) (pick : Selection m) :
    chance (clearing pick) ≤ chance (missed r pick) + chance (remaining r pick) +
      (DenseFirstJoint.units 1 : ℚ) / 2^209 := by
  rw [partition r pick]
  exact add_le_add le_rfl ((joint reg space idle pick).trans round209)

def idleAt (v : App.View) : Offer := ⟨fun _ => ⟨[],0,#[]⟩,v,[],[]⟩

def admitted (g : Policy) (a : Commitment) : Route :=
  if a.valid then ownerRoute g a else DenseJournal.fixed none

theorem invalid (g : Policy) {a : Commitment} (bad : a.valid = false)
    (pick : Selection m) (x : Population m) :
    missed (admitted g a) pick x ↔ clearing pick x := by
  simp [missed,admitted,bad,DenseJournal.fixed]

/-- The 1712-word owner hash is a real read here. This theorem makes
no change to the length parameter of the given population. -/
theorem fromOwner (g : Policy) (a : Commitment) (room : 1712 ≤ m+10) (pick : Selection m) :
    let r := admitted g a
    (∀ f : Blocks.Table m, (unionAt m (idleAt a.view) r (oracle f)).card ≤ 729) ∧
    chance (funded r pick) ≤ (((729 * 2^64 + 1770 : Nat) : ℚ) + 2) / 2^256 ∧
    chance (clearing pick) ≤ chance (missed r pick) + chance (remaining r pick) +
      (DenseFirstJoint.units 1 : ℚ) / 2^209 := by
  intro r
  have spec : Spec m 5 r := by
    unfold r admitted
    split
    next valid => exact ownerSpec g valid room
    next => exact constSpec _ _ _
  have space : 192 ≤ m+10 := by omega
  exact ⟨unionBound spec _ space,joint spec space (idleAt a.view) pick,
    ledger spec space (idleAt a.view) pick⟩

/-- Separate input convention for an already registered seed. No
truncation, extra table coordinates, or conditioning on that digest. -/
theorem fromSeed (g : Policy) (v : App.View) (u : Seed)
    (space : 192 ≤ m+10) (pick : Selection m) :
    let r := routed g v u
    chance (clearing pick) ≤ chance (missed r pick) + chance (remaining r pick) +
      (DenseFirstJoint.units 1 : ℚ) / 2^209 :=
  ledger (routedSpec m g v u) space (idleAt v) pick

/- A later choice of memory rows needs its own cover. Enumerate from
the policy and the pre-answer state over ALL tables. Only the sets of
tests remove duplicates. No read is removed from the journal. -/
open Blocks.WorkView (Read)

theorem firstRequest {k : Request} (H : Oracle) (t : Nat) (v : History)
    (newKey : k ∉ v.map Prod.fst) (used : k ∈ (run c s t v H).value.map Prod.fst) :
    ∃ i < t, ∃ depth : Read,
      k ∉ (run c s i v H).value.map Prod.fst ∧
      CPU.Bridge.Worker.Events.next c s (run c s i v H).value = some (k,depth) := by
  induction t generalizing v with
  | zero => exact (newKey used).elim
  | succ t ih =>
    rw [run] at used
    cases ask : CPU.Bridge.Worker.Events.next c s v with
    | none =>
      rw [ask] at used
      exact (newKey used).elim
    | some pair =>
      rcases pair with ⟨j,d⟩
      by_cases eq : k = j
      · subst j
        exact ⟨0,Nat.zero_lt_succ _,d,newKey,ask⟩
      cases d with
      | full =>
        rw [ask] at used
        change k ∈ ((j,Visible.memory (result (collect j H).value)) :: v).map Prod.fst at used
        rw [List.map_cons,List.mem_cons] at used
        exact (used.elim eq newKey).elim
      | probe =>
        let h : History := (j,.word (probe j H).value.toNat) :: v
        rw [ask] at used
        have absent : k ∉ h.map Prod.fst := by
          intro mem
          unfold h at mem
          rw [List.map_cons,List.mem_cons] at mem
          exact mem.elim eq newKey
        obtain ⟨i,lt,depth,no,read⟩ := ih h absent used
        refine ⟨i+1,Nat.succ_lt_succ lt,depth,?_⟩
        rw [run,ask]
        exact ⟨no,read⟩

/-- A public state before the first read at k. The private word on a
busy lane is absent from the scheduler's event history. -/
def before (g : Policy) (u : Seed) (k : Request) (z : Finished Request)
    (f : Blocks.Table m) : Prop :=
  let cfg := App.config u
  let clock := g.clock u
  ∃ i < cfg.fuel+1, ∃ depth : Read,
    let v := (run cfg clock i [] (oracle f)).value
    k ∉ v.map Prod.fst ∧ CPU.Bridge.Worker.Events.next cfg clock v = some (k,depth) ∧
    (Stage.search cfg clock).close v = z

theorem located (g : Policy) (u : Seed) (k : Request) (f : Blocks.Table m)
    (read : k ∈ (search g u (oracle f)).value.map Prod.fst) :
    ∃ z, before g u k z f := by
  let cfg := App.config u
  obtain ⟨i,lt,d,no,ask⟩ := firstRequest cfg (g.clock u) (k := k) (oracle f)
    (cfg.fuel+1) [] (by simp) read
  exact ⟨(Stage.search cfg (g.clock u)).close (run cfg (g.clock u) i [] (oracle f)).value,
    i,lt,d,no,ask,rfl⟩

abbrev Trace := NativeSampler.Memory.Trace

def laterTrace (b : Source) : Trace := App.trace11 (Factors.table b.jobs b.base.tops)

def chosenRows : Option Source → Finset Trace
  | none => ∅
  | some b => {laterTrace b}

theorem rowIff (o : Option Source) (tr : Trace) :
    tr ∈ chosenRows o ↔ ∃ b, o = some b ∧ laterTrace b = tr := by
  cases o with
  | none => simp [chosenRows]
  | some b => simp [chosenRows,eq_comm]

def alternatives (m : Nat) (g : Policy) (a : Commitment) (u : Seed)
    (k : Request) (z : Finished Request) : Finset Trace :=
  ((univ : Finset (Blocks.Table m)).filter fun t =>
    startSeed a t = u ∧ before g u k z t).biUnion fun t =>
      chosenRows (ownerRoute g a (oracle t)).value

theorem alternativesIff {g : Policy} {a : Commitment} {u : Seed} {k : Request}
    {z : Finished Request} {tr : Trace} :
    tr ∈ alternatives m g a u k z ↔
      ∃ t : Blocks.Table m, startSeed a t = u ∧ before g u k z t ∧
        ∃ b, (ownerRoute g a (oracle t)).value = some b ∧ laterTrace b = tr := by
  simp only [alternatives,mem_biUnion,mem_filter,mem_univ,true_and,rowIff,and_assoc]

theorem linkedSubset (d : Prepare) (clock : Seed → Schedule)
    (later : Seed → Finished Request → Option DenseBatchPosting.Selector)
    (a : Commitment) (u : Seed) (k : Request) (z : Finished Request) :
    alternatives m (linked d clock later) a u k z ⊆ {traceAt d a u} := by
  intro tr h
  obtain ⟨t,eq,_,b,out,rfl⟩ := alternativesIff.mp h
  rw [mem_singleton,← eq]
  exact (linkedRows d clock later a t out).2.2

/-- Include the registered test even on a cut with no dispatch. Each
different later trace adds one existing long-test coefficient. -/
def cover (tr : Trace) (xs : Finset Trace) : NativeSampler.Joint.Menu :=
  ⟨∅,insert tr (xs.erase tr)⟩

theorem coverPrice (tr : Trace) (xs : Finset Trace) :
    (cover tr xs).memories.card = (xs.erase tr).card + 1 ∧
    (NativeSampler.Joint.long (cover tr xs)).card ≤
      (((xs.erase tr).card + 1) * (Ledger.program * 2^46)) *
        Fintype.card NativeSampler.DrawLayout.Digest ^ 5 := by
  have count : (cover tr xs).memories.card = (xs.erase tr).card + 1 :=
    card_insert_of_notMem (notMem_erase _ _)
  have zero : NativeSampler.Joint.amount (cover tr xs) = 0 := by
    change (∑ x ∈ (∅ : Finset NativeSampler.Joint.Lookup), NativeSampler.LookupWork.charge x.kind) = 0
    rw [sum_empty]
  exact ⟨count,price_memories (cover tr xs) zero (Nat.le_of_eq count)⟩

theorem linkedNoExtra (d : Prepare) (clock : Seed → Schedule)
    (later : Seed → Finished Request → Option DenseBatchPosting.Selector)
    (a : Commitment) (u : Seed) (k : Request) (z : Finished Request) :
    (alternatives m (linked d clock later) a u k z).erase (traceAt d a u) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro tr mem
  obtain ⟨ne,h⟩ := mem_erase.mp mem
  exact ne (mem_singleton.mp (linkedSubset d clock later a u k z h))

theorem registeredHit (tr : Trace) (xs : Finset Trace) (b : Batch)
    {left : Nat × NativeSampler.LookupWork.Pair} (live : left ∈ NativeSampler.LookupWork.all)
    (hit : (left,result b) ∈ FreshTrials.hits (NativeMemoryTrials.action tr).choice) :
    batch b ∈ NativeSampler.Joint.long (cover tr xs) := by
  apply (NativeSampler.Joint.long_event _ _).mpr
  exact Or.inr ⟨tr,mem_insert_self _ _,(NativeMemoryTrials.projected_hit tr (batch b) live).mp hit⟩

theorem laterHit (d : Prepare) (g : Policy) (a : Commitment) (f : Blocks.Table m)
    (k : Request) {z : Finished Request} (first : before g (startSeed a f) k z f)
    {b : Source} (picked : (ownerRoute g a (oracle f)).value = some b)
    {left : Nat × NativeSampler.LookupWork.Pair} (live : left ∈ NativeSampler.LookupWork.all) :
    let u := startSeed a f
    let xs := (collect k (oracle f)).value
    (left,result xs) ∈ FreshTrials.hits (NativeMemoryTrials.action (laterTrace b)).choice →
      batch xs ∈ NativeSampler.Joint.long
        (cover (traceAt d a u) (alternatives m g a u k z)) := by
  intro u xs hit
  have mem : laterTrace b ∈ alternatives m g a u k z :=
    alternativesIff.mpr ⟨f,rfl,first,b,picked,rfl⟩
  apply (NativeSampler.Joint.long_event _ _).mpr
  refine Or.inr ⟨laterTrace b,?_,(NativeMemoryTrials.projected_hit (laterTrace b) (batch xs) live).mp hit⟩
  by_cases same : laterTrace b = traceAt d a u
  · exact mem_insert.mpr (Or.inl same)
  · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨same,mem⟩))

/-- The registered layout gives the existing all-table worker
invariant for this trace, with the same clock as the journal. -/
theorem simulation {K : Type} (base : Blocks.Concrete.Scenario Request K)
    (g : Policy) (d : Prepare) (a : Commitment) (u : Seed)
    (f : Request → QueryOracle.Answer NativeMemoryTrials.space) :
    let b := App.forTable base (Factors.table (d u) a.view.tops)
    CPU.Bridge.Simulates
      (CPU.Bridge.Worker.Events.job (App.config u) (g.clock u) (App.memory b))
      CPU.workers f (CPU.Bridge.Worker.Events.plan (App.config u) (g.clock u)) := by
  intro b
  exact App.all_tables b u
    (fun _ => ⟨11,App.layout,le_rfl,App.emitted11 (Factors.table (d u) a.view.tops)⟩)
    (g.clock u) f

/-- Deterministic comparison only. No property of the pinned primitive
is used for the ideal-population inequalities. -/
theorem ownerConcrete (a : Commitment) (n : UInt64) :
    let u := (DenseJournal.read a.msg concrete).value
    u = a.seed ∧
    words (collect ((App.config u).header.key n.toNat) concrete).value =
      DenseFirstExternal.produce a.msg n := by
  intro u
  have seed : u = Blake.hashes.hash a.msg :=
    congrArg (fun h : Hashes => h.hash a.msg) DenseCascade.honest
  exact ⟨seed,by rw [seed]; exact concreteWords a.msg n⟩

/-- Separate full-proof control. The equality of offers on Returns
does not identify the two decision streams. -/
theorem tick7829 :
    let x := DenseLaneBounds.Dense67a.firstDecision
    x.tick = 7829 ∧ x.actual = .poll 1 ∧
    DenseParallelFifth.turn none x.menu = .worker (.poll 0) ∧
    DensePhysicalStream.agrees (fun _ _ => none) x = false :=
  ⟨rfl,rfl,rfl,rfl⟩

#print axioms bindSpec
#print axioms constSpec
#print axioms otherSpec
#print axioms ten
#print axioms probeSpec
#print axioms rawValue
#print axioms rawLog
#print axioms startSpec
#print axioms linkSpec
#print axioms collectSpec
#print axioms collectAt
#print axioms collectLog
#print axioms five
#print axioms width
#print axioms firstWord
#print axioms tableBlock
#print axioms modes
#print axioms ticket
#print axioms concreteWords
#print axioms runSpec
#print axioms afterFull
#print axioms runPlay
#print axioms issued
#print axioms cancelled
#print axioms atCheck
#print axioms noReplies
#print axioms checkDelivery
#print axioms worker
#print axioms adaptFields
#print axioms routedSpec
#print axioms ownerSpec
#print axioms ownerLog
#print axioms dispatchAt
#print axioms earlyExact
#print axioms earlyPrice
#print axioms earlyHit
#print axioms atIssue
#print axioms linkedRows
#print axioms followSpec
#print axioms combinedSpec
#print axioms stopped
#print axioms executed
#print axioms prefixIff
#print axioms stable
#print axioms routeStable
#print axioms unionExact
#print axioms unionBound
#print axioms suffix
#print axioms freshCells
#print axioms retainedOffer
#print axioms old29
#print axioms repeatPrice
#print axioms price
#print axioms ownerPrice
#print axioms partition
#print axioms inLoss
#print axioms joint
#print axioms round209
#print axioms ledger
#print axioms invalid
#print axioms fromOwner
#print axioms fromSeed
#print axioms firstRequest
#print axioms located
#print axioms rowIff
#print axioms alternativesIff
#print axioms linkedSubset
#print axioms coverPrice
#print axioms linkedNoExtra
#print axioms registeredHit
#print axioms laterHit
#print axioms simulation
#print axioms ownerConcrete
#print axioms tick7829

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstAdaptive
end
