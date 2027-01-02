import NativeWorkFirstCached
import NativeWorkFirstJoint
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseFifthDelivery

/-!
The prior journal for the first correction stops at the fifth join.
Count occurrences in the executable mixed controller, including repeats.
The public caller also pays for its depot and header on the same table.
A delivery that passes reads the ten-word work key and then 30 more
eight-word keys before the correction. These 30 are part of the chain,
so they must not be included in the join-time cache.

Only the classical table and the restricted shared experiment are priced.
Execution of a deployed worker and agreement of a receipt with the
submission are separate statements.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3600000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstChronology

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open DenseDispatch (Oracle)
open DenseMix (Frame Instruction Notice Policy)
open DenseJournal (Call Checked nextCall)
open DenseEightKeys (keys)
open DenseEightLog (Bound Valid)
open DenseVisitLabels (Offer)
open DenseWorkerCharge (losses residual)
open DenseFirstPopulation (keys_append)
open DenseFirstCached (Cuts inOrder)
open DenseBatchPosting (Setup Selector Cap Folded script startRows startFrame startLog)
open DenseDrawPolicy (replies)
open DenseDomain (oracle)
open Finset
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete Fintype.card
attribute [local irreducible] DenseMix.run DenseLaunch.gkr DenseDepot.build DenseSerialFFT.columns
attribute [local irreducible] DenseWhir.replay DenseWhir.front DenseContest.search
attribute [local irreducible] DenseMixing.mix DenseCanopy.first DenseStripes.leaf
attribute [local irreducible] DenseFramePath.request DenseVisitChain.root DenseEightKeys.keys
attribute [local irreducible] DenseLinks.path DenseLinks.reads DenseWorkerCharge.losses

variable {m n : Nat} {b : Setup} {H : Oracle}

/- Inspect the actual cap continuation, including a partially fed tree.
The result width of a subtree is eight. Its parent requests two results. -/
def Away : Instruction m → Prop
  | .regular k _ => k.length ≠ 8
  | .worker _ => True
  | .stop => True

def Wide : Cap → Prop
  | .done _ => True
  | .ask k more => k.length ≠ 8 ∧ ∀ d, Wide (more d)

theorem wideRoot (k : Words) (ne : k.length ≠ 8) (next : DenseBatchPosting.Continue)
    (ok : ∀ a : Words, a.length = 8 → Wide (next a)) :
    Wide (DenseBatchPosting.rootCall k next) :=
  ⟨ne,fun d => ok (List.ofFn d) List.length_ofFn⟩

theorem wideTree {leaf : DensePaths.Leaves} (width : ∀ j, (leaf j).length = 192)
    (h j : Nat) (next : DenseBatchPosting.Continue)
    (ok : ∀ a : Words, a.length = 8 → Wide (next a)) :
    Wide (DenseBatchPosting.tree leaf h j next) := by
  induction h generalizing j next with
  | zero =>
    rw [DenseBatchPosting.tree]
    exact wideRoot _ (by rw [width]; decide) next ok
  | succ h ih =>
    rw [DenseBatchPosting.tree]
    apply ih
    intro a ha
    apply ih
    intro z hz
    refine wideRoot _ ?_ next ok
    simp [ha,hz]

theorem wideForest {leaf : DensePaths.Leaves} (width : ∀ j, (leaf j).length = 192)
    (h : Nat) (js : List Nat) (next : DenseBatchPosting.Continue)
    (ok : ∀ a, Wide (next a)) :
    Wide (DenseBatchPosting.forest leaf h js next) := by
  induction js generalizing next with
  | nil => rw [DenseBatchPosting.forest]; exact ok []
  | cons j js ih =>
    rw [DenseBatchPosting.forest]
    refine wideTree width h j _ ?_
    intro a _
    exact ih _ (fun z => ok (a ++ z))

theorem wideInitial (b : Setup) (y : Folded) : Wide (DenseBatchPosting.initialCap b y) := by
  dsimp only [DenseBatchPosting.initialCap]
  split
  · exact True.intro
  · exact wideForest (DenseStripes.width _ _) _ _ _ (fun _ => True.intro)

def WideState : Option (Folded × Cap) → Prop
  | none => True
  | some z => Wide z.2

theorem wideFold (b : Setup) (hs : List Notice) : WideState (DenseBatchPosting.atFold b hs) := by
  rw [DenseBatchPosting.atFold]
  cases DenseBatchPosting.lastJob hs with
  | none => exact True.intro
  | some w =>
    simp only [Bind.bind,Option.bind_some]
    cases DenseBatchPosting.batchAt b w.before with
    | none => exact True.intro
    | some x => exact wideInitial b ⟨x,w.nonce,w.digest⟩

theorem wideAt (b : Setup) (hs : List Notice) : WideState (DenseBatchPosting.atCap b hs) := by
  induction hs with
  | nil => exact wideFold b []
  | cons a hs ih =>
    cases a with
    | worker s => exact wideFold b (.worker s :: hs)
    | regular k d =>
      rw [DenseBatchPosting.atCap]
      cases eq : DenseBatchPosting.atCap b hs with
      | none => exact True.intro
      | some z =>
        rw [eq] at ih
        obtain ⟨y,q⟩ := z
        cases q with
        | done => exact True.intro
        | ask w more =>
          change w.length ≠ 8 ∧ ∀ x, Wide (more x) at ih
          exact ih.2 d

theorem capAway (m : Nat) (y : Folded) (q : Cap) (ok : Wide q) :
    Away (DenseBatchPosting.capCmd m y q) := by
  cases q with
  | done => exact True.intro
  | ask k more =>
    rw [DenseBatchPosting.capCmd]
    split
    · exact (show k.length ≠ 8 ∧ ∀ d, Wide (more d) from ok).1
    · exact True.intro

theorem afterAway (m : Nat) (b : Setup) (hs : List Notice) :
    Away (DenseBatchPosting.afterJob m b hs) := by
  rw [DenseBatchPosting.afterJob]
  split
  · cases DenseBatchPosting.batchAt b hs <;> exact True.intro
  · split
    · have ok := wideAt b hs
      cases eq : DenseBatchPosting.atCap b hs with
      | none => exact True.intro
      | some z =>
        rw [eq] at ok
        obtain ⟨y,q⟩ := z
        exact capAway m y q ok
    · exact True.intro

theorem respondAway (m : Nat) (b : Setup) (hs : List Notice) :
    Away (DenseBatchPosting.respond m b hs) := by
  unfold DenseBatchPosting.respond
  split <;> first | exact True.intro | exact afterAway m b _ | split <;> exact True.intro

/- The count is one lookup reply followed by the ordinary blocks
of the compiled absorption plan. A disabled trigger also cannot ask. -/
theorem planCount : DenseDrawPrefix.asks DenseAbsorbs.plan = 23 :=
  DenseAbsorbs.sizes.2.2.2.2

theorem noDraw (tape first : Words) (ds : List Seed) (many : 24 ≤ ds.length) :
    DenseDrawTree.offer (DenseDrawTree.beginDraws tape first) ds = none := by
  cases ds with
  | nil => simp at many
  | cons d ds =>
    rw [DenseDrawTree.beginDraws]
    split
    · rw [DenseDrawPrefix.ask_cons]
      apply DenseDrawPrefix.compile_done
      rw [planCount]
      rw [List.length_cons] at many
      omega
    · rfl

theorem drawAway (m : Nat) (tape : Words) (ctl : DenseDriver.Controller)
    (hs : List Notice) (many : 24 ≤ (replies hs).length) :
    Away (DenseDrawPolicy.policy m tape ctl hs) := by
  have alt : Away (DenseDrawPolicy.fallback m ctl (DenseDrawPolicy.signals hs)) := by
    rw [DenseDrawPolicy.fallback]
    cases ctl (DenseDrawPolicy.signals hs) <;> exact True.intro
  cases active : DenseDrawPolicy.trigger (DenseDrawPolicy.signals hs) with
  | none => rw [DenseDrawPolicy.outside m active]; exact alt
  | some k => rw [DenseDrawPolicy.release m active (noDraw tape k _ many)]; exact alt

theorem callerAway (m : Nat) (b : Setup) (hs : List Notice)
    (many : 24 ≤ (replies hs).length) :
    Away (DenseGkrPosted.caller m b.start b.job b.v b.e hs) := by
  rw [DenseGkrPosted.caller]
  cases DenseGkrPosted.report b.job b.v b.e hs with
  | none =>
    dsimp only [DenseDrawPrefix.adaptive]
    exact drawAway m _ _ hs many
  | some out =>
    change Away (DenseGkrPosted.requestBatch m out)
    rw [DenseGkrPosted.requestBatch]
    cases out.status <;> exact True.intro

def Limited (p : Policy m) : Prop :=
  ∀ hs, 24 ≤ (replies hs).length → Away (p hs)

theorem routed (r : DenseParallelFifth.Route m) (before : Limited r.prior) :
    Limited r.policy := by
  intro hs many
  rw [DenseParallelFifth.Route.policy]
  split
  · cases DenseParallelFifth.view hs with
    | none =>
      cases r.offer hs with
      | none => exact before hs many
      | some => exact True.intro
    | some x =>
      obtain ⟨c,i,s⟩ := x
      exact True.intro
  · exact before hs many

theorem priorLimited (m : Nat) (b : Setup) : Limited (DenseBatchPosting.prior m b) := by
  intro hs many
  rw [DenseBatchPosting.prior,DenseGkrPosted.route]
  split
  · exact callerAway m b hs many
  · exact respondAway m b hs

theorem limited (m : Nat) (b : Setup) (sel : Selector) :
    Limited (DenseBatchPosting.route m b sel).policy :=
  routed (DenseBatchPosting.route m b sel) (priorLimited m b)

/- Propagate a remaining occurrence count. Nothing is removed from the
journal. A non-eight ordinary reply also advances the reply clock. -/
def left (f : Frame) : Nat := 24 - (replies f.history).length

theorem step (f : Frame) (a : Instruction m) (H : Oracle)
    (limit : 24 ≤ (replies f.history).length → Away a) :
    let y := DenseMix.advance f a H
    ∃ i, Valid i y.log ∧ i + left y.value ≤ left f := by
  cases a with
  | stop =>
    exact ⟨0,DenseEightLog.fixed 0 {f with live := false} H,by change 0 + left f ≤ left f; omega⟩
  | worker cmd =>
    simp only [DenseMix.advance,nextCall,DenseJournal.fixed,List.append_nil]
    refine ⟨0,DenseEightLog.roots (DenseSegment.ten _ _ H),?_⟩
    simp only [left,DenseMix.worker,replies,List.length_reverse,List.filterMap_append,
      List.length_append]
    omega
  | regular k len =>
    simp only [DenseMix.advance,nextCall,DenseJournal.fixed,List.append_nil]
    have inc (s : Seed) :
        left (DenseMix.regular f k s) = 24 - ((replies f.history).length + 1) := by
      simp [left,DenseMix.regular,replies]
    by_cases eight : k.length = 8
    · have small : (replies f.history).length < 24 := by
        by_contra h
        exact (show k.length ≠ 8 from limit (by omega)) eight
      refine ⟨1,DenseEightLog.read k H,?_⟩
      rw [inc,left]
      omega
    · refine ⟨0,DenseEightLog.other k eight H,?_⟩
      rw [inc,left]
      omega

theorem runBound {p : Policy m} (hp : Limited p) (n : Nat) (f : Frame) :
    Bound (left f) (DenseMix.run p n f) := by
  induction n generalizing f with
  | zero => rw [DenseMix.run]; exact DenseEightLog.fixed _ _
  | succ n ih =>
    rw [DenseMix.run]
    split
    · intro H
      let y := DenseMix.advance f (p f.history) H
      obtain ⟨i,ok,le⟩ := step f (p f.history) H (hp f.history)
      have cat := DenseEightLog.append ok (ih y.value H)
      exact ⟨cat.1,cat.2.trans le⟩
    · exact DenseEightLog.fixed _ _

theorem mixedBound (m : Nat) (b : Setup) (sel : Selector) (n : Nat) :
    Bound 24 (DenseMix.run (DenseBatchPosting.route m b sel).policy n DenseMix.boot) :=
  runBound (limited m b sel) n DenseMix.boot

/- Identify the precise list at the registered mixed budget. The number of
guarded GKR reads is computed, never assumed. A standard-layer stop may
already have all 24 reads. -/
def priorKeys (b : Setup) (H : Oracle) := DenseGkrPosted.keys H (script b H)

theorem priorLength (b : Setup) (H : Oracle) : (priorKeys b H).length ≤ 24 :=
  DenseGkrPosted.count b.job b.v b.e (DenseGkrPosted.publicKey b.start H) H

theorem readyLength (h : DenseBatchPosting.Header b H) {z : Layer}
    (ready : (DenseBatchPosting.sent b H).status = .ready z) :
    (priorKeys b H).length = 24 := by
  rw [priorKeys,script,h.1]
  exact DenseGkrPosted.ready_count _ _ _ _ h.2 ready

theorem priorWidth (h : DenseBatchPosting.Header b H) :
    ∀ k ∈ priorKeys b H, k.length = 8 := by
  intro k mem
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have width : (DenseGkrPosted.publicKey b.start H).length = 8 := List.length_ofFn
  have issued := (DenseGkrPosted.at_input b.job b.v b.e H h.2 width [] i lt).2.2.2.2
  exact DenseDrawTree.wellSized _ _
    (issued.trans (List.getElem?_eq_getElem lt))

theorem ledgerKeys (H : Oracle) (xs : List Words) (ok : ∀ k ∈ xs, k.length = 8) :
    keys (DenseDrawPolicy.ledger H xs) = xs := by
  induction xs with
  | nil => simp [keys,DenseEightLog.keep,DenseDrawPolicy.ledger]
  | cons k xs ih =>
    have wid := ok k (List.mem_cons_self ..)
    have rest := ih (fun a ha => ok a (List.mem_cons_of_mem k ha))
    change keys ([.full k (H k)] ++ DenseDrawPolicy.ledger H xs) = _
    rw [keys_append,rest]
    simp [keys,DenseEightLog.keep,DenseDriver.partialKey,wid]

theorem lookupKeys (s : Seed) (H : Oracle) : keys (DenseDrawBoot.lookupLog s H) = [] := by
  have ten : (DenseLookup.root s).length = 10 := by
    simp [DenseLookup.root,DenseDispatch.key]
  simp [DenseDrawBoot.lookupLog,keys,DenseEightLog.keep,DenseDriver.partialKey,ten]

theorem startKeys (h : DenseBatchPosting.Header b H) :
    keys (startLog b H) = priorKeys b H := by
  rw [startLog,keys_append,lookupKeys,List.nil_append]
  exact ledgerKeys H _ (priorWidth h)

/-- Both routing tests agree through the suspension. There is no
assumption about any of the serial reports or fifth worker decisions. -/
theorem atStart (m : Nat) (sel : Selector) (h : DenseBatchPosting.Header b H) (k : Nat) :
    let r := DenseBatchPosting.route m b sel
    DenseMix.run r.policy (k + (startRows b H).length) DenseMix.boot H =
      DenseMixedRetry.pay (startLog b H) (DenseMix.run r.policy k (startFrame b H) H) := by
  intro r
  have span := DenseBatchPosting.boot m h
  have early := span.early r rfl 0 (by rw [DenseParallelFifth.Earlier]; trivial)
  rw [Nat.zero_add] at early
  have exactRun : DenseMix.run r.prior (startRows b H).length DenseMix.boot H =
      ⟨startFrame b H,startLog b H⟩ := DenseBatchPosting.exact_run span
  have go : DenseMix.proceed (DenseMix.run r.prior (startRows b H).length DenseMix.boot H).value =
      true := by
    rw [exactRun]
    change DenseMix.proceed (startFrame b H) = true
    have port := (DenseBatchPosting.start_port h).1
    rw [DenseMix.proceed,port.live,port.cur]
    rfl
  rw [DenseParallelFifth.splice r H _ k _ early go,exactRun]

theorem afterStart (m : Nat) (sel : Selector) (h : DenseBatchPosting.Header b H) (k : Nat) :
    keys (DenseMix.run (DenseBatchPosting.route m b sel).policy (k + (startRows b H).length)
      DenseMix.boot H).log = priorKeys b H := by
  let r := DenseBatchPosting.route m b sel
  have cat : keys (DenseMix.run r.policy (k + (startRows b H).length) DenseMix.boot H).log =
      priorKeys b H ++ keys (DenseMix.run r.policy k (startFrame b H) H).log := by
    rw [atStart m sel h k,DenseMixedRetry.pay,keys_append,startKeys h]
  rw [cat]
  suffices empty : keys (DenseMix.run r.policy k (startFrame b H) H).log = [] by
    rw [empty,List.append_nil]
  cases status : (DenseBatchPosting.sent b H).status with
  | ready z =>
    have le := DenseEightKeys.length (mixedBound m b sel (k + (startRows b H).length) H)
    rw [cat,List.length_append,readyLength h status] at le
    exact List.eq_nil_of_length_eq_zero (by omega)
  | stopped index why =>
    have port := (DenseBatchPosting.start_port h).1
    have go : DenseMix.proceed (startFrame b H) = true := by
      rw [DenseMix.proceed,port.live,port.cur]
      rfl
    have halt : r.policy (startFrame b H).history = .stop := by
      rw [DenseParallelFifth.Route.policy,port.count,ite_eq_right (by decide : ¬ (1:Nat) = 4)]
      change DenseBatchPosting.prior m b (startFrame b H).history = _
      rw [DenseBatchPosting.choice m h,DenseGkrPosted.requestBatch,status]
    cases k with
    | zero => simp [DenseMix.run,DenseJournal.fixed,keys,DenseEightLog.keep]
    | succ k =>
      rw [(DenseGkrPosted.stopped_rest r.policy H _ go halt k).1]
      simp [keys,DenseEightLog.keep]

/- A smaller fuel limit can cut inside the six lookup commands or
inside the guarded block. In either case preserve the original order. -/
open DenseParallelFifth (tick reports)

theorem earlyAgreement {p q : Policy m} {f : Frame} {k : Nat}
    (same : ∀ hs, tick hs ≤ 6 → reports hs < 4 → q hs = p hs)
    (go : DenseMix.proceed (DenseMix.run p k f H).value = true)
    (low : tick (DenseMix.run p k f H).value.history ≤ 6)
    (few : reports (DenseMix.run p k f H).value.history < 4)
    (le : n ≤ k) :
    DenseMix.run q n f H = DenseMix.run p n f H := by
  induction n generalizing k f with
  | zero => rw [DenseMix.run,DenseMix.run]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have live := DenseMixedRetry.initial_live p (k+1) f H go
      have info := DenseBatchPosting.lift_boot p p (k+1) f H go low few
      have cmd := same f.history info.1 info.2.1
      rw [DenseMixedRetry.next_frame p f H k live] at go low few
      have tail := ih (k := k) (f := (DenseMix.advance f (p f.history) H).value)
        go low few (Nat.le_of_succ_le_succ le)
      rw [DenseMixedRetry.next_frame q f H n live,DenseMixedRetry.next_frame p f H n live,
        cmd,tail]

theorem atDraw (m : Nat) (sel : Selector) (h : DenseBatchPosting.Header b H)
    (i : Nat) (le : i ≤ (priorKeys b H).length) :
    keys (DenseMix.run (DenseBatchPosting.route m b sel).policy (i+6) DenseMix.boot H).log =
      (priorKeys b H).take i := by
  let p := DenseGkrPosted.caller m b.start b.job b.v b.e
  let q := (DenseBatchPosting.route m b sel).policy
  have same : ∀ hs, tick hs ≤ 6 → reports hs < 4 → q hs = p hs := by
    intro hs low few
    unfold q
    rw [DenseParallelFifth.Route.policy,ite_eq_right (Nat.ne_of_lt few)]
    change DenseBatchPosting.prior m b hs = p hs
    rw [DenseBatchPosting.prior,DenseGkrPosted.route,DenseBatchPosting.ticks,ite_eq_left low]
  have full : DenseMix.run p (startRows b H).length DenseMix.boot H =
      ⟨startFrame b H,startLog b H⟩ := by
    have x := DenseGkrPosted.execute m b.start b.job b.v b.e H h.2 0
    dsimp only at x
    rw [Nat.add_zero,DenseMix.run,DenseJournal.fixed,List.append_nil] at x
    rw [DenseBatchPosting.start_length]
    exact x
  have port := (DenseBatchPosting.start_port h).1
  have go : DenseMix.proceed (startFrame b H) = true := by
    rw [DenseMix.proceed,port.live,port.cur]
    rfl
  have len : i+6 ≤ (startRows b H).length := by
    rw [DenseBatchPosting.start_length]
    exact Nat.add_le_add_right le 6
  have eq := earlyAgreement (H := H) (f := DenseMix.boot) (k := (startRows b H).length)
    same (by rw [full]; exact go) (by rw [full]; exact port.clock.le)
    (by rw [full]; exact Nat.lt_of_le_of_lt port.count.le (by decide : 1 < 4)) len
  have part := (DenseGkrPosted.pause m b.start b.job b.v b.e H h.2 i le).1
  rw [eq,part,keys_append,lookupKeys,List.nil_append]
  apply ledgerKeys H ((priorKeys b H).take i)
  intro k mem
  apply priorWidth h k
  rw [← List.take_append_drop i (priorKeys b H)]
  exact List.mem_append.mpr (Or.inl mem)

theorem emptyPrefix (q : Policy m) (H : Oracle) (f : Frame) (n k : Nat)
    (le : n ≤ k) (empty : keys (DenseMix.run q k f H).log = []) :
    keys (DenseMix.run q n f H).log = [] := by
  induction n generalizing k f with
  | zero => simp [DenseMix.run,DenseJournal.fixed,keys,DenseEightLog.keep]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      by_cases go : DenseMix.proceed f = true
      · have both {xs ys : List Words} (eq : xs ++ ys = []) : xs = [] ∧ ys = [] := by
          cases xs with
          | nil => exact ⟨rfl,eq⟩
          | cons => cases eq
        rw [DenseMixedRetry.next_frame q f H k go,DenseMixedRetry.pay,keys_append] at empty
        obtain ⟨first,rest⟩ := both empty
        rw [DenseMixedRetry.next_frame q f H n go,DenseMixedRetry.pay,keys_append,
          first,List.nil_append]
        exact ih (k := k) (f := (DenseMix.advance f (q f.history) H).value)
          (Nat.le_of_succ_le_succ le) rest
      · rw [DenseMix.run,ite_eq_right go]
        simp [DenseJournal.fixed,keys,DenseEightLog.keep]

theorem allFuel (m : Nat) (b : Setup) (sel : Selector) (H : Oracle)
    (h : DenseBatchPosting.Header b H) (n : Nat) :
    keys (DenseMix.run (DenseBatchPosting.route m b sel).policy n DenseMix.boot H).log =
      (priorKeys b H).take (n-6) := by
  by_cases short : n < 6
  · rw [Nat.sub_eq_zero_of_le short.le,List.take_zero]
    exact emptyPrefix _ _ _ n 6 short.le (atDraw m sel h 0 (Nat.zero_le _))
  by_cases le : n-6 ≤ (priorKeys b H).length
  · have eq := atDraw m sel h (n-6) le
    rw [Nat.sub_add_cancel (by omega : 6 ≤ n)] at eq
    exact eq
  · have late : (startRows b H).length ≤ n := by
      rw [DenseBatchPosting.start_length]
      change (priorKeys b H).length + 6 ≤ n
      omega
    have eq := afterStart m sel h (n - (startRows b H).length)
    rw [Nat.sub_add_cancel late] at eq
    rw [List.take_of_length_le (by omega : (priorKeys b H).length ≤ n-6)]
    exact eq

theorem countAtFuel (m : Nat) (sel : Selector) (h : DenseBatchPosting.Header b H)
    (n : Nat) :
    (keys (DenseMix.run (DenseBatchPosting.route m b sel).policy n DenseMix.boot H).log).length =
      min (n-6) (priorKeys b H).length := by
  rw [allFuel m b sel H h n,List.length_take]

theorem exactPrior (m : Nat) (sel : Selector) (h : DenseBatchPosting.Header b H)
    (enough : 30 ≤ n) :
    keys (DenseMix.run (DenseBatchPosting.route m b sel).policy n DenseMix.boot H).log = priorKeys b H := by
  rw [allFuel m b sel H h n]
  exact List.take_of_length_le ((priorLength b H).trans (by omega))

theorem enoughBudget : 30 ≤ DenseBatchPosting.budget := by
  unfold DenseBatchPosting.budget
  omega

/-- Include the actual public depot and full header. Neither is an
eight-word input. The selected route depends on both returned values. -/
theorem publicKeysAt (fuel : Nat) (enough : 30 ≤ fuel) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (sel : Selector) (H : Oracle) (top : v.tops.length = 8) (width : e.length = 42) :
    keys (DenseBatchPosting.publicWith fuel m jobs v e sel H).log =
      priorKeys (DenseBatchPosting.config jobs v e false H) H := by
  let c := DenseBatchPosting.config jobs v e false H
  have header : DenseBatchPosting.Header c H := ⟨rfl,DenseGkrPosted.lead_size jobs v H top⟩
  have depot : keys (DenseDepot.build (DenseAffineBase.leaves jobs) H).log = [] :=
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      (DenseEightKeys.length (DenseEightTrees.depot
        (f := DenseAffineBase.leaves jobs) (DenseGather.width _) H)))
  have notEight : (DenseLookup.header c.v e).length ≠ 8 := by
    simp only [DenseLookup.header,List.length_append,width]
    omega
  have head : keys (DenseJournal.read (DenseLookup.header c.v e) H).log = [] :=
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      (DenseEightKeys.length (DenseEightLog.other _ notEight H)))
  rw [DenseBatchPosting.ordered]
  change keys ((DenseDepot.build (DenseAffineBase.leaves jobs) H).log ++
    ((DenseJournal.read (DenseLookup.header c.v e) H).log ++
      (DenseMix.run (DenseBatchPosting.route m c sel).policy fuel DenseMix.boot H).log)) = _
  rw [keys_append,keys_append,depot,head,List.nil_append,List.nil_append]
  exact exactPrior m sel header enough

theorem publicKeys (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (sel : Selector) (H : Oracle) (top : v.tops.length = 8) (width : e.length = 42) :
    keys (DenseBatchPosting.publicRun m jobs v e sel H).log =
      priorKeys (DenseBatchPosting.config jobs v e false H) H := by
  exact publicKeysAt _ enoughBudget m jobs v e sel H top width

/- The selector changes only the return value. It can use the whole
public history including repeats, failed work and an early stop. -/
def Certified (m : Nat) (p : Call Offer) : Prop :=
  Checked m p ∧ Cuts m p ∧ Bound 24 p

theorem submitCuts (q : Policy m) (pick : DenseMixChoice.Select) (n : Nat) :
    Cuts m (DenseMixChoice.submit q pick n) := by
  have eq : DenseMixChoice.submit q pick n =
      nextCall (DenseMix.run q n DenseMix.boot)
        (fun f => DenseJournal.fixed (DenseMixChoice.choose pick f)) := by
    funext H
    simp only [DenseMixChoice.submit,nextCall,DenseJournal.fixed,List.append_nil]
  rw [eq]
  exact DenseFirstCached.bindCuts (DenseFirstCached.mixedCuts q n DenseMix.boot)
    (fun _ => DenseFirstCached.pureCuts _ _)

theorem submitSpec {q : Policy m} (h : Limited q) (pick : DenseMixChoice.Select) (n : Nat) :
    Certified m (DenseMixChoice.submit q pick n) :=
  ⟨DenseMixChoice.checked q pick n,submitCuts q pick n,
    fun H => runBound h n DenseMix.boot H⟩

/-- Selection after the depot and header may use their actual returns.
The controller and selector functions are fixed before the table draw. -/
abbrev Choose := DenseDepot.Image → Seed → DenseMixChoice.Select

def publicAt (fuel : Nat) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) (sel : Selector)
    (pick : Choose) : Call Offer :=
  nextCall (DenseDepot.build (DenseAffineBase.leaves jobs)) fun img =>
    let w := DenseBaseCall.input v img
    nextCall (DenseJournal.read (DenseLookup.header w e)) fun s =>
      DenseMixChoice.submit (DenseBatchPosting.route m ⟨jobs 6,w,e,s,false⟩ sel).policy
        (pick img s) fuel

theorem publicLogAt (fuel : Nat) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) (sel : Selector)
    (pick : Choose) (H : Oracle) :
    (publicAt fuel m jobs v e sel pick H).log =
      (DenseBatchPosting.publicWith fuel m jobs v e sel H).log := rfl

/-- Instantiate the adaptive selector with the actual delivery sender.
The full journal starts with the depot and header even though the
outgoing offer itself uses only the subsequent mixed frame. -/
theorem publicOutgoingAt (fuel : Nat) (m : Nat) (jobs : Masks.Jobs) (v : View) (e ref : Words)
    (sel : Selector) (src : DenseQuerySender.Source) (H : Oracle) :
    let c := DenseBatchPosting.config jobs v e false H
    let head := DenseLookup.header c.v e
    let pick : Choose := fun img _ =>
      DenseFifthDelivery.selector jobs (DenseBaseCall.input v img) e ref src
    let y := DenseFifthDelivery.outgoing (DenseBatchPosting.route m c sel).policy fuel
      jobs c.v e ref src H
    publicAt fuel m jobs v e sel pick H =
      ⟨y.value,(DenseDepot.build (DenseAffineBase.leaves jobs) H).log ++
        (.full head (H head) :: y.log)⟩ := rfl

theorem publicSpecAt (fuel : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) (sel : Selector)
    (pick : Choose) (width : e.length = 42)
    (room : v.tops.length + e.length + 128 ≤ m+10) :
    Certified m (publicAt fuel m jobs v e sel pick) := by
  have wide : ∀ i, (DenseAffineBase.leaves jobs i).length = 64 := DenseGather.width _
  have depot := DenseDepot.checked (m := m) (f := DenseAffineBase.leaves jobs) wide (by omega)
  have zero := DenseEightTrees.depot (f := DenseAffineBase.leaves jobs) wide
  have fits (img : DenseDepot.Image) :
      (DenseLookup.header (DenseBaseCall.input v img) e).length ≤ m+10 := by
    simp only [DenseLookup.header,DenseBaseCall.input,List.length_append,List.length_take]
    omega
  have off (img : DenseDepot.Image) :
      (DenseLookup.header (DenseBaseCall.input v img) e).length ≠ 8 := by
    simp only [DenseLookup.header,List.length_append,width]
    omega
  unfold publicAt
  refine ⟨?_,?_,?_⟩
  · apply DenseJournal.compose depot
    intro img
    apply DenseJournal.compose (DenseJournal.ordinary (fits img))
    intro s
    exact DenseMixChoice.checked ..
  · apply DenseFirstCached.bindCuts (DenseFirstCached.silent depot zero)
    intro img
    apply DenseFirstCached.bindCuts (DenseFirstCached.readCuts (fits img))
    intro s
    exact submitCuts _ _ _
  · refine DenseEightLog.bind (n := 24) zero ?_
    intro img
    refine DenseEightLog.bind (n := 24) (DenseEightLog.other _ (off img)) ?_
    intro s H
    exact mixedBound m ⟨jobs 6,DenseBaseCall.input v img,e,s,false⟩ sel
      fuel H

def publicOffer := publicAt DenseBatchPosting.budget

theorem publicLog (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) (sel : Selector)
    (pick : Choose) (H : Oracle) :
    (publicOffer m jobs v e sel pick H).log =
      (DenseBatchPosting.publicRun m jobs v e sel H).log :=
  publicLogAt DenseBatchPosting.budget m jobs v e sel pick H

theorem publicOutgoing (m : Nat) (jobs : Masks.Jobs) (v : View) (e ref : Words)
    (sel : Selector) (src : DenseQuerySender.Source) (H : Oracle) :
    let c := DenseBatchPosting.config jobs v e false H
    let head := DenseLookup.header c.v e
    let pick : Choose := fun img _ =>
      DenseFifthDelivery.selector jobs (DenseBaseCall.input v img) e ref src
    let y := DenseFifthDelivery.outgoing (DenseBatchPosting.route m c sel).policy DenseBatchPosting.budget
      jobs c.v e ref src H
    publicOffer m jobs v e sel pick H =
      ⟨y.value,(DenseDepot.build (DenseAffineBase.leaves jobs) H).log ++
        (.full head (H head) :: y.log)⟩ :=
  publicOutgoingAt DenseBatchPosting.budget m jobs v e ref sel src H

theorem publicSpec (jobs : Masks.Jobs) (v : View) (e : Words) (sel : Selector)
    (pick : Choose) (width : e.length = 42)
    (room : v.tops.length + e.length + 128 ≤ m+10) :
    Certified m (publicOffer m jobs v e sel pick) :=
  publicSpecAt DenseBatchPosting.budget jobs v e sel pick width room

/- First occurrences must advance by at least one for each ordered
link. In particular the final address cannot occur at a position < 30. -/
theorem lastStamp {xs : List Words} {k : Words} (ord : DenseFirstCached.ordered H xs k)
    (i : Nat) (small : i ≤ 30) :
    i ≤ DenseFirstCached.stamp (DenseLinks.path H k i) xs := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact Nat.lt_of_le_of_lt (ih (by omega)) (ord i (i+1) (Nat.lt_succ_self i) small)

theorem noOrdered {p : Call Offer} (bound : Bound 24 p) : inOrder m p = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t hit
  obtain ⟨old,ord⟩ := mem_filter.mp hit
  have hi := lastStamp ord 30 le_rfl
  have lo := (DenseFirstCached.firstTime (DenseFirstCached.fullyCached old 30 le_rfl) ()).1
  have le := DenseEightKeys.length (bound (oracle t))
  exact (Nat.not_lt_of_ge (show 24 ≤ 30 by decide))
    (Nat.lt_of_le_of_lt hi (lo.trans_le le))

theorem charge {p : Call Offer} (ok : Certified m p) :
    inOrder m p = ∅ ∧
    (residual m p).card * 2^256 ≤ 300 * Fintype.card (Blocks.Table m) ∧
    (losses m p).card * 2^256 ≤ (729 * 2^64 + 1485) * Fintype.card (Blocks.Table m) :=
  ⟨noOrdered ok.2.2,DenseFirstCached.cachePrice ok.2.1 ok.2.2,
    DenseFirstCached.price ok.1 ok.2.1 ok.2.2⟩

/-- Specialization of mixedPrice. The scan over fuel positions remains
an alternative. The second branch now scans at most 24 occurrences and
has no ordered remainder. The total loss bound includes all repeats. -/
theorem mixedPrice (m : Nat) (b : Setup) (sel : Selector) (pick : DenseMixChoice.Select)
    (n : Nat) :
    let q := (DenseBatchPosting.route m b sel).policy
    let p := DenseMixChoice.submit q pick n
    inOrder m p = ∅ ∧
    (residual m p).card * 2^256 ≤
      min (DenseFirstPopulation.cacheBill q p n * 2^64)
        (300 * Fintype.card (Blocks.Table m)) ∧
    (losses m p).card * 2^256 ≤ (729 * 2^64 + 1485) * Fintype.card (Blocks.Table m) := by
  intro q p
  obtain ⟨empty,old,all⟩ := charge (submitSpec (limited m b sel) pick n)
  refine ⟨empty,le_min ?_ old,all⟩
  have h := Nat.mul_le_mul_right (2^64) (DenseFirstPopulation.mixed_cache q pick n)
  rw [Nat.mul_assoc _ (2^192),← pow_add] at h
  exact h

/-- The alternate fifth route with the physical query sender also
inherits the limit from the very same earlier BatchPosting policy. -/
theorem outgoing (m : Nat) (b : Setup) (sel : Selector) (n : Nat)
    (jobs : Masks.Jobs) (v : View) (e ref : Words) (src : DenseQuerySender.Source) :
    let r := DenseFifthDelivery.route (DenseBatchPosting.prior m b) sel jobs v e ref src
    let p := DenseFifthDelivery.outgoing r.policy n jobs v e ref src
    inOrder m p = ∅ ∧
    (residual m p).card * 2^256 ≤ 300 * Fintype.card (Blocks.Table m) ∧
    (losses m p).card * 2^256 ≤ (729 * 2^64 + 1485) * Fintype.card (Blocks.Table m) := by
  intro r p
  have hp : Limited r.policy := routed r (priorLimited m b)
  exact charge (submitSpec hp (DenseFifthDelivery.selector jobs v e ref src) n)

theorem publicPrice (jobs : Masks.Jobs) (v : View) (e : Words) (sel : Selector)
    (pick : Choose) (width : e.length = 42)
    (room : v.tops.length + e.length + 128 ≤ m+10) :
    let p := publicOffer m jobs v e sel pick
    inOrder m p = ∅ ∧
    (residual m p).card * 2^256 ≤ 300 * Fintype.card (Blocks.Table m) ∧
    (losses m p).card * 2^256 ≤ (729 * 2^64 + 1485) * Fintype.card (Blocks.Table m) :=
  charge (publicSpec jobs v e sel pick width room)

theorem receipts (jobs : Masks.Jobs) (v : View) (e : Words) (sel : Selector)
    (pick : Choose) (width : e.length = 42)
    (room : v.tops.length + e.length + 128 ≤ m+10) (out : DenseFirstPopulation.Output m) :
    let p := publicOffer m jobs v e sel pick
    (DenseFirstPopulation.event jobs out).card * 2^256 ≤
      DenseFirstPopulation.otherCount jobs p out * 2^256 +
      (729 * 2^64 + 1485) * Fintype.card (Blocks.Table m) := by
  obtain ⟨ok,cuts,lim⟩ := publicSpec jobs v e sel pick width room
  exact DenseFirstCached.population ok cuts lim jobs out

/- Track delivery on the same mixed call. Distinguish a missing join,
a full failed verification and a successful chain. -/
open DenseFifthDelivery (joined resume)

theorem joinedState {f : Frame} (yes : joined f = true) :
    ∃ t rep, f.cursor = ⟨t,4,.verify rep⟩ ∧ f.live = true ∧ rep.cfg.bits = 21 := by
  cases hc : f.cursor with
  | mk t sid mode =>
    cases mode with
    | verify rep =>
      simp only [joined,hc,DenseMix.atJoin,Bool.and_eq_true,beq_iff_eq] at yes
      exact ⟨t,rep,by rw [yes.1.2],yes.1.1,yes.2⟩
    | _ => simp [joined,hc,DenseMix.atJoin] at yes

theorem chainKeys (H : Oracle) (k : Words) (ten : k.length = 10) (n : Nat) :
    keys (DenseLinks.reads H k (n+1)) = DenseLinks.links H k n := by
  have off : keys [.full k (H k)] = [] := by
    simp [keys,DenseEightLog.keep,DenseDriver.partialKey,ten]
  rw [DenseLinks.itinerary]
  change keys ([.full k (H k)] ++ DenseDrawPolicy.ledger H (DenseLinks.links H k n)) = _
  rw [keys_append,off,List.nil_append]
  exact ledgerKeys H _ (DenseLinks.widths H k n).2

/-- Return the actual ten-word key only when the resume will draw.
The verification itself is charged on either outcome of the full test. -/
def drawing (H : Oracle) (f : Frame) : Option Words :=
  if joined f then
    match f.cursor.mode with
    | .verify rep =>
      let k := DenseFifthDelivery.root rep
      if HashRead.passes (H k 0) rep.cfg.bits then some k else none
    | _ => none
  else none

theorem resumeKeys (m n : Nat) (H : Oracle) (f : Frame) :
    keys (resume m n f H).log =
      match drawing H f with
      | none => []
      | some k => DenseLinks.links H k n := by
  cases j : joined f with
  | false =>
    simp [resume,drawing,j,DenseJournal.fixed,keys,DenseEightLog.keep]
  | true =>
    obtain ⟨t,rep,cur,live,bits⟩ := joinedState j
    have ten : (DenseFifthDelivery.root rep).length = 10 := by
      simp [DenseFifthDelivery.root,DenseDispatch.key]
    cases pass : HashRead.passes (H (DenseFifthDelivery.root rep) 0) rep.cfg.bits with
    | false =>
      rw [(DenseFifthDelivery.rejected m n H cur live bits pass).1]
      simp [drawing,j,cur,pass,keys,DenseEightLog.keep,DenseDriver.partialKey,ten]
    | true =>
      rw [(DenseFifthDelivery.continued m n H cur live bits pass).1]
      simp only [drawing,j,cur,pass,↓reduceIte]
      exact chainKeys H _ ten n

theorem deliveryKeys (m : Nat) (sel : Selector) (h : DenseBatchPosting.Header b H)
    (enough : 30 ≤ n) (i : Nat) :
    let q := (DenseBatchPosting.route m b sel).policy
    let y := DenseMix.run q n DenseMix.boot H
    keys (DenseFifthDelivery.run q n i H).log =
      priorKeys b H ++ (match drawing H y.value with
        | none => []
        | some k => DenseLinks.links H k i) := by
  intro q y
  change keys (y.log ++ (resume m i y.value H).log) = _
  rw [keys_append,resumeKeys,exactPrior m sel h enough]

theorem stoppedJoin {p : Policy m} {f : Frame} (go : DenseMix.proceed f = true)
    (halt : p f.history = .stop) (H : Oracle) (k : Nat) :
    joined (DenseMix.run p k f H).value = false := by
  cases k with
  | zero =>
    rw [DenseMix.run]
    change joined f = false
    have no : DenseMix.atJoin f.cursor = false := by
      simp [DenseMix.proceed] at go
      exact go.2
    simp [joined,no]
  | succ k =>
    rw [DenseMix.run,ite_eq_left go,halt]
    change joined (DenseMix.run p k {f with live := false} H).value = false
    cases k <;> simp [DenseMix.run,DenseMix.proceed,DenseJournal.fixed,joined]

/-- A join forces all the guarded requests, even if the final digest
will fail. No fifth-worker return is used in proving the upper bound. -/
theorem joinedLength (m : Nat) (sel : Selector) (h : DenseBatchPosting.Header b H)
    (enough : 30 ≤ n)
    (yes : joined (DenseMix.run (DenseBatchPosting.route m b sel).policy n DenseMix.boot H).value = true) :
    (priorKeys b H).length = 24 := by
  cases status : (DenseBatchPosting.sent b H).status with
  | ready z => exact readyLength h status
  | stopped index why =>
    let r := DenseBatchPosting.route m b sel
    have port := (DenseBatchPosting.start_port h).1
    have go : DenseMix.proceed (startFrame b H) = true := by
      rw [DenseMix.proceed,port.live,port.cur]
      rfl
    have halt : r.policy (startFrame b H).history = .stop := by
      rw [DenseParallelFifth.Route.policy,port.count,ite_eq_right (by decide : ¬ (1:Nat) = 4)]
      change DenseBatchPosting.prior m b (startFrame b H).history = _
      rw [DenseBatchPosting.choice m h,DenseGkrPosted.requestBatch,status]
    have le : (startRows b H).length ≤ n := by
      rw [DenseBatchPosting.start_length]
      change (priorKeys b H).length + 6 ≤ n
      have := priorLength b H
      omega
    have eq := atStart m sel h (n - (startRows b H).length)
    rw [Nat.sub_add_cancel le] at eq
    rw [eq] at yes
    have no := stoppedJoin go halt H (n - (startRows b H).length)
    have bad : false = true := no.symm.trans yes
    cases bad

theorem deliveryCounts (m : Nat) (sel : Selector) (h : DenseBatchPosting.Header b H)
    (enough : 30 ≤ n) :
    let q := (DenseBatchPosting.route m b sel).policy
    let y := DenseMix.run q n DenseMix.boot H
    let count := fun i => (keys (DenseFifthDelivery.run q n i H).log).length
    (keys y.log).length = (priorKeys b H).length ∧
      match drawing H y.value with
      | none => ∀ i, count i = (priorKeys b H).length
      | some _ => (keys y.log).length = 24 ∧ count 30 = 54 ∧ count 31 = 55 := by
  intro q y count
  have pre : keys y.log = priorKeys b H := exactPrior m sel h enough
  have next (i : Nat) := deliveryKeys m sel h enough i
  refine ⟨congrArg List.length pre,?_⟩
  cases eq : drawing H y.value with
  | none =>
    intro i
    unfold count
    rw [next i,eq,List.append_nil]
  | some k =>
    have yes : joined y.value = true := by
      cases j : joined y.value with
      | true => rfl
      | false => simp [drawing,j] at eq
    have len := joinedLength m sel h enough yes
    have num (i : Nat) : count i = 24 + i := by
      unfold count
      rw [next i,eq,List.length_append,len,(DenseLinks.widths H k i).1]
    exact ⟨(congrArg List.length pre).trans len,num 30,num 31⟩

/-- Compare the selector's literal visit pause with the real delivery.
An address disagreement is left visible to the receipt classifier. -/
theorem pauseAtJoin (q : Policy m) (pick : DenseMixChoice.Select) (n : Nat) (H : Oracle)
    {t : Nat} {rep : DenseDriver.Report}
    (cur : (DenseMix.run q n DenseMix.boot H).value.cursor = ⟨t,4,.verify rep⟩)
    (live : (DenseMix.run q n DenseMix.boot H).value.live = true)
    (bits : rep.cfg.bits = 21)
    (pass : HashRead.passes (H (DenseFifthDelivery.root rep) 0) rep.cfg.bits = true)
    (same : DenseVisitChain.root (DenseMixChoice.submit q pick n H).value =
      DenseFifthDelivery.root rep) :
    let p := DenseMixChoice.submit q pick n
    let x := DenseFifthDelivery.run q n 30 H
    let z := DenseVisitChain.pause p 31 H
    z = ⟨((p H).value,DenseFifthDelivery.latest x.value.history),x.log⟩ ∧
      DenseFifthDelivery.run q n 31 H =
        ⟨DenseDrawPolicy.push H x.value z.value.2,z.log ++ [.full z.value.2 (H z.value.2)]⟩ := by
  intro p x z
  obtain ⟨eq,last⟩ := DenseFifthDelivery.through q n 30 H cur live bits pass
  have addr : z.value.2 = DenseLinks.path H (DenseFifthDelivery.root rep) 31 := by
    change DenseLinks.path H (DenseVisitChain.root (p H).value) 31 = _
    rw [same]
  have log : z.log = x.log := by
    change (p H).log ++ DenseLinks.reads H (DenseVisitChain.root (p H).value) 31 =
      (DenseFifthDelivery.run q n 30 H).log
    rw [same,eq]
    rfl
  have key : z.value.2 = DenseFifthDelivery.latest x.value.history := addr.trans last.symm
  constructor
  · rw [← key,← log]
    rfl
  · rw [addr,log]
    exact (DenseFifthDelivery.correction q n H cur live bits pass).2.1

/- One shared experiment. Each predeclared source runs the whole
depot/header/mixed call on the sampled table. The ultimate selection,
including whether there is a submission, can depend on the entire pair.
No bound on the universe of sources is used. -/
open DenseFirstJoint (Population sample chance)
open DenseFirstPopulation (Receipt label)

structure Source where
  jobs : Masks.Jobs
  base : View
  extra : Words
  select : Selector
  choose : Choose
  top : base.tops.length = 8
  width : extra.length = 42

def Source.caller (a : Source) (m : Nat) :=
  publicOffer m a.jobs a.base a.extra a.select a.choose

def risk (m : Nat) (a : Source) := losses m (a.caller m)

theorem each (a : Source) (room : 192 ≤ m+10) :
    (risk m a).card * 2^256 ≤ (729 * 2^64 + 1485) * Fintype.card (Blocks.Table m) := by
  have fits : a.base.tops.length + a.extra.length + 128 ≤ m+10 := by
    rw [a.top,a.width]
    omega
  exact (publicPrice a.jobs a.base a.extra a.select a.choose a.width fits).2.2

def combined (m : Nat) (as : List Source) : Finset (Blocks.Table m) :=
  as.foldr (fun a acc => risk m a ∪ acc) ∅

theorem covers (as : List Source) {a : Source} (mem : a ∈ as) :
    risk m a ⊆ combined m as := by
  induction as with
  | nil => contradiction
  | cons s ss ih =>
    rw [combined,List.foldr_cons]
    rcases List.mem_cons.mp mem with eq | later
    · subst s
      exact subset_union_left
    · exact (ih later).trans subset_union_right

theorem combinedBound (as : List Source) (room : 192 ≤ m+10) :
    (combined m as).card * 2^256 ≤
      as.length * (729 * 2^64 + 1485) * Fintype.card (Blocks.Table m) := by
  induction as with
  | nil => simp [combined]
  | cons a ss ih =>
    change (risk m a ∪ combined m ss).card * 2^256 ≤ _
    refine (Nat.mul_le_mul_right _ (card_union_le ..)).trans ?_
    rw [Nat.add_mul,List.length_cons,Nat.succ_mul,Nat.add_mul,Nat.add_comm]
    exact Nat.add_le_add ih (each a room)

abbrev Selection (m : Nat) := Population m → Option (Source × Receipt)

def clearing (pick : Selection m) (x : Population m) :=
  ∃ a r, pick x = some (a,r) ∧ DenseKeptTransfer.clears r.session a.jobs

def priced (as : List Source) (pick : Selection m) (x : Population m) :=
  ∃ a r, pick x = some (a,r) ∧ DenseKeptTransfer.clears r.session a.jobs ∧
    a ∈ as ∧ label a.jobs (a.caller m) (sample x) r = .sample

def exceptional (as : List Source) (pick : Selection m) (x : Population m) :=
  ∃ a r, pick x = some (a,r) ∧ DenseKeptTransfer.clears r.session a.jobs ∧
    (a ∉ as ∨ label a.jobs (a.caller m) (sample x) r ≠ .sample)

attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite

theorem partition (as : List Source) (pick : Selection m) :
    chance (clearing pick) = chance (exceptional as pick) + chance (priced as pick) := by
  unfold chance Blocks.WorkQuantum.Bounded.Poly.avg
  rw [← add_div,← sum_add_distrib]
  refine congrArg (fun q : ℚ => q / (Fintype.card (Population m) : ℚ)) ?_
  apply sum_congr rfl
  intro x _
  by_cases yes : clearing pick x
  · obtain ⟨a,r,eq,clear⟩ := yes
    simp only [clearing,exceptional,priced,eq,Option.some.injEq,Prod.mk.injEq]
    simp only [and_assoc]
    by_cases mem : a ∈ as <;>
      by_cases good : label a.jobs (a.caller m) (sample x) r = .sample <;>
      simp [mem,good]
  · have off : ¬ exceptional as pick x :=
      fun ⟨a,r,eq,clear,_⟩ => yes ⟨a,r,eq,clear⟩
    have miss : ¬ priced as pick x :=
      fun ⟨a,r,eq,clear,_⟩ => yes ⟨a,r,eq,clear⟩
    simp [yes,off,miss]

theorem inUnion (as : List Source) (pick : Selection m) (x : Population m)
    (paid : priced as pick x) : sample x ∈ combined m as := by
  obtain ⟨a,r,_,clear,mem,tag⟩ := paid
  apply covers as mem
  apply DenseFirstPopulation.sample_sub a.jobs (a.caller m) (fun _ => some r)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,r,rfl,clear⟩,congrArg some tag⟩

theorem jointPrice (as : List Source) (pick : Selection m) (room : 192 ≤ m+10) :
    chance (priced as pick) ≤ ((as.length : ℚ) * (729 * 2^64 + 1485) + 2) / 2^256 := by
  have h := DenseFirstJoint.transfer _ _ (inUnion as pick) _ (combinedBound as room)
  norm_num at h ⊢
  exact h

theorem withRemainder (as : List Source) (pick : Selection m) (room : 192 ≤ m+10) :
    chance (clearing pick) ≤ chance (exceptional as pick) +
      ((as.length : ℚ) * (729 * 2^64 + 1485) + 2) / 2^256 := by
  rw [partition as pick]
  exact add_le_add_right (jointPrice as pick room) _

/-- The rounding premise is about an independently supplied list only.
In particular the component count does not prove this premise. -/
theorem units209 (as : List Source) (pick : Selection m) (room : 192 ≤ m+10)
    (small : as.length ≤ 4095) :
    chance (clearing pick) ≤ chance (exceptional as pick) +
      (DenseFirstJoint.units as.length : ℚ) / 2^209 := by
  rw [partition as pick]
  exact add_le_add_right ((jointPrice as pick room).trans (DenseFirstJoint.rounds_up _ small)) _

#print axioms Away
#print axioms Wide
#print axioms wideRoot
#print axioms wideTree
#print axioms wideForest
#print axioms wideInitial
#print axioms WideState
#print axioms wideFold
#print axioms wideAt
#print axioms capAway
#print axioms afterAway
#print axioms respondAway
#print axioms planCount
#print axioms noDraw
#print axioms drawAway
#print axioms callerAway
#print axioms Limited
#print axioms routed
#print axioms priorLimited
#print axioms limited
#print axioms left
#print axioms step
#print axioms runBound
#print axioms mixedBound
#print axioms priorKeys
#print axioms priorLength
#print axioms readyLength
#print axioms priorWidth
#print axioms ledgerKeys
#print axioms lookupKeys
#print axioms startKeys
#print axioms atStart
#print axioms afterStart
#print axioms earlyAgreement
#print axioms atDraw
#print axioms emptyPrefix
#print axioms allFuel
#print axioms countAtFuel
#print axioms exactPrior
#print axioms enoughBudget
#print axioms publicKeysAt
#print axioms publicAt
#print axioms publicLogAt
#print axioms publicOutgoingAt
#print axioms publicSpecAt
#print axioms publicKeys
#print axioms Certified
#print axioms submitCuts
#print axioms submitSpec
#print axioms Choose
#print axioms publicOffer
#print axioms publicLog
#print axioms publicOutgoing
#print axioms publicSpec
#print axioms lastStamp
#print axioms noOrdered
#print axioms charge
#print axioms mixedPrice
#print axioms outgoing
#print axioms publicPrice
#print axioms receipts
#print axioms joinedState
#print axioms chainKeys
#print axioms drawing
#print axioms resumeKeys
#print axioms deliveryKeys
#print axioms stoppedJoin
#print axioms joinedLength
#print axioms deliveryCounts
#print axioms pauseAtJoin
#print axioms Source
#print axioms Source.caller
#print axioms risk
#print axioms each
#print axioms combined
#print axioms covers
#print axioms combinedBound
#print axioms Selection
#print axioms clearing
#print axioms priced
#print axioms exceptional
#print axioms partition
#print axioms inUnion
#print axioms jointPrice
#print axioms withRemainder
#print axioms units209

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstChronology
end
