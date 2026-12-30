import NativeWorkPollEnvelope
import NativeWorkAppDenseSpill
import NativeWorkAppDenseCallerCharge
import NativeWorkAppDenseLaneBounds
import NativeWorkAppDenseCausalSchedule
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDensePhysicalStream
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseWorkers
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseExposure
import NativeWorkAppDenseMinimum
import NativeWorkAppDenseBill
import NativeWorkAppDenseLinks
import NativeWorkAppDenseJournal
import NativeWorkAppDenseIssuedRun
import NativeWorkAppDenseSavedCall
import NativeWorkAppDenseQueryCall
import NativeWorkAppDenseControl
import NativeWorkAppDenseLocks
import NativeWorkAppDenseFifthDelivery
import NativeWorkAppDenseLaunch
import NativeWorkAppDenseProposal
import NativeWorkAppDenseSerial
import NativeWorkAppDenseRank
import NativeWorkAppDenseOutside
import NativeWorkAppDenseDriver
import NativeWorkAppDenseMix
import NativeWorkAppDenseCaller
import NativeWorkAppDenseDomain
import NativeWorkAppDenseEightKeys
import NativeWorkAppDenseEightLog
import NativeWorkAppDenseFirstPopulation
import NativeWorkAppDenseReceived
import NativeWorkHashRead
import NativeWorkFirstChronology
import NativeWorkFirstCoverage
import NativeWorkFirstJoint
import NativeWorkFirstAdmission

/-!
FF09 v33. Lean 4.35.0. Pin 849000e6aa2cfeea783efa1341db2192197ca420.
The extra input is the checked round106 NativeWorkPollEnvelope.lean,
SHA256 8bd0ecba61a7a594f1a9ef5167178a5d92dab2e9893955c6049e45b1acd53c64.

Two-worker deterministic fifth launch only. The analytic window is
unchanged. Compare both endpoints on ONE table. Taking their union
does not concatenate two physical executions. The selector cannot
inspect that union. An open path can be extended for purposes of a set
inclusion without producing a report or replacing a failed attempt.
The registered suffix includes the rejecting full read, and the 31
further links only on the branch selected by the root word.

Use remaining_from_launch and window_cut at a worker cut. The latter
needs only twoHits for the launch in question. On original ideal tables
this follows from hits_of_short and DenseSpill.Window.outside, uniformly
over earlier seed choices. Use preflight once for the joint event. The
two uncovered first-coverage terms and independent later debits remain.

Use reader_cut and ticket_cut on the same advance equation. A raw audit
placeholder does not satisfy that premise (PollEnvelope.pending_wire).
active_budget works without a completed report. registered_reader uses
a checked completed file to bind the recipe and derive numerical facts
about that file. Its prior and suffix are computed accounting logs.
Native provenance, missing rows and any timing rule require separate
evidence. No concrete run is declared typical of an ideal table.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.PollBudget

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Observed (Observation Op)
open DenseWorkers (Job Pool State Lane)
open DenseDispatch (Input Oracle input concrete key)
open DenseExposure (Cell seen slots)
open DenseMinimum (addr sentinel)
open DenseLaneBounds (Log Slice Within atLane countsAt envelope priority Modeled Measured)
open DenseCausalSchedule (Source initialLog suffix)
open DenseParallelFifth (spec bill)
open DenseWinners (winner)
open DenseCallerCharge (fee fee_eq billed)
open DenseCallerCharge.Admission (offer registered cover expanded outer base menu Batch
  spill overrun overflow)
open DenseCausalSchedule.Budget (Registry compile)
open DenseFirstCoverage (Recipe)
open DenseSpill.Window (laneWindow Short rare)
open PollEnvelope (Path Next Ask observe)
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseDispatch.concrete DenseWorkers.valid DenseWorkers.move
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done DenseWhir.replay
attribute [local irreducible] DenseMix.run DenseIssuedRun.run DenseSerialFFT.columns
attribute [local irreducible] DenseDepot.build DenseFifthDelivery.run DenseOutside.run
attribute [local irreducible] DenseLaunch.gkr DenseBranches.make DenseContest.search
attribute [local irreducible] DenseJournal.search DenseNextCommit.run Fintype.card
attribute [local irreducible] DenseSpill.Window.rare Finset.biUnion Finset.univ

noncomputable section

variable {m t u d w i : Nat} {H : Oracle} {c : Input} {a : Seed}
  {s z : Pool} {ops more : List Op} {es fs raw : Log} {ns ms : List Nat}
  {jobs : Masks.Jobs} {v : View} {e : Words} {U A : Type}

/-! ## A single extremal raw bill, before the common verifier suffix -/

theorem sum_mono (x : Slice H c w ns es) (y : Slice H c w ms fs)
    (le : Within ns ms) : ns.sum ≤ ms.sum := by
  rw [DenseLaneBounds.total_two x.len,DenseLaneBounds.total_two y.len]
  exact Nat.add_le_add le.1 le.2

theorem endpoint (all : ∀ S : Source, Modeled H m jobs v e c w S) :
    let left := countsAt (priority 0) m jobs v e H
    let right := countsAt (priority 1) m jobs v e H
    ∃ ns raw, Slice H c w ns raw ∧ ns.sum = max left.sum right.sum ∧
      seen (DenseLaneBounds.envelope m jobs v e H).log =
        seen (DenseCallerCharge.billed H c w (initialLog jobs v e H) raw) ∧
      ∀ ks ys, Slice H c w ks ys → Within ks ns := by
  intro left right
  obtain ⟨xs,x,hx⟩ := (all (priority 0)).1
  obtain ⟨ys,y,hy⟩ := (all (priority 1)).1
  have pair : seen (DenseLaneBounds.envelope m jobs v e H).log =
      seen (DenseCallerCharge.billed H c w (initialLog jobs v e H) xs) ∪
      seen (DenseCallerCharge.billed H c w (initialLog jobs v e H) ys) := by
    unfold DenseLaneBounds.envelope
    rewrite [DenseCallerCharge.Admission.joint_log,DenseExposure.append,hx,hy]
    rfl
  have lo {ks zs} (b : Slice H c w ks zs) : atLane ks 0 ≤ atLane left 0 :=
    DenseLaneBounds.full_upper b (by decide : 0 < 2) ((all (priority 0)).2 0 (by decide) rfl)
  have hi {ks zs} (b : Slice H c w ks zs) : atLane ks 1 ≤ atLane right 1 :=
    DenseLaneBounds.full_upper b (by decide : 1 < 2) ((all (priority 1)).2 1 (by decide) rfl)
  rcases DenseLaneBounds.comparable x y with xy | yx
  · have sub := DenseLaneBounds.lift_sub (initialLog jobs v e H) (suffix H (key c w))
      (DenseLaneBounds.sub_of_counts x.wide x.account y.account xy)
    exact ⟨right,ys,y,(max_eq_right (sum_mono x y xy)).symm,
      pair.trans (Finset.union_eq_right.mpr sub),fun _ _ b => ⟨(lo b).trans xy.1,hi b⟩⟩
  · have sub := DenseLaneBounds.lift_sub (initialLog jobs v e H) (suffix H (key c w))
      (DenseLaneBounds.sub_of_counts y.wide y.account x.account yx)
    exact ⟨left,xs,x,(max_eq_left (sum_mono y x yx)).symm,
      pair.trans (Finset.union_eq_left.mpr sub),fun _ _ b => ⟨lo b,(hi b).trans yx.2⟩⟩

/-- Even if the next instruction never retires, the old issue is in
the footprint. The existential continuation in extend_path is internal. -/
theorem below (x : Slice H c w ns raw) (greatest : ∀ ks ys, Slice H c w ks ys → Within ks ns)
    (path : Path H c t c.initial ops es u s) :
    seen es ⊆ seen raw ∧ es.length ≤ ns.sum := by
  obtain ⟨_,rest,_,_,_,seg⟩ := PollEnvelope.extend_path x.wide path
  have y := DenseLaneBounds.from_segment x.wide seg
  have eq := DenseMinimum.unique y.best x.best
  rw [eq] at y
  have le := greatest _ _ y
  have sub := DenseLaneBounds.sub_of_counts x.wide y.account x.account le
  have size := (y.account.count.le.trans (sum_mono y x le))
  rw [List.length_append] at size
  rw [DenseExposure.append] at sub
  exact ⟨fun _ h => sub (Finset.mem_union.mpr (.inl h)),by omega⟩

/-- A single physical seed needs just one passing index in each lane.
This is also a useful finite witness at a nonrandom reader boundary. -/
def twoHits (H : Oracle) (c : Input) :=
  ∀ i < 2, ∃ k < laneWindow, DenseSerial.passes H c (addr i k) = true

theorem hits_of_short (short : Short H) (a : Seed) : twoHits H (spec a) := by
  intro i lane
  by_contra no
  apply short a i lane
  intro k lt
  cases test : DenseSerial.passes H (spec a) (addr i k) with
  | false => rfl
  | true => exact False.elim (no ⟨k,lt,test⟩)

theorem capped (hits : twoHits H c) (x : Slice H c w ns raw) (lane : i < 2) :
    atLane ns i ≤ laneWindow := by
  obtain ⟨k,lt,pass⟩ := hits i lane
  exact (DenseLaneBounds.full_upper x lane (n := k+1) (.inr ⟨k,rfl,pass⟩)).trans (Nat.succ_le_of_lt lt)

theorem sum_window (hits : twoHits H c) (x : Slice H c w ns raw) :
    ns.sum ≤ 2 * laneWindow := by
  rw [DenseLaneBounds.total_two x.len,two_mul]
  exact Nat.add_le_add (capped hits x (by decide : 0 < 2)) (capped hits x (by decide : 1 < 2))

theorem seed_window (hits : twoHits H (spec a)) (x : Slice H (spec a) w ns raw) :
    seen raw ⊆ DenseSpill.probes a := by
  intro cell mem
  obtain ⟨j,lane,k,lt,eq⟩ := DenseLaneBounds.row_out x.account mem
  have width : (spec a).width = 2 := rfl
  rw [width] at lane eq
  have ok := lt.trans_le (capped hits x lane)
  exact Finset.mem_image.mpr ⟨(⟨j,lane⟩,⟨k,ok⟩),Finset.mem_univ _,eq.symm⟩

theorem hit_winner (hits : twoHits H c) (x : Slice H c w ns raw) :
    w ≠ sentinel := by
  intro eq
  subst w
  have full := DenseLaneBounds.exhausted x (by decide : 0 < 2)
  have small := capped hits x (by decide : 0 < 2)
  rw [full,DenseRank.constants.1,DenseSpill.Window.constants.1] at small
  omega

/-! ## Current requests, live tickets and arbitrary future cuts -/

/-- Fix the original start tick t and the paid ordered worker reads es.
Take any finite continuation from the specific pool at u, even empty.
Keep both the reads through this cut and every possible next request
after it. Next also ranges over compatible silent histories. The exact
suffix is accessible only at a legal join. -/
def demand (H : Oracle) (c : Input) (t : Nat) (es : Log) (u : Nat) (s : Pool)
    (cell : Cell) : Prop :=
  ∃ more fs d z, Path H c u s more fs d z ∧
    (cell ∈ seen (es ++ fs) ∨
     (DenseDriver.close c z = true ∧ cell ∈ seen (suffix H (key c z.best))) ∨
     ∃ q, Next H c t (es ++ fs) q ∧ cell ∈ slots (observe H c q))

theorem immediate {cell : Cell}
    (h : ∃ q, Next H c t es q ∧ cell ∈ slots (observe H c q)) (u : Nat) (s : Pool) :
    demand H c t es u s cell := by
  refine ⟨[],[],u,s,.stop,.inr (.inr ?_)⟩
  rw [List.append_nil]
  exact h

theorem next_paid (x : Slice H c w ns raw) (greatest : ∀ ks ys, Slice H c w ks ys → Within ks ns)
    {q : Ask} (h : Next H c t es q) :
    slots (observe H c q) ⊆ seen (raw ++ suffix H (key c w)) := by
  rw [DenseExposure.append]
  cases q with
  | probe j k =>
    obtain ⟨_,_,_,path⟩ := PollEnvelope.probe_path x.wide h
    have inc := (below x greatest path).1
    rw [DenseExposure.append,DenseExposure.cons,DenseExposure.empty,Finset.union_empty] at inc
    exact fun _ hx => Finset.mem_union.mpr (.inl (inc (Finset.mem_union.mpr (.inr hx))))
  | verify k =>
    obtain ⟨_,y⟩ := PollEnvelope.verify_slice x.wide h
    have eq := DenseMinimum.unique y.best x.best
    subst k
    exact fun _ hx => Finset.mem_union.mpr
      (.inr (PollEnvelope.seen_of_mem (PollEnvelope.root_in H _) hx))

theorem demand_sub (x : Slice H c w ns raw)
    (greatest : ∀ ks ys, Slice H c w ks ys → Within ks ns)
    (path : Path H c t c.initial ops es u s) {cell : Cell} (h : demand H c t es u s cell) :
    cell ∈ seen (raw ++ suffix H (key c w)) := by
  obtain ⟨more,fs,d,z,tail,hit⟩ := h
  have whole := PollEnvelope.append path tail
  rcases hit with mem | ⟨done,mem⟩ | ⟨q,next,mem⟩
  · rw [DenseExposure.append]
    exact Finset.mem_union.mpr (.inl ((below x greatest whole).1 mem))
  · obtain ⟨_,seg⟩ := PollEnvelope.closed_segment whole done
    have eq := DenseMinimum.unique (DenseLaneBounds.from_segment x.wide seg).best x.best
    rw [eq] at mem
    rw [DenseExposure.append]
    exact Finset.mem_union.mpr (.inr mem)
  · exact next_paid x greatest next mem

/-- The same residual bound applies to the union of all futures.
Subtract already paid positions before adding any suffix. -/
theorem future_card (x : Slice H c w ns raw)
    (greatest : ∀ ks ys, Slice H c w ks ys → Within ks ns)
    (path : Path H c t c.initial ops es u s) :
    ∃ T : Finset Cell, (∀ cell, cell ∈ T ↔ demand H c t es u s cell) ∧
      seen es ⊆ T ∧ T ⊆ seen (raw ++ suffix H (key c w)) ∧
      (T \ seen es).card ≤ ns.sum - es.length + fee (suffix H (key c w)) raw := by
  let T := (seen (raw ++ suffix H (key c w))).filter (demand H c t es u s)
  have exactSet : ∀ cell, cell ∈ T ↔ demand H c t es u s cell := by
    intro cell
    unfold T
    rw [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨demand_sub x greatest path h,h⟩⟩
  have paid : seen es ⊆ T := by
    intro cell mem
    apply (exactSet cell).mpr
    refine ⟨[],[],u,s,.stop,.inl ?_⟩
    rw [List.append_nil]
    exact mem
  have sub : T ⊆ seen (raw ++ suffix H (key c w)) :=
    fun _ h => (Finset.mem_filter.mp h).1
  refine ⟨T,exactSet,paid,sub,?_⟩
  have bound := Finset.card_le_card sub
  have count := PollEnvelope.paid path
  have size : (seen es).card = es.length := (DenseLaneBounds.raw_card count).trans count.count.symm
  rw [Finset.card_sdiff_of_subset paid,size]
  rw [DenseCallerCharge.extend,DenseLaneBounds.raw_card x.account] at bound
  omega

/-- One root word was issued before verification on a non-exhausted
search. The actual fee may be smaller still, including repeated links. -/
theorem suffix_cost (x : Slice H c w ns raw) (win : w ≠ sentinel) :
    fee (suffix H (key c w)) raw ≤
      if HashRead.passes (H (key c w) 0) 21 then 255 else 7 := by
  let k := key c w
  let root : Log := [.full k (H k)]
  have paid : fee root raw = 7 := by
    have size := DenseBill.support x.account x.best
    rw [DenseCallerCharge.extend,DenseLaneBounds.raw_card x.account,DenseBill.cost,
      ite_eq_right win] at size
    exact Nat.add_left_cancel size
  change fee (suffix H k) raw ≤ if HashRead.passes (H k 0) 21 then 255 else 7
  by_cases pass : HashRead.passes (H k 0) 21 = true
  · let rest : Log := (DenseLinks.links H k 31).map (fun r => .full r (H r))
    have splitLog : suffix H k = root ++ rest := DenseCallerCharge.suffix_pass H k pass
    have size := DenseCallerCharge.log_limit rest
    have len : rest.length = 31 := by
      unfold rest
      rw [List.length_map,(DenseLinks.widths H k 31).1]
    rw [len] at size
    rw [ite_eq_left pass,splitLog,DenseCallerCharge.add_fee,paid]
    have le := (DenseCallerCharge.fee_le rest (raw ++ root)).trans size
    omega
  · have no : suffix H k = root := by unfold suffix; exact ite_eq_right pass
    rewrite [ite_eq_right pass,no,paid]
    exact le_rfl

/-- A model of the complete worker gives the sharp length and the
registered pair even on a rare table. No clock agreement is used. -/
theorem open_cut (all : ∀ S : Source, Modeled H m jobs v e c w S)
    (path : Path H c t c.initial ops es u s) :
    let limit := max (countsAt (priority 0) m jobs v e H).sum
      (countsAt (priority 1) m jobs v e H).sum
    s.pending.length ≤ 2 ∧
    (∀ more fs d z, Path H c u s more fs d z →
      fee fs es = fs.length ∧ es.length + fs.length ≤ limit ∧
      fs.length ≤ limit - es.length ∧ es.length + fs.length ≤ DenseMinimum.endIndex) ∧
    ∃ ns raw, Slice H c w ns raw ∧ ns.sum = limit ∧
      seen (DenseLaneBounds.envelope m jobs v e H).log =
        seen (DenseCallerCharge.billed H c w (initialLog jobs v e H) raw) ∧
      ∃ T : Finset Cell, (∀ cell, cell ∈ T ↔ demand H c t es u s cell) ∧
        seen es ⊆ T ∧ T ⊆ seen (raw ++ suffix H (key c w)) ∧
        (T \ seen es).card ≤ limit - es.length + fee (suffix H (key c w)) raw := by
  intro limit
  obtain ⟨ks,ys,x,len,eq,greatest⟩ := endpoint all
  have safe := (PollEnvelope.safe_end path (DenseLocks.start _ _)).1
  refine ⟨(PollEnvelope.outstanding x.wide safe).2,
    fun _ _ _ _ tail => PollEnvelope.remaining x.wide all path tail,ks,ys,x,len,eq,?_⟩
  obtain ⟨T,iffT,paid,sub,size⟩ := future_card x greatest path
  rw [len] at size
  exact ⟨T,iffT,paid,sub,size⟩

/-! ## Deriving the actual debit from the registered transitions -/

variable {r : Recipe}

def launch (r : Recipe) (H : Oracle) :=
  DenseQueryCall.launch (r.fields.jobs 6)
    (DenseOutside.run (r.fields.jobs 6) (DenseSavedCall.source r.fields.jobs r.fields.base H)
      r.fields.extra H).value

def priorLog (r : Recipe) (H : Oracle) :=
  initialLog r.fields.jobs r.fields.base r.fields.extra H

def longest (m : Nat) (r : Recipe) (H : Oracle) :=
  max (countsAt (priority 0) m r.fields.jobs r.fields.base r.fields.extra H).sum
    (countsAt (priority 1) m r.fields.jobs r.fields.base r.fields.extra H).sum

/-- The outside transition suffices, so fifth-job acceptance, a
submitted proof and even an issued packet are unnecessary. Conversely
a real issued packet supplies the transition for its own input. -/
theorem issued {pol : DenseContest.Policy} {pkt : DenseSqueeze.Packet}
    (ok : DenseAnswerCut.issued
      (DenseIssuedRun.run r.fields.jobs pol r.fields.base r.fields.extra H).value = some pkt) :
    ∃ a, launch r H = some a := by
  obtain ⟨_,_,_,success⟩ := DenseIssuedRun.necessary ok
  obtain ⟨bs,fs⟩ := DenseSavedCall.produced success
  exact ⟨_,DenseQueryCall.launched bs fs success.outside⟩

theorem remaining_from_launch (top : Masks.TopOK r.fields.base.tops = true)
    (space : 192 ≤ m+10) (hit : launch r H = some a)
    (path : Path H (spec a) t (spec a).initial ops es u s)
    (tail : Path H (spec a) u s more fs d z) :
    fee fs es = fs.length ∧ es.length + fs.length ≤ longest m r H ∧
    fs.length ≤ longest m r H - es.length ∧ es.length + fs.length ≤ DenseMinimum.endIndex := by
  obtain ⟨_,all⟩ := DenseLaneBounds.modeled r.top top space H (jobs := r.fields.jobs)
    (e := r.fields.extra) (seed := a) hit
  exact PollEnvelope.remaining (c := spec a) (by decide : 16 < 21) all path tail

/-- The converse direction for a closed segment preserves the original
read order, including silent commands. -/
theorem of_segment {signals : List DenseDriver.Signal} {rows : List Observation}
    (seg : DenseCaller.Segment H c 4 t s signals rows es u z) :
    (∃ ops, Path H c t s ops es u z) ∧ DenseDriver.close c z = true := by
  induction seg with
  | done closed => exact ⟨⟨[],.stop⟩,closed⟩
  | more go _ ih =>
    obtain ⟨⟨_,tail⟩,closed⟩ := ih
    exact ⟨⟨_,.step go tail⟩,closed⟩

theorem reached_count (S : Source) (top : Masks.TopOK r.fields.base.tops = true)
    (space : 192 ≤ m+10) (hit : launch r H = some a) :
    ∃ t ops es u z, Path H (spec a) t (spec a).initial ops es u z ∧
      DenseDriver.close (spec a) z = true ∧
      es.length = (countsAt S m r.fields.jobs r.fields.base r.fields.extra H).sum := by
  obtain ⟨_,_,_,_,_,_,runs⟩ := DenseCausalSchedule.all_tables m r.fields.jobs r.fields.base
    r.fields.extra r.top top space H hit
  obtain ⟨_,_,_,ys,_,q,walk,_,_,_,account,_,joined,_⟩ := runs S
  obtain ⟨⟨ops,path⟩,closed⟩ := of_segment (DenseParallelFifth.segment walk)
  have counts : countsAt S m r.fields.jobs r.fields.base r.fields.extra H =
      q.lanes.map Lane.count := by
    rewrite [countsAt,joined]
    rfl
  exact ⟨_,ops,ys,_,q,path,closed,by rw [counts]; exact account.count⟩

/-- The ceiling is optimal over all legal worker paths for this
launch. It need not be attainable from a particular interrupted pool. -/
theorem sharp (top : Masks.TopOK r.fields.base.tops = true)
    (space : 192 ≤ m+10) (hit : launch r H = some a) (N : Nat) :
    longest m r H ≤ N ↔
      ∀ t ops es u z, Path H (spec a) t (spec a).initial ops es u z → es.length ≤ N := by
  constructor
  · intro bound t ops es u z path
    have le := (remaining_from_launch top space hit path (.stop : Path H (spec a) u z [] [] u z)).2.1
    exact (show es.length ≤ longest m r H from le).trans bound
  · intro bound
    have each (S : Source) : (countsAt S m r.fields.jobs r.fields.base r.fields.extra H).sum ≤ N := by
      obtain ⟨_,_,_,_,_,path,_,eq⟩ := reached_count S top space hit
      exact eq.symm.le.trans (bound _ _ _ _ _ path)
    exact max_le (each (priority 0)) (each (priority 1))

/-- Bind the ordered offer itself using the prior public run, before
using any comparison of sets. In particular, this equation is not
inferred from equality of the counted words. -/
theorem offer_order (g : Registry) (top : Masks.TopOK r.fields.base.tops = true)
    (space : 192 ≤ m+10) (hit : launch r H = some a) :
    ∃ n ks ys, Slice H (spec a) n ks ys ∧
      (offer g m r H).log = priorLog r H ++ ys ∧
      (registered g m r H).log = (offer g m r H).log ++ suffix H (key (spec a) n) := by
  let S := g.source r.fields.scheduler
  obtain ⟨_,_,_,n,_,_,runs⟩ := DenseCausalSchedule.all_tables m r.fields.jobs r.fields.base
    r.fields.extra r.top top space H hit
  obtain ⟨_,_,_,ys,_,q,walk,_,best,_,_,_,joined,order⟩ := runs S
  have x := DenseLaneBounds.from_segment (c := spec a) (by decide : 16 < 21)
    (DenseParallelFifth.segment walk)
  rw [best] at x
  have old : (offer g m r H).log = priorLog r H ++ ys := by
    rewrite [(DenseCallerCharge.Admission.offer_extension g m r H).1]
    change (DenseBatchPosting.publicRun m r.fields.jobs r.fields.base r.fields.extra
      (DenseCausalSchedule.selector S) H).log = _
    rewrite [joined]
    rfl
  refine ⟨n,_,ys,x,old,?_⟩
  rw [old]
  exact order

/-- An ordered projection, including repeats, for the exact class of
addresses used by the registered first-offer accounting. -/
theorem no_eight (account : DenseBill.Account H c ns es) : DenseEightKeys.keys es = [] := by
  have empty : DenseEightLog.keep es = [] := by
    cases eq : DenseEightLog.keep es with
    | nil => rfl
    | cons op tail =>
      have mem : op ∈ DenseEightLog.keep es := by rw [eq]; exact List.mem_cons_self
      unfold DenseEightLog.keep at mem
      obtain ⟨inside,eight⟩ := List.mem_filter.mp mem
      obtain ⟨_,_,_,_,_,_,_,rfl⟩ := account.entry op inside
      simp [DenseBill.probe,DenseDriver.partialKey,DenseDispatch.key] at eight
  rw [DenseEightKeys.keys,empty,List.map_nil]

theorem ordered_projection (g : Registry) (top : Masks.TopOK r.fields.base.tops = true)
    (space : 192 ≤ m+10) (hit : launch r H = some a)
    (path : Path H (spec a) t (spec a).initial ops es u s)
    (tail : Path H (spec a) u s more fs d z) :
    DenseEightKeys.keys (priorLog r H ++ (es ++ fs)) =
      DenseEightKeys.keys (offer g m r H).log ∧
    (DenseDriver.close (spec a) z = true →
      DenseEightKeys.keys (DenseCallerCharge.billed H (spec a) z.best (priorLog r H) (es ++ fs)) =
        DenseEightKeys.keys (registered g m r H).log) := by
  obtain ⟨w,_,ys,x,old,saved⟩ := offer_order g top space hit
  have whole := PollEnvelope.append path tail
  have eq : DenseEightKeys.keys (priorLog r H ++ (es ++ fs)) =
      DenseEightKeys.keys (offer g m r H).log := by
    rw [old,DenseFirstPopulation.keys_append,DenseFirstPopulation.keys_append (priorLog r H) ys,
      no_eight (PollEnvelope.paid whole),no_eight x.account]
  refine ⟨eq,?_⟩
  intro done
  obtain ⟨_,seg⟩ := PollEnvelope.closed_segment whole done
  have win := DenseMinimum.unique (DenseLaneBounds.from_segment x.wide seg).best x.best
  rw [DenseCallerCharge.billed,← List.append_assoc,win,saved,DenseFirstPopulation.keys_append,eq,
    DenseFirstPopulation.keys_append (offer g m r H).log]

theorem fee_split (family old tail : Log) (sub : seen (old ++ tail) ⊆ seen family) :
    fee family old = fee tail old + fee family (old ++ tail) := by
  have eq : seen (tail ++ family) \ seen old = seen family \ seen old := by
    rw [DenseExposure.append]
    rw [DenseExposure.append] at sub
    have inside : seen tail ⊆ seen family := fun _ h => sub (Finset.mem_union.mpr (.inr h))
    rw [Finset.union_eq_right.mpr inside]
  rw [← DenseCallerCharge.add_fee,fee_eq,fee_eq,eq]

/-- Charge the common suffix once at its exact fee, and only the
excess of the losing lane after that. The new numerical ceiling is
a consequence for launched recipes, never a changed runtime limit. -/
theorem union_charge (g : Registry) (top : Masks.TopOK r.fields.base.tops = true)
    (space : 192 ≤ m+10) (hit : launch r H = some a) (short : Short H)
    (all : ∀ S : Source, Modeled H m r.fields.jobs r.fields.base r.fields.extra (spec a) w S) :
    let old := (offer g m r H).log
    let saved := (registered g m r H).log
    let family := (cover m r H).log
    let post := suffix H (key (spec a) w)
    saved = old ++ post ∧ fee family old = fee post old + fee family saved ∧
    fee post old ≤ 255 ∧ fee family saved ≤ laneWindow ∧ fee family old ≤ 703922431 := by
  intro old saved family post
  obtain ⟨_,raw,x,_,eq,_⟩ := endpoint all
  obtain ⟨b,_,ys,y,before,after⟩ := offer_order g top space hit
  have agree := DenseMinimum.unique y.best x.best
  subst b
  have order : saved = old ++ post := after
  have sub : seen saved ⊆ seen family :=
    (DenseLaneBounds.envelope_covers all (all (g.source r.fields.scheduler)).1).2.2
  have splitFee : fee family old = fee post old + fee family saved := by
    rw [order] at sub ⊢
    exact fee_split family old post sub
  have credit : fee post old ≤ 255 := by
    have inc : seen ys ⊆ seen old := by
      unfold old
      rw [before,DenseExposure.append]
      exact Finset.subset_union_right
    have bound := suffix_cost y (hit_winner (hits_of_short short a) y)
    apply (DenseCallerCharge.Admission.larger_prior post ys old inc).trans
    unfold post
    apply bound.trans
    split <;> decide
  have cap : fee family saved ≤ laneWindow := by
    have same : seen family = seen (DenseCallerCharge.billed H (spec a) w (priorLog r H) raw) := eq
    rw [fee_eq,same,← fee_eq]
    exact DenseSpill.compare_segment short x (priorLog r H) (all (g.source r.fields.scheduler)).1
  refine ⟨order,splitFee,credit,cap,?_⟩
  rw [DenseSpill.Window.constants.1] at cap
  omega

/-- The raw union never alters the number of eight-word-key exposures
in the registered set. This is a projection of sets, not a statement
about instruction order. -/
theorem unchanged_eight (all : ∀ S : Source, Modeled H m jobs v e c w S)
    (S : Source) (cell : Cell) (eight : cell.1.length = 8) :
    cell ∈ seen (DenseLaneBounds.envelope m jobs v e H).log ↔
      cell ∈ seen (DenseCausalSchedule.run S m jobs v e H).log := by
  obtain ⟨_,_,x,_,eq,_⟩ := endpoint all
  obtain ⟨_,y,order⟩ := (all S).1
  rw [eq,order]
  exact DenseCallerCharge.eight_unchanged x y _ eight

/-- The debit for all launched variants and the existing mixed tail
of the registered frame, including a tail that stops early. -/
theorem launched_debit (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (top : Masks.TopOK r.fields.base.tops = true)
    (space : 192 ≤ m+10) (hit : launch r H = some a) (short : Short H) :
    fee (expanded g p n r H).log (offer g m r H).log ≤ 703922431 + n * 8 := by
  obtain ⟨_,all⟩ := DenseLaneBounds.modeled r.top top space H (jobs := r.fields.jobs)
    (e := r.fields.extra) (seed := a) hit
  have cap := (union_charge g top space hit short all).2.2.2.2
  have inc : seen (registered g m r H).log ⊆ seen (cover m r H).log :=
    (DenseLaneBounds.envelope_covers all (all (g.source r.fields.scheduler)).1).2.2
  rw [DenseCallerCharge.Admission.expanded_log]
  exact DenseCallerCharge.Admission.nested_limit _ _ _ _ _ _ inc cap
    (DenseCallerCharge.after_limit _ _ _ _ _)

/-! ## One finite set for every continuation and every next-request menu -/

theorem charged_cut (top : Masks.TopOK r.fields.base.tops = true)
    (space : 192 ≤ m+10) (hit : launch r H = some a)
    (path : Path H (spec a) t (spec a).initial ops es u s) {cell : Cell}
    (mem : cell ∈ seen (priorLog r H) ∨ demand H (spec a) t es u s cell) :
    cell ∈ seen (cover m r H).log := by
  obtain ⟨_,all⟩ := DenseLaneBounds.modeled r.top top space H (jobs := r.fields.jobs)
    (e := r.fields.extra) (seed := a) hit
  obtain ⟨_,_,x,_,eq,greatest⟩ := endpoint all
  unfold cover
  rw [eq,DenseCallerCharge.billed,DenseExposure.append]
  rcases mem with old | future
  · exact Finset.mem_union.mpr (.inl old)
  · exact Finset.mem_union.mpr (.inr (demand_sub x greatest path future))

theorem window_cut (top : Masks.TopOK r.fields.base.tops = true)
    (space : 192 ≤ m+10) (hit : launch r H = some a)
    (path : Path H (spec a) t (spec a).initial ops es u s) (hits : twoHits H (spec a)) :
    s.pending.length ≤ 2 ∧ longest m r H ≤ 2 * laneWindow ∧
    (∀ more fs d z, Path H (spec a) u s more fs d z →
      fee fs es = fs.length ∧ fs.length ≤ longest m r H - es.length ∧
      es.length + fs.length ≤ 2 * laneWindow) ∧
    ∃ (w : Nat) (T : Finset Cell), (∀ cell, cell ∈ T ↔ demand H (spec a) t es u s cell) ∧
      seen es ⊆ T ∧
      T ⊆ DenseSpill.probes a ∪ seen (suffix H (key (spec a) w)) ∧
      (T \ seen es).card ≤ longest m r H - es.length + 255 ∧
      (∀ more fs d z, Path H (spec a) u s more fs d z →
        DenseDriver.close (spec a) z = true → z.best = w) ∧
      ∃ lst : List Ask, lst.length ≤ 2 ∧
        (∀ G : Oracle, DenseExposure.Same H G (seen es) →
          ∀ q, q ∈ lst ↔ Next G (spec a) t es q) ∧
        fee (lst.map (observe H (spec a))) es ≤ 8 ∧
        seen (lst.map (observe H (spec a))) ⊆ T := by
  obtain ⟨w,all⟩ := DenseLaneBounds.modeled r.top top space H (jobs := r.fields.jobs)
    (e := r.fields.extra) (seed := a) hit
  obtain ⟨pend,remain,ns,raw,x,len,_,T,exactSet,old,sub,bound⟩ := open_cut all path
  have cap : longest m r H ≤ 2 * laneWindow := len.symm.le.trans (sum_window hits x)
  refine ⟨pend,cap,?_,w,T,exactSet,old,?_,?_,?_,?_⟩
  · intro more fs d z tail
    have b := remain more fs d z tail
    exact ⟨b.1,b.2.2.1,b.2.1.trans cap⟩
  · rw [DenseExposure.append] at sub
    intro cell hx
    rcases Finset.mem_union.mp (sub hx) with probe | post
    · exact Finset.mem_union.mpr (.inl (seed_window hits x probe))
    · exact Finset.mem_union.mpr (.inr post)
  · have pay := suffix_cost x (hit_winner hits x)
    have small : fee (suffix H (key (spec a) w)) raw ≤ 255 := by
      apply pay.trans
      split <;> decide
    exact bound.trans (Nat.add_le_add_left small _)
  · intro more fs d z tail done
    obtain ⟨_,seg⟩ := PollEnvelope.closed_segment (PollEnvelope.append path tail) done
    exact DenseMinimum.unique (DenseLaneBounds.from_segment x.wide seg).best x.best
  · obtain ⟨lst,len',stable,cost,mem⟩ := PollEnvelope.frontier x.wide path
    exact ⟨lst,len',stable,cost,fun cell h =>
      (exactSet cell).mpr (immediate ((mem cell).mp h) u s)⟩

/-- Batch.physical requires a completed mathematical segment. Taking
the exact prefix returns the original ordered bill including pending
issues. Neither the fabricated tail nor an immediate menu is reported
as a physical observation. -/
theorem prefix_batch (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    {book : DenseFirstCoverage.Plan U} (listed : r ∈ menu book)
    (top : Masks.TopOK r.fields.base.tops = true) (hit : launch r H = some a)
    (path : Path H (spec a) t (spec a).initial ops es u s) :
    Batch g p n book H (priorLog r H ++ es) 0 := by
  have wide : 16 < (spec a).bits := by change 16 < 21; decide
  obtain ⟨_,rest,_,q,_,seg⟩ := PollEnvelope.extend_path wide path
  have full : Batch g p n book H (priorLog r H ++
      ((es ++ rest) ++ suffix H (key (spec a) q.best))) 0 :=
    .physical r listed top a hit seg
  rw [List.append_assoc es,← List.append_assoc (priorLog r H) es] at full
  have cut := Batch.take (priorLog r H ++ es).length full
  rw [List.take_left] at cut
  exact cut

/-- A set that combines different continuation histories need not be
an ordered Batch. Every cell is nevertheless inside the existing
outer menu even on rare tables. -/
theorem menu_cut (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    {book : DenseFirstCoverage.Plan U} (listed : r ∈ menu book)
    (top : Masks.TopOK r.fields.base.tops = true) (space : 192 ≤ m+10)
    (hit : launch r H = some a) (path : Path H (spec a) t (spec a).initial ops es u s)
    (B : Finset Cell)
    (mem : ∀ cell ∈ B, cell ∈ seen (priorLog r H) ∨ demand H (spec a) t es u s cell) :
    B ⊆ seen (outer g p n book H).log ∧
      (B \ seen (base g m book H).log).card ≤
        fee (outer g p n book H).log (base g m book H).log := by
  have outerInc := DenseCallerCharge.Admission.included
    (expanded g p n) listed H
  have inner := (DenseCallerCharge.Admission.expanded_parts g p n r H).1
  have sub : B ⊆ seen (outer g p n book H).log :=
    fun cell h => outerInc (inner (charged_cut top space hit path (mem cell h)))
  refine ⟨sub,?_⟩
  rw [fee_eq]
  exact Finset.card_le_card (fun _ h =>
    Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩)

/-- Any number of listed cuts, possibly chosen adaptively at the
same table. No disjointness of callers, tickets or seeds is required. -/
theorem pooled_cuts (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (book : DenseFirstCoverage.Plan U) (space : 192 ≤ m+10) (short : Short H)
    (B : Finset Cell)
    (mem : ∀ cell ∈ B, ∃ r ∈ menu book, Masks.TopOK r.fields.base.tops = true ∧
      ∃ a t ops es u s, launch r H = some a ∧
        Path H (spec a) t (spec a).initial ops es u s ∧
        (cell ∈ seen (priorLog r H) ∨ demand H (spec a) t es u s cell)) :
    (B \ seen (base g m book H).log).card ≤ DenseSpill.threshold book n := by
  have sub : B ⊆ seen (outer g p n book H).log := by
    intro cell hx
    obtain ⟨q,listed,top,_,_,_,_,_,_,hit,path,atCell⟩ := mem cell hx
    have inc := DenseCallerCharge.Admission.included (expanded g p n) listed H
    exact inc ((DenseCallerCharge.Admission.expanded_parts g p n q H).1
      (charged_cut top space hit path atCell))
  have pay := DenseSpill.aggregate g p n book short
  rw [fee_eq] at pay
  refine Nat.le_trans (Finset.card_le_card ?_) pay
  intro cell h
  exact Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩

/-! ## One paid event in the original experiment -/

/-- The first alternative can be witnessed by a stopped continuation.
The second tests the whole support against the joined key, even for a
different legal interleaving at the prefix. The third permits *one set*
of cells drawn from arbitrarily many continuations of the same launch.
No issued packet, observed outcome or particular selector is required. -/
def pollAlarm (g : Registry) (m : Nat) (H : Oracle) :=
  ∃ r : Recipe, Masks.TopOK r.fields.base.tops = true ∧
    ∃ a t ops es u s, launch r H = some a ∧ Path H (spec a) t (spec a).initial ops es u s ∧
    ((∃ more fs d z, Path H (spec a) u s more fs d z ∧
        (2 * laneWindow < es.length + fs.length ∨
          ¬ seen (es ++ fs) ⊆ DenseSpill.probes a)) ∨
     (∃ more fs d z, Path H (spec a) u s more fs d z ∧ DenseDriver.close (spec a) z = true ∧
        ∃ cell, demand H (spec a) t es u s cell ∧
          cell ∉ DenseSpill.probes a ∪ seen (suffix H (key (spec a) z.best))) ∨
     (∃ B : Finset Cell,
        (∀ cell ∈ B, cell ∈ seen (priorLog r H) ∨ demand H (spec a) t es u s cell) ∧
        703922431 < (B \ seen (offer g m r H).log).card))

theorem poll_sub (g : Registry) (space : 192 ≤ m+10) (table : Blocks.Table m)
    (alarm : pollAlarm g m (DenseDomain.oracle table)) : table ∈ rare m := by
  by_contra off
  let H := DenseDomain.oracle table
  have short : Short H := DenseSpill.Window.outside off
  obtain ⟨r,top,a,t,ops,es,u,s,hit,path,bad⟩ := alarm
  have hits := hits_of_short short a
  obtain ⟨_,_,remain,w,T,iffT,_,inc,_,winnerEq,_⟩ := window_cut top space hit path hits
  rcases bad with ⟨more,fs,d,z,tail,over⟩ | ⟨more,fs,d,z,tail,done,cell,h,miss⟩ | ⟨B,mem,big⟩
  · rcases over with large | miss
    · exact Nat.not_lt_of_ge (remain more fs d z tail).2.2 large
    · obtain ⟨_,_,_,_,_,seg⟩ := PollEnvelope.extend_path (c := spec a)
        (by decide : 16 < 21) (PollEnvelope.append path tail)
      have block := DenseLaneBounds.from_segment (c := spec a) (by decide : 16 < 21) seg
      have sub := DenseSpill.probe_sub short block
      rw [DenseExposure.append] at sub
      exact miss (fun _ hx => sub (Finset.mem_union.mpr (.inl hx)))
  · rw [winnerEq more fs d z tail done] at miss
    exact miss (inc ((iffT cell).mpr h))
  · obtain ⟨_,all⟩ := DenseLaneBounds.modeled r.top top space H (jobs := r.fields.jobs)
      (e := r.fields.extra) (seed := a) hit
    have bound := (union_charge g top space hit short all).2.2.2.2
    rw [fee_eq] at bound
    refine Nat.not_lt_of_ge (Nat.le_trans (Finset.card_le_card ?_) bound) big
    intro cell hx
    obtain ⟨h,no⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨charged_cut top space hit path (mem cell h),no⟩

open DenseFirstJoint (Population sample chance)
open DenseFirstCoverage (History anyClear anyMiss anyOther assigned listed dispatch_mem mem_unassigned)
open DenseFirstAdmission (JobTable)
open GuestPublication (Command)
attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite

/-- A joint alarm on the exact original table. In particular, no
multiplication by the number of interrupted histories is involved. -/
def alarms (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (book : DenseFirstCoverage.Plan U) (table : Blocks.Table m) :=
  table ∈ spill g p n book (overflow (DenseSpill.threshold book n)) ∨
  overrun g p n book (DenseSpill.threshold book n) table ∨
  DenseSpill.physicalAlarm g m (DenseDomain.oracle table) ∨
  pollAlarm g m (DenseDomain.oracle table)

theorem simultaneous (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    (book : DenseFirstCoverage.Plan U) (space : 192 ≤ m+10)
    (small : (DenseFirstCoverage.entries book).length ≤ 2916) :
    let xs := DenseFirstCoverage.declared (compile g) book
    let paid := DenseFirstChronology.combined m xs ∪ rare m
    (∀ table, table ∈ DenseFirstChronology.combined m xs ∨ alarms g p n book table →
      table ∈ paid) ∧
    chance (fun x : Population m => sample x ∈ paid) ≤
      (DenseFirstJoint.units xs.length : ℚ) / 2^209 := by
  intro xs paid
  obtain ⟨incl,price⟩ := DenseSpill.simultaneous g p n book space small
  refine ⟨?_,price⟩
  intro table h
  rcases h with old | h
  · exact incl table (.inl old)
  rcases h with extra | beyond | physical | poll
  · exact incl table (.inr (.inl extra))
  · exact incl table (.inr (.inr (.inl beyond)))
  · exact incl table (.inr (.inr (.inr physical)))
  · exact Finset.mem_union.mpr (.inr (poll_sub g space table poll))

/-- Isolate first-work cases on this same enlarged paid set. A
registered slot with no representative and an unsupported label
are retained on their original execution, without conditioning. -/
theorem first_cases (g : Registry) (book : DenseFirstCoverage.Plan U) (h : History m A)
    (x : Population m) (fired : anyClear (compile g) h x)
    (miss : ¬ anyMiss (compile g) book h x) (other : ¬ anyOther (compile g) book h x) :
    sample x ∈ DenseFirstChronology.combined m (DenseFirstCoverage.declared (compile g) book) := by
  let prog := compile g
  let xs := DenseFirstCoverage.declared prog book
  obtain ⟨a,ha,i,r,w,t,clear,_⟩ := fired
  have rep : DenseFirstCoverage.seen xs x (DenseFirstCoverage.actual prog i) := by
    by_contra absent
    have no : assigned book a = false := by
      cases eq : assigned book a with
      | false => rfl
      | true => exact (absent (listed (dispatch_mem prog book w eq) m
          (DenseDomain.oracle (sample x)))).elim
    exact miss ⟨a,(mem_unassigned ..).mpr ⟨ha,no⟩,i,r,w,t,clear,absent⟩
  apply DenseFirstCoverage.charge xs x (a := DenseFirstCoverage.actual prog i) (r := r) clear rep
  by_contra tag
  exact other ⟨a,ha,i,r,w,t,clear,rep,tag⟩

/-- One invocation of simultaneous supplies the entire numerical
term. The old spill and the new support alarm are not priced apart. -/
theorem preflight {qs : List (Command U)} {scope : Nat} {table : JobTable}
    (ok : DenseFirstAdmission.preflight qs scope table = true) (space : 192 ≤ m+10)
    (g : Registry) (p : DenseMix.Policy m) (n : Nat) (h : History m A) :
    let prog := compile g
    let book := DenseFirstAdmission.plan qs scope (DenseFirstAdmission.register table)
    let xs := DenseFirstCoverage.declared prog book
    let paid := DenseFirstChronology.combined m xs ∪ rare m
    let left := fun x => sample x ∉ paid ∧ anyMiss prog book h x
    let other := fun x => sample x ∉ paid ∧ ¬anyMiss prog book h x ∧ anyOther prog book h x
    chance (fun x => DenseCausalSchedule.Budget.anywhere h x ∨ alarms g p n book (sample x)) ≤
      chance left + chance other +
        (DenseFirstJoint.units (DenseFirstAdmission.volume qs scope
          (DenseFirstAdmission.register table)) : ℚ) / 2^209 := by
  intro prog book xs paid left other
  have len : xs.length = DenseFirstAdmission.volume qs scope (DenseFirstAdmission.register table) :=
    DenseFirstAdmission.declared_count prog qs scope (DenseFirstAdmission.register table)
  have small : (DenseFirstCoverage.entries book).length ≤ 2916 :=
    DenseFirstAdmission.preflight_bound ok
  obtain ⟨inc,price⟩ := simultaneous g p n book space small
  rw [← len,DenseCausalSchedule.Budget.anywhere_eq prog h]
  let event := fun x => anyClear prog h x ∨ alarms g p n book (sample x)
  have splitAll (x : Population m) (ev : event x) :
      (left x ∨ other x) ∨ sample x ∈ paid := by
    by_cases inside : sample x ∈ paid
    · exact .inr inside
    rcases ev with clear | alarm
    · by_cases miss : anyMiss prog book h x
      · exact .inl (.inl ⟨inside,miss⟩)
      by_cases wrong : anyOther prog book h x
      · exact .inl (.inr ⟨inside,miss,wrong⟩)
      exact .inr (inc _ (.inl (first_cases g book h x clear miss wrong)))
    · exact .inr (inc _ (.inr alarm))
  exact (DenseCallerCharge.Admission.subadd event (fun x => left x ∨ other x)
    (fun x => sample x ∈ paid) splitAll).trans
      (add_le_add (DenseCallerCharge.Admission.subadd _ left other (fun _ h => h)) price)

/-! ## Physical reader. Recover the actual state at the cut. -/

section
variable {js : List Job} {j : Job} {pre os : List Observation} {stop : State}
  {capture : DenseRegisteredPrior.Capture} {fold : DenseWhir.Fold} {pol : DenseContest.Policy}

theorem active_state {fromState : State} {tail : List Job}
    (pos : js[4]? = some j) (rest : fromState.rest = j :: tail)
    (active : fromState.status = .active s) (id : fromState.sid = 4)
    (steps : (DenseParallelFifth.rows ops).foldlM DenseWorkers.advance fromState = some stop) :
    ∃ z, stop.status = .active z ∧ stop.sid = 4 ∧
      Path concrete (input j) fromState.tick s ops (bill js ops) stop.tick z := by
  induction ops generalizing fromState s with
  | nil =>
    change some fromState = some stop at steps
    cases Option.some.inj steps
    exact ⟨s,active,id,.stop⟩
  | cons o body ih =>
    change (.work o :: DenseParallelFifth.rows body).foldlM DenseWorkers.advance fromState =
      some stop at steps
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
    obtain ⟨q,one,later⟩ := steps
    simp only [DenseWorkers.advance,rest,active,id,Bind.bind,pure,Option.bind_eq_some_iff] at one
    obtain ⟨p,mv,eq⟩ := one
    have fields : q.rest = j::tail ∧ q.status = .active p ∧ q.sid = 4 ∧
        q.tick = fromState.tick+1 := by
      cases o <;> cases eq <;> exact ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨qr,qa,qi,qt⟩ := fields
    obtain ⟨z,last,sid,path⟩ := ih qr qa qi later
    obtain ⟨plan,go,out⟩ := DenseDispatch.reconstruct mv
    have peq : (plan.action.run concrete).pool = p := congrArg DenseDispatch.Update.pool out
    rw [qt,← peq] at path
    have step := Path.step go path
    have op : (plan.action.run concrete).op = o := congrArg DenseDispatch.Update.op out
    have cost : PollEnvelope.reads concrete (input j) fromState.tick s plan =
        DenseControl.bill js (.work o) :=
      DenseControl.charged pos mv go ⟨fromState.tick,4,.live (input j) s⟩
    rw [op,cost] at step
    exact ⟨z,last,sid,step⟩

/-- No matches check or completion is needed. The existential pool is
the one actually returned by advance, including its pending packets. -/
theorem reader_cut (pos : js[4]? = some j) (bits : j.key.bits = 21)
    (steps : (pre ++ .start 4 :: DenseParallelFifth.rows ops).foldlM DenseWorkers.advance
      ({rest := js} : State) = some stop) :
    let obs := pre ++ .start 4 :: DenseParallelFifth.rows ops
    ∃ z, stop.status = .active z ∧ stop.sid = 4 ∧
      Path concrete (input j) (PollEnvelope.startAt js) (input j).initial ops
        (bill js ops) stop.tick z ∧
      DenseWorkers.live stop = z.pending ∧ z.pending.length ≤ 2 ∧
      (∀ i, z.count i = obs.countP (DenseWorkers.issuedBy 4 i)) ∧
      ∃ finished : Observed.Pending,
        finished.map Prod.fst = obs.flatMap DenseWorkers.finishedAt ∧
        (DenseWorkers.tickets 0 obs).Perm (finished ++ z.pending) ∧
        (obs.flatMap DenseWorkers.finishedAt ++ z.pending.map Prod.fst).Nodup ∧
        stop.issued = finished.length + z.pending.length := by
  intro obs
  obtain ⟨clock,balance,_⟩ := PollEnvelope.interrupted pos bits steps
  have count := DenseWorkers.tally_start steps 4
  simp only [List.foldlM_append,List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
  obtain ⟨b,early,q,start,body⟩ := steps
  obtain ⟨idle,id⟩ := DenseFifthDelivery.start_state start
  have info := DenseWorkers.run early
  have time : b.tick = pre.length := info.tick.trans (Nat.zero_add _)
  have rest : b.rest = js.drop 4 := by rw [← id]; exact info.jobs js rfl
  cases eq : b.rest with
  | nil => simp [DenseWorkers.advance,eq] at start
  | cons j' tail =>
    have same : js[4]? = some j' := by
      have hd : b.rest[0]? = some j' := by rw [eq]; rfl
      rw [rest,List.getElem?_drop,Nat.add_zero] at hd
      exact hd
    have jEq := Option.some.inj (same.symm.trans pos)
    subst j'
    have boot : q.rest = j::tail ∧ q.status = .active j.initial ∧ q.sid = 4 ∧
        q.tick = PollEnvelope.startAt js := by
      simp only [DenseWorkers.advance,eq,idle,guard,Bind.bind,pure,Option.bind_eq_some_iff] at start
      obtain ⟨_,_,update⟩ := start
      cases update
      exact ⟨rfl,rfl,id,congrArg (fun n => n+1) (time.trans clock)⟩
    obtain ⟨qr,qa,qi,qt⟩ := boot
    obtain ⟨z,last,sid,path⟩ := active_state pos qr qa qi body
    rw [qt] at path
    have safe := (PollEnvelope.safe_end path (DenseLocks.start _ _)).1
    have wide : 16 < (input j).bits := by change 16 < j.key.bits; rw [bits]; decide
    have live : DenseWorkers.live stop = z.pending := by rw [DenseWorkers.live,last]
    rw [live] at balance
    refine ⟨z,last,sid,path,live,(PollEnvelope.outstanding wide safe).2,?_,balance⟩
    intro i
    have n := count i
    rewrite [DenseWorkers.tally,sid,last] at n
    exact n

/-- A ticket contains its own private probe value. This projection
does not make that value available to the scheduler at issue time. -/
def ticketRead (j : Job) (ticket : Nat × ProbePacket.Packet) : DenseDriver.Exposure :=
  .partialWord (key (input j) ticket.2.value) ticket.2.raw

theorem issued_order (pos : js[4]? = some j) (moves : DenseCausalSchedule.Moves j t s ops) :
    bill js ops =
      (DenseWorkers.tickets t (DenseParallelFifth.rows ops)).map (ticketRead j) := by
  induction ops generalizing t s with
  | nil => rfl
  | cons o body ih =>
    rw [DenseCausalSchedule.Moves] at moves
    obtain ⟨q,step,tail⟩ := moves
    change DenseControl.bill js (.work o) ++ bill js body =
      (DenseWorkers.posted t (.work o) ++
        DenseWorkers.tickets (t+1) (DenseParallelFifth.rows body)).map (ticketRead j)
    rw [List.map_append,ih tail]
    cases o with
    | probe k packet =>
      have id := (DenseWorkers.issued_at step).1
      rewrite [id,DenseControl.bill,pos]
      rfl
    | poll | complete | publish => rfl

/-- Restrict the global balance to exactly this launch. The first
equality is in issue order. Only the retirement partition uses Perm.
An outstanding entry is already included in the paid prefix, and
retirement does not require adding its low word to a future budget. -/
theorem ticket_cut (pos : js[4]? = some j)
    (steps : (pre ++ .start 4 :: DenseParallelFifth.rows ops).foldlM DenseWorkers.advance
      ({rest := js} : State) = some stop) :
    let body := DenseParallelFifth.rows ops
    let posted := DenseWorkers.tickets (PollEnvelope.startAt js) body
    let xs := bill js ops
    xs = posted.map (ticketRead j) ∧
    ∃ finished : Observed.Pending,
      finished.map Prod.fst = body.flatMap DenseWorkers.finishedAt ∧
      posted.Perm (finished ++ DenseWorkers.live stop) ∧
      xs.length = finished.length + (DenseWorkers.live stop).length ∧
      (∀ ticket ∈ DenseWorkers.live stop, slots (ticketRead j ticket) ⊆ seen xs) ∧
      ∃ b, pre.foldlM DenseWorkers.advance ({rest := js} : State) = some b ∧
        stop.issued = b.issued + xs.length := by
  intro body posted xs
  obtain ⟨clock,j',atJ,moves,_⟩ := DenseCausalSchedule.active_prefix steps
  have eq := Option.some.inj (atJ.symm.trans pos)
  subst j'
  have order : xs = posted.map (ticketRead j) := by
    rw [clock] at moves
    exact issued_order pos moves
  simp only [List.foldlM_append,Bind.bind,Option.bind_eq_some_iff] at steps
  obtain ⟨b,early,run⟩ := steps
  have start := run
  simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at start
  obtain ⟨q,first,_⟩ := start
  have idle : DenseWorkers.live b = [] := by
    rw [DenseWorkers.live,(DenseFifthDelivery.start_state first).1]
  have now : b.tick = pre.length := (DenseWorkers.run early).tick.trans (Nat.zero_add _)
  have ids : DenseWorkers.tickets b.tick (.start 4 :: body) = posted := by
    rewrite [now,clock]
    rfl
  have info := DenseWorkers.run run
  obtain ⟨finished,retired,bal⟩ := info.balance
  have issued := info.issued
  rw [ids,idle,List.append_nil] at bal
  rw [ids] at issued
  have size : xs.length = posted.length := by rw [order,List.length_map]
  refine ⟨order,finished,retired,bal,?_,?_,b,early,?_⟩
  · rw [size,bal.length_eq,List.length_append]
  · intro ticket live
    have mem : ticket ∈ posted := bal.mem_iff.mpr (List.mem_append_right _ live)
    apply PollEnvelope.seen_of_mem
    rw [order]
    exact List.mem_map_of_mem mem
  · rw [size,issued]

/-- The fourth response fixes exactly the seed consumed by the outside
launch. Derive it from the three ordinary answers and the ready record. -/
theorem launch_return {b : DenseBatchPosting.Setup} {receipt : DenseBatchPosting.Receipt}
    (ok : DenseBatchPosting.Returns b H receipt) :
    DenseQueryCall.launch b.job (DenseOutside.run b.job b.v b.e H).value =
      some (DenseBatchPosting.output b H receipt).2 := by
  have ready : (DenseLaunch.gkr b.job b.v b.e H).value.status = .ready receipt.l := ok.ready
  obtain ⟨bs,fs⟩ := DenseSavedCall.project (DenseProposal.issued ready ok.batch) ok.batch ok.fold
  exact DenseQueryCall.launched bs fs ok.outside

/-- Derive the launch input, as opposed to inferring it from the
worker length vector or from the final selected nonce. -/
theorem binding {session : DenseReceived.Session}
    (space : 192 ≤ m+10) (checked : DenseRegisteredPrior.Checked capture fold session js os stop)
    (link : capture.sourceOK r.fields.jobs pol r.fields.base = true)
    (extra : r.fields.extra = capture.e) (pos : js[4]? = some j) :
    Masks.TopOK r.fields.base.tops = true ∧
    ∃ a, launch r concrete = some a ∧ input j = spec a := by
  obtain ⟨view,tape,large⟩ := DenseRegisteredPrior.source_fields checked.verified link
  have top := checked.top
  have h := checked.verified
  rw [view] at top h
  rw [tape] at h
  obtain ⟨pkt,hit⟩ := (DenseRegisteredPrior.issued_iff (v := r.fields.base)
    (jobs := r.fields.jobs) (pol := pol) (e := capture.e) top r.top).mpr large
  obtain ⟨receipt,_,_,returns,arrival,atFour,_,_,_,_,_,slot,_⟩ :=
    DenseBatchPosting.receipt r.top top space hit (capture.tail r.fields.jobs pol r.fields.base)
      h checked.plan false (DenseCausalSchedule.selector (priority 0))
  rw [DenseBatchPosting.Slot,List.getElem?_map,pos,Option.map_some] at slot
  have seedEq := congrArg Prod.snd (Option.some.inj (atFour.symm.trans arrival.actual))
  have cfg := (Option.some.inj slot).trans (congrArg spec seedEq)
  refine ⟨top,_,?_,cfg⟩
  unfold launch
  rw [extra]
  exact launch_return returns

open DenseLaneBounds.Dense67a (Fields fieldsOK fields_iff firstDecision)
open PollEnvelope (recorded startAt)

/-- Only this previously unmeasured part of lane zero is needed for
the all-interleavings window in the dense67a case. One witness works,
without requiring that it be the first passing address. -/
def extraHit (j : Job) :=
  ∃ k, 1048576 ≤ k ∧ k < laneWindow ∧
    DenseSerial.passes concrete (input j) (addr 0 k) = true

theorem witness_iff (data : Measured js os j) (fields : Fields j) :
    twoHits concrete (input j) ↔ extraHit j := by
  obtain ⟨miss,_,pass,_⟩ := DenseLaneBounds.Dense67a.measured_results data fields
  constructor
  · intro both
    obtain ⟨k,lt,found⟩ := both 0 (by decide)
    refine ⟨k,?_,lt,found⟩
    by_contra! early
    rw [miss k early] at found
    contradiction
  · rintro ⟨k,_,lt,found⟩ i lane
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact ⟨k,lt,found⟩
    · exact ⟨977801,by rw [DenseSpill.Window.constants.1]; decide,pass⟩

/-- For the recorded run itself no new hash evaluation is necessary. -/
theorem measured_window (data : Measured js os j) (fields : Fields j) (cfg : input j = spec a) :
    (PollEnvelope.recorded js j os).length = 2026378 ∧
    seen (PollEnvelope.recorded js j os) ⊆ DenseSpill.probes a := by
  have x : Slice concrete (spec a) (winner j) j.lengths (PollEnvelope.recorded js j os) := by
    rw [← cfg]
    exact data.slice
  have small : ∀ i < 2, atLane j.lengths i ≤ laneWindow := by
    intro i hi
    rw [fields.counts,DenseSpill.Window.constants.1]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  refine ⟨x.account.count.trans (by rewrite [fields.counts]; rfl),?_⟩
  intro cell mem
  obtain ⟨i,lane,k,lt,eq⟩ := DenseLaneBounds.row_out x.account mem
  have width : (spec a).width = 2 := rfl
  rw [width] at lane eq
  exact Finset.mem_image.mpr ⟨(⟨i,lane⟩,⟨k,lt.trans_le (small i lane)⟩),
    Finset.mem_univ _,eq.symm⟩

/-- Reconstruct the fifth part of the accounting log for the measured
job, through the verifier. The prior part comes from the source. -/
def throughFile (r : Recipe) (js : List Job) (j : Job) (os : List Observation) :=
  DenseCallerCharge.billed concrete (input j) (winner j) (priorLog r concrete) (PollEnvelope.recorded js j os)

/-- This is a deterministic bound for the recorded job and all its
cuts. It requires neither a new lane-zero hit nor Short concrete.
It is separate from the worst-interleaving cost. -/
theorem measured_debit (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    {book : DenseFirstCoverage.Plan U} (listed : r ∈ menu book)
    (top : Masks.TopOK r.fields.base.tops = true) (space : 192 ≤ m+10)
    (hit : launch r concrete = some a) (cfg : input j = spec a)
    (data : Measured js os j) (fields : Fields j) (k : Nat) :
    let cut := (throughFile r js j os).take k
    Batch g p n book concrete cut 0 ∧
      fee cut (registered g m r concrete).log ≤ 65536 ∧
      fee cut (base g m book concrete).log ≤ fee cut (offer g m r concrete).log ∧
      fee cut (offer g m r concrete).log ≤ 65791 := by
  intro cut
  let actual := throughFile r js j os
  let old := (offer g m r concrete).log
  let saved := (registered g m r concrete).log
  let post := suffix concrete (key (input j) (winner j))
  have batch : Batch g p n book concrete actual 0 := by
    obtain ⟨z,path,closed,best,_⟩ := PollEnvelope.measured_path data
    obtain ⟨_,seg⟩ := PollEnvelope.closed_segment path closed
    unfold actual throughFile DenseCallerCharge.billed priorLog
    rewrite [← best,cfg]
    rw [cfg] at seg
    exact .physical r listed top a hit seg
  obtain ⟨w,_,ys,y,order,after⟩ := offer_order g top space hit
  rw [← cfg] at y after
  have same := DenseMinimum.unique y.best data.slice.best
  subst w
  have savedEq : saved = old ++ post := after
  have postCap : fee post old ≤ 255 := by
    have win : winner j ≠ sentinel := by
      rewrite [(DenseLaneBounds.Dense67a.measured_results data fields).2.2.2,sentinel]
      decide
    have sub : seen ys ⊆ seen old := by
      unfold old
      rw [order,DenseExposure.append]
      exact Finset.subset_union_right
    apply (DenseCallerCharge.Admission.larger_prior post ys old sub).trans
    apply (suffix_cost y win).trans
    split <;> decide
  have actualCap : fee actual saved ≤ 65536 := by
    have facts := DenseLaneBounds.Dense67a.deviations data fields y
    have fixed := facts.1
    have low := facts.2.1
    have zero : atLane j.lengths 0 = 1048576 := by rewrite [fields.counts]; rfl
    have one : atLane j.lengths 1 = 977802 := by rewrite [fields.counts]; rfl
    have target : saved = priorLog r concrete ++ (ys ++ post) := by
      unfold saved
      rewrite [after,order,List.append_assoc]
      rfl
    unfold actual throughFile DenseCallerCharge.billed
    rewrite [fee_eq,target]
    apply (DenseLaneBounds.lift_charge (priorLog r concrete) post data.slice y).trans
    unfold DenseLaneBounds.excess
    omega
  have sub : seen cut ⊆ seen actual :=
    PollEnvelope.seen_of_sub (es := actual.take k) (fs := actual)
      (fun _ h => List.mem_of_mem_take h)
  have paid : fee cut saved ≤ 65536 := (DenseCallerCharge.reduce_fee sub saved).trans actualCap
  refine ⟨Batch.take k batch,paid,DenseCallerCharge.Admission.larger_prior _ _ _
    (DenseCallerCharge.Admission.included (offer g m) listed concrete),?_⟩
  have inc : seen cut ⊆ seen (post ++ cut) := by
    rw [DenseExposure.append]
    exact Finset.subset_union_right
  apply (DenseCallerCharge.reduce_fee inc old).trans
  rw [DenseCallerCharge.add_fee,← savedEq]
  omega

def laneZero (m : Nat) (r : Recipe) (H : Oracle) :=
  atLane (countsAt (priority 0) m r.fields.jobs r.fields.base r.fields.extra H) 0

theorem measured_peak (data : Measured js os j) (fields : Fields j)
    (all : ∀ S : Source, Modeled concrete m r.fields.jobs r.fields.base r.fields.extra
      (input j) (winner j) S) :
    let n := laneZero m r concrete
    1048576 < n ∧ longest m r concrete = n + 977802 ∧
      (n ≤ laneWindow ↔ extraHit j) ∧
      (longest m r concrete ≤ 704899978 ↔ extraHit j) := by
  intro n
  let left := countsAt (priority 0) m r.fields.jobs r.fields.base r.fields.extra concrete
  let right := countsAt (priority 1) m r.fields.jobs r.fields.base r.fields.extra concrete
  obtain ⟨_,x,_⟩ := (all (priority 0)).1
  obtain ⟨_,y,_⟩ := (all (priority 1)).1
  obtain ⟨one,gt,_⟩ := DenseLaneBounds.Dense67a.first_excess data fields x
    (all (priority 0)).2
  have other := (DenseLaneBounds.Dense67a.deviations data fields y).1
  have full : DenseLaneBounds.Full concrete (input j) 0 n :=
    (all (priority 0)).2 0 (by decide) rfl
  have le : Within right left := ⟨DenseLaneBounds.full_upper y (by decide : 0 < 2) full,
    (other.trans one.symm).le⟩
  have peak : longest m r concrete = n + 977802 := by
    change max left.sum right.sum = n + 977802
    have size : right.sum ≤ left.sum := sum_mono y x le
    have len : left.length = 2 := x.len
    have fixed : atLane left 1 = 977802 := one
    rewrite [max_eq_left size,DenseLaneBounds.total_two len,fixed]
    rfl
  have strict : 1048576 < n := gt
  have test : n ≤ laneWindow ↔ extraHit j := by
    constructor
    · intro bound
      rcases full with exhausted | ⟨k,eq,pass⟩
      · rw [exhausted,DenseRank.constants.1,DenseSpill.Window.constants.1] at bound
        omega
      · exact ⟨k,by omega,by omega,pass⟩
    · intro later
      exact capped ((witness_iff data fields).mpr later) x (by decide : 0 < 2)
  refine ⟨strict,peak,test,?_⟩
  rw [← test,peak,DenseSpill.Window.constants.1]
  omega

/-- The missing concrete test is necessary as well as sufficient for
this all-path length bound. This makes no statement about the chance
of a hit in a deterministic hash trace. -/
theorem concrete_sharp (top : Masks.TopOK r.fields.base.tops = true)
    (space : 192 ≤ m+10) (hit : launch r concrete = some a) (cfg : input j = spec a)
    (data : Measured js os j) (fields : Fields j) :
    (∀ t ops es u z, Path concrete (input j) t (input j).initial ops es u z →
      es.length ≤ 704899978) ↔ extraHit j := by
  obtain ⟨w,all⟩ := DenseLaneBounds.modeled r.top top space concrete (jobs := r.fields.jobs)
    (e := r.fields.extra) (seed := a) hit
  rw [← cfg] at all
  obtain ⟨_,x,_⟩ := (all (priority 0)).1
  have win := DenseMinimum.unique x.best data.slice.best
  subst w
  have iff0 := (measured_peak (r := r) data fields all).2.2.2
  rw [cfg]
  exact (sharp top space hit 704899978).symm.trans iff0

/-- The exact worker set on an arbitrary registered policy can be
smaller than the priority-zero set. The known 983040 lower bound
allows a further credit without any hypothesis about the timing. -/
theorem measured_charge (g : Registry) (data : Measured js os j) (fields : Fields j)
    (all : ∀ S : Source, Modeled concrete m r.fields.jobs r.fields.base r.fields.extra
      (input j) (winner j) S) :
    let n := laneZero m r concrete
    let full := (cover m r concrete).log
    let old := (registered g m r concrete).log
    fee full old ≤ n - 983040 ∧ (extraHit j → fee full old ≤ 702939136) := by
  intro n full old
  obtain ⟨ns,raw,x,_,eq,_⟩ := endpoint all
  obtain ⟨_,y,order⟩ := (all (g.source r.fields.scheduler)).1
  have h0 : atLane ns 0 ≤ n := DenseLaneBounds.full_upper x (by decide : 0 < 2)
    ((all (priority 0)).2 0 (by decide) rfl)
  have h1 := (DenseLaneBounds.Dense67a.deviations data fields x).1
  have h2 := (DenseLaneBounds.Dense67a.deviations data fields y).1
  have lo := (DenseLaneBounds.Dense67a.deviations data fields y).2.1
  have le : fee full old ≤ n - 983040 := by
    unfold full cover old registered
    rewrite [fee_eq,eq,order,DenseCallerCharge.billed]
    apply (DenseLaneBounds.lift_charge (initialLog r.fields.jobs r.fields.base r.fields.extra concrete)
      (suffix concrete (key (input j) (winner j))) x y).trans
    unfold DenseLaneBounds.excess
    omega
  refine ⟨le,?_⟩
  intro later
  have bound : n ≤ laneWindow := (measured_peak (r := r) data fields all).2.2.1.mpr later
  rw [DenseSpill.Window.constants.1] at bound
  omega

/-- Check a work-only cut directly against the supplied plan. The
launch may come from binding or an independent earlier transition.
This statement does not require a full worker file. -/
theorem active_budget (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    {book : DenseFirstCoverage.Plan U} (listed : r ∈ menu book)
    (space : 192 ≤ m+10) (top : Masks.TopOK r.fields.base.tops = true)
    (hit : launch r concrete = some a) (pos : js[4]? = some j) (cfg : input j = spec a)
    (steps : (pre ++ .start 4 :: DenseParallelFifth.rows ops).foldlM DenseWorkers.advance
      ({rest := js} : State) = some stop) :
    let xs := bill js ops
    ∃ z, stop.status = .active z ∧ DenseWorkers.live stop = z.pending ∧
      z.pending.length ≤ 2 ∧
      Path concrete (input j) (startAt js) (input j).initial ops xs stop.tick z ∧
      Batch g p n book concrete (priorLog r concrete ++ xs) 0 ∧
      (∀ more fs d q, Path concrete (input j) stop.tick z more fs d q →
        fee fs xs = fs.length ∧ xs.length + fs.length ≤ longest m r concrete) ∧
      (∀ cell, demand concrete (input j) (startAt js) xs stop.tick z cell →
        cell ∈ seen (outer g p n book concrete).log) ∧
      (twoHits concrete (input j) →
        ∃ w, ∀ cell, demand concrete (input j) (startAt js) xs stop.tick z cell →
          cell ∈ DenseSpill.probes a ∪ seen (suffix concrete (key (input j) w))) := by
  intro xs
  have bits : j.key.bits = 21 := congrArg Input.bits cfg
  obtain ⟨z,status,_,path,live,pend,_⟩ := reader_cut pos bits steps
  refine ⟨z,status,live,pend,path,?_⟩
  rw [cfg] at path ⊢
  refine ⟨prefix_batch g p n listed top hit path,?_,?_,?_⟩
  · intro more fs d q tail
    have res := remaining_from_launch top space hit path tail
    exact ⟨res.1,res.2.1⟩
  · intro cell h
    have inc := DenseCallerCharge.Admission.included (expanded g p n) listed concrete
    exact inc ((DenseCallerCharge.Admission.expanded_parts g p n r concrete).1
      (charged_cut top space hit path (.inr h)))
  · intro hits
    obtain ⟨_,_,_,w,T,exactSet,_,sub,_⟩ := window_cut top space hit path hits
    exact ⟨w,fun cell h => sub ((exactSet cell).mpr h)⟩

/-- The registered capture supplies the job slot, outside input,
actual bill, public source model and both negative priority controls.
The quantifier on cuts below uses their own unfinished advance state.
The measured counts are only used in the conclusions about this file. -/
theorem registered_reader (g : Registry) (p : DenseMix.Policy m) (n : Nat)
    {book : DenseFirstCoverage.Plan U} (listed : r ∈ menu book)
    (space : 192 ≤ m+10) (ok : capture.inspect = some (fold,js,os,stop))
    (link : capture.sourceOK r.fields.jobs pol r.fields.base = true)
    (extra : r.fields.extra = capture.e) (pos : js[4]? = some j)
    (fields : fieldsOK j = true) :
    ∃ a, launch r concrete = some a ∧ input j = spec a ∧ Measured js os j ∧
      (PollEnvelope.recorded js j os).length = 2026378 ∧
      seen (PollEnvelope.recorded js j os) ⊆ DenseSpill.probes a ∧
      (∀ k : Nat,
        let cut := (throughFile r js j os).take k
        Batch g p n book concrete cut 0 ∧
          fee cut (registered g m r concrete).log ≤ 65536 ∧
          fee cut (base g m book concrete).log ≤ fee cut (offer g m r concrete).log ∧
          fee cut (offer g m r concrete).log ≤ 65791) ∧
      (∀ m b, DenseCausalSchedule.verdict (priority 0) m b js os = false) ∧
      (DensePhysicalStream.base js 4 = 7828 → ∀ k old,
        os[7829]? = some (.work (.poll 4 1 k old)) →
        firstDecision ∈ DensePhysicalStream.decisions (DensePhysicalStream.boot js) os ∧
        DensePhysicalStream.agrees (fun _ _ => none) firstDecision = false) ∧
      1048576 < laneZero m r concrete ∧
      longest m r concrete = laneZero m r concrete + 977802 ∧
      (longest m r concrete ≤ 704899978 ↔ extraHit j) ∧
      fee (cover m r concrete).log (registered g m r concrete).log ≤
        laneZero m r concrete - 983040 ∧
      (extraHit j → fee (cover m r concrete).log (registered g m r concrete).log ≤ 702939136) ∧
      ∀ (before : List Observation) (body : List Op) (state : State),
        (before ++ .start 4 :: DenseParallelFifth.rows body).foldlM DenseWorkers.advance
          ({rest := js} : State) = some state →
        let xs := bill js body
        ∃ z, state.status = .active z ∧ DenseWorkers.live state = z.pending ∧
          z.pending.length ≤ 2 ∧
          Batch g p n book concrete (priorLog r concrete ++ xs) 0 ∧
          (∀ more fs d q, Path concrete (input j) state.tick z more fs d q →
            fee fs xs = fs.length ∧ xs.length + fs.length ≤ laneZero m r concrete + 977802) ∧
          (∀ cell, demand concrete (input j) (startAt js) xs state.tick z cell →
            cell ∈ seen (outer g p n book concrete).log) ∧
          (extraHit j → ∃ w, ∀ cell, demand concrete (input j) (startAt js) xs state.tick z cell →
            cell ∈ DenseSpill.probes a ∪ seen (suffix concrete (key (input j) w))) := by
  obtain ⟨session,j',checked,data⟩ := DenseLaneBounds.inspected ok
  have same := Option.some.inj (data.pos.symm.trans pos)
  subst j'
  obtain ⟨top,a,hit,cfg⟩ := binding (r := r) space checked link extra pos
  have f := (fields_iff j).mp fields
  obtain ⟨_,all⟩ := DenseLaneBounds.source space checked link data
  rw [← extra] at all
  obtain ⟨size,inside⟩ := measured_window data f cfg
  obtain ⟨strict,peak,_,test⟩ := measured_peak (r := r) data f all
  obtain ⟨debit,small⟩ := measured_charge (r := r) g data f all
  refine ⟨a,hit,cfg,data,size,inside,measured_debit (r := r) g p n listed top space hit cfg data f,
    DenseLaneBounds.Dense67a.rejected data f,?_,
    strict,peak,test,debit,small,?_⟩
  · intro clock k old row
    have past : 4 < stop.sid := by rw [(DenseWorkers.closed checked.done).2.2.1]; decide
    obtain ⟨mem,_,no⟩ := DenseLaneBounds.Dense67a.conflict checked.steps past data clock row
    exact ⟨mem,no⟩
  · intro before body state steps xs
    obtain ⟨q,status,live,pend,_,batch,remain,charged,under⟩ :=
      active_budget g p n listed space top hit pos cfg steps
    refine ⟨q,status,live,pend,batch,?_,charged,fun witness =>
      under ((witness_iff data f).mpr witness)⟩
    intro more fs d y tail
    have b := remain more fs d y tail
    exact ⟨b.1,b.2.trans_eq peak⟩

end

end

#print axioms PollBudget.sum_mono
#print axioms PollBudget.endpoint
#print axioms PollBudget.below
#print axioms PollBudget.twoHits
#print axioms PollBudget.hits_of_short
#print axioms PollBudget.capped
#print axioms PollBudget.sum_window
#print axioms PollBudget.seed_window
#print axioms PollBudget.hit_winner
#print axioms PollBudget.demand
#print axioms PollBudget.immediate
#print axioms PollBudget.next_paid
#print axioms PollBudget.demand_sub
#print axioms PollBudget.future_card
#print axioms PollBudget.suffix_cost
#print axioms PollBudget.open_cut
#print axioms PollBudget.launch
#print axioms PollBudget.priorLog
#print axioms PollBudget.longest
#print axioms PollBudget.issued
#print axioms PollBudget.remaining_from_launch
#print axioms PollBudget.of_segment
#print axioms PollBudget.reached_count
#print axioms PollBudget.sharp
#print axioms PollBudget.offer_order
#print axioms PollBudget.no_eight
#print axioms PollBudget.ordered_projection
#print axioms PollBudget.fee_split
#print axioms PollBudget.union_charge
#print axioms PollBudget.unchanged_eight
#print axioms PollBudget.launched_debit
#print axioms PollBudget.charged_cut
#print axioms PollBudget.window_cut
#print axioms PollBudget.prefix_batch
#print axioms PollBudget.menu_cut
#print axioms PollBudget.pooled_cuts
#print axioms PollBudget.pollAlarm
#print axioms PollBudget.poll_sub
#print axioms PollBudget.alarms
#print axioms PollBudget.simultaneous
#print axioms PollBudget.first_cases
#print axioms PollBudget.preflight
#print axioms PollBudget.active_state
#print axioms PollBudget.reader_cut
#print axioms PollBudget.ticketRead
#print axioms PollBudget.issued_order
#print axioms PollBudget.ticket_cut
#print axioms PollBudget.launch_return
#print axioms PollBudget.binding
#print axioms PollBudget.extraHit
#print axioms PollBudget.witness_iff
#print axioms PollBudget.measured_window
#print axioms PollBudget.throughFile
#print axioms PollBudget.measured_debit
#print axioms PollBudget.laneZero
#print axioms PollBudget.measured_peak
#print axioms PollBudget.concrete_sharp
#print axioms PollBudget.measured_charge
#print axioms PollBudget.active_budget
#print axioms PollBudget.registered_reader

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.PollBudget
