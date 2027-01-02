import NativeWorkAppDenseCausalSchedule
import NativeWorkAppDenseDispatcher
import NativeWorkAppDensePhysicalStream
import NativeWorkAppDensePhysicalPrefix
import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseMinimum
import NativeWorkAppDenseBill
import NativeWorkAppDenseLocks
import NativeWorkAppDenseEnabled
import NativeWorkAppDenseJournal
import NativeWorkAppDenseJoint
import NativeWorkAppDenseSerialMass
import NativeWorkSchedule
import NativeWorkFirstJoint
import NativeWorkAppDenseWorkGate

/-!
FF09 v33, CPU interval, pin 4ae222a. The dependency
NativeWorkAppDenseCausalSchedule is the checked inbox94 integration.

Scope: deterministic two-lane dispatch on an unchanged table. Polls
test the next chunk base against the published minimum. A passing
lane terminates even if its publication loses. The lane index and its
own issuance ordinal determine the address. Absolute issue ticks
still identify physical tickets.

Every comparison keeps the two ordered bills separate. A joint
calculation analyzes two functions of the SAME table. It does not
ask production to run a second schedule. A set of agreeing tables
for a physical observation is not the event that a private scheduler
takes that path. No fitted selector is used.

The saved dense67a comparison is negative. The reported first conflict
at tick 7829 is poll 0 versus poll 1. The inspector exited 1 after
3,960,463 races, 27,257,264 observations, 36 reports, 13,628,421
probes and 13,628,385 discarded probes. The last section states
exactly which supplied fields specialize the proofs.

Server entry points
* Dense67a.first_files takes the pure checkCapture result. Apply
  Dense67a.fieldsOK to its slot-four job. Dense67a.measured_clock
  also takes the base tick. Dense67a.conflict uses the decoded row.
* registered and Dense67a.first_registered add the retained source
  binding and compare the registered caller on the same oracle.
* joint_population gives the exposure-event inequality for an
  arbitrary event on the original pair. It supplies no fixed-hash
  or general QROM conclusion and changes no budget parameter.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLaneBounds

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Observed (Op Observation Pending pop idle)
open CPU.Bridge.Worker.Events (Phase)
open DenseWorkers (Pool Job Lane State)
open ProbePacket (Packet)
open NativeWorkSchedule (nonce limit)
open DenseDispatch (Oracle Input key low high input concrete Command Plan Public
  dispatch reservation visible mask clean forget)
open DenseDriver (Spec Cursor Choice Signal Controller Node Exposure Result Reason run prepend)
open DenseLocks (Safe Valid)
open DenseRank (cap)
open DenseMinimum (addr sentinel endIndex ResultOK)
open DenseSerial (passes)
open DenseCaller (Segment execute Policy)
open DenseParallelFifth (Route Walk Started spec opening tick bill Physical)
open DenseCausalSchedule (Source selector)
open DenseMix (Frame Notice)
open DenseJournal (Call Entry Checked)
open DenseExposure (Cell seen)
open DenseWinners (winner)
open DenseAffineBase (leaves)
open DenseBill (Account)
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseDispatch.concrete DenseWorkers.valid DenseWorkers.move
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done DenseWhir.replay
attribute [local irreducible] DenseMix.run DenseIssuedRun.run DenseSerialFFT.columns
attribute [local irreducible] DenseDepot.build DenseFifthDelivery.run DenseOutside.run
attribute [local irreducible] DenseLaunch.gkr DenseBranches.make DenseQueryCall.run
attribute [local irreducible] DenseMixing.mix DenseProposal.produce DenseContest.search
attribute [local irreducible] DenseJournal.search DenseNextCommit.run Fintype.card

/-! ## Finite population and directional charge -/

noncomputable section
section
variable {m : Nat} {A B : Finset Cell} {α β : Type}
variable {p : Call α} {q : Call β}

/-- Extend a fixed observation by exactly the previously free cells. -/
theorem split_mass (m : Nat) (H : Oracle) (a : A ⊆ DenseDomain.domain m)
    (b : B ⊆ DenseDomain.domain m) :
    (DenseJoint.tables m H A).card =
      (DenseJoint.tables m H (A ∪ B)).card * (2^32)^(B \ A).card := by
  have total := DenseJoint.mass (Finset.union_subset a b) H
  have size : (A ∪ B).card = (B \ A).card + A.card := by
    have sub : A ⊆ A ∪ B := Finset.subset_union_left
    have eq : (A ∪ B) \ A = B \ A := by
      ext x
      simp only [Finset.mem_sdiff,Finset.mem_union]
      tauto
    have h := Finset.card_sdiff_of_subset sub
    rw [eq] at h
    have le := Finset.card_le_card sub
    omega
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (2^32 : Nat)^A.card by positivity)
  rw [DenseJoint.mass a H,Nat.mul_assoc,← pow_add,← size]
  exact total.symm

def joint (p : Call α) (q : Call β) : Call (DenseJournal.Entry α × DenseJournal.Entry β) :=
  fun H => ⟨(p H,q H),(p H).log ++ (q H).log⟩

theorem joint_checked (a : Checked m p) (b : Checked m q) : Checked m (joint p q) := by
  constructor
  · intro H
    exact (DenseDriver.appended ..).mpr ⟨a.fits H,b.fits H⟩
  · intro H G h
    obtain ⟨f,g⟩ := (DenseDriver.appended ..).mp h
    unfold joint
    rw [a.replay H G f,b.replay H G g]
  · intro H
    simp only [joint,DenseExposure.append]
    exact Finset.union_subset (a.bound H) (b.bound H)

theorem partition (a : Checked m p) (b : Checked m q) :
    let z := joint p q
    (∑ e ∈ DenseJournal.paths m z, DenseJournal.weight m e) =
      Fintype.card (Blocks.Table m) ∧
    (∀ keep : DenseJournal.Entry α → Prop,
      (∑ e ∈ (DenseJournal.paths m z).filter (fun e => keep e.value.1),
        DenseJournal.weight m e) =
      ∑ e ∈ (DenseJournal.paths m p).filter keep, DenseJournal.weight m e) ∧
    (∀ keep : DenseJournal.Entry β → Prop,
      (∑ e ∈ (DenseJournal.paths m z).filter (fun e => keep e.value.2),
        DenseJournal.weight m e) =
      ∑ e ∈ (DenseJournal.paths m q).filter keep, DenseJournal.weight m e) := by
  intro z
  have ok : Checked m z := joint_checked a b
  refine ⟨DenseJournal.conservation ok,?_,?_⟩
  · intro keep
    rw [← DenseJournal.group ok,← DenseJournal.group a]
    all_goals rfl
  · intro keep
    rw [← DenseJournal.group ok,← DenseJournal.group b]
    all_goals rfl

theorem by_cells (a : Checked m p) (H : Oracle) :
    DenseJournal.tables m p H = DenseJoint.tables m H (seen (p H).log) := by
  ext g
  simp only [DenseJournal.tables,DenseJoint.tables,Finset.mem_filter,DenseJournal.agrees a]

theorem joint_factor (a : Checked m p) (b : Checked m q) (H : Oracle) :
    let z := joint p q
    let left := seen (p H).log
    let right := seen (q H).log
    DenseJournal.weight m (p H) =
      DenseJournal.weight m (z H) * (2^32)^(right \ left).card ∧
    DenseJournal.weight m (q H) =
      DenseJournal.weight m (z H) * (2^32)^(left \ right).card := by
  intro z left right
  have ok : Checked m z := joint_checked a b
  have cells : seen (z H).log = left ∪ right := DenseExposure.append _ _
  rw [← DenseJournal.free a,← DenseJournal.free b,← DenseJournal.free ok,
    by_cells a,by_cells b,by_cells ok,cells]
  refine ⟨split_mass m H (a.bound H) (b.bound H),?_⟩
  rw [Finset.union_comm left right]
  exact split_mass m H (b.bound H) (a.bound H)

end

/-! ## Prefix geometry -/

def atLane (ns : List Nat) (i : Nat) := (ns[i]?).getD 0

def excess (ns ms : List Nat) :=
  (atLane ns 0 - atLane ms 0) + (atLane ns 1 - atLane ms 1)

def Within (ns ms : List Nat) :=
  atLane ns 0 ≤ atLane ms 0 ∧ atLane ns 1 ≤ atLane ms 1

section
variable {H G : Oracle} {c : Input} {i k n w : Nat} {ns ms : List Nat}
variable {es fs : List Exposure}

theorem present (lt : k < atLane ns i) : ∃ n, ns[i]? = some n ∧ k < n := by
  unfold atLane at lt
  cases h : ns[i]? with
  | none => rw [h] at lt; exact False.elim (Nat.not_lt_zero _ lt)
  | some n => rw [h] at lt; exact ⟨n,rfl,lt⟩

theorem total_two (len : ns.length = 2) :
    ns.sum = atLane ns 0 + atLane ns 1 := by
  cases ns with
  | nil => simp at len
  | cons a rest =>
    cases rest with
    | nil => simp at len
    | cons b tail =>
      cases tail with
      | nil => simp [atLane]
      | cons d more => simp at len

theorem raw_card (a : Account H c ns es) : (seen es).card = ns.sum := by
  rw [DenseBill.footprint a,Finset.card_product,Finset.card_singleton,Nat.mul_one,
    List.toFinset_card_of_nodup a.unique,List.length_map,a.count]

theorem row_in (a : Account H c ns es) (lt : k < atLane ns i) :
    (key c (nonce c.width i k),0) ∈ seen es := by
  obtain ⟨n,pos,room⟩ := present lt
  have h := DenseCausalSchedule.catalog_at c pos room 0
  rw [Nat.zero_add] at h
  rw [DenseBill.footprint a,DenseCausalSchedule.keys_of_counts a]
  exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr h,Finset.mem_singleton.mpr rfl⟩

theorem row_out (a : Account H c ns es) {v : Cell} (hv : v ∈ seen es) :
    ∃ i < c.width, ∃ k < atLane ns i,
      v = (key c (nonce c.width i k),0) := by
  rw [DenseBill.footprint a] at hv
  obtain ⟨keys,word⟩ := Finset.mem_product.mp hv
  obtain ⟨e,mem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp keys)
  obtain ⟨j,n,r,pos,lane,lt,_,rfl⟩ := a.entry e mem
  refine ⟨j,lane,r,?_,Prod.ext eq.symm (Finset.mem_singleton.mp word)⟩
  rw [atLane,pos]
  exact lt

theorem charged_lower (wide : 16 < c.bits) (a : Account H c ns es)
    (lane : i < 2) (room : k < cap) (hit : DenseMinimum.charged H c es (addr i k)) :
    k < atLane ns i := by
  have width : c.width = 2 := ite_eq_right (by omega)
  obtain ⟨j,n,r,pos,hw,lt,bound,eq⟩ := a.entry _ hit
  have keys := congrArg DenseDriver.partialKey eq
  have low : addr i k < limit := NativeWorkSchedule.nonce_bound lane room
  have same := ((DenseSerial.Mass.key_iff low bound).mp
    (show key c (addr i k) = key c (nonce c.width j r) from keys)).2
  rw [width] at hw same
  obtain ⟨rfl,rfl⟩ := NativeWorkSchedule.nonce_injective lane hw
    (show nonce 2 i k = nonce 2 j r from same)
  rw [atLane,pos]
  exact lt

/-- Charge all nonces at or below the minimum in the finite domain.
This also covers exhaustion without a passing lane. -/
theorem lower (wide : 16 < c.bits) (a : Account H c ns es) (res : ResultOK H c es w)
    (lane : i < 2) (room : k < cap) (le : addr i k ≤ w) : k < atLane ns i := by
  apply charged_lower wide a lane room
  have small := DenseMinimum.bound lane room
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · exact (res.smaller _ small lt).1
  · rw [eq] at small ⊢
    rcases res.best_ok with none | success
    · have h := DenseRank.constants.1
      unfold sentinel at none
      unfold endIndex at small
      omega
    · exact success.2.1

theorem sub_of_counts (wide : 16 < c.bits) (a : Account H c ns es)
    (b : Account G c ms fs) (le : Within ns ms) : seen es ⊆ seen fs := by
  intro v mem
  obtain ⟨i,lane,k,lt,rfl⟩ := row_out a mem
  have width : c.width = 2 := ite_eq_right (by omega)
  rw [width] at lane
  apply row_in b
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact lt.trans_le le.1
  · exact lt.trans_le le.2

theorem raw_delta (wide : 16 < c.bits) (a : Account H c ns es)
    (b : Account G c ms fs) (len : ns.length = 2) (len' : ms.length = 2)
    (order : Within ns ms ∨ Within ms ns) :
    (seen es \ seen fs).card = excess ns ms := by
  rcases order with le | ge
  · have sub := sub_of_counts wide a b le
    have empty : seen es \ seen fs = ∅ := by
      ext x
      constructor
      · intro h
        obtain ⟨hx,no⟩ := Finset.mem_sdiff.mp h
        exact False.elim (no (sub hx))
      · simp
    rw [empty,Finset.card_empty,excess,Nat.sub_eq_zero_of_le le.1,Nat.sub_eq_zero_of_le le.2]
  · rw [Finset.card_sdiff_of_subset (sub_of_counts wide b a ge),
      raw_card a,raw_card b,total_two len,total_two len',excess]
    unfold Within at ge
    omega

end

/-! ## Certificates for each completed lane -/

section
variable {H : Oracle} {c : Input} {s u : Pool} {x : Lane}
variable {t i sid last : Nat} {es reads : List Exposure}
variable {ns : List Signal} {os : List Observation}

def AllMiss (H : Oracle) (c : Input) (i n : Nat) :=
  ∀ k < n, DenseSerial.passes H c (addr i k) = false

def ClosedLane (H : Oracle) (c : Input) (i n : Nat) (hit : Option Nat) : Prop :=
  n ≤ cap ∧ (∀ k, k+1 < n → DenseSerial.passes H c (addr i k) = false) ∧
    ((hit = none ∧ n % 65536 = 0 ∧ AllMiss H c i n) ∨
     ∃ k, n = k+1 ∧ hit = some (addr i k) ∧ DenseSerial.passes H c (addr i k) = true)

def Track (H : Oracle) (c : Input) (i : Nat) (x : Lane) : Prop :=
  x.count ≤ cap ∧ (∀ k, k+1 < x.count → DenseSerial.passes H c (addr i k) = false) ∧
    match x.phase with
    | .poll => x.hit = none
    | .offer | .done => ClosedLane H c i x.count x.hit
    | _ => True

def Tracks (H : Oracle) (c : Input) (s : Pool) :=
  ∀ i x, s.lanes[i]? = some x → Track H c i x

theorem track_set {y : Lane} {best : Nat} {qs : Observed.Pending}
    (old : Tracks H c s) (pos : s.lanes[i]? = some x) (fresh : Track H c i y) :
    Tracks H c ⟨s.lanes.set i y,best,qs⟩ := by
  intro j z h
  change (s.lanes.set i y)[j]? = some z at h
  by_cases eq : i = j
  · subst j
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp pos).choose] at h
    cases h
    exact fresh
  · rw [List.getElem?_set_ne eq] at h
    exact old j z h

theorem track_resume (wide : 16 < c.bits) {n : Nat} (le : n ≤ cap)
    (clear : AllMiss H c i n) : Track H c i ⟨c.resume n,n,none⟩ := by
  have prev : ∀ k, k+1 < n → DenseSerial.passes H c (addr i k) = false :=
    fun k lt => clear k (by omega)
  refine ⟨le,prev,?_⟩
  by_cases room : n < c.cap
  · have phase : c.resume n = .ready ∨ c.resume n = .poll := by
      rw [Input.resume,ite_eq_left room]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases phase with h | h
    · rewrite [h]
      exact True.intro
    · rewrite [h]
      rfl
  · rewrite [Input.resume,ite_eq_right room]
    have eq : c.cap = cap := ite_eq_right (by omega)
    have full : n = cap := by omega
    have block : n % 65536 = 0 := by rw [full,DenseRank.constants.1]
    exact ⟨le,prev,Or.inl ⟨rfl,block,clear⟩⟩

theorem track_start (H : Oracle) (wide : 16 < c.bits) : Tracks H c c.initial := by
  intro i x pos
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? pos)
  exact track_resume wide (Nat.zero_le _) (fun k lt => by omega)

theorem track_complete {ticket : Nat} {p : Packet} {qs : Observed.Pending}
    (wide : 16 < c.bits) (safe : Safe c t s) (inv : DenseMinimum.Invariant H c es s)
    (old : Tracks H c s) (found : Observed.pop ticket s.pending = some (p,qs))
    (pos : s.lanes[p.index]? = some x) :
    Tracks H c ⟨s.lanes.set p.index ⟨if p.passed then Phase.offer else c.resume x.count,
      x.count,if p.passed then some p.value else none⟩,s.best,qs⟩ := by
  obtain ⟨_,⟨y,other,phase⟩,_⟩ := DenseLocks.popped safe found
  rw [pos] at other
  cases other
  have h := inv.lanes _ _ pos
  simp only [DenseMinimum.LaneOK,phase] at h
  obtain ⟨j,q,count,clear,mem,_,value,_,_,test⟩ := h
  obtain ⟨ys,first⟩ := DenseLocks.find_ticket safe.tickets mem
  rw [found] at first
  cases first
  have prev := old _ _ pos
  apply track_set old pos
  cases pass : p.passed
  · apply track_resume wide prev.1
    intro k lt
    by_cases eq : k = j
    · subst k
      rw [← value]
      exact test.symm.trans pass
    · exact (clear k (by omega)).2
  · refine ⟨prev.1,prev.2.1,prev.1,prev.2.1,Or.inr ⟨j,count,?_,?_⟩⟩
    · exact congrArg some value
    · rw [← value]
      exact test.symm.trans pass

theorem track_step {cmd : Command} {v : Plan}
    (wide : 16 < c.bits) (safe : Safe c t s) (inv : DenseMinimum.Invariant H c es s)
    (old : Tracks H c s) (step : DenseDispatch.dispatch c sid t s cmd = some v) :
    Tracks H c (v.action.run H).pool := by
  cases cmd with
  | issue w =>
    obtain ⟨y,pos,ready,_,rfl⟩ := DenseDispatch.issue step
    have clear := inv.lanes _ _ pos
    simp only [DenseMinimum.LaneOK,ready] at clear
    have room := safe.lanes _ _ pos
    simp only [Valid,ready] at room
    rw [show c.cap = cap from ite_eq_right (by omega)] at room
    simp only [reservation,DenseDispatch.Request.run]
    apply track_set old pos
    exact ⟨room,fun k lt => (clear k (Nat.lt_of_succ_lt_succ lt)).2,True.intro⟩
  | poll i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,pos,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have poll := of_decide_eq_true h
    cases out
    have clear := inv.lanes _ _ pos
    simp only [DenseMinimum.LaneOK,poll] at clear
    have room := safe.lanes _ _ pos
    simp only [Valid,poll] at room
    have prev := old _ _ pos
    simp only [Track,poll] at prev
    apply track_set old pos
    split
    · exact ⟨prev.1,prev.2.1,True.intro⟩
    · exact ⟨prev.1,prev.2.1,prev.1,prev.2.1,
        Or.inl ⟨prev.2.2,room.2,fun k lt => (clear k lt).2⟩⟩
  | publish i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,pos,_,_,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have offer := of_decide_eq_true h
    cases out
    have prev := old _ _ pos
    simp only [Track,offer] at prev
    apply track_set old pos
    exact prev
  | complete k =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at step
    obtain ⟨⟨q,ys⟩,found,x,pos,_,_,out⟩ := step
    cases out
    simp only [DenseDispatch.Request.run,show ¬c.bits ≤ 16 by omega,decide_false,
      Bool.and_false,Bool.false_eq_true,↓reduceIte]
    exact track_complete wide safe inv old found pos

theorem track_path (wide : 16 < c.bits) (path : Segment H c sid t s ns os reads last u)
    (safe : Safe c t s) (inv : DenseMinimum.Invariant H c es s)
    (old : Tracks H c s) (incl : ∀ e ∈ reads, e ∈ es) :
    Safe c last u ∧ DenseDriver.close c u = true ∧ Tracks H c u := by
  induction path with
  | done stop => exact ⟨safe,stop,old⟩
  | more step _ ih =>
    apply ih (DenseLocks.advance H safe step)
      (DenseMinimum.advance wide safe inv step (fun e h => incl e (List.mem_append_left _ h)))
      (track_step wide safe inv old step)
    exact fun e h => incl e (List.mem_append_right _ h)

theorem lane_report (wide : 16 < c.bits)
    (path : Segment H c sid t c.initial ns os reads last u) :
    u.lanes.length = 2 ∧ ∀ i n hit,
      (u.lanes.map Lane.count)[i]? = some n → (u.lanes.map Lane.hit)[i]? = some hit →
      ClosedLane H c i n hit := by
  obtain ⟨safe,stop,track⟩ := track_path (es := reads) wide path
    (DenseLocks.start _ _) (DenseMinimum.initial _ _ _) (track_start H wide) (fun _ h => h)
  have all := DenseEnabled.empty.mp ((DenseEnabled.join safe wide).mp stop)
  refine ⟨safe.width.trans (ite_eq_right (by omega)),?_⟩
  intro i n hit count atHit
  rw [List.getElem?_map] at count atHit
  cases atPos : u.lanes[i]? with
  | none => rw [atPos] at count; contradiction
  | some x =>
    rw [atPos,Option.map_some] at count atHit
    cases count
    cases atHit
    have done := all _ (List.mem_of_getElem? atPos)
    have good := track _ _ atPos
    simp only [Track,done] at good
    exact good.2.2

end

/-! ## The two fixed priority programs -/

section

variable {m a t i : Nat} {r : Route m} {hs : List Notice}
variable {c : Input} {s : Pool} {x : Lane} {qs : Observed.Pending} {H : Oracle}

/-- The inspector's first preset is the zero-priority instance. For lane
one, the second entry wins a race, with the same single-entry fallback. -/
def priority (a : Nat) : Source :=
  ⟨fun _ _ menu _ => if a = 0 then none else menu[1]?,fun _ => 0⟩

theorem priority_selector :
    selector (priority 0) = DensePhysicalPrefix.pick (fun _ _ => none) := rfl

theorem priority_turn {cmd : Command} (sel : r.select = selector (priority a))
    (ha : a < 2) (width : s.lanes.length = 2)
    (off : DenseDispatcher.offer s a = some cmd) :
    DenseParallelFifth.decision r hs t s = .worker cmd := by
  rw [DenseParallelFifth.decision,sel]
  change DenseParallelFifth.turn
    (if a = 0 then none else (DensePhysicalPrefix.enabled s)[1]?)
    (DenseEnabled.choices s.lanes) = _
  rw [DensePhysicalPrefix.masked,DenseEnabled.choices,width,
    show List.range 2 = [0,1] by rfl]
  let xs := [0,1].filterMap (DenseDispatcher.offer s)
  change DenseParallelFifth.turn (if a = 0 then none else xs[1]?) xs = _
  unfold xs
  rcases (show a = 0 ∨ a = 1 by omega) with zero | one
  · subst a
    cases h : DenseDispatcher.offer s 1 <;>
      simp only [List.filterMap,off,h] <;> rfl
  · subst a
    cases h : DenseDispatcher.offer s 0 with
    | none =>
      simp only [List.filterMap,off,h]
      all_goals rfl
    | some x =>
      simp only [List.filterMap,off,h]
      change DenseParallelFifth.turn (some cmd) [x,cmd] = _
      simp [DenseParallelFifth.turn]

theorem priority_publish (sel : r.select = selector (priority a)) (ha : a < 2)
    (multi : 16 < c.bits) (safe : Safe c t s) (pos : s.lanes[a]? = some x)
    (live : x.phase ≠ .done)
    (taken : DenseParallelFifth.decision r hs t s = .worker (.publish i)) : i = a := by
  have width : s.lanes.length = 2 := safe.width.trans (ite_eq_right (by omega))
  obtain ⟨cmd,h⟩ : ∃ cmd, DenseEnabled.command a x = some cmd := by
    cases ph : x.phase <;> simp [DenseEnabled.command,ph] at live ⊢
  have off : DenseDispatcher.offer s a = some cmd := by
    rw [DenseDispatcher.offer,pos,Option.bind_some,h]
  have force := priority_turn (hs := hs) (t := t) sel ha width off
  have own := DenseDispatcher.owner_of_offer safe off
  rw [Choice.worker.inj (force.symm.trans taken)] at own
  exact Option.some.inj own

/-- While the priority lane is live, the minimum is still the sentinel.
A priority lane can finish without a hit only at exhaustion. -/
def Lead (c : Input) (a : Nat) (s : Pool) : Prop :=
  ∀ x, s.lanes[a]? = some x →
    (x.phase ≠ .done → s.best = DenseMinimum.sentinel) ∧
    (x.phase = .done → x.hit = none → c.cap ≤ x.count)

theorem lead_set {y : Lane} {best : Nat} (old : Lead c a s)
    (pos : s.lanes[i]? = some x)
    (fresh : i = a → (y.phase ≠ .done → best = DenseMinimum.sentinel) ∧
      (y.phase = .done → y.hit = none → c.cap ≤ y.count))
    (other : i ≠ a → ∀ z, s.lanes[a]? = some z → z.phase ≠ .done → best = s.best) :
    Lead c a ⟨s.lanes.set i y,best,qs⟩ := by
  intro z mem
  change (s.lanes.set i y)[a]? = some z at mem
  by_cases atLane : i = a
  · subst i
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp pos).choose] at mem
    cases mem
    exact fresh rfl
  · rw [List.getElem?_set_ne atLane] at mem
    exact ⟨fun live => (other atLane z mem live).trans ((old z mem).1 live),(old z mem).2⟩

theorem lead_step {cmd : Command} {v : Plan} (H : Oracle)
    (sel : r.select = selector (priority a)) (ha : a < 2)
    (multi : 16 < c.bits) (safe : Safe c t s) (old : Lead c a s)
    (taken : DenseParallelFifth.decision r hs t s = .worker cmd)
    (step : DenseDispatch.dispatch c 4 t s cmd = some v) :
    Lead c a (v.action.run H).pool := by
  cases cmd with
  | issue w =>
    obtain ⟨x,pos,ready,_,rfl⟩ := DenseDispatch.issue step
    simp only [DenseDispatch.reservation,DenseDispatch.Request.run]
    refine lead_set old pos ?_ (fun _ _ _ _ => rfl)
    intro eq
    rw [eq] at pos
    exact ⟨fun _ => (old _ pos).1 (by simp [ready]),by intro h; cases h⟩
  | poll i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,pos,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have poll := of_decide_eq_true h
    cases out
    refine lead_set old pos ?_ (fun _ _ _ _ => rfl)
    intro eq
    subst i
    have best := (old _ pos).1 (by simp [poll])
    have room := safe.lanes _ _ pos
    simp only [DenseLocks.Valid,poll] at room
    have lt := DenseDispatch.within (DenseEnabled.bit_index safe pos).1 room.1
    have go : nonce c.width a x.count < s.best := by
      rw [best,DenseMinimum.sentinel]
      unfold NativeWorkSchedule.limit at lt
      omega
    rw [ite_eq_left go]
    exact ⟨fun _ => best,by intro h; cases h⟩
  | publish i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,pos,n,hit,_,_,out⟩ := step
    cases out
    apply lead_set old pos
    · intro _
      refine ⟨fun h => False.elim (h rfl),?_⟩
      intro _ noHit
      change x.hit = none at noHit
      rw [hit] at noHit
      contradiction
    · intro ne z mem live
      exact False.elim (ne (priority_publish sel ha multi safe mem live taken))
  | complete k =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at step
    obtain ⟨⟨q,ys⟩,found,x,pos,_,_,out⟩ := step
    cases out
    simp only [DenseDispatch.Request.run,show ¬c.bits ≤ 16 by omega,decide_false,
      Bool.and_false,Bool.false_eq_true,↓reduceIte]
    refine lead_set old pos ?_ (fun _ _ _ _ => rfl)
    intro eq
    obtain ⟨_,⟨y,other,phase⟩,_⟩ := DenseLocks.popped safe found
    have same : y = x := Option.some.inj (other.symm.trans pos)
    subst y
    rw [eq] at pos
    refine ⟨fun _ => (old _ pos).1 (by simp [phase]),?_⟩
    intro done _
    change (if q.passed then Phase.offer else c.resume x.count) = .done at done
    change c.cap ≤ x.count
    by_contra! lt
    split at done
    · contradiction
    · rw [Input.resume,ite_eq_left lt] at done
      split at done <;> contradiction

theorem priority_terminal {ns : List Signal} {os : List Observation} {es : List Exposure}
    {last : Nat} {u : Pool} (sel : r.select = selector (priority a))
    (ha : a < 2) (multi : 16 < c.bits)
    (path : Walk r H c hs t s ns os es last u) (safe : Safe c t s)
    (old : Lead c a s) :
    ∀ x, u.lanes[a]? = some x → x.hit = none → c.cap ≤ x.count := by
  induction path with
  | done stop =>
    intro x pos
    have ended := DenseEnabled.empty.mp ((DenseEnabled.join safe multi).mp stop)
    exact (old x pos).2 (ended _ (List.mem_of_getElem? pos))
  | more taken step _ ih =>
    exact ih (DenseLocks.advance H safe step) (lead_step H sel ha multi safe old taken step)

theorem priority_bound {ns : List Signal} {os : List Observation} {es : List Exposure}
    {last : Nat} {u : Pool} (sel : r.select = selector (priority a))
    (ha : a < 2) (multi : 16 < c.bits)
    (path : Walk r H c hs t c.initial ns os es last u) :
    ∀ x, u.lanes[a]? = some x → x.hit = none → c.cap ≤ x.count := by
  apply priority_terminal sel ha multi path (DenseLocks.start _ _)
  intro y pos
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? pos)
  have posCap : 0 < c.cap := by
    have eq : c.cap = DenseRank.cap := ite_eq_right (by omega)
    rw [eq,DenseRank.constants.1]
    decide
  refine ⟨fun _ => rfl,?_⟩
  intro done
  change c.resume 0 = .done at done
  simp only [Input.resume,ite_eq_left posCap] at done
  split at done <;> contradiction

end

/-! ## Bounds at a join, derived from the path -/

structure Slice (H : Oracle) (c : Input) (w : Nat) (ns : List Nat)
    (es : List Exposure) : Prop where
  wide : 16 < c.bits
  len : ns.length = 2
  account : Account H c ns es
  best : ResultOK H c es w
  lanes : ∀ i < 2, ∃ hit, ClosedLane H c i (atLane ns i) hit

/-- This lane used its entire available prefix. The hit need not
have won the race. -/
def Full (H : Oracle) (c : Input) (i n : Nat) :=
  n = cap ∨ ∃ k, n = k+1 ∧ DenseSerial.passes H c (addr i k) = true

def PriorityEnd (S : Source) (H : Oracle) (c : Input) (ns : List Nat) :=
  ∀ i < 2, S = priority i → Full H c i (atLane ns i)

section
variable {H : Oracle} {c : Input} {s u : Pool} {t i sid k last w : Nat}
variable {es fs : List Exposure} {ns ms : List Nat} {os : List Observation}
variable {signals : List Signal} {m : Nat} {r : Route m} {hs : List Notice}
variable {S : Source} {js : List Job} {j : Job} {ops : List Op}

theorem lane_at {xs : List Lane} {x : Lane} (pos : xs[i]? = some x) :
    atLane (xs.map Lane.count) i = x.count := by
  simp [atLane,List.getElem?_map,pos]

theorem from_segment (wide : 16 < c.bits)
    (path : Segment H c sid t c.initial signals os es last u) :
    Slice H c u.best (u.lanes.map Lane.count) es := by
  obtain ⟨len,each⟩ := lane_report wide path
  refine ⟨wide,by rw [List.length_map,len],DenseBill.tally path,
    DenseMinimum.closed (es := es) wide path (DenseLocks.start _ _)
      (DenseMinimum.initial _ _ _) (fun _ h => h),?_⟩
  intro a lt
  have ha : a < u.lanes.length := by omega
  have pos := List.getElem?_eq_getElem ha
  rw [lane_at pos]
  exact ⟨u.lanes[a].hit,each a _ _ (by simp only [List.getElem?_map,pos,Option.map_some])
    (by simp only [List.getElem?_map,pos,Option.map_some])⟩

theorem from_walk (wide : 16 < c.bits) (sel : r.select = selector S)
    (path : Walk r H c hs t c.initial signals os es last u) :
    Slice H c u.best (u.lanes.map Lane.count) es ∧
    PriorityEnd S H c (u.lanes.map Lane.count) := by
  have a := from_segment wide (DenseParallelFifth.segment path)
  refine ⟨a,?_⟩
  intro i lt same
  subst S
  have len := a.len
  rw [List.length_map] at len
  have hi : i < u.lanes.length := by omega
  have pos := List.getElem?_eq_getElem hi
  rw [lane_at pos]
  have terminal := priority_bound sel lt wide path _ pos
  have done : ClosedLane H c i u.lanes[i].count u.lanes[i].hit :=
    (lane_report wide (DenseParallelFifth.segment path)).2 i _ _
      (by simp only [List.getElem?_map,pos,Option.map_some])
      (by simp only [List.getElem?_map,pos,Option.map_some])
  rcases done.2.2 with ⟨miss,_⟩ | ⟨n,count,_,hit⟩
  · have eq : c.cap = cap := ite_eq_right (by omega)
    rw [eq] at terminal
    exact Or.inl (Nat.le_antisymm done.1 (terminal miss))
  · exact Or.inr ⟨n,count,hit⟩

theorem from_scan (pos : js[4]? = some j) (wide : 16 < j.key.bits)
    (ok : DenseParallelFifth.scan j t (input j).initial ops = some u) :
    Slice concrete (input j) (winner j) j.lengths (bill js ops) ∧
    ∀ i n hit, j.lengths[i]? = some n → j.passing[i]? = some hit →
      ClosedLane concrete (input j) i n hit := by
  obtain ⟨signals,path⟩ := DenseCausalSchedule.segment pos wide ok
  obtain ⟨_,_,counts,hits,best,_⟩ :=
    DenseParallelFifth.matched wide (DenseParallelFifth.scan_close ok)
  have a := from_segment (c := input j) wide path
  have h := (lane_report (c := input j) wide path).2
  rw [counts,best] at a
  rw [counts,hits] at h
  exact ⟨a,h⟩

theorem full_upper (a : Slice H c w ns es) (lane : i < 2) {n : Nat}
    (full : Full H c i n) : atLane ns i ≤ n := by
  obtain ⟨hit,cert⟩ := a.lanes i lane
  rcases full with rfl | ⟨k,rfl,pass⟩
  · exact cert.1
  · by_contra! gt
    have fail := cert.2.1 k gt
    rw [pass] at fail
    contradiction

theorem winner_exact (a : Slice H c w ns es) (lane : i < 2) (room : k < cap)
    (win : addr i k = w) :
    atLane ns i = k+1 := by
  have lo := lower a.wide a.account a.best lane room (le_of_eq win)
  have pass : DenseSerial.passes H c (addr i k) = true := by
    rcases a.best.best_ok with endCase | success
    · have h := DenseMinimum.bound lane room
      have size := DenseRank.constants.1
      unfold endIndex at h
      unfold sentinel at endCase
      omega
    · rw [win]
      exact success.2.2
  exact Nat.le_antisymm (full_upper a lane (.inr ⟨k,rfl,pass⟩)) lo

theorem exhausted (a : Slice H c sentinel ns es) (lane : i < 2) :
    atLane ns i = cap := by
  obtain ⟨_,cert⟩ := a.lanes i lane
  apply Nat.le_antisymm cert.1
  by_contra! small
  have h := DenseMinimum.bound lane small
  have size := DenseRank.constants.1
  unfold endIndex at h
  have le : addr i (atLane ns i) ≤ sentinel := by unfold sentinel; omega
  exact (Nat.lt_irrefl _) (lower a.wide a.account a.best lane small le)

/-- With two lanes a single coordinate can differ. When no nonce
succeeds both lanes exhaust. -/
theorem comparable (a : Slice H c w ns es) (b : Slice H c w ms fs) :
    Within ns ms ∨ Within ms ns := by
  rcases a.best.best_ok with endCase | ⟨small,_,_⟩
  · subst w
    left
    exact ⟨le_of_eq ((exhausted a (by decide : 0 < 2)).trans
      (exhausted b (by decide : 0 < 2)).symm),
      le_of_eq ((exhausted a (by decide : 1 < 2)).trans
      (exhausted b (by decide : 1 < 2)).symm)⟩
  · obtain ⟨p,lane,j,room,found⟩ := DenseMinimum.coordinates small
    have eq := (winner_exact a lane room found).trans (winner_exact b lane room found).symm
    unfold Within
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega

theorem raw_difference (a : Slice H c w ns es) (b : Slice H c w ms fs) :
    (seen es \ seen fs).card = excess ns ms :=
  raw_delta a.wide a.account b.account a.len b.len (comparable a b)

end

/-! ## Comparing two completed bills

The prefix and suffix below are the actual shared depot, outside
and verification reads. The new-cell charge removes collisions with
both of them. The per-search count alone does not do that.
-/

abbrev Log := List Exposure

def WithBill (H : Oracle) (c : Input) (w : Nat) (head tail : Log)
    (ns : List Nat) (xs : Log) :=
  ∃ es, Slice H c w ns es ∧ xs = head ++ (es ++ tail)

structure Transfer (m : Nat) (H : Oracle) (ns ms : List Nat)
    (xs ys : Log) : Prop where
  ordered : Within ns ms ∨ Within ms ns
  leftSub : Within ns ms → seen xs ⊆ seen ys
  rightSub : Within ms ns → seen ys ⊆ seen xs
  extraLeft : (seen xs \ seen ys).card ≤ excess ns ms
  extraRight : (seen ys \ seen xs).card ≤ excess ms ns
  bounded : seen xs ∪ seen ys ⊆ DenseDomain.domain m
  leftMass : (DenseJoint.tables m H (seen xs)).card =
    (DenseJoint.tables m H (seen xs ∪ seen ys)).card * (2^32)^(seen ys \ seen xs).card
  rightMass : (DenseJoint.tables m H (seen ys)).card =
    (DenseJoint.tables m H (seen xs ∪ seen ys)).card * (2^32)^(seen xs \ seen ys).card
  combined : (DenseJoint.tables m H (seen xs ∪ seen ys)).card *
    (2^32)^(seen xs ∪ seen ys).card = Fintype.card (Blocks.Table m)

section
variable {m : Nat} {H : Oracle} {c : Input} {w : Nat} {ns ms : List Nat}
variable {es fs xs ys head tail : Log}

theorem fresh (head tail es fs : Log) :
    seen (head ++ (es ++ tail)) \ seen (head ++ (fs ++ tail)) =
      (seen es \ seen fs) \ seen (head ++ tail) := by
  ext v
  simp only [DenseExposure.append,Finset.mem_sdiff,Finset.mem_union]
  tauto

theorem lift_sub (head tail : Log) (h : seen es ⊆ seen fs) :
    seen (head ++ (es ++ tail)) ⊆ seen (head ++ (fs ++ tail)) := by
  intro x hx
  simp only [DenseExposure.append,Finset.mem_union] at hx ⊢
  rcases hx with inHead | inMiddle | inTail
  · exact .inl inHead
  · exact .inr (.inl (h inMiddle))
  · exact .inr (.inr inTail)

theorem lift_charge (head tail : Log)
    (a : Slice H c w ns es) (b : Slice H c w ms fs) :
    (seen (head ++ (es ++ tail)) \ seen (head ++ (fs ++ tail))).card ≤
      excess ns ms := by
  rw [fresh,← raw_difference a b]
  exact Finset.card_le_card (fun _ mem => (Finset.mem_sdiff.mp mem).1)

theorem transfer (a : WithBill H c w head tail ns xs) (b : WithBill H c w head tail ms ys)
    (bound : seen ys ⊆ DenseDomain.domain m) : Transfer m H ns ms xs ys := by
  obtain ⟨es,sa,rfl⟩ := a
  obtain ⟨fs,sb,rfl⟩ := b
  have other := DenseCausalSchedule.substitute_bill sa.account bound
  have both := Finset.union_subset other bound
  refine ⟨comparable sa sb,
    fun h => lift_sub _ _ (sub_of_counts sa.wide sa.account sb.account h),
    fun h => lift_sub _ _ (sub_of_counts sb.wide sb.account sa.account h),
    lift_charge _ _ sa sb,lift_charge _ _ sb sa,both,split_mass m H other bound,
    ?_,DenseJoint.mass both H⟩
  rw [Finset.union_comm]
  exact split_mass m H bound other

/-- Both maximal endpoints are attained by fixed programs chosen
without the table. Their union covers even a checked physical scan
whose schedule has no asserted causal implementation. -/
theorem cover {ls rs : List Nat} {left right : Log}
    (a : WithBill H c w head tail ls left) (b : WithBill H c w head tail rs right)
    (lo : PriorityEnd (priority 0) H c ls) (hi : PriorityEnd (priority 1) H c rs)
    (x : WithBill H c w head tail ns xs) :
    atLane ns 0 ≤ atLane ls 0 ∧ atLane ns 1 ≤ atLane rs 1 ∧
    seen xs ⊆ seen (left ++ right) := by
  obtain ⟨es,sa,rfl⟩ := a
  obtain ⟨fs,sb,rfl⟩ := b
  obtain ⟨zs,sz,rfl⟩ := x
  have h0 := full_upper sz (by decide : 0 < 2) (lo 0 (by decide) rfl)
  have h1 := full_upper sz (by decide : 1 < 2) (hi 1 (by decide) rfl)
  refine ⟨h0,h1,?_⟩
  rw [DenseExposure.append (head ++ (es ++ tail))]
  rcases comparable sa sb with ab | ba
  · have h : Within ns rs := ⟨h0.trans ab.1,h1⟩
    intro v hv
    exact Finset.mem_union.mpr (.inr (lift_sub head tail
      (sub_of_counts sz.wide sz.account sb.account h) hv))
  · have h : Within ns ls := ⟨h0,h1.trans ba.2⟩
    intro v hv
    exact Finset.mem_union.mpr (.inl (lift_sub head tail
      (sub_of_counts sz.wide sz.account sa.account h) hv))

end

/-! ## Registered public callers on the original table space -/

open DenseCausalSchedule (initialLog suffix laneCounts observedLog verdict)
open DenseBatchPosting (publicRun)

def countsAt (S : Source) (m : Nat) (jobs : Masks.Jobs) (base : View)
    (e : Words) (H : Oracle) :=
  match (publicRun m jobs base e (selector S) H).value.cursor.mode with
  | .verify rep => rep.counts
  | _ => []

theorem first_caller (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words) :
    DenseCausalSchedule.run (priority 0) m jobs base e =
      DenseRegisteredPrior.run (fun _ _ => none) m jobs base e := rfl

def envelope (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words) :=
  joint (DenseCausalSchedule.run (priority 0) m jobs base e)
    (DenseCausalSchedule.run (priority 1) m jobs base e)

section
variable {m : Nat} {jobs : Masks.Jobs} {base : View} {e : Words}

/-- Unconditional on reaching the fifth launch. Negative paths and
nonpublication remain on their original tables. -/
theorem all_paths (room : base.tops.length + e.length + 128 ≤ m+10) :
    let z := envelope m jobs base e
    Checked m z ∧
    (∑ path ∈ DenseJournal.paths m z, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) ∧
    ∀ S : Source,
      let q := DenseCausalSchedule.run S m jobs base e
      Checked m q ∧
      (∑ path ∈ DenseJournal.paths m (joint q z), DenseJournal.weight m path) =
        Fintype.card (Blocks.Table m) ∧
      ∀ keep : DenseJournal.Entry Frame → Prop,
        (∑ path ∈ (DenseJournal.paths m (joint q z)).filter (fun p => keep p.value.1),
          DenseJournal.weight m path) =
        ∑ path ∈ (DenseJournal.paths m q).filter keep, DenseJournal.weight m path := by
  intro z
  have ok : Checked m z := joint_checked
    (DenseCausalSchedule.checked (priority 0) m jobs base e room)
    (DenseCausalSchedule.checked (priority 1) m jobs base e room)
  refine ⟨ok,DenseJournal.conservation ok,?_⟩
  intro S q
  have qa : Checked m q := DenseCausalSchedule.checked S m jobs base e room
  have both := partition qa ok
  exact ⟨qa,both.1,both.2.1⟩

def Modeled (H : Oracle) (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words)
    (c : Input) (w : Nat) (S : Source) :=
  let ns := countsAt S m jobs base e H
  WithBill H c w (initialLog jobs base e H) (suffix H (key c w))
    ns (DenseCausalSchedule.run S m jobs base e H).log ∧ PriorityEnd S H c ns

/-- Only the outside launch is required. The continuation includes the
single verification read on failure and the original link log on pass. -/
theorem modeled (eight : base.tops.length = 8) (top : Masks.TopOK base.tops = true)
    (space : 192 ≤ m+10) (H : Oracle) {seed : Seed}
    (hit : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs base H) e H).value = some seed) :
    ∃ w, ∀ S : Source, Modeled H m jobs base e (spec seed) w S := by
  obtain ⟨r,f,ks,w,_,_,all⟩ :=
    DenseCausalSchedule.all_tables m jobs base e eight top space H hit
  refine ⟨w,?_⟩
  intro S
  obtain ⟨_,ns,os,reads,last,u,path,_,best,_,_,_,joined,order⟩ := all S
  have wide : 16 < (spec seed).bits := by change 16 < 21; decide
  obtain ⟨a,b⟩ := from_walk (S := S) (r := DenseBatchPosting.route m
    (DenseBatchPosting.config jobs base e false H) (selector S)) wide rfl path
  have counts : countsAt S m jobs base e H = u.lanes.map Lane.count := by
    rewrite [countsAt,joined]
    rfl
  rw [best] at a
  dsimp only [Modeled]
  rw [counts]
  exact ⟨⟨reads,a,order.trans (List.append_assoc ..)⟩,b⟩

theorem envelope_covers {H : Oracle} {c : Input} {w : Nat} {xs : Log} {ns : List Nat}
    (all : ∀ S : Source, Modeled H m jobs base e c w S)
    (a : WithBill H c w (initialLog jobs base e H) (suffix H (key c w)) ns xs) :
    atLane ns 0 ≤ atLane (countsAt (priority 0) m jobs base e H) 0 ∧
    atLane ns 1 ≤ atLane (countsAt (priority 1) m jobs base e H) 1 ∧
    seen xs ⊆ seen (envelope m jobs base e H).log := by
  have l := all (priority 0)
  have r := all (priority 1)
  exact cover l.1 r.1 l.2 r.2 a

theorem across (eight : base.tops.length = 8) (top : Masks.TopOK base.tops = true)
    (space : 192 ≤ m+10) (room : base.tops.length + e.length + 128 ≤ m+10)
    (H : Oracle) {seed : Seed}
    (hit : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs base H) e H).value = some seed)
    (S T : Source) :
    let p := DenseCausalSchedule.run S m jobs base e
    let q := DenseCausalSchedule.run T m jobs base e
    let z := envelope m jobs base e
    let ns := countsAt S m jobs base e H
    let ms := countsAt T m jobs base e H
    Transfer m H ns ms (p H).log (q H).log ∧
    seen (p H).log ⊆ seen (z H).log ∧
    DenseJournal.weight m (p H) =
      DenseJournal.weight m (z H) * (2^32)^(seen (z H).log \ seen (p H).log).card ∧
    ∀ G, z G = z H → p G = p H := by
  intro p q z ns ms
  obtain ⟨w,all⟩ := modeled eight top space H hit
  have qa : Checked m q := DenseCausalSchedule.checked T m jobs base e room
  have pa : Checked m p := DenseCausalSchedule.checked S m jobs base e room
  have za : Checked m z := (all_paths (jobs := jobs) room).1
  have sub : seen (p H).log ⊆ seen (z H).log :=
    (envelope_covers all (all S).1).2.2
  refine ⟨transfer (all S).1 (all T).1 (qa.bound H),sub,?_,?_⟩
  · rw [← DenseJournal.free pa,← DenseJournal.free za,by_cells pa,by_cells za]
    have eq := split_mass m H (pa.bound H) (za.bound H)
    rw [Finset.union_eq_right.mpr sub] at eq
    exact eq
  · intro G eq
    exact (DenseJournal.agrees pa H G).mpr fun x hx =>
      (DenseJournal.agrees za H G).mp eq x (sub hx)

end

/-! ## Transfer of a numerator

A test here concerns a set of exposed words and is increasing under
inclusion. For example it can ask whether any address in an independently
declared set was exposed. A schedule comparison, an ordered trace test
or an assertion of acceptance need not have this property.

Use a separate event U on original tables for every uncovered case
of interest, including physical interruptions. Taking U to be True
charges the entire population. No probabilities are conditioned on
having reached the fifth launch.
-/

section
variable {m : Nat} {jobs : Masks.Jobs} {base : View} {e : Words}

def Increasing (test : Finset Cell → Prop) :=
  ∀ x y, x ⊆ y → test x → test y

def Possible (jobs : Masks.Jobs) (base : View) (e : Words) (H : Oracle)
    (test : Finset Cell → Prop) : Prop :=
  ∃ seed start signals records reads last u,
    DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs base H) e H).value = some seed ∧
    Segment H (spec seed) 4 start (spec seed).initial signals records reads last u ∧
    test (seen (initialLog jobs base e H ++
      (reads ++ suffix H (key (spec seed) u.best))))

theorem possible_bound (eight : base.tops.length = 8) (top : Masks.TopOK base.tops = true)
    (space : 192 ≤ m+10) {H : Oracle} {test : Finset Cell → Prop}
    (inc : Increasing test) (h : Possible jobs base e H test) :
    test (seen (envelope m jobs base e H).log) := by
  obtain ⟨seed,start,signals,records,reads,last,u,launch,path,taken⟩ := h
  obtain ⟨w,all⟩ := modeled eight top space H launch
  have wide : 16 < (spec seed).bits := by change 16 < 21; decide
  have a := from_segment wide path
  obtain ⟨es,b,_⟩ := (all (priority 0)).1
  have eq := DenseMinimum.unique a.best b.best
  rw [eq] at a taken
  have actual : WithBill H (spec seed) w (initialLog jobs base e H)
      (suffix H (key (spec seed) w)) (u.lanes.map Lane.count)
      (initialLog jobs base e H ++ (reads ++ suffix H (key (spec seed) w))) :=
    ⟨reads,a,rfl⟩
  exact inc _ _ (envelope_covers all actual).2.2 taken

def bucket (p : Blocks.Table m → Prop) := Finset.univ.filter p

theorem mem_bucket {p : Blocks.Table m → Prop} {t : Blocks.Table m} :
    t ∈ bucket p ↔ t ∈ (Finset.univ : Finset (Blocks.Table m)) ∧ p t := by
  simp only [bucket,Finset.mem_filter]

def number (p : Blocks.Table m → Prop) : Nat := (bucket p).card

def price {α : Type} (q : Call α) (m : Nat) (keep : DenseJournal.Entry α → Prop) :=
  ∑ x ∈ (DenseJournal.paths m q).filter keep, DenseJournal.weight m x

theorem charge {α : Type} {q : Call α} (ok : Checked m q) (keep : DenseJournal.Entry α → Prop) :
    number (fun t : Blocks.Table m => keep (q (DenseDomain.oracle t))) = price q m keep :=
  DenseJournal.group ok keep

theorem disjoint_count (a b : Blocks.Table m → Prop) :
    number (fun t => a t ∨ b t) = number a + number (fun t => ¬a t ∧ b t) := by
  have eq : bucket (fun t => a t ∨ b t) =
      bucket a ∪ bucket (fun t => ¬a t ∧ b t) := by
    ext t
    simp only [bucket,Finset.mem_union,Finset.mem_filter]
    tauto
  have sep : Disjoint (bucket a) (bucket (fun t => ¬a t ∧ b t)) := by
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      (mem_bucket.mp hb).2.1 (mem_bucket.mp ha).2
  unfold number
  rw [eq,Finset.card_union_of_disjoint sep]

theorem extra_witness {test : Finset Cell → Prop} (inc : Increasing test)
    {xs ys : Log} (extra : ¬test (seen xs) ∧ test (seen ys)) :
    0 < (seen ys \ seen xs).card := by
  by_contra! zero
  apply extra.1
  refine inc _ _ ?_ extra.2
  intro c mem
  by_contra missing
  have pos := Finset.card_pos.mpr
    (show (seen ys \ seen xs).Nonempty from ⟨c,Finset.mem_sdiff.mpr ⟨mem,missing⟩⟩)
  omega

/-- Pay the original caller once, then the additional event on the
joint paths, then uncovered original tables once. The joint paths
charge distinct words using joint_factor. Neither priority is selected
by the result. In particular the table count is not multiplied by
the number of possible schedules. -/
theorem population (S : Source) (eight : base.tops.length = 8)
    (top : Masks.TopOK base.tops = true) (space : 192 ≤ m+10)
    (room : base.tops.length + e.length + 128 ≤ m+10)
    (test : Finset Cell → Prop) (inc : Increasing test) (U : Blocks.Table m → Prop) :
    let q := DenseCausalSchedule.run S m jobs base e
    let z := envelope m jobs base e
    let y := joint q z
    let old := price q m (fun p => test (seen p.log))
    let extra := price y m (fun p =>
      ¬test (seen p.value.1.log) ∧ test (seen p.value.2.log))
    let rest := number (fun t : Blocks.Table m =>
      ¬(test (seen (q (DenseDomain.oracle t)).log) ∨
        test (seen (z (DenseDomain.oracle t)).log)) ∧ U t)
    number (fun t : Blocks.Table m =>
      Possible jobs base e (DenseDomain.oracle t) test ∨ U t) ≤ old + extra + rest ∧
    old + extra + rest ≤ Fintype.card (Blocks.Table m) := by
  intro q z y old extra rest
  let A := fun t : Blocks.Table m => test (seen (q (DenseDomain.oracle t)).log)
  let B := fun t : Blocks.Table m => test (seen (z (DenseDomain.oracle t)).log)
  have good : Checked m q := DenseCausalSchedule.checked S m jobs base e room
  have ok : Checked m y := joint_checked good (all_paths (jobs := jobs) room).1
  have paid : number A = old :=
    charge good (fun p => test (seen p.log))
  have added : number (fun t => ¬A t ∧ B t) = extra :=
    charge ok (fun p => ¬test (seen p.value.1.log) ∧ test (seen p.value.2.log))
  have eq : number (fun t => (A t ∨ B t) ∨ U t) = old + extra + rest := by
    rw [disjoint_count (fun t => A t ∨ B t) U,disjoint_count A B,paid,added]
  rw [← eq]
  unfold number
  constructor
  · apply Finset.card_le_card
    intro t mem
    obtain ⟨here,h | h⟩ := mem_bucket.mp mem
    · exact mem_bucket.mpr ⟨here,.inl (.inr (possible_bound eight top space inc h))⟩
    · exact mem_bucket.mpr ⟨here,.inr h⟩
  · exact Finset.card_le_univ _

end

/-! ## The original joint work-gate experiment

Use the registered joint sample unchanged. The single comparison
below is a way to price the whole union. Do not add a second work
comparison to a budget that has already paid for that same union.
No numerical allowance for new cells is assumed.
-/

section
open DenseFirstJoint (Population sample chance)
open Blocks.WorkQuantum.Bounded.Poly (avg)
attribute [local instance 2000] instFintypeProd
attribute [local instance] DenseFirstJoint.atKeyFinite DenseFirstJoint.familyFinite

variable {m : Nat} {jobs : Masks.Jobs} {base : View} {e : Words}

theorem gate (E K : Population m → Prop) (b : Finset (Blocks.Table m))
    (covering : ∀ x, K x → sample x ∈ b) :
    chance E ≤ chance (fun x => E x ∧ ¬K x) +
      ((b.card : ℚ) / Fintype.card (Blocks.Table m) + 2 / (2 : ℚ)^256) := by
  let f : Blocks.Table m → ℚ := fun t => if t ∈ b then 1 else 0
  have cmp := DenseWorkGate.experiment f (by intro t; unfold f; split <;> norm_num)
  have avg_eq : avg f = (b.card : ℚ) / Fintype.card (Blocks.Table m) := by
    simp [avg,f]
  have le : avg (fun x => f (sample x)) - avg f ≤ 2 / (2 : ℚ)^256 :=
    (abs_le.mp cmp).2
  have mono : chance E ≤ chance (fun x => E x ∧ ¬K x) + avg (fun x => f (sample x)) := by
    unfold chance avg
    rw [← add_div,← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro x _
    by_cases h : E x
    · by_cases k : K x
      · simp [h,k,f,covering x k]
      · simp [h,k,f]
        all_goals split <;> norm_num
    · simp [h,f]
      all_goals split <;> norm_num
  rw [← avg_eq]
  have bound : avg (fun x => f (sample x)) ≤ avg f + 2 / (2 : ℚ)^256 := by
    exact (sub_le_iff_le_add.mp le).trans_eq (add_comm _ _)
  exact mono.trans (add_le_add_right bound _)

/-- E may use the entire physical attempt history on the original
pair. On E, failure of coverage by any complete allowed fifth job
stays in the first summand. The two integer prices are disjoint.
In particular the second is not the price of an independent draw. -/
theorem joint_population (S : Source) (eight : base.tops.length = 8)
    (top : Masks.TopOK base.tops = true) (space : 192 ≤ m+10)
    (room : base.tops.length + e.length + 128 ≤ m+10)
    (test : Finset Cell → Prop) (inc : Increasing test) (E : Population m → Prop) :
    let q := DenseCausalSchedule.run S m jobs base e
    let z := envelope m jobs base e
    let y := joint q z
    let old := price q m (fun p => test (seen p.log))
    let extra := price y m (fun p =>
      ¬test (seen p.value.1.log) ∧ test (seen p.value.2.log))
    let K := fun x : Population m =>
      Possible jobs base e (DenseDomain.oracle (sample x)) test
    chance E ≤ chance (fun x => E x ∧ ¬K x) +
      (((old + extra : Nat) : ℚ) / Fintype.card (Blocks.Table m) + 2 / (2 : ℚ)^256) ∧
    old + extra ≤ Fintype.card (Blocks.Table m) ∧
    ∀ x, K x → ¬test (seen (q (DenseDomain.oracle (sample x))).log) →
      0 < (seen (z (DenseDomain.oracle (sample x))).log \
           seen (q (DenseDomain.oracle (sample x))).log).card := by
  intro q z y old extra K
  let A := fun t : Blocks.Table m => test (seen (q (DenseDomain.oracle t)).log)
  let B := fun t : Blocks.Table m => test (seen (z (DenseDomain.oracle t)).log)
  let b := bucket (fun t => A t ∨ B t)
  have good : Checked m q := DenseCausalSchedule.checked S m jobs base e room
  have ok : Checked m y := joint_checked good (all_paths (jobs := jobs) room).1
  have paid : number A = old := charge good (fun p => test (seen p.log))
  have added : number (fun t => ¬A t ∧ B t) = extra :=
    charge ok (fun p => ¬test (seen p.value.1.log) ∧ test (seen p.value.2.log))
  have eq : b.card = old + extra := by
    change number (fun t => A t ∨ B t) = _
    rw [disjoint_count A B,paid,added]
  have covered (x : Population m) (kx : K x) : B (sample x) :=
    possible_bound eight top space inc kx
  have incl (x : Population m) (kx : K x) : sample x ∈ b := by
    exact mem_bucket.mpr ⟨Finset.mem_univ _,.inr (covered x kx)⟩
  refine ⟨?_,?_,fun x hx no => extra_witness inc ⟨no,covered x hx⟩⟩
  · rw [← eq]
    exact gate E K b incl
  · rw [← eq]
    exact Finset.card_le_univ _

end

/-! ## Connection to the registered capture -/

open DenseBatchPosting (Arrival Returns)
open DenseParallelFifth (closed)
open DenseRegisteredPrior (Capture)
open DensePhysicalStream (selectOps)

section
variable {m : Nat} {jobs : Masks.Jobs} {base : View} {e : Words}
variable {receipt : DenseBatchPosting.Receipt} {f : Frame} {ks : List Words}
variable {j : Job} {js : List Job} {ops : List Op} {os : List Observation}
variable {a : Capture} {u : DenseWhir.Fold} {stop : State} {pol : DenseContest.Policy}

theorem from_arrival (S : Source) (eight : base.tops.length = 8)
    (w : Returns (DenseBatchPosting.config jobs base e false concrete) concrete receipt)
    (path : Arrival m (DenseBatchPosting.config jobs base e false concrete) concrete receipt f ks)
    (cfg : input j = spec (DenseBatchPosting.output
      (DenseBatchPosting.config jobs base e false concrete) concrete receipt).2)
    (paid : Slice concrete (input j) (winner j) j.lengths (bill js ops)) :
    Modeled concrete m jobs base e (input j) (winner j) S := by
  let z := DenseCausalSchedule.run S m jobs base e concrete
  let addr := key (input j) (winner j)
  have h := DenseBatchPosting.handoff path w (selector S)
  dsimp only at h
  rw [← cfg] at h
  obtain ⟨signals,records,reads,last,u,walk,ran,_,_⟩ := h
  have wide : 16 < (input j).bits := by rw [cfg]; change 16 < 21; decide
  obtain ⟨a,p⟩ := from_walk (S := S) (r := DenseBatchPosting.route m
    (DenseBatchPosting.config jobs base e false concrete) (selector S)) wide rfl walk
  have same := DenseMinimum.unique a.best paid.best
  have joined := DenseCausalSchedule.with_depot S m jobs base e concrete eight w ran
  let frame := closed (input j) (opening f (input j)) signals records last u
  have cur : frame.cursor = ⟨last+1,4,.verify (DenseDriver.summary (input j) u)⟩ := rfl
  have bits : (input j).bits = 21 := congrArg Input.bits cfg
  have tail : (DenseFifthDelivery.resume m 31 frame concrete).log =
      suffix concrete (key (input j) u.best) := DenseCausalSchedule.suffix_eq m concrete cur rfl bits
  rw [same] at tail a
  have eq : z.log = initialLog jobs base e concrete ++ (reads ++ suffix concrete addr) := by
    unfold z
    rw [DenseCausalSchedule.ledger,DenseCausalSchedule.resumed,DenseJournal.nextCall,joined]
    change ((DenseDepot.build (leaves jobs) concrete).log ++
        ((DenseOutside.run (jobs 6) (DenseSavedCall.source jobs base concrete) e concrete).log ++
        reads)) ++ (DenseFifthDelivery.resume m 31 frame concrete).log = _
    rw [tail]
    simp only [initialLog,addr,List.append_assoc]
  have counts : u.lanes.map DenseWorkers.Lane.count = countsAt S m jobs base e concrete := by
    rewrite [countsAt,joined]
    rfl
  dsimp only [Modeled]
  rw [← counts]
  exact ⟨⟨reads,a,eq⟩,p⟩

/-- No reference to the producer wire or to an accepted scheduler.
A checked scan binds the counts, hits, ticket permutation and minimum. -/
structure Measured (js : List Job) (os : List Observation) (j : Job) : Prop where
  pos : js[4]? = some j
  bits : j.key.bits = 21
  extent : (selectOps js 4 j os).length = DenseJobClock.work j
  scan : ∃ z, DenseParallelFifth.scan j (DensePhysicalStream.base js 4+1)
    (input j).initial (selectOps js 4 j os) = some z
  paid : DenseCausalSchedule.PaidSlice js j (DensePhysicalStream.base js 4+1)
    (selectOps js 4 j os)
  slice : Slice concrete (input j) (winner j) j.lengths (bill js (selectOps js 4 j os))
  lane : ∀ i n hit, j.lengths[i]? = some n → j.passing[i]? = some hit →
    ClosedLane concrete (input j) i n hit

theorem measure (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop)
    (past : 4 < stop.sid) (pos : js[4]? = some j) (bits : j.key.bits = 21) :
    Measured js os j := by
  obtain ⟨_,time,len,_,z,_,_,_,scan⟩ := DensePhysicalStream.interval steps pos past
  rw [DensePhysicalStream.fifth_scan,time] at scan
  have wide : 16 < j.key.bits := by omega
  obtain ⟨charge,lanes⟩ := from_scan pos wide scan
  exact ⟨pos,bits,len,⟨z,scan⟩,DenseCausalSchedule.physical_account pos wide scan,charge,lanes⟩

theorem inspected (ok : a.inspect = some (u,js,os,stop)) :
    ∃ session j, DenseRegisteredPrior.Checked a u session js os stop ∧ Measured js os j := by
  obtain ⟨session,checked⟩ := DenseRegisteredPrior.inspect ok
  obtain ⟨j,_,_,raw,_⟩ := DenseParallelFifth.received checked.verified
    checked.plan checked.steps checked.done
  have bits : j.key.bits = 21 := congrArg Input.bits raw.cfg
  have past : 4 < stop.sid := by rw [(DenseWorkers.closed checked.done).2.2.1]; decide
  exact ⟨session,j,checked,measure checked.steps past raw.pos bits⟩

/-- Exact consumer-side association. Use the checked fifth input in
the slot returned by the generated prior. The selector used in receipt
only supplies a route for the previous four searches. -/
theorem source {s : DenseReceived.Session} (space : 192 ≤ m+10)
    (checked : DenseRegisteredPrior.Checked a u s js os stop)
    (link : a.sourceOK jobs pol base = true) (data : Measured js os j) :
    base.tops.length + a.e.length + 128 ≤ m+10 ∧
    ∀ S : Source, Modeled concrete m jobs base a.e (input j) (winner j) S := by
  obtain ⟨view,tape,large⟩ := DenseRegisteredPrior.source_fields checked.verified link
  have top := checked.top
  have h := checked.verified
  rw [view] at top h
  rw [tape] at h
  have eight : base.tops.length = 8 := (DenseGkrPosted.front_room h.front).1
  have width : a.e.length = 42 := (DenseGkrPosted.front_room h.front).2.1
  obtain ⟨pkt,hit⟩ := (DenseRegisteredPrior.issued_iff (v := base) (jobs := jobs)
    (pol := pol) (e := a.e) top eight).mpr large
  obtain ⟨r,f,ks,w,path,atFour,_,_,_,_,_,slot,_⟩ :=
    DenseBatchPosting.receipt eight top space hit (a.tail jobs pol base)
      h checked.plan false (selector (priority 0))
  rw [DenseBatchPosting.Slot,List.getElem?_map,data.pos,Option.map_some] at slot
  have seedEq := congrArg Prod.snd (Option.some.inj (atFour.symm.trans path.actual))
  have cfg := (Option.some.inj slot).trans (congrArg spec seedEq)
  exact ⟨by omega,fun S => from_arrival S eight w path cfg data.slice⟩

/-- The caller's actual weight and the physical agreement set are
both measured inside the same original table space. The comparison
does not assume any agreement on operations, counts or success of a
scheduler check. -/
theorem registered (space : 192 ≤ m+10) (ok : a.inspect = some (u,js,os,stop))
    (link : a.sourceOK jobs pol base = true) :
    ∃ s j, DenseRegisteredPrior.Checked a u s js os stop ∧ Measured js os j ∧
      let xs := observedLog jobs base a.e js j (selectOps js 4 j os)
      let z := envelope m jobs base a.e
      seen xs ⊆ seen (z concrete).log ∧
      (DenseJoint.tables m concrete (seen xs)).card =
        DenseJournal.weight m (z concrete) * (2^32)^(seen (z concrete).log \ seen xs).card ∧
      ∀ S : Source,
        let q := DenseCausalSchedule.run S m jobs base a.e
        let ms := laneCounts S m jobs base a.e
        Checked m q ∧
        (∑ path ∈ DenseJournal.paths m q, DenseJournal.weight m path) =
          Fintype.card (Blocks.Table m) ∧
        Modeled concrete m jobs base a.e (input j) (winner j) S ∧
        Transfer m concrete j.lengths ms xs (q concrete).log ∧
        DenseJournal.weight m (q concrete) =
          (DenseJoint.tables m concrete (seen xs ∪ seen (q concrete).log)).card *
            (2^32)^(seen xs \ seen (q concrete).log).card := by
  obtain ⟨s,j,checked,data⟩ := inspected ok
  obtain ⟨room,all⟩ := source space checked link data
  refine ⟨s,j,checked,data,?_⟩
  intro xs z
  have physical : WithBill concrete (input j) (winner j) (initialLog jobs base a.e concrete)
      (suffix concrete (key (input j) (winner j))) j.lengths xs :=
    ⟨_,data.slice,rfl⟩
  have sub : seen xs ⊆ seen (z concrete).log := (envelope_covers all physical).2.2
  have zc : Checked m z := (all_paths (jobs := jobs) room).1
  refine ⟨sub,?_,?_⟩
  · have bound : seen xs ⊆ DenseDomain.domain m := fun _ h => zc.bound concrete (sub h)
    have eq := split_mass m concrete bound (zc.bound concrete)
    rw [Finset.union_eq_right.mpr sub] at eq
    rw [← DenseJournal.free zc,by_cells zc]
    exact eq
  · intro S q ms
    have good : Checked m q := DenseCausalSchedule.checked S m jobs base a.e room
    have tr := transfer physical (all S).1 (good.bound concrete)
    refine ⟨good,DenseJournal.conservation good,all S,tr,?_⟩
    rw [← DenseJournal.free good,by_cells good]
    exact tr.rightMass

end

/-! ## dense67a

The constants here are measurements to compare against the actual
job record. Neither the priorities nor their inputs use them. In
particular the winning nonce is derived, not a field of the fixture.
-/

namespace Dense67a

def lengths : List Nat := [1048576,977802]
def hits : List (Option Nat) := [none,some 1960841]

structure Fields (j : Job) : Prop where
  counts : j.lengths = lengths
  results : j.passing = hits

def fieldsOK (j : Job) : Bool := decide (j.lengths = lengths ∧ j.passing = hits)

theorem fields_iff (j : Job) : fieldsOK j = true ↔ Fields j := by
  rw [fieldsOK,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.counts,h.results⟩⟩

section
variable {j : Job} {js : List Job} {os : List Observation}
variable {ops : List Op} {t m : Nat} {u : Pool} {stop : State}
variable {ns : List Nat} {es : Log} {H : Oracle} {c : Input}

theorem arithmetic : addr 1 977801 = 1960841 ∧ addr 0 983039 = 1900543 ∧
    addr 0 983040 = 1966080 ∧ addr 0 1048576 = 2097152 ∧
    983039 < cap ∧ 977801 < cap ∧ 1048576 < cap ∧
    1960841 < endIndex ∧ 1960841 < sentinel := by decide +kernel

theorem measured_clock (data : Measured js os j) (v : Fields j)
    (start : DensePhysicalStream.base js 4 = 7828) :
    (selectOps js 4 j os).length = 4052789 ∧
    DensePhysicalStream.joinCount js 4 j = 4060619 ∧
    DensePhysicalStream.base js 4 + DenseJobClock.ticks j = 4060621 ∧
    (bill js (selectOps js 4 j os)).length = 2026378 := by
  have work : DenseJobClock.work j = 4052789 := by
    simp only [DenseJobClock.work,v.counts,v.results,DenseJobClock.closedCost,
      DenseJobClock.cost,Job.cap,data.bits]
    all_goals decide +kernel
  rw [data.extent,DensePhysicalStream.joinCount,DenseJobClock.ticks,start,work,
    data.paid.account.count,v.counts]
  all_goals decide +kernel

theorem measured_results (data : Measured js os j) (v : Fields j) :
    AllMiss concrete (input j) 0 1048576 ∧
    AllMiss concrete (input j) 1 977801 ∧
    DenseSerial.passes concrete (input j) (addr 1 977801) = true ∧ winner j = 1960841 := by
  have lanes := data.lane
  rw [v.counts,v.results] at lanes
  have zero := lanes 0 1048576 none rfl rfl
  have one := lanes 1 977802 (some 1960841) rfl rfl
  have miss0 : AllMiss concrete (input j) 0 1048576 := by
    rcases zero.2.2 with h|⟨_,_,bad,_⟩
    · exact h.2.2
    · contradiction
  have miss1 : AllMiss concrete (input j) 1 977801 :=
    fun k lt => one.2.1 k (by omega)
  have hit : DenseSerial.passes concrete (input j) (addr 1 977801) = true := by
    rcases one.2.2 with ⟨bad,_⟩ | ⟨k,count,_,pass⟩
    · contradiction
    · have h : k = 977801 := by omega
      rw [h] at pass
      exact pass
  refine ⟨miss0,miss1,hit,?_⟩
  have res := data.slice.best
  obtain ⟨keyEq,_,_,_,_,_,_,small,limitEq⟩ := arithmetic
  rw [keyEq] at hit
  have upper : winner j ≤ 1960841 := by
    by_contra! lt
    have fail := (res.smaller 1960841 small lt).2
    rw [hit] at fail
    contradiction
  apply Nat.le_antisymm upper
  by_contra! lt
  rcases res.best_ok with endCase | ⟨room,_,pass⟩
  · omega
  obtain ⟨i,lane,k,_,eq⟩ := DenseMinimum.coordinates room
  rw [← eq] at pass lt
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have below : k < 1048576 := by
      apply (DenseMinimum.monotone 0).lt_iff_lt.mp
      rw [arithmetic.2.2.2.1]
      omega
    rw [miss0 k below] at pass
    contradiction
  · have below : k < 977801 := by
      apply (DenseMinimum.monotone 1).lt_iff_lt.mp
      rw [keyEq]
      exact lt
    rw [miss1 k below] at pass
    contradiction

/-- An independent upper endpoint uses actual responses, but only as
a conclusion about what the already-fixed priority will do. -/
theorem strictly_longer {n : Nat}
    (miss : AllMiss H c 0 1048576) (done : Full H c 0 n) : 1048576 < n := by
  rcases done with rfl | ⟨k,rfl,pass⟩
  · have size := DenseRank.constants.1
    omega
  · by_contra! le
    rw [miss k (by omega)] at pass
    contradiction

theorem range (a : Slice H c 1960841 ns es) (miss : AllMiss H c 0 1048576) :
    atLane ns 1 = 977802 ∧ 983040 ≤ atLane ns 0 ∧ atLane ns 0 ≤ cap ∧
    (atLane ns 0 = 983040 ∨ atLane ns 0 = 1048576 ∨ 1048576 < atLane ns 0) ∧
    (atLane ns 0 % 65536 = 0 ∨
      ∃ k ≥ 1048576, atLane ns 0 = k+1 ∧ DenseSerial.passes H c (addr 0 k) = true) := by
  obtain ⟨win,prev,_,_,room0,room1,_⟩ := arithmetic
  have fixed := winner_exact a (by decide : 1 < 2) room1 win
  have lo := lower a.wide a.account a.best (by decide : 0 < 2) room0
    (by rw [prev]; decide)
  obtain ⟨h,bound⟩ := a.lanes 0 (by decide)
  refine ⟨fixed,lo,bound.1,?_⟩
  rcases bound.2.2 with none | ⟨k,eq,_,hit⟩
  · have align := none.2.1
    exact ⟨by omega,Or.inl align⟩
  · have gt := strictly_longer miss (n := atLane ns 0) (.inr ⟨k,eq,hit⟩)
    exact ⟨.inr (.inr gt),Or.inr ⟨k,by omega,eq,hit⟩⟩

theorem priority_range (a : Slice H c 1960841 ns es)
    (miss : AllMiss H c 0 1048576) (full : PriorityEnd (priority 0) H c ns) :
    atLane ns 1 = 977802 ∧ 1048576 < atLane ns 0 ∧ atLane ns 0 ≤ cap ∧
    ((atLane ns 0 = cap ∧ AllMiss H c 0 cap) ∨
      ∃ k ≥ 1048576, atLane ns 0 = k+1 ∧ AllMiss H c 0 k ∧
        DenseSerial.passes H c (addr 0 k) = true) := by
  have finish := full 0 (by decide) rfl
  have gt := strictly_longer miss finish
  obtain ⟨h,cert⟩ := a.lanes 0 (by decide)
  refine ⟨(range a miss).1,gt,cert.1,?_⟩
  rcases cert.2.2 with ⟨_,_,all⟩ | ⟨k,eq,_,hit⟩
  · rcases finish with eq | ⟨k,eq,pass⟩
    · exact .inl ⟨eq,eq ▸ all⟩
    · rw [all k (by omega)] at pass
      contradiction
  · exact .inr ⟨k,by omega,eq,fun r lt => cert.2.1 r (by omega),hit⟩

/-- Count exclusion without needing the first divergent row, the
producer, a posted prefix or any later agreement. -/
theorem impossible {r : Route m} {hs : List Notice}
    (pos : js[4]? = some j) (bits : j.key.bits = 21) (v : Fields j)
    (scan : DenseParallelFifth.scan j t (input j).initial ops = some u)
    (sel : r.select = selector (priority 0)) :
    ¬ DenseParallelFifth.Selects r j hs t (input j).initial ops := by
  intro chosen
  have wide : 16 < j.key.bits := by omega
  obtain ⟨_,walk⟩ := DenseParallelFifth.reconstruct pos wide scan chosen
  have full := (from_walk (c := input j) wide sel walk).2 0 (by decide) rfl
  obtain ⟨_,_,counts,_,_,_⟩ :=
    DenseParallelFifth.matched wide (DenseParallelFifth.scan_close scan)
  rw [counts,v.counts] at full
  have lanes := (from_scan pos wide scan).2
  rw [v.counts,v.results] at lanes
  rcases (lanes 0 1048576 none rfl rfl).2.2 with ⟨_,_,clear⟩ | ⟨_,_,bad,_⟩
  · exact (Nat.lt_irrefl 1048576) (strictly_longer clear full)
  · contradiction

theorem rejected (data : Measured js os j) (v : Fields j)
    (m : Nat) (b : DenseBatchPosting.Setup) :
    verdict (priority 0) m b js os = false := by
  obtain ⟨z,scan⟩ := data.scan
  let ctl := DenseBatchPosting.route m b (selector (priority 0))
  rw [verdict,data.pos]
  let now := DensePhysicalStream.base js 4
  let hs := (opening (DenseCausalSchedule.previous m b now) (input j)).history
  change DenseCausalSchedule.test (priority 0) (input j) hs (now+1) (selectOps js 4 j os) = false
  cases yes : DenseCausalSchedule.test (priority 0) (input j) hs (now+1) (selectOps js 4 j os) with
  | false => rfl
  | true =>
    have chosen := (DenseCausalSchedule.test_iff (S := priority 0) (r := ctl) rfl scan hs).mp yes
    exact False.elim (impossible data.pos data.bits v scan (r := ctl) rfl chosen)

theorem inspector {pre : List Observation} {seed : Seed}
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop)
    (physical : Physical js os j pre ops seed) (v : Fields j) :
    DensePhysicalPrefix.authorize (fun _ _ => none) js os = false ∧
    (DensePhysicalStream.decisions (DensePhysicalStream.boot js) os).all
      (DensePhysicalStream.agrees (fun _ _ => none)) = false := by
  rw [DensePhysicalStream.authorized _ physical.pos steps,and_self]
  let ctl : Route 0 := ⟨fun _ => .stop,fun _ => none,selector (priority 0)⟩
  cases ok : DensePhysicalPrefix.authorize (fun _ _ => none) js os with
  | false => rfl
  | true =>
    have selected := (DensePhysicalPrefix.authorization (route := ctl)
      (arb := fun _ _ => none) rfl steps physical []).mp ok
    obtain ⟨_,scan⟩ := physical.checked
    have bits : j.key.bits = 21 := congrArg Input.bits physical.cfg
    exact False.elim (impossible physical.pos bits v scan (r := ctl) rfl selected)

/-- The very first eligible menu, before any response from this job. -/
theorem initial_menu (c : Input) (bits : c.bits = 21) :
    DensePhysicalPrefix.enabled c.initial = [.poll 0,.poll 1] := by
  have width : c.width = 2 := ite_eq_right (by omega)
  have bound : 0 < c.cap := by
    rw [Input.cap,bits]
    decide +kernel
  have phase : c.resume 0 = .poll := by
    simp [Input.resume,bound,show ¬c.bits ≤ 16 by omega]
  rewrite [DensePhysicalPrefix.masked,Input.initial,width,phase]
  rfl

def firstDecision : DensePhysicalStream.Decision := ⟨7829,[.poll 0,.poll 1],.poll 1⟩

/-- Pin the reported discrepancy to an absolute index of the decoded
stream and to the inspector's own contested-decision list. The observed
poll is evidence for this lemma alone. Count exclusion above does
not read this field. -/
theorem conflict {base old : Nat}
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop)
    (past : 4 < stop.sid) (data : Measured js os j)
    (start : DensePhysicalStream.base js 4 = 7828)
    (row : os[7829]? = some (.work (.poll 4 1 base old))) :
    firstDecision ∈ DensePhysicalStream.decisions (DensePhysicalStream.boot js) os ∧
    DenseParallelFifth.turn none firstDecision.menu = .worker (.poll 0) ∧
    DensePhysicalStream.agrees (fun _ _ => none) firstDecision = false := by
  obtain ⟨layout,len,_,s,_,early,id,idle,_⟩ :=
    DensePhysicalStream.interval steps data.pos past
  let left := os.take (DensePhysicalStream.base js 4)
  obtain ⟨tail,eq⟩ := layout
  let rest : List Observation := DenseParallelFifth.rows (selectOps js 4 j os) ++
    .event (2*4) :: .digest (2*4) j.digest :: .event (2*4+1) :: tail
  let front : List Observation := left ++ [.start 4]
  have splitOs : os = front ++ rest := by
    unfold front
    rw [List.append_assoc]
    exact eq
  have size : front.length = 7829 := by
    change left.length = _ at len
    rw [show front = left ++ [.start 4] from rfl,List.length_append,len,start]
    all_goals rfl
  have first : rest[0]? = some (.work (.poll 4 1 base old)) := by
    rw [splitOs,← size,List.getElem?_append_right (le_refl _),Nat.sub_self] at row
    exact row
  obtain ⟨more,cons⟩ : ∃ more, rest = .work (.poll 4 1 base old) :: more := by
    cases listEq : rest with
    | nil => rw [listEq] at first; contradiction
    | cons x xs =>
      rw [listEq,List.getElem?_cons_zero] at first
      exact ⟨xs,by rw [Option.some.inj first]⟩
  have all := steps
  rw [splitOs,List.foldlM_append] at all
  obtain ⟨x,head,_⟩ := Option.bind_eq_some_iff.mp all
  have one : DenseWorkers.advance s (.start 4) = some x := by
    change (left ++ [Observation.start 4]).foldlM DenseWorkers.advance
      ({rest := js} : State) = some x at head
    change left.foldlM DenseWorkers.advance ({rest := js} : State) = some s at early
    rw [List.foldlM_append] at head
    obtain ⟨y,prev,after⟩ := Option.bind_eq_some_iff.mp head
    rw [early] at prev
    cases prev
    rw [List.foldlM_cons] at after
    obtain ⟨v,step,done⟩ := Option.bind_eq_some_iff.mp after
    change some v = some x at done
    cases done
    exact step
  have info := DenseWorkers.run early
  have atHead : s.rest[0]? = some j := by
    rw [show s.rest = js.drop s.sid from info.jobs js rfl,List.getElem?_drop,id]
    exact data.pos
  have mode : x.status = .active j.initial ∧ x.sid = 4 := by
    cases listEq : s.rest with
    | nil => rw [listEq] at atHead; contradiction
    | cons y ys =>
      rw [listEq,List.getElem?_cons_zero] at atHead
      have same := Option.some.inj atHead
      subst y
      simp only [DenseWorkers.advance,listEq,idle,Bind.bind,pure,guard,
        Option.bind_eq_some_iff] at one
      obtain ⟨_,_,update⟩ := one
      cases update
      exact ⟨rfl,id⟩
  have time : x.tick = 7829 := (DenseWorkers.run head).tick.trans
    ((Nat.zero_add _).trans size)
  have menu : DensePhysicalPrefix.enabled j.initial = [.poll 0,.poll 1] :=
    initial_menu (input j) data.bits
  refine ⟨(DensePhysicalStream.locate steps).mpr ?_,rfl,rfl⟩
  refine ⟨front,.work (.poll 4 1 base old),more,x,
    splitOs.trans (congrArg (fun t => front ++ t) cons),head,?_⟩
  simp only [DensePhysicalStream.row,mode.1,mode.2,↓reduceIte]
  rw [DensePhysicalStream.race,time,menu]
  exact List.mem_cons_self

/-- Exact charge on the actual job slice. An earlier stop on lane
zero can omit just the last chunk. A later stop is bounded by the
first passing probe or by exhaustion. -/
theorem deviations (data : Measured js os j) (v : Fields j)
    (other : Slice concrete (input j) (winner j) ns es) :
    let observed := bill js (selectOps js 4 j os)
    atLane ns 1 = 977802 ∧ 983040 ≤ atLane ns 0 ∧ atLane ns 0 ≤ cap ∧
    (atLane ns 0 = 983040 ∨ atLane ns 0 = 1048576 ∨ 1048576 < atLane ns 0) ∧
    (seen observed \ seen es).card = 1048576 - atLane ns 0 ∧
    (seen es \ seen observed).card = atLane ns 0 - 1048576 ∧
    ((seen observed \ seen es).card = 0 ∨ (seen observed \ seen es).card = 65536) ∧
    (seen es \ seen observed).card ≤ 9223372036853661696 := by
  intro observed
  obtain ⟨miss,_,_,win⟩ := measured_results data v
  have raw0 := raw_difference data.slice other
  have raw1 := raw_difference other data.slice
  rw [win] at other
  obtain ⟨fixed,lo,hi,choices,_⟩ := range other miss
  have zero : atLane j.lengths 0 = 1048576 := by rewrite [v.counts]; rfl
  have one : atLane j.lengths 1 = 977802 := by rewrite [v.counts]; rfl
  rw [excess,zero,one,fixed,Nat.sub_self,Nat.add_zero] at raw0 raw1
  have d0 : (seen observed \ seen es).card = 1048576 - atLane ns 0 := raw0
  have d1 : (seen es \ seen observed).card = atLane ns 0 - 1048576 := raw1
  refine ⟨fixed,lo,hi,choices,d0,d1,?_,?_⟩
  · rw [d0]
    rcases choices with h|h|h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h])
    · exact Or.inl (Nat.sub_eq_zero_of_le h.le)
  · rw [d1]
    have bound := DenseRank.constants.1
    omega

theorem first_excess (data : Measured js os j) (v : Fields j)
    (other : Slice concrete (input j) (winner j) ns es)
    (force : PriorityEnd (priority 0) concrete (input j) ns) :
    let observed := bill js (selectOps js 4 j os)
    atLane ns 1 = 977802 ∧ 1048576 < atLane ns 0 ∧ atLane ns 0 ≤ cap ∧
    Within j.lengths ns ∧ seen observed ⊆ seen es ∧
    (seen es \ seen observed).card = atLane ns 0 - 1048576 ∧
    0 < (seen es \ seen observed).card ∧ observed ≠ es := by
  intro observed
  obtain ⟨miss,_⟩ := measured_results data v
  obtain ⟨fixed,_,hi,_,_,extra,_⟩ := deviations data v other
  have gt := strictly_longer miss (force 0 (by decide) rfl)
  have le : Within j.lengths ns := by
    rw [v.counts]
    exact ⟨Nat.le_of_lt gt,le_of_eq fixed.symm⟩
  have ne : observed ≠ es := by
    intro eq
    have len : observed.length = j.lengths.sum := data.slice.account.count
    rw [eq,other.account.count,v.counts,total_two other.len,fixed] at len
    change atLane ns 0 + 977802 = 2026378 at len
    omega
  refine ⟨fixed,gt,hi,le,sub_of_counts other.wide data.slice.account other.account le,
    extra,?_,ne⟩
  exact lt_of_lt_of_eq (Nat.sub_pos_of_lt gt) extra.symm

end

/-- Driver boundary. The check can return a complete audit even when
the scheduling comparison is false. The timing, command and aggregate
observations are separate from the two lane report fields. -/
theorem first_files {src : DensePhysicalStream.Sources} {chunks : List (List NC4.Sparse.Byte)}
    {a : DensePhysicalStream.Audit}
    (ok : DensePhysicalStream.checkCapture (fun _ _ => none) src chunks = some a) :
    ∃ js adv os j, DensePhysicalStream.readPlan src = some (js,adv) ∧
      ObservationWire.decode chunks.flatten = some os ∧ Measured js os j ∧
      js.length = 36 ∧ a.worker.sid = 36 ∧ a.worker.tick = os.length ∧
      a.races = (DensePhysicalStream.decisions (DensePhysicalStream.boot js) os).length ∧
      (a.worker.issued = 13628421 →
        ∃ skipped : Finset Nat, skipped.card = 13628385 ∧
          ∀ i, i ∈ skipped ↔ i ∈ ((DenseWorkers.tickets 0 os).map Prod.fst).toFinset ∧
            ¬ DenseWinners.IsWinner js os i) ∧
      (fieldsOK j = true → a.agreed = false ∧
        ∀ m b, verdict (priority 0) m b js os = false) ∧
      (DensePhysicalStream.base js 4 = 7828 → ∀ base old,
        os[7829]? = some (.work (.poll 4 1 base old)) →
        firstDecision ∈ DensePhysicalStream.decisions (DensePhysicalStream.boot js) os ∧
        DensePhysicalStream.agrees (fun _ _ => none) firstDecision = false) := by
  obtain ⟨js,adv,reader,plan,tr,eof,done⟩ := DensePhysicalStream.capture ok
  obtain ⟨_,_,_,_,_,_,_,replay,pass⟩ := DensePhysicalStream.read_plan plan
  obtain ⟨_,_,len,_,os,dec,steps,_,_,_,_,agree,num,_,_,_,_,skipped⟩ :=
    DensePhysicalStream.checked pass tr eof done
  obtain ⟨_,verified⟩ := DenseReceived.extract replay
  obtain ⟨j,_,_,physical,_⟩ := DenseParallelFifth.received verified
    (DensePhysicalStream.plan_of_check pass).1 steps done
  have sid := (DenseWorkers.closed done).2.2.1
  have past : 4 < a.worker.sid := by rw [sid]; decide
  have bits : j.key.bits = 21 := congrArg Input.bits physical.cfg
  have data := measure steps past physical.pos bits
  refine ⟨js,adv,os,j,plan,dec,data,len,sid,(DenseWorkers.run steps).tick.trans (Nat.zero_add _),
    num,?_,?_,?_⟩
  · intro count
    obtain ⟨lost,size,exactly⟩ := skipped
    rw [count] at size
    exact ⟨lost,size,exactly⟩
  · intro test
    have v := (fields_iff j).mp test
    exact ⟨agree.trans (inspector steps physical v).1,rejected data v⟩
  · intro start base old row
    obtain ⟨mem,_,no⟩ := conflict steps past data start row
    exact ⟨mem,no⟩

/-- Direct specialization to the preset used by the inspector.
The linked prior and the capture determine the common input. No
schedule comparison is required as an input. The full-log cost is
charged only for new words and can be smaller than the job cost. -/
theorem first_registered {m : Nat} {a : Capture} {u : DenseWhir.Fold}
    {js : List Job} {os : List Observation} {stop : State} {j : Job}
    {jobs : Masks.Jobs} {pol : DenseContest.Policy} {base : View}
    (space : 192 ≤ m+10) (ok : a.inspect = some (u,js,os,stop))
    (link : a.sourceOK jobs pol base = true) (pos : js[4]? = some j)
    (valid : fieldsOK j = true) :
    let S := priority 0
    let ns := laneCounts S m jobs base a.e
    let q := DenseCausalSchedule.run S m jobs base a.e
    let observed := bill js (selectOps js 4 j os)
    let xs := observedLog jobs base a.e js j (selectOps js 4 j os)
    verdict S m (DenseBatchPosting.config jobs base a.e false concrete) js os = false ∧
    atLane ns 1 = 977802 ∧ 1048576 < atLane ns 0 ∧ atLane ns 0 ≤ cap ∧
    xs ≠ (q concrete).log ∧ seen xs ⊆ seen (q concrete).log ∧
    (seen (q concrete).log \ seen xs).card ≤ atLane ns 0 - 1048576 ∧
    (DenseJoint.tables m concrete (seen xs)).card =
      DenseJournal.weight m (q concrete) * (2^32)^(seen (q concrete).log \ seen xs).card ∧
    (∑ path ∈ DenseJournal.paths m q, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) ∧
    ∃ es, Slice concrete (input j) (winner j) ns es ∧
      (q concrete).log = initialLog jobs base a.e concrete ++
        (es ++ suffix concrete (key (input j) (winner j))) ∧
      seen observed ⊆ seen es ∧
      (seen es \ seen observed).card = atLane ns 0 - 1048576 ∧
      0 < (seen es \ seen observed).card := by
  intro S ns q observed xs
  obtain ⟨_,k,_,data,_,_,all⟩ := registered space ok link
  have same : k = j := Option.some.inj (data.pos.symm.trans pos)
  subst k
  have v := (fields_iff j).mp valid
  obtain ⟨good,total,mdl,tr,_⟩ := all S
  obtain ⟨⟨es,sl,order⟩,force⟩ := mdl
  change Slice concrete (input j) (winner j) ns es at sl
  change PriorityEnd (priority 0) concrete (input j) ns at force
  obtain ⟨fixed,gt,hi,le,sub,extra,positive,ne⟩ := first_excess data v sl force
  have incl : seen xs ⊆ seen (q concrete).log := tr.leftSub le
  have log_ne : xs ≠ (q concrete).log := by
    intro sameLog
    apply ne
    exact (DenseRegisteredPrior.cancel_middle (initialLog jobs base a.e concrete)
      (suffix concrete (key (input j) (winner j))) observed es).mp (sameLog.trans order)
  refine ⟨rejected data v m _,fixed,gt,hi,log_ne,incl,?_,?_,total,
    es,sl,order,sub,extra,positive⟩
  · have fee : (seen (q concrete).log \ seen xs).card ≤ excess ns j.lengths := tr.extraRight
    have zero : atLane j.lengths 0 = 1048576 := by rewrite [v.counts]; rfl
    have one : atLane j.lengths 1 = 977802 := by rewrite [v.counts]; rfl
    rw [excess,zero,one,fixed,Nat.sub_self,Nat.add_zero] at fee
    exact fee
  · have chk : Checked m q := good
    have factor : (DenseJoint.tables m concrete (seen xs)).card =
        (DenseJoint.tables m concrete (seen xs ∪ seen (q concrete).log)).card *
          (2^32)^(seen (q concrete).log \ seen xs).card := tr.leftMass
    rw [Finset.union_eq_right.mpr incl] at factor
    rw [← DenseJournal.free chk,by_cells chk]
    exact factor

end Dense67a

end

#print axioms split_mass
#print axioms joint
#print axioms joint_checked
#print axioms partition
#print axioms by_cells
#print axioms joint_factor
#print axioms atLane
#print axioms excess
#print axioms Within
#print axioms present
#print axioms total_two
#print axioms raw_card
#print axioms row_in
#print axioms row_out
#print axioms charged_lower
#print axioms lower
#print axioms sub_of_counts
#print axioms raw_delta
#print axioms AllMiss
#print axioms ClosedLane
#print axioms Track
#print axioms Tracks
#print axioms track_set
#print axioms track_resume
#print axioms track_start
#print axioms track_complete
#print axioms track_step
#print axioms track_path
#print axioms lane_report
#print axioms priority
#print axioms priority_selector
#print axioms priority_turn
#print axioms priority_publish
#print axioms Lead
#print axioms lead_set
#print axioms lead_step
#print axioms priority_terminal
#print axioms priority_bound
#print axioms Slice
#print axioms Full
#print axioms PriorityEnd
#print axioms lane_at
#print axioms from_segment
#print axioms from_walk
#print axioms from_scan
#print axioms full_upper
#print axioms winner_exact
#print axioms exhausted
#print axioms comparable
#print axioms raw_difference
#print axioms Log
#print axioms WithBill
#print axioms Transfer
#print axioms fresh
#print axioms lift_sub
#print axioms lift_charge
#print axioms transfer
#print axioms cover
#print axioms countsAt
#print axioms first_caller
#print axioms envelope
#print axioms all_paths
#print axioms Modeled
#print axioms modeled
#print axioms envelope_covers
#print axioms across
#print axioms Increasing
#print axioms Possible
#print axioms possible_bound
#print axioms bucket
#print axioms number
#print axioms price
#print axioms charge
#print axioms mem_bucket
#print axioms disjoint_count
#print axioms extra_witness
#print axioms population
#print axioms gate
#print axioms joint_population
#print axioms from_arrival
#print axioms Measured
#print axioms measure
#print axioms inspected
#print axioms source
#print axioms registered
#print axioms Dense67a.lengths
#print axioms Dense67a.hits
#print axioms Dense67a.Fields
#print axioms Dense67a.fieldsOK
#print axioms Dense67a.fields_iff
#print axioms Dense67a.arithmetic
#print axioms Dense67a.measured_clock
#print axioms Dense67a.measured_results
#print axioms Dense67a.strictly_longer
#print axioms Dense67a.range
#print axioms Dense67a.priority_range
#print axioms Dense67a.impossible
#print axioms Dense67a.rejected
#print axioms Dense67a.inspector
#print axioms Dense67a.initial_menu
#print axioms Dense67a.firstDecision
#print axioms Dense67a.conflict
#print axioms Dense67a.deviations
#print axioms Dense67a.first_excess
#print axioms Dense67a.first_files
#print axioms Dense67a.first_registered

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLaneBounds
