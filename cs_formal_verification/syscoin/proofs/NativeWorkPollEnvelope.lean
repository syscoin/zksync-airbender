import NativeWorkSchedule
import NativeWorkAppDenseWorkers
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseDriver
import NativeWorkAppDenseLocks
import NativeWorkAppDenseEnabled
import NativeWorkAppDenseNotices
import NativeWorkAppDenseRank
import NativeWorkAppDenseCaller
import NativeWorkAppDenseMinimum
import NativeWorkAppDenseBill
import NativeWorkAppDenseExposure
import NativeWorkAppDenseLinks
import NativeWorkAppDenseControl
import NativeWorkAppDenseWorkerStop
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseDispatcher
import NativeWorkAppDensePhysicalPrefix
import NativeWorkAppDensePhysicalStream
import NativeWorkAppDenseCausalSchedule
import NativeWorkAppDenseLaneBounds
import NativeWorkAppDenseCallerCharge
import NativeWorkMemoryAttribution

/-!
FF09 v33. Lean 4.35.0. e416fe9846dccd29fdcb70408140a673332facfd.

Scope is job 4 of the standalone CPU reader, full rounds, two logical
workers, deterministic_pow and a serialized pow_audit. In transcript/src/
pow.rs (992–1007,1087–1231) each worker polls once per owned chunk.
A successful candidate stages an offer. fetch_min retires its worker
even if the old result is smaller. The last worker runs inline, and
worker/src/lib.rs (416–421,454–463) joins the scope before finalization.
transcript/src/pow/audit/packets.rs (312–382,459–687) orders active
atomic operations and ticket logging. An issue row is backpatched.
transcript/src/blake2s.rs (363–427) rereads the full winning input.
The relaxed operations alone do not give an unaudited chronological log.

We analyze all finite paths through the pinned dispatch, including cuts
with live tickets. A reference extension is used only for set inclusion.
The support of the next request forgets even the ordering of intervening
silent steps. It fixes the already paid worker prefix on the original
table. The causal selector sees less, since pending words are private.
No choice of clocks, no success conditioning, no spill probability.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.PollEnvelope

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Observed (Op Observation)
open CPU.Bridge.Worker.Events (Phase)
open ProbePacket (Packet)
open NativeWorkSchedule (nonce limit rounds)
open DenseWorkers (Job Lane Pool State)
open DenseDispatch (Input Oracle Plan Command concrete input key forget reservation)
open DenseDriver (Signal Exposure Fits)
open DenseLocks (Safe Valid)
open DenseMinimum (addr endIndex sentinel)
open DenseRank (cap)
open DenseBill (Account)
open DenseExposure (Cell seen slots)
open DenseCallerCharge (fee)
open DenseLaneBounds (Log Slice atLane Measured priority)
open DenseParallelFifth (spec bill)
open DensePhysicalStream (selectOps)
open DenseCausalSchedule (Source initialLog suffix)
open DenseNotices (hide)
open DenseWinners (winner)
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed
  DenseDispatch.concrete DenseWorkers.valid DenseWorkers.move DenseWorkers.inputs
  DenseWorkers.done DenseWhir.replay DenseMix.run DenseDepot.build DenseOutside.run
  DenseFifthDelivery.run DenseJournal.search Fintype.card

variable {H G : Oracle} {c : Input} {i j k n t u d m : Nat} {s p z : Pool}
  {x y : Lane} {cmd : Command} {v : Plan} {es fs xs : Log} {ops more : List Op}

theorem width (wide : 16 < c.bits) : c.width = 2 := ite_eq_right (by omega)
theorem capacity (wide : 16 < c.bits) : c.cap = cap := ite_eq_right (by omega)

theorem partition :
    rounds 2 = 140737488355327 ∧ cap = 9223372036854710272 ∧
    endIndex + 131070 = limit ∧ sentinel = limit + 1 := by
  exact ⟨rfl,DenseRank.constants.1,DenseRank.constants.2.1,rfl⟩

/-- The min with remaining nonce space in Rust never shortens one
of these chunks. Division and remainder identify its exact owner. -/
theorem chunk (lane : i < 2) (room : n < cap) :
    let base := (i + n / 65536 * 2) * 65536
    n / 65536 < rounds 2 ∧ min 65536 (limit - base) = 65536 ∧
    addr i n = base + n % 65536 ∧ addr i n / 65536 % 2 = i ∧
    addr i n / 131072 * 65536 + addr i n % 65536 = n := by
  intro base
  have r : n / 65536 < rounds 2 := by unfold DenseRank.cap at room; omega
  have len : base + 65536 ≤ limit := NativeWorkSchedule.block_bound lane r
  refine ⟨r,min_eq_left (by omega),rfl,?_,?_⟩ <;> unfold addr nonce <;> omega

def reads (H : Oracle) (c : Input) (t : Nat) (s : Pool) (v : Plan) : Log :=
  (DenseDriver.worker ⟨t,4,.live c s⟩ c v).see H

/-- Source cases for a successful move. Only issue requests a new
word. Completion uses a strictly older ticket already in this pool. -/
inductive Turn (H : Oracle) (c : Input) (t : Nat) (s : Pool) :
    Command → Op → Log → Pool → Prop where
  | poll {i : Nat} {x : Lane} (pos : s.lanes[i]? = some x)
      (phase : x.phase = .poll) (boundary : x.count % 65536 = 0) (room : x.count < cap) :
      Turn H c t s (.poll i) (.poll 4 i (addr i x.count) s.best) []
        {s with lanes := s.lanes.set i {x with phase := if addr i x.count < s.best then .ready else .done}}
  | issue {w : Word} {x : Lane} (pos : s.lanes[w.toNat]? = some x)
      (phase : x.phase = .ready) (lane : w.toNat < 2) (room : x.count < cap)
      (free : Observed.idle w.toNat s.pending = true) :
      Turn H c t s (.issue w)
        ((reservation c 4 t s w x.count).action.run H).op
        [DenseBill.probe H c (addr w.toNat x.count)]
        ((reservation c 4 t s w x.count).action.run H).pool
  | complete {ticket : Nat} {q : Packet} {qs : Observed.Pending} {x : Lane}
      (pop : Observed.pop ticket s.pending = some (q,qs)) (past : ticket < t)
      (pos : s.lanes[q.index]? = some x) (phase : x.phase = .busy ticket q.raw.toNat) :
      Turn H c t s (.complete ticket) (.complete ticket) []
        ⟨s.lanes.set q.index ⟨if q.passed then .offer else c.resume x.count,
          x.count,if q.passed then some q.value else none⟩,s.best,qs⟩
  | publish {i n : Nat} {x : Lane} (pos : s.lanes[i]? = some x)
      (phase : x.phase = .offer) (hit : x.hit = some n) :
      Turn H c t s (.publish i) (.publish 4 i n s.best) []
        {s with lanes := s.lanes.set i {x with phase := .done},best := min s.best n}

theorem turn_of_dispatch (H : Oracle) (wide : 16 < c.bits) (safe : Safe c t s)
    (step : DenseDispatch.dispatch c 4 t s cmd = some v) :
    Turn H c t s cmd (v.action.run H).op (reads H c t s v) (v.action.run H).pool := by
  cases cmd with
  | issue w =>
    obtain ⟨a,pos,phase,_,rfl⟩ := DenseDispatch.issue step
    have room := safe.lanes _ _ pos
    simp only [Valid,phase,capacity wide] at room
    have lane := (DenseEnabled.bit_index safe pos).1
    rw [width wide] at lane
    have free := DenseLocks.available safe pos (by simp [phase])
    have pay : reads H c t s (reservation c 4 t s w a.count) =
        [DenseBill.probe H c (addr w.toNat a.count)] := by
      simp only [reads,reservation,DenseDriver.worker,DenseDriver.Node.see,width wide]
      all_goals rfl
    rw [pay]
    exact .issue pos phase lane room free
  | poll a =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨b,pos,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have poll := of_decide_eq_true h
    have room := safe.lanes _ _ pos
    simp only [Valid,poll,capacity wide] at room
    cases out
    rw [width wide]
    exact .poll pos poll room.2 room.1
  | publish a =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨b,pos,_,hit,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    cases out
    exact .publish pos (of_decide_eq_true h) hit
  | complete a =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨⟨q,qs⟩,pop,b,pos,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have checks := Bool.and_eq_true_iff.mp h
    cases out
    simp only [DenseDispatch.Request.run,show ¬c.bits ≤ 16 by omega,decide_false,Bool.and_false,
      Bool.false_eq_true,↓reduceIte]
    exact .complete pop (of_decide_eq_true checks.1) pos (of_decide_eq_true checks.2)

/-- The immediate menu is exactly the legal dispatch domain even with
two private completions. No assumed worker preference is needed. -/
theorem menu (wide : 16 < c.bits) (safe : Safe c t s) :
    let choices := DensePhysicalPrefix.enabled s
    choices.length ≤ 2 ∧
    (DenseDriver.close c s = true ↔ choices = []) ∧
    (∀ b, b ∈ choices ↔ ∃ a, DenseDispatch.dispatch c 4 t s b = some a) ∧
    (∀ b a, DenseDispatch.dispatch c 4 t s b = some a → ∀ F : Oracle,
      DenseNotices.receive c t (hide s) a.visible = some (hide (a.action.run F).pool)) := by
  intro choices
  have same : choices = DenseEnabled.choices s.lanes := DensePhysicalPrefix.masked s
  refine ⟨?_,by rw [same]; exact DenseEnabled.join safe wide,?_,?_⟩
  · by_cases many : 1 < choices.length
    · obtain ⟨a,b,eq,_⟩ := DenseDispatcher.ordered_menu safe many
      change (DensePhysicalPrefix.enabled s).length ≤ 2
      rw [eq]
      all_goals exact Nat.le_refl 2
    · omega
  · intro b
    rw [same]
    exact ⟨DenseEnabled.legal safe 4,fun ⟨_,step⟩ => DenseEnabled.selected step⟩
  · exact fun _ _ step F => DenseNotices.receive_step F step

/-- The prior causal input interface restricts selections, never expands
the legal menu. The cutoff is at the current tick, before the response. -/
theorem causal_turn (S : Source) (hs : List DenseMix.Notice)
    (wide : 16 < c.bits) (safe : Safe c t s) :
    (DenseDriver.close c s = true ∧ DenseCausalSchedule.act S hs t (hide s) = .join) ∨
    ∃ b a, DenseCausalSchedule.act S hs t (hide s) = .worker b ∧
      DenseDispatch.dispatch c 4 t s b = some a ∧
      ∀ F : Oracle, Turn F c t s b (a.action.run F).op (reads F c t s a)
        (a.action.run F).pool := by
  by_cases empty : DensePhysicalPrefix.enabled s = []
  · have done := (menu wide safe).2.1.mpr empty
    exact .inl ⟨done,DenseCausalSchedule.closed_act S hs t done⟩
  · obtain ⟨b,mem,chosen⟩ := DenseParallelFifth.turn_enabled
      (DenseCausalSchedule.selector S hs t (hide s)) empty
    obtain ⟨a,go⟩ := ((menu wide safe).2.2.1 b).mp mem
    exact .inr ⟨b,a,chosen,go,fun F => turn_of_dispatch F wide safe go⟩

/-! ## Open interpreter paths, with both operation order and charges -/

inductive Path (H : Oracle) (c : Input) :
    Nat → Pool → List Op → Log → Nat → Pool → Prop where
  | stop {t : Nat} {s : Pool} : Path H c t s [] [] t s
  | step {t u : Nat} {s z : Pool} {b : Command} {a : Plan} {ops : List Op} {es : Log}
      (go : DenseDispatch.dispatch c 4 t s b = some a)
      (tail : Path H c (t+1) (a.action.run H).pool ops es u z) :
      Path H c t s ((a.action.run H).op :: ops) (reads H c t s a ++ es) u z

theorem safe_end (path : Path H c t s ops es u z) (safe : Safe c t s) :
    Safe c u z ∧ u = t + ops.length := by
  induction path with
  | stop => exact ⟨safe,rfl⟩
  | step go _ ih =>
    obtain ⟨ok,time⟩ := ih (DenseLocks.advance H safe go)
    exact ⟨ok,by rw [List.length_cons,time]; omega⟩

theorem account (path : Path H c t s ops es u z) (safe : Safe c t s)
    (old : Account H c (s.lanes.map Lane.count) xs) :
    Account H c (z.lanes.map Lane.count) (xs ++ es) := by
  induction path generalizing xs with
  | stop => simpa only [List.append_nil] using old
  | step go _ ih =>
    rw [← List.append_assoc]
    exact ih (DenseLocks.advance H safe go) (DenseBill.next safe old go)

theorem paid (path : Path H c t c.initial ops es u z) :
    Account H c (z.lanes.map Lane.count) es :=
  account path (DenseLocks.start _ _) (DenseBill.initial H c)

theorem replay_step (go : DenseDispatch.dispatch c 4 t s cmd = some v)
    (agree : Fits G (reads H c t s v)) :
    reads G c t s v = reads H c t s v ∧ v.action.run G = v.action.run H := by
  cases cmd with
  | issue w =>
    obtain ⟨a,_,_,_,rfl⟩ := DenseDispatch.issue go
    have word : G (key c (nonce c.width w.toNat a.count)) 0 =
        H (key c (nonce c.width w.toNat a.count)) 0 :=
      agree (.partialWord (key c (nonce c.width w.toNat a.count))
        (H (key c (nonce c.width w.toNat a.count)) 0)) List.mem_cons_self
    simp only [reads,reservation,DenseDriver.worker,DenseDriver.Node.see,
      DenseDispatch.Request.run,word,and_self]
  | poll i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at go
    obtain ⟨_,_,_,_,out⟩ := go
    cases out
    exact ⟨rfl,rfl⟩
  | publish i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at go
    obtain ⟨_,_,_,_,_,_,out⟩ := go
    cases out
    exact ⟨rfl,rfl⟩
  | complete k =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at go
    obtain ⟨⟨_,_⟩,_,_,_,_,_,out⟩ := go
    cases out
    exact ⟨rfl,rfl⟩

theorem fits (path : Path H c t s ops es u z) : Fits H es := by
  induction path with
  | stop => simp [Fits]
  | step _ _ ih =>
    apply (DenseDriver.appended ..).mpr
    refine ⟨?_,ih⟩
    unfold reads
    exact DenseDriver.exact_read H _

theorem replay (path : Path H c t s ops es u z) (agree : Fits G es) :
    Path G c t s ops es u z := by
  induction path with
  | stop => exact .stop
  | step go _ ih =>
    obtain ⟨a,b⟩ := (DenseDriver.appended ..).mp agree
    obtain ⟨cost,out⟩ := replay_step go a
    have tail := ih b
    rw [← out] at tail
    rw [← cost,← out]
    exact .step go tail

theorem append (a : Path H c t s ops es u p) (b : Path H c u p more fs d z) :
    Path H c t s (ops ++ more) (es ++ fs) d z := by
  induction a with
  | stop => exact b
  | step go _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .step go (ih b)

theorem closed_segment (path : Path H c t s ops es u z) (done : DenseDriver.close c z = true) :
    ∃ ns, DenseCaller.Segment H c 4 t s ns (DenseParallelFifth.rows ops) es u z := by
  induction path with
  | stop => exact ⟨[],.done done⟩
  | step go _ ih =>
    obtain ⟨ns,seg⟩ := ih done
    exact ⟨_,.more go seg⟩

/-- Termination is used as an existence proof for a mathematical
extension. No report, answer or ticket is appended to a recording. -/
theorem can_finish (H : Oracle) (wide : 16 < c.bits) (safe : Safe c t s)
    (fuel : Nat) (room : DenseRank.rank c s ≤ fuel) :
    ∃ ops es u z, Path H c t s ops es u z ∧ DenseDriver.close c z = true := by
  induction fuel generalizing t s with
  | zero =>
    by_cases empty : DenseEnabled.choices s.lanes = []
    · exact ⟨[],[],t,s,.stop,(DenseEnabled.join safe wide).mpr empty⟩
    obtain ⟨_,mem,_⟩ := DenseCaller.chooses 0 empty
    obtain ⟨_,go⟩ := DenseEnabled.legal safe 4 mem
    have lt := DenseRank.decreases H wide safe go
    omega
  | succ fuel ih =>
    by_cases empty : DenseEnabled.choices s.lanes = []
    · exact ⟨[],[],t,s,.stop,(DenseEnabled.join safe wide).mpr empty⟩
    obtain ⟨_,mem,_⟩ := DenseCaller.chooses 0 empty
    obtain ⟨_,go⟩ := DenseEnabled.legal safe 4 mem
    have lt := DenseRank.decreases H wide safe go
    obtain ⟨_,_,u,z,tail,done⟩ := ih (DenseLocks.advance H safe go) (by omega)
    exact ⟨_,_,u,z,.step go tail,done⟩

theorem extend_path (wide : 16 < c.bits) (path : Path H c t c.initial ops es u s) :
    ∃ more rest d z ns, DenseCaller.Segment H c 4 t c.initial ns (DenseParallelFifth.rows (ops ++ more)) (es ++ rest) d z := by
  have safe := (safe_end path (DenseLocks.start _ _)).1
  obtain ⟨more,rest,d,z,tail,done⟩ := can_finish H wide safe _ (Nat.le_refl _)
  exact ⟨more,rest,d,z,closed_segment (append path tail) done⟩

/-! ## Local cancellation barrier

At a cut after a publication, the next denied poll of lane i is
the first aligned lane count whose base reaches the published minimum.
An already admitted chunk may get past it. A ready boundary has paid
for the poll but has yet to issue its first probe. A busy boundary
has already paid for the last probe of the previous chunk. -/

def denied (i best : Nat) : Nat :=
  (((best + 65535) / 65536 + 1 - i) / 2) * 65536

theorem denied_exact (lane : i < 2) (aligned : n % 65536 = 0) (best : Nat) :
    best ≤ addr i n ↔ denied i best ≤ n := by
  unfold denied addr nonce
  omega

def reserve (x : Lane) := if x.phase = .ready then x.count + 1 else x.count

def fence (i best : Nat) (x : Lane) :=
  max (denied i best) (((reserve x + 65535) / 65536) * 65536)

def Limited (i n : Nat) (s : Pool) : Prop :=
  ∀ x, s.lanes[i]? = some x → reserve x ≤ n

def Guarded (i n : Nat) (s : Pool) : Prop :=
  s.best ≤ addr i n ∧ Limited i n s

theorem guard_start (lane : i < 2) (pos : s.lanes[i]? = some x) :
    fence i s.best x % 65536 = 0 ∧ Guarded i (fence i s.best x) s := by
  have aligned : fence i s.best x % 65536 = 0 := by unfold fence denied; omega
  refine ⟨aligned,(denied_exact lane aligned _).mpr (le_max_left ..),?_⟩
  intro y loc
  rw [pos,Option.some.injEq] at loc
  subst y
  unfold fence
  omega

theorem guard_set {best : Nat} {qs : Observed.Pending}
    (old : Limited i n s) (here : i = j → reserve y ≤ n) :
    Limited i n ⟨s.lanes.set j y,best,qs⟩ := by
  intro a loc
  change (s.lanes.set j y)[i]? = some a at loc
  by_cases eq : j = i
  · subst j
    have lt := (List.getElem?_eq_some_iff.mp loc).choose
    rw [List.length_set] at lt
    rw [List.getElem?_set_self lt,Option.some.injEq] at loc
    subst a
    exact here rfl
  · rw [List.getElem?_set_ne eq] at loc
    exact old _ loc

theorem reserve_le (x : Lane) : x.count ≤ reserve x := by
  unfold reserve
  split <;> omega

def Grants (i n : Nat) (o : Op) : Prop :=
  ∃ old, addr i n < old ∧ o = .poll 4 i (addr i n) old

theorem no_grant {o : Op} (wide : 16 < c.bits) (aligned : n % 65536 = 0)
    (old : Limited i n s) (turn : Turn H c t s cmd o es z) (skip : ¬ Grants i n o) :
    Limited i n z := by
  cases turn with
  | @poll a b pos phase boundary room =>
    apply guard_set old
    intro eq
    subst a
    have le := (reserve_le b).trans (old _ pos)
    by_cases test : addr i b.count < s.best
    · have lt : b.count < n := by
        rcases Nat.lt_or_eq_of_le le with lt | same
        · exact lt
        · subst n
          exact False.elim (skip ⟨_,test,rfl⟩)
      simpa [reserve,test] using (show b.count + 1 ≤ n from lt)
    · simpa [reserve,test] using le
  | @issue w b pos phase lane room free =>
    simp only [reservation,DenseDispatch.Request.run]
    apply guard_set old
    intro eq
    have loc : s.lanes[i]? = some b := by rw [eq]; exact pos
    have le := old _ loc
    simpa [reserve,phase] using le
  | @complete ticket q qs b pop past pos phase =>
    apply guard_set old
    intro eq
    have loc : s.lanes[i]? = some b := by rw [eq]; exact pos
    have le := (reserve_le b).trans (old _ loc)
    rcases Nat.lt_or_eq_of_le le with lt | same
    · have one (a : Lane) : reserve a ≤ a.count + 1 := by
        unfold reserve
        split <;> omega
      exact Nat.le_trans (one _) lt
    · have boundary : b.count % 65536 = 0 := same.symm ▸ aligned
      have no : c.resume b.count ≠ .ready := by
        unfold Input.resume
        split
        · simp [show ¬c.bits ≤ 16 by omega,boundary]
        · simp
      have skip : (if q.passed then Phase.offer else c.resume b.count) ≠ .ready := by
        split
        · simp
        · exact no
      exact (show reserve (⟨if q.passed then .offer else c.resume b.count,b.count,
        if q.passed then some q.value else none⟩ : Lane) = b.count from ite_eq_right skip).le.trans le
  | @publish a m b pos phase hit =>
    apply guard_set old
    intro eq
    subst a
    have le := (reserve_le b).trans (old _ pos)
    simpa [reserve] using le

theorem grant_value {o : Op} (turn : Turn H c t s cmd o es z)
    (grant : Grants i n o) : addr i n < s.best ∧ s.best = z.best := by
  obtain ⟨old,lt,eq⟩ := grant
  cases turn with
  | poll _ _ _ _ =>
    have same : s.best = old := (Op.poll.inj eq).2.2.2
    exact ⟨same.symm ▸ lt,rfl⟩
  | issue _ _ _ _ _ => simp [reservation,DenseDispatch.Request.run] at eq
  | complete _ _ _ _ | publish _ _ _ => contradiction

theorem guard_turn {o : Op} (wide : 16 < c.bits) (aligned : n % 65536 = 0)
    (old : Guarded i n s) (turn : Turn H c t s cmd o es z) : Guarded i n z := by
  have skip : ¬ Grants i n o := fun g => (Nat.not_lt.mpr old.1) (grant_value turn g).1
  refine ⟨?_,no_grant wide aligned old.2 turn skip⟩
  have le : z.best ≤ s.best := by
    cases turn with
    | poll | issue | complete => exact le_rfl
    | publish => exact min_le_left ..
  exact le.trans old.1

theorem guard_path (wide : 16 < c.bits) (aligned : n % 65536 = 0)
    (safe : Safe c t s) (old : Guarded i n s) (path : Path H c t s ops es u z) : Guarded i n z := by
  induction path with
  | stop => exact old
  | step go _ ih =>
    exact ih (DenseLocks.advance H safe go)
      (guard_turn wide aligned old (turn_of_dispatch H wide safe go))

theorem post_publication (wide : 16 < c.bits) (safe : Safe c t s)
    (lane : i < 2) (pos : s.lanes[i]? = some x)
    (path : Path H c t s ops es u z) (last : z.lanes[i]? = some y) :
    y.count ≤ fence i s.best x ∧
    y.count - x.count ≤ max (denied i s.best - x.count)
      (((reserve x + 65535) / 65536) * 65536 - x.count) ∧
    (denied i s.best ≤ x.count → y.count - x.count ≤ 65536) := by
  obtain ⟨align,old⟩ := guard_start lane pos
  have le := (reserve_le y).trans ((guard_path wide align safe old path).2 _ last)
  refine ⟨le,?_⟩
  have bound : reserve x ≤ x.count+1 := by unfold reserve; split <;> omega
  unfold fence at le
  constructor <;> omega

/-- For a cut at which the measured winner has been published,
the losing lane's first forbidden poll is exactly the sixteenth.
Thus a measured final count of sixteen chunks forces a prior grant
or an already reached count. There is no one-chunk global skew rule. -/
theorem necessary_grant (wide : 16 < c.bits) (safe : Safe c t s)
    (pub : s.best = 1960841) (pos : s.lanes[0]? = some x)
    (path : Path H c t s ops es u z) (last : z.lanes[0]? = some y)
    (count : y.count = 1048576) :
    denied 0 s.best = 983040 ∧
    (983040 < x.count ∨ (x.count = 983040 ∧ x.phase = .ready)) := by
  have cut : denied 0 s.best = 983040 := by rw [pub]; all_goals rfl
  have le := (post_publication wide safe (by decide : 0 < 2) pos path last).1
  rw [count,fence,cut,reserve] at le
  refine ⟨cut,?_⟩
  split at le
  · rename_i yes
    by_cases h : 983040 < x.count
    · exact .inl h
    · exact .inr ⟨by omega,yes⟩
  · exact .inl (by omega)

/-! ## Exact next-request support

The prefix below is only the ordered worker read list. Quantification
over paths includes arbitrary intervening polls, completions, losing
publications and retirements. A finer fixed public history can only
remove choices. Requests are distinguished by kind, before the answer.
-/

inductive Ask where
  | probe (lane n : Nat)
  | verify (n : Nat)
  deriving DecidableEq

def observe (H : Oracle) (c : Input) : Ask → Exposure
  | .probe _ n => .partialWord (key c n) (H (key c n) 0)
  | .verify n => .full (key c n) (H (key c n))

def available (c : Input) (s : Pool) : Ask → Prop
  | .probe a n => ∃ x, s.lanes[a]? = some x ∧ x.phase = .ready ∧ addr a x.count = n
  | .verify w => DenseDriver.close c s = true ∧ s.best = w

def Next (H : Oracle) (c : Input) (t : Nat) (es : Log) (a : Ask) :=
  ∃ ops u s, Path H c t c.initial ops es u s ∧ available c s a

variable {a : Ask} {w : Nat} {ns ms : List Nat}

theorem switch_table (h : Next H c t es a) (agree : DenseExposure.Same H G (seen es)) :
    Next G c t es a := by
  obtain ⟨ops,u,s,path,here⟩ := h
  exact ⟨ops,u,s,replay path ((DenseExposure.fits_iff (fits path)).mpr agree),here⟩

theorem cylinder (agree : DenseExposure.Same H G (seen es)) :
    Next H c t es = Next G c t es := by
  funext r
  exact propext ⟨fun h => switch_table h agree,fun h => switch_table h (fun x hx => (agree x hx).symm)⟩

theorem issue_step (wide : 16 < c.bits) (safe : Safe c t s)
    (pos : s.lanes[i]? = some x) (ready : x.phase = .ready) :
    ∃ v, DenseDispatch.dispatch c 4 t s (.issue (BitVec.ofNat 32 i)) = some v ∧
      v.visible = .issue i (addr i x.count) ∧
      ∀ F : Oracle, reads F c t s v = [DenseBill.probe F c (addr i x.count)] := by
  have mem : Command.issue (BitVec.ofNat 32 i) ∈ DenseEnabled.choices s.lanes :=
    DenseEnabled.mem.mpr ⟨i,x,pos,by simp [DenseEnabled.command,ready]⟩
  obtain ⟨q,step⟩ := DenseEnabled.legal safe 4 mem
  refine ⟨q,step,?_⟩
  obtain ⟨b,loc,_,_,rfl⟩ := DenseDispatch.issue step
  have idx := (DenseEnabled.bit_index safe pos).2
  rw [idx,pos,Option.some.injEq] at loc
  subst b
  constructor
  · simp only [reservation,idx,width wide]
    all_goals rfl
  · intro F
    simp only [reads,reservation,DenseDriver.worker,DenseDriver.Node.see,idx,width wide]
    all_goals rfl

theorem probe_path (wide : 16 < c.bits) (h : Next H c t es (.probe i n)) :
    ∃ ops u s, Path H c t c.initial ops (es ++ [DenseBill.probe H c n]) u s := by
  obtain ⟨ops,u,s,path,x,pos,ready,rfl⟩ := h
  obtain ⟨v,go,_,cost⟩ := issue_step wide (safe_end path (DenseLocks.start _ _)).1 pos ready
  have last : Path H c u s [(v.action.run H).op] (reads H c u s v ++ []) (u+1)
      (v.action.run H).pool := .step go .stop
  rw [List.append_nil,cost] at last
  exact ⟨_,_,_,append path last⟩

theorem verify_slice (wide : 16 < c.bits) (h : Next H c t es (.verify w)) :
    ∃ ns, Slice H c w ns es := by
  obtain ⟨ops,u,s,path,done,rfl⟩ := h
  obtain ⟨_,seg⟩ := closed_segment path done
  exact ⟨_,DenseLaneBounds.from_segment wide seg⟩

theorem tracked (wide : 16 < c.bits) (path : Path H c t s ops es u z)
    (safe : Safe c t s) (inv : DenseMinimum.Invariant H c xs s)
    (old : DenseLaneBounds.Tracks H c s) (sub : ∀ e ∈ es, e ∈ xs) :
    DenseLaneBounds.Tracks H c z := by
  induction path with
  | stop => exact old
  | step go _ ih =>
    exact ih (DenseLocks.advance H safe go)
      (DenseMinimum.advance wide safe inv go (fun e mem => sub e (List.mem_append_left _ mem)))
      (DenseLaneBounds.track_step wide safe inv old go)
      (fun e mem => sub e (List.mem_append_right _ mem))

def Counts (H : Oracle) (c : Input) (es : Log) (ns : List Nat) :=
  Account H c ns es ∧ ∀ i, atLane ns i ≤ cap

theorem counts (wide : 16 < c.bits) (path : Path H c t c.initial ops es u z) :
    Counts H c es (z.lanes.map Lane.count) := by
  have track := tracked (xs := es) wide path (DenseLocks.start _ _)
    (DenseMinimum.initial _ _ _) (DenseLaneBounds.track_start H wide) (fun _ h => h)
  refine ⟨paid path,?_⟩
  intro i
  cases loc : z.lanes[i]? with
  | none => simp [atLane,List.getElem?_map,loc]
  | some b =>
    rw [DenseLaneBounds.lane_at loc]
    exact (track _ _ loc).1

theorem included_count (wide : 16 < c.bits) (prev : Counts H c es ns)
    (later : Account H c ms fs) (inc : seen es ⊆ seen fs) (lane : i < 2) :
    atLane ns i ≤ atLane ms i := by
  by_contra! lt
  have room := lt.trans_le (prev.2 i)
  have mem := inc (DenseLaneBounds.row_in prev.1 lt)
  rw [width wide] at mem
  have bound := NativeWorkSchedule.nonce_bound lane room
  rw [DenseBill.footprint later] at mem
  obtain ⟨e,visit,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_product.mp mem).1)
  obtain ⟨j,b,k,pos,hw,small,other,rfl⟩ := later.entry _ visit
  have same := ((DenseSerial.Mass.key_iff other bound).mp
    (show key c (nonce c.width j k) = key c (nonce 2 i (atLane ms i)) from eq)).2
  rw [width wide] at hw same
  obtain ⟨rfl,rfl⟩ := NativeWorkSchedule.nonce_injective hw lane same
  rw [atLane,pos,Option.getD_some] at small
  exact (Nat.lt_irrefl _) small

theorem fixed_count (wide : 16 < c.bits) (a0 : Counts H c es ns) (b0 : Counts H c es ms)
    (lane : i < 2) : atLane ns i = atLane ms i :=
  Nat.le_antisymm (included_count wide a0 b0.1 (fun _ h => h) lane)
    (included_count wide b0 a0.1 (fun _ h => h) lane)

def upcoming (ns : List Nat) (i : Nat) : Ask := .probe i (addr i (atLane ns i))

theorem only_next (wide : 16 < c.bits) (old : Counts H c es ns)
    (h : Next H c t es (.probe i n)) :
    i < 2 ∧ atLane ns i < cap ∧ Ask.probe i n = upcoming ns i := by
  obtain ⟨_,_,_,path,b,pos,ready,rfl⟩ := h
  have safe := (safe_end path (DenseLocks.start _ _)).1
  have lane := (DenseEnabled.bit_index safe pos).1
  rw [width wide] at lane
  have room := safe.lanes _ _ pos
  simp only [Valid,ready,capacity wide] at room
  have eq := fixed_count wide old (counts wide path) lane
  rw [DenseLaneBounds.lane_at pos] at eq
  exact ⟨lane,eq.symm ▸ room,by rw [upcoming,eq]⟩

/-- A request is always realisable through the same driver. A full
verification consumes the complete digest even when it rejects. -/
theorem verify_driver (h : Next H c t es (.verify w)) :
    ∃ ops u s, Path H c t c.initial ops es u s ∧ DenseDriver.close c s = true ∧
      s.best = w ∧
      (DenseCaller.terminal H c 4 u s).reads = [observe H c (.verify w)] ∧
      (DenseCaller.terminal H c 4 u s).reason =
        if HashRead.passes (H (key c w) 0) c.bits then .stopped else .rejected := by
  obtain ⟨ops,u,s,path,done,rfl⟩ := h
  exact ⟨ops,u,s,path,done,rfl,rfl,rfl⟩

theorem verifier_unique (wide : 16 < c.bits)
    (check : Next H c t es (.verify w)) (other : Next H c t es (.verify n)) : n = w := by
  obtain ⟨_,a0⟩ := verify_slice wide check
  obtain ⟨_,b0⟩ := verify_slice wide other
  exact DenseMinimum.unique b0.best a0.best

/-- If some path could already verify, an alternative extra probe
requires a strictly longer prefix of its own lane on the *same* table. -/
theorem room_after (wide : 16 < c.bits) (old : Counts H c es ns)
    (check : Next H c t es (.verify w)) (probe : Next H c t es (.probe i n)) :
    ∃ ms fs, Slice H c w ms fs ∧ atLane ns i < atLane ms i := by
  obtain ⟨lane,room,eq⟩ := only_next wide old probe
  have id : n = addr i (atLane ns i) := by
    unfold upcoming at eq
    exact (Ask.probe.inj eq).2
  obtain ⟨ops,u,s,path⟩ := probe_path wide probe
  obtain ⟨_,rest,_,z,_,seg⟩ := extend_path wide path
  have block := DenseLaneBounds.from_segment wide seg
  obtain ⟨_,closed⟩ := verify_slice wide check
  have best := DenseMinimum.unique block.best closed.best
  rw [best] at block
  refine ⟨_,_,block,DenseLaneBounds.charged_lower wide block.account lane room ?_⟩
  rw [← id]
  exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

theorem no_probe_end (wide : 16 < c.bits)
    (check : Next H c t es (.verify sentinel)) (probe : Next H c t es (.probe i n)) :
    False := by
  obtain ⟨_,_,_,path,done,_⟩ := verify_driver check
  have old := counts wide path
  obtain ⟨lane,room,_⟩ := only_next wide old probe
  obtain ⟨_,seg⟩ := closed_segment path done
  have closed := DenseLaneBounds.from_segment wide seg
  have same := DenseMinimum.unique closed.best (verify_slice wide check).choose_spec.best
  rw [same] at closed
  exact (Nat.ne_of_lt room) (DenseLaneBounds.exhausted closed lane)

theorem sibling_only (wide : 16 < c.bits) (check : Next H c t es (.verify w))
    (winLane : j < 2) (winRoom : k < cap) (win : addr j k = w)
    (probe : Next H c t es (.probe i n)) : i ≠ j := by
  rintro rfl
  obtain ⟨_,_,s,path,done,best,_⟩ := verify_driver check
  obtain ⟨_,seg⟩ := closed_segment path done
  have first := DenseLaneBounds.from_segment wide seg
  rw [best] at first
  obtain ⟨_,_,last,lt⟩ := room_after wide (counts wide path) check probe
  have one := DenseLaneBounds.winner_exact first winLane winRoom win
  have two := DenseLaneBounds.winner_exact last winLane winRoom win
  exact (Nat.ne_of_lt lt) (one.trans two.symm)

theorem cost_verify (wide : 16 < c.bits) (check : Next H c t es (.verify w)) :
    fee [observe H c (.verify w)] es = if w = sentinel then 8 else 7 := by
  obtain ⟨_,closed⟩ := verify_slice wide check
  have charge := DenseBill.support closed.account closed.best
  rw [DenseCallerCharge.extend,DenseLaneBounds.raw_card closed.account,DenseBill.cost] at charge
  exact Nat.add_left_cancel charge

theorem cost_probe (H : Oracle) (c : Input) (es : Log) (i n : Nat) :
    fee [observe H c (.probe i n)] es ≤ 1 := by
  apply Nat.le_trans (DenseCallerCharge.fee_le _ _)
  rw [DenseExposure.cons,DenseExposure.empty,Finset.union_empty,observe,
    DenseExposure.slots,Finset.card_singleton]

/-- A two-element cover, uniformly over all schedules compatible with
the same paid prefix. The 7+1 branch uses the previous low word once.
The sentinel has eight words but no competing next probe. -/
theorem cover_two (wide : 16 < c.bits) (old : Counts H c es ns) (t : Nat) :
    ∃ menu : List Ask, menu.length ≤ 2 ∧ fee (menu.map (observe H c)) es ≤ 8 ∧
      ∀ r, Next H c t es r → r ∈ menu := by
  by_cases can : ∃ w, Next H c t es (.verify w)
  · obtain ⟨w,check⟩ := can
    have cost := cost_verify wide check
    by_cases last : w = sentinel
    · subst w
      refine ⟨[.verify sentinel],by decide,?_,?_⟩
      · change fee [observe H c (.verify sentinel)] es ≤ 8
        rw [cost,ite_eq_left rfl]
      · intro r h
        cases r with
        | probe i n => exact (no_probe_end wide check h).elim
        | verify n => rw [verifier_unique wide check h]; exact List.mem_cons_self
    · obtain ⟨_,closed⟩ := verify_slice wide check
      have small := (closed.best.best_ok.resolve_left last).1
      obtain ⟨j,winLane,k,room,win⟩ := DenseMinimum.coordinates small
      refine ⟨[.verify w,upcoming ns (1-j)],by simp,?_,?_⟩
      · change fee ([observe H c (.verify w)] ++ [observe H c (upcoming ns (1-j))]) es ≤ 8
        rw [DenseCallerCharge.add_fee,cost,ite_eq_right last,upcoming]
        exact Nat.add_le_add_left (cost_probe ..) 7
      · intro r h
        cases r with
        | verify n => rw [verifier_unique wide check h]; exact List.mem_cons_self
        | probe i n =>
          obtain ⟨lt,_,eq⟩ := only_next wide old h
          have ne := sibling_only wide check winLane room win h
          rw [eq,show i = 1-j by omega]
          exact List.mem_cons_of_mem _ List.mem_cons_self
  · refine ⟨[upcoming ns 0,upcoming ns 1],by simp,?_,?_⟩
    · change fee ([observe H c (upcoming ns 0)] ++ [observe H c (upcoming ns 1)]) es ≤ 8
      rw [DenseCallerCharge.add_fee,upcoming,upcoming]
      exact (Nat.add_le_add (cost_probe ..) (cost_probe ..)).trans (by decide)
    · intro r h
      cases r with
      | verify n => exact (can ⟨n,h⟩).elim
      | probe i n =>
        obtain ⟨lt,_,eq⟩ := only_next wide old h
        rw [eq]
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp

theorem seen_of_mem {e : Exposure} (mem : e ∈ es) : slots e ⊆ seen es := by
  intro y hy
  exact Finset.mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr mem,hy⟩

theorem seen_of_sub (inc : ∀ e ∈ es, e ∈ fs) : seen es ⊆ seen fs := by
  intro x hx
  obtain ⟨e,mem,atE⟩ := Finset.mem_biUnion.mp hx
  exact seen_of_mem (inc e (List.mem_toFinset.mp mem)) atE

/-- Exact union. A single list of pre-answer requests works for every
completion of the table off the paid cells. Observations on different
tables can have different values. Only the keys and kinds are fixed. -/
theorem frontier (wide : 16 < c.bits) (path : Path H c t c.initial ops es u z) :
    ∃ menu : List Ask, menu.length ≤ 2 ∧
      (∀ G : Oracle, DenseExposure.Same H G (seen es) →
        ∀ r, r ∈ menu ↔ Next G c t es r) ∧
      fee (menu.map (observe H c)) es ≤ 8 ∧
      ∀ cell, cell ∈ seen (menu.map (observe H c)) ↔
        ∃ r, Next H c t es r ∧ cell ∈ slots (observe H c r) := by
  obtain ⟨lst,len,cost,covers⟩ := cover_two wide (counts wide path) t
  let keep := lst.filter (fun r => decide (Next H c t es r))
  have exactSet : ∀ r, r ∈ keep ↔ Next H c t es r := by
    intro r
    simp only [keep,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨covers _ h,h⟩⟩
  refine ⟨keep,(List.length_filter_le _ _).trans len,?_,?_,?_⟩
  · intro G same r
    rw [exactSet,cylinder same]
  · apply Nat.le_trans _ cost
    apply DenseCallerCharge.reduce_fee
    apply seen_of_sub
    intro e mem
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨r,covers r ((exactSet r).mp h),rfl⟩
  · intro cell
    constructor
    · intro mem
      obtain ⟨e,hit,paidAt⟩ := Finset.mem_biUnion.mp mem
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
      exact ⟨r,(exactSet r).mp hr,paidAt⟩
    · rintro ⟨r,hr,hc⟩
      exact seen_of_mem (List.mem_map.mpr ⟨r,(exactSet r).mpr hr,rfl⟩) hc

/-! ## Inclusion at every actual read, including interrupted paths -/

theorem one_read {o : Op} (turn : Turn H c t s cmd o es z) :
    es = [] ∨ ∃ r, available c s r ∧ es = [observe H c r] := by
  cases turn with
  | poll | complete | publish => exact .inl rfl
  | @issue w b pos phase lane room free =>
    exact .inr ⟨.probe w.toNat (addr w.toNat b.count),⟨b,pos,phase,rfl⟩,rfl⟩

theorem advance (path : Path H c t c.initial ops es u s)
    (go : DenseDispatch.dispatch c 4 u s cmd = some v) :
    Path H c t c.initial (ops ++ [(v.action.run H).op])
      (es ++ reads H c u s v) (u+1) (v.action.run H).pool := by
  have one : Path H c u s [(v.action.run H).op] (reads H c u s v ++ []) (u+1)
      (v.action.run H).pool := .step go .stop
  rw [List.append_nil] at one
  exact append path one

theorem read_split {front rest : Log} {e : Exposure}
    (wide : 16 < c.bits) (tail : Path H c u s more fs d z)
    (before : Path H c t c.initial ops es u s) (eq : fs = front ++ e :: rest) :
    ∃ r, Next H c t (es ++ front) r ∧ observe H c r = e := by
  induction tail generalizing ops es front with
  | stop =>
    have impossible := congrArg List.length eq
    rw [List.length_nil,List.length_append,List.length_cons] at impossible
    omega
  | @step now last q lastPool b a os ys go later ih =>
    have safe := (safe_end before (DenseLocks.start _ _)).1
    have after := advance before go
    rcases one_read (turn_of_dispatch H wide safe go) with empty | ⟨r,atR,one⟩
    · rw [empty,List.append_nil] at after
      rw [empty,List.nil_append] at eq
      exact ih after eq
    · rw [one,List.singleton_append] at eq
      cases front with
      | nil =>
        rw [List.append_nil]
        exact ⟨r,⟨_,_,_,before,atR⟩,(List.cons.inj eq).1⟩
      | cons h front =>
        rw [List.cons_append] at eq
        obtain ⟨value,part⟩ := List.cons.inj eq
        rw [one,value] at after
        have next := ih after part
        rw [List.append_assoc,List.singleton_append] at next
        exact next

theorem every_read (wide : 16 < c.bits) (path : Path H c t c.initial ops es u s)
    {front rest : Log} {e : Exposure} (eq : es = front ++ e :: rest) :
    ∃ r, Next H c t front r ∧ observe H c r = e :=
  read_split (ops := []) (es := []) (front := front) wide path .stop eq

/- Prefix + alternative requests in the same two fixed endpoint
journals. No assertion about reaching either endpoint in production. -/
section
variable {jobs : Masks.Jobs} {base : View} {extra : Words}

theorem paid_in (wide : 16 < c.bits)
    (all : ∀ S : Source, DenseLaneBounds.Modeled H m jobs base extra c w S)
    (path : Path H c t c.initial ops es u s) :
    seen (initialLog jobs base extra H ++ es) ⊆
      seen (DenseLaneBounds.envelope m jobs base extra H).log := by
  obtain ⟨_,rest,_,z,_,seg⟩ := extend_path wide path
  have chunk0 := DenseLaneBounds.from_segment wide seg
  obtain ⟨_,left,_⟩ := (all (priority 0)).1
  have same := DenseMinimum.unique chunk0.best left.best
  rw [same] at chunk0
  have whole : DenseLaneBounds.WithBill H c w (initialLog jobs base extra H)
      (suffix H (key c w)) (z.lanes.map Lane.count)
      (initialLog jobs base extra H ++ ((es ++ rest) ++ suffix H (key c w))) :=
    ⟨_,chunk0,rfl⟩
  have sub := (DenseLaneBounds.envelope_covers all whole).2.2
  intro cell mem
  apply sub
  rw [DenseExposure.append] at mem
  rw [DenseExposure.append,DenseExposure.append (es ++ rest),DenseExposure.append es]
  rcases Finset.mem_union.mp mem with head | raw
  · exact Finset.mem_union.mpr (.inl head)
  · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl
      (Finset.mem_union.mpr (.inl raw)))))

theorem root_in (H : Oracle) (k : Words) :
    Exposure.full k (H k) ∈ suffix H k := by
  unfold DenseCausalSchedule.suffix
  split
  · have first : (DenseLinks.reads H k 32)[0]? = some (.full k (H k)) :=
      DenseLinks.issued H k (by decide : 0 < 32)
    exact List.mem_of_getElem? first
  · exact List.mem_cons_self

theorem next_in (wide : 16 < c.bits)
    (all : ∀ S : Source, DenseLaneBounds.Modeled H m jobs base extra c w S)
    (h : Next H c t es a) :
    slots (observe H c a) ⊆ seen (DenseLaneBounds.envelope m jobs base extra H).log := by
  cases a with
  | probe i n =>
    obtain ⟨_,_,_,path⟩ := probe_path wide h
    intro cell mem
    apply paid_in wide all path
    exact seen_of_mem (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)) mem
  | verify n =>
    obtain ⟨ms,actual⟩ := verify_slice wide h
    obtain ⟨_,left,_⟩ := (all (priority 0)).1
    have same := DenseMinimum.unique actual.best left.best
    subst n
    have whole : DenseLaneBounds.WithBill H c w (initialLog jobs base extra H)
        (suffix H (key c w)) ms
        (initialLog jobs base extra H ++ (es ++ suffix H (key c w))) :=
      ⟨_,actual,rfl⟩
    intro cell mem
    apply (DenseLaneBounds.envelope_covers all whole).2.2
    exact seen_of_mem (List.mem_append_right _ (List.mem_append_right _ (root_in H _))) mem

theorem prefix_union (wide : 16 < c.bits)
    (all : ∀ S : Source, DenseLaneBounds.Modeled H m jobs base extra c w S)
    (path : Path H c t c.initial ops es u s) :
    ∃ menu : List Ask, menu.length ≤ 2 ∧
      (∀ G : Oracle, DenseExposure.Same H G (seen es) →
        ∀ r, r ∈ menu ↔ Next G c t es r) ∧
      fee (menu.map (observe H c)) es ≤ 8 ∧
      seen ((initialLog jobs base extra H ++ es) ++ menu.map (observe H c)) ⊆
        seen (DenseLaneBounds.envelope m jobs base extra H).log := by
  obtain ⟨lst,len,stable,cost,exactSet⟩ := frontier wide path
  refine ⟨lst,len,stable,cost,?_⟩
  rw [DenseExposure.append]
  apply Finset.union_subset (paid_in wide all path)
  intro cell mem
  obtain ⟨_,h,paidAt⟩ := (exactSet cell).mp mem
  exact next_in wide all h paidAt

end

open DenseCausalSchedule.Budget (Registry)
open DenseFirstCoverage (Recipe)

/-- For a recipe already listed, the union is inside the original
outer account, including the stopped prefix. This is zero incremental
fee relative to that account, not relative to the first policy alone. -/
theorem listed_union {U : Type} {book : DenseFirstCoverage.Plan U}
    (g : Registry) (policy : DenseMix.Policy m) (fuel : Nat) (r : Recipe)
    (listed : r ∈ DenseCallerCharge.Admission.menu book)
    (top : Masks.TopOK r.fields.base.tops = true) (space : 192 ≤ m+10)
    {seed : Seed} (launch : DenseQueryCall.launch (r.fields.jobs 6)
      (DenseOutside.run (r.fields.jobs 6) (DenseSavedCall.source r.fields.jobs r.fields.base H)
        r.fields.extra H).value = some seed)
    (path : Path H (spec seed) t (spec seed).initial ops es u s) :
    ∃ menu : List Ask, menu.length ≤ 2 ∧
      (∀ G : Oracle, DenseExposure.Same H G (seen es) →
        ∀ q, q ∈ menu ↔ Next G (spec seed) t es q) ∧
      fee (menu.map (observe H (spec seed))) es ≤ 8 ∧
      fee ((initialLog r.fields.jobs r.fields.base r.fields.extra H ++ es) ++
        menu.map (observe H (spec seed)))
        (DenseCallerCharge.Admission.outer g policy fuel book H).log = 0 := by
  obtain ⟨w,all⟩ := DenseLaneBounds.modeled r.top top space H launch
  have wide : 16 < (spec seed).bits := by change 16 < 21; decide
  obtain ⟨lst,len,stable,cost,sub⟩ := prefix_union wide all path
  have incl := DenseCallerCharge.Admission.included
    (DenseCallerCharge.Admission.expanded g policy fuel) listed H
  have left := (DenseCallerCharge.Admission.expanded_parts g policy fuel r H).1
  refine ⟨lst,len,stable,cost,Nat.eq_zero_of_le_zero ?_⟩
  apply DenseCallerCharge.Admission.no_debit
  exact fun _ hx => incl (left (sub hx))

/-! ## Concrete packet and observation readers

The unfinished branch does not require Job.matches. A provisional
input uses only the seed and width. It still cannot make the canonical
codec accept a pending raw sentinel or a missing report. -/

def bare (c : Input) : Job :=
  ⟨⟨List.ofFn c.seed,0,0,c.bits⟩,c.seed,[],[],[]⟩

theorem independent (job : Job) (t : Nat) (p : Pool) (o : Op) :
    (bare (input job)).initial = job.initial ∧
    DenseWorkers.move (bare (input job)) 4 t p o = DenseWorkers.move job 4 t p o := by
  constructor
  · rfl
  · cases o <;> unfold DenseWorkers.move <;> try unfold DenseWorkers.valid
    all_goals rfl

theorem pending_wire (row : Observed.StartRow) (w lo hi : Word)
    (miss : row.verification = none ∨ row.report = none) :
    ProbePacket.unpack [w,lo,hi,0,4294967295] = none ∧ StartWire.pack 4 row = none :=
  ⟨MemoryAttribution.unpatched w lo hi,MemoryAttribution.cannot_pack row 4 miss⟩

variable {job : Job} {js : List Job} {os pre : List Observation} {stop : State}

theorem of_moves (pos : js[4]? = some job) (ok : DenseCausalSchedule.Moves job t s ops) :
    ∃ z, Path concrete (input job) t s ops (bill js ops) (t + ops.length) z ∧
      ∀ p, DenseParallelFifth.scan job t s ops = some p → z = p := by
  induction ops generalizing t s with
  | nil =>
    refine ⟨s,.stop,?_⟩
    intro p done
    rw [DenseParallelFifth.scan] at done
    split at done
    · exact Option.some.inj done
    · contradiction
  | cons o tail ih =>
    rw [DenseCausalSchedule.Moves] at ok
    obtain ⟨p,moved,rest⟩ := ok
    obtain ⟨z,path,closed⟩ := ih rest
    obtain ⟨v,go,out⟩ := DenseDispatch.reconstruct moved
    have peq : (v.action.run concrete).pool = p := congrArg DenseDispatch.Update.pool out
    rw [← peq] at path
    have step := Path.step go path
    have op : (v.action.run concrete).op = o := congrArg DenseDispatch.Update.op out
    have cost : reads concrete (input job) t s v = DenseControl.bill js (.work o) :=
      DenseControl.charged pos moved go ⟨t,4,.live (input job) s⟩
    rw [op,cost,show t+1+tail.length = t+(tail.length+1) by omega] at step
    refine ⟨z,step,?_⟩
    intro q scan
    rw [DenseParallelFifth.scan,Option.bind_eq_some_iff] at scan
    obtain ⟨w,eq,last⟩ := scan
    have same := Option.some.inj (eq.symm.trans moved)
    subst w
    exact closed q last

theorem of_scan (pos : js[4]? = some job)
    (ok : DenseParallelFifth.scan job t s ops = some z) :
    Path concrete (input job) t s ops (bill js ops) (t+ops.length) z := by
  obtain ⟨p,path,same⟩ := of_moves pos (DenseCausalSchedule.scan_moves ok)
  rw [same z ok] at path
  exact path

/-- The fifth portion can end with outstanding tickets. Absolute
ticket labels are kept across the preceding four jobs. -/
theorem interrupted (pos : js[4]? = some job) (bits : job.key.bits = 21)
    (steps : (pre ++ .start 4 :: DenseParallelFifth.rows ops).foldlM DenseWorkers.advance
      ({rest := js} : State) = some stop) :
    let allRows := pre ++ .start 4 :: DenseParallelFifth.rows ops
    pre.length = DensePhysicalStream.base js 4 ∧
    (∃ closed : Observed.Pending, closed.map Prod.fst = allRows.flatMap DenseWorkers.finishedAt ∧
      (DenseWorkers.tickets 0 allRows).Perm (closed ++ DenseWorkers.live stop) ∧
      (allRows.flatMap DenseWorkers.finishedAt ++ (DenseWorkers.live stop).map Prod.fst).Nodup ∧
      stop.issued = closed.length + (DenseWorkers.live stop).length) ∧
    ∃ z, Path concrete (input job) (pre.length+1) (input job).initial ops
        (bill js ops) (pre.length+1+ops.length) z ∧
      ∃ menu : List Ask, menu.length ≤ 2 ∧
        (∀ G : Oracle, DenseExposure.Same concrete G (seen (bill js ops)) →
          ∀ r, r ∈ menu ↔ Next G (input job) (pre.length+1) (bill js ops) r) ∧
        fee (menu.map (observe concrete (input job))) (bill js ops) ≤ 8 := by
  intro allRows
  obtain ⟨time,j0,atJ,moves,_⟩ := DenseCausalSchedule.active_prefix steps
  have same := Option.some.inj (atJ.symm.trans pos)
  subst j0
  obtain ⟨z,path,_⟩ := of_moves pos moves
  have wide : 16 < (input job).bits := by change 16 < job.key.bits; omega
  obtain ⟨lst,sz,causal,cost,_⟩ := frontier wide path
  refine ⟨time,?_,z,path,lst,sz,causal,cost⟩
  have run := DenseWorkers.run steps
  obtain ⟨finished,ids,perm⟩ := run.balance
  change (DenseWorkers.tickets 0 allRows ++ []).Perm (finished ++ DenseWorkers.live stop) at perm
  rw [List.append_nil] at perm
  have nd := ((DenseWorkers.tickets_distinct 0 allRows).1).perm (perm.map Prod.fst)
  rw [List.map_append,ids] at nd
  have count : stop.issued = 0 + (DenseWorkers.tickets 0 allRows).length := run.issued
  rw [Nat.zero_add,perm.length_eq,List.length_append] at count
  exact ⟨finished,ids,perm,nd,count⟩

theorem stream_cut {bytes : List NC4.Sparse.Byte} {reader : ObservationWire.Stream}
    {arb : DensePhysicalPrefix.Arbiter} {a : DensePhysicalStream.Audit}
    (trace : DensePhysicalStream.Trace arb js bytes reader a)
    (pos : js[4]? = some job) (bits : job.key.bits = 21) :
    ∃ observed, ObservationWire.Reached bytes observed reader ∧
      a.worker.tick = reader.count ∧
      (∀ before : List Observation, ∀ body : List Op,
        observed = before ++ .start 4 :: DenseParallelFifth.rows body →
        ∃ z, Path concrete (input job) (before.length+1) (input job).initial body
          (bill js body) (before.length+1+body.length) z) := by
  obtain ⟨observed,wire,steps,time,_⟩ :=
    DenseCausalSchedule.partial_stream (DensePhysicalStream.segments trace)
  refine ⟨observed,wire,time,?_⟩
  intro before body eq
  rw [eq] at steps
  obtain ⟨_,_,z,path,_⟩ := interrupted pos bits steps
  exact ⟨z,path⟩

def startAt (js : List Job) := DensePhysicalStream.base js 4 + 1
def recorded (js : List Job) (job : Job) (os : List Observation) :=
  bill js (selectOps js 4 job os)

theorem measured_path (data : Measured js os job) :
    ∃ z, Path concrete (input job) (startAt js) (input job).initial
        (selectOps js 4 job os) (recorded js job os)
        (startAt js + (selectOps js 4 job os).length) z ∧
      DenseDriver.close (input job) z = true ∧ z.best = winner job ∧
      z.lanes.map Lane.count = job.lengths ∧ z.pending = [] := by
  obtain ⟨z,scan⟩ := data.scan
  have wide : 16 < job.key.bits := by rw [data.bits]; decide
  obtain ⟨done,_,counts0,_,best,empty⟩ :=
    DenseParallelFifth.matched wide (DenseParallelFifth.scan_close scan)
  exact ⟨z,of_scan data.pos scan,done,best,counts0,empty⟩

def transcript (js : List Job) (job : Job) (os : List Observation) :=
  recorded js job os ++ [observe concrete (input job) (.verify (winner job))]

theorem snoc_split {front rest : Log} {e f : Exposure}
    (eq : es ++ [f] = front ++ e :: rest) :
    (∃ tail, es = front ++ e :: tail) ∨ (es = front ∧ f = e) := by
  induction es generalizing front with
  | nil =>
    cases front with
    | nil => exact .inr ⟨rfl,(List.cons.inj eq).1⟩
    | cons =>
      have impossible := congrArg List.length eq
      simp only [List.length_append,List.length_cons,List.length_nil] at impossible
      omega
  | cons a es ih =>
    cases front with
    | nil => exact .inl ⟨es,congrArg (fun v => v :: es) (List.cons.inj eq).1⟩
    | cons b front =>
      rw [List.cons_append,List.cons_append] at eq
      obtain ⟨rfl,part⟩ := List.cons.inj eq
      rcases ih part with ⟨tail,h⟩ | ⟨h,he⟩
      · exact .inl ⟨tail,by rw [h,List.cons_append]⟩
      · exact .inr ⟨by rw [h],he⟩

/-- Every occurrence, including the finalizer after join. -/
theorem measured_next (data : Measured js os job) {front rest : Log} {e : Exposure}
    (eq : transcript js job os = front ++ e :: rest) :
    ∃ r, Next concrete (input job) (startAt js) front r ∧ observe concrete (input job) r = e := by
  obtain ⟨z,path,done,best,_⟩ := measured_path data
  have wide : 16 < (input job).bits := by change 16 < job.key.bits; rw [data.bits]; decide
  rcases snoc_split (es := recorded js job os) eq with ⟨_,part⟩ | ⟨same,he⟩
  · exact every_read wide path part
  · rw [← same]
    exact ⟨.verify (winner job),⟨_,_,_,path,done,best⟩,he⟩

/-- Membership concerns the request *before* its response. Only the last
conjunct names the answer on the concrete table. -/
theorem at_read (data : Measured js os job) {front rest : Log} {e : Exposure}
    (eq : transcript js job os = front ++ e :: rest) :
    ∃ lst : List Ask, lst.length ≤ 2 ∧
      (∀ G : Oracle, DenseExposure.Same concrete G (seen front) →
        ∀ r, r ∈ lst ↔ Next G (input job) (startAt js) front r) ∧
      fee (lst.map (observe concrete (input job))) front ≤ 8 ∧
      ∃ r ∈ lst, observe concrete (input job) r = e := by
  obtain ⟨r,h,value⟩ := measured_next data eq
  have wide : 16 < (input job).bits := by change 16 < job.key.bits; rw [data.bits]; decide
  obtain ⟨ops,u,s,path,here⟩ := h
  obtain ⟨lst,len,stable,cost,_⟩ := frontier wide path
  exact ⟨lst,len,stable,cost,r,(stable concrete (fun _ _ => rfl) r).mpr
    ⟨ops,u,s,path,here⟩,value⟩

open DenseLaneBounds.Dense67a (fieldsOK firstDecision)

/-- Legal initial poll, failed priority comparison and count-only
rejection coexist. Neither the chosen poll nor the counts select a
policy. The clock equality and decoded poll are explicit file tests. -/
theorem checkCapture {src : DensePhysicalStream.Sources} {chunks : List (List NC4.Sparse.Byte)}
    {audit : DensePhysicalStream.Audit}
    (ok : DensePhysicalStream.checkCapture (fun _ _ => none) src chunks = some audit) :
    ∃ js adv os j, DensePhysicalStream.readPlan src = some (js,adv) ∧
      ObservationWire.decode chunks.flatten = some os ∧ Measured js os j ∧
      (∀ front e rest, transcript js j os = front ++ e :: rest →
        ∃ r, Next concrete (input j) (startAt js) front r ∧ observe concrete (input j) r = e) ∧
      (∃ plan, DenseDispatch.dispatch (input j) 4 (startAt js) (input j).initial
        (.poll 1) = some plan) ∧
      (fieldsOK j = true → audit.agreed = false ∧
        ∀ m b, DenseCausalSchedule.verdict (priority 0) m b js os = false) ∧
      (DensePhysicalStream.base js 4 = 7828 → ∀ base old,
        os[7829]? = some (.work (.poll 4 1 base old)) →
        firstDecision ∈ DensePhysicalStream.decisions (DensePhysicalStream.boot js) os ∧
        DensePhysicalStream.agrees (fun _ _ => none) firstDecision = false) := by
  obtain ⟨jobs,adv,obs,j,plan,dec,data,_,_,_,_,_,countsFail,tickFail⟩ :=
    DenseLaneBounds.Dense67a.first_files ok
  refine ⟨jobs,adv,obs,j,plan,dec,data,fun _ _ _ eq => measured_next data eq,?_,
    countsFail,tickFail⟩
  have wide : 16 < (input j).bits := by change 16 < j.key.bits; rw [data.bits]; decide
  apply ((menu wide (DenseLocks.start (input j) (startAt jobs))).2.2.1 (.poll 1)).mp
  rw [DenseLaneBounds.Dense67a.initial_menu (input j) data.bits]
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- The checked prior supplies the launch. Inclusion holds for every
possible alternative at the paid prefix, with one population even
for tables that never launch. Keep the actual state at the job cut. -/
theorem registered {a : DenseRegisteredPrior.Capture} {f : DenseWhir.Fold}
    {pol : DenseContest.Policy} {jobs : Masks.Jobs} {base : View}
    (space : 192 ≤ m+10) (ok : a.inspect = some (f,js,os,stop))
    (link : a.sourceOK jobs pol base = true) :
    ∃ session j, DenseRegisteredPrior.Checked a f session js os stop ∧ Measured js os j ∧
      (∃ xs ys w, os = xs ++ ys ∧
        xs.foldlM DenseWorkers.advance ({rest := js} : State) = some w ∧
        w.sid = 5 ∧ w.status = .beginJob ∧ w.tick = xs.length ∧
        (∀ k, Observation.start k ∈ xs → k < 5) ∧
        (DenseWorkers.tickets 0 xs |>.map Prod.fst).Perm (xs.flatMap DenseWorkers.finishedAt)) ∧
      let pair := DenseLaneBounds.envelope m jobs base a.e
      (∑ path ∈ DenseJournal.paths m pair, DenseJournal.weight m path) =
        Fintype.card (Blocks.Table m) ∧
      ∀ front e rest, transcript js j os = front ++ e :: rest →
        ∃ lst : List Ask, lst.length ≤ 2 ∧
          (∀ G : Oracle, DenseExposure.Same concrete G (seen front) →
            ∀ r, r ∈ lst ↔ Next G (input j) (startAt js) front r) ∧
          fee (lst.map (observe concrete (input j))) front ≤ 8 ∧
          (∃ r ∈ lst, observe concrete (input j) r = e) ∧
          seen ((initialLog jobs base a.e concrete ++ front) ++
            lst.map (observe concrete (input j))) ⊆ seen (pair concrete).log := by
  obtain ⟨session,j,checked,data⟩ := DenseLaneBounds.inspected ok
  obtain ⟨room,all⟩ := DenseLaneBounds.source space checked link data
  refine ⟨session,j,checked,data,DenseWorkerStop.cut checked.steps checked.done,?_⟩
  intro pair
  refine ⟨(DenseLaneBounds.all_paths (jobs := jobs) room).2.1,?_⟩
  intro front e rest eq
  obtain ⟨r,h,value⟩ := measured_next data eq
  have wide : 16 < (input j).bits := by change 16 < j.key.bits; rw [data.bits]; decide
  obtain ⟨ops,u,s,path,here⟩ := h
  obtain ⟨lst,len,stable,cost,sub⟩ := prefix_union wide all path
  exact ⟨lst,len,stable,cost,⟨r,(stable concrete (fun _ _ => rfl) r).mpr
    ⟨ops,u,s,path,here⟩,value⟩,sub⟩

/-! ## A forced order in the decoded record

No start-time hypothesis or preferred lane is needed. A change to the
final value needs a publication by the owner of that address. Crossing
an aligned count needs a grant, and if the final value forbids this
grant the publication is still to come. -/

theorem change_owner {o : Op} (wide : 16 < c.bits) (safe : Safe c t s)
    (track : DenseLaneBounds.Tracks H c s) (turn : Turn H c t s cmd o es z)
    (lane : j < 2) (out : z.best = addr j k) (diff : s.best ≠ addr j k) :
    o = .publish 4 j (addr j k) s.best ∧ addr j k < s.best := by
  cases turn with
  | poll | complete | issue => exact False.elim (diff out)
  | @publish a w b pos phase hit =>
    change min s.best w = addr j k at out
    have lt : w < s.best := by omega
    rw [min_eq_right lt.le] at out
    have own := (DenseEnabled.bit_index safe pos).1
    rw [width wide] at own
    have closed := track _ _ pos
    simp only [DenseLaneBounds.Track,phase] at closed
    rcases closed.2.2.2.2 with ⟨bad,_⟩ | ⟨r,_,value,_⟩
    · rw [hit] at bad
      contradiction
    · have eq : addr a r = addr j k := (Option.some.inj (value.symm.trans hit)).trans out
      have same := (NativeWorkSchedule.nonce_injective own lane eq).1
      subst a
      rw [out] at lt
      exact ⟨by rw [out],lt⟩

theorem publication (wide : 16 < c.bits) (lane : j < 2)
    (path : Path H c t s ops es u z) (safe : Safe c t s)
    (inv : DenseMinimum.Invariant H c xs s) (track : DenseLaneBounds.Tracks H c s)
    (sub : ∀ e ∈ es, e ∈ xs) (out : z.best = addr j k) (diff : s.best ≠ addr j k) :
    ∃ before after old, ops = before ++ .publish 4 j (addr j k) old :: after ∧
      addr j k < old := by
  induction path with
  | stop => exact False.elim (diff out)
  | @step now last q finalPool b a os ys go later ih =>
    by_cases h : (a.action.run H).pool.best = addr j k
    · obtain ⟨event,lt⟩ := change_owner wide safe track (turn_of_dispatch H wide safe go)
        lane h diff
      exact ⟨[],os,q.best,congrArg (fun v => v :: os) event,lt⟩
    · obtain ⟨pre,post,old,eq,lt⟩ := ih (DenseLocks.advance H safe go)
        (DenseMinimum.advance wide safe inv go (fun e mem => sub e (List.mem_append_left _ mem)))
        (DenseLaneBounds.track_step wide safe inv track go)
        (fun e mem => sub e (List.mem_append_right _ mem)) out h
      exact ⟨(a.action.run H).op :: pre,post,old,by rw [eq,List.cons_append],lt⟩

theorem grant_before_publication (wide : 16 < c.bits) (aligned : n % 65536 = 0)
    (lane : j < 2) (forbidden : addr j k ≤ addr i n)
    (path : Path H c t s ops es u z) (safe : Safe c t s)
    (inv : DenseMinimum.Invariant H c xs s) (track : DenseLaneBounds.Tracks H c s)
    (sub : ∀ e ∈ es, e ∈ xs) (old : Limited i n s) (crossed : ¬ Limited i n z)
    (out : z.best = addr j k) :
    ∃ before mid after observed prior,
      ops = before ++ .poll 4 i (addr i n) observed :: (mid ++
        .publish 4 j (addr j k) prior :: after) ∧
      addr i n < observed ∧ addr j k < prior := by
  induction path with
  | stop => exact False.elim (crossed old)
  | @step now last q finalPool b a os ys go later ih =>
    have turn := turn_of_dispatch H wide safe go
    have next := DenseLocks.advance H safe go
    have inv' := DenseMinimum.advance wide safe inv go
      (fun e mem => sub e (List.mem_append_left _ mem))
    have track' := DenseLaneBounds.track_step wide safe inv track go
    have sub' : ∀ e ∈ ys, e ∈ xs := fun e mem => sub e (List.mem_append_right _ mem)
    by_cases g : Grants i n (a.action.run H).op
    · obtain ⟨larger,same⟩ := grant_value turn g
      have diff : (a.action.run H).pool.best ≠ addr j k := by omega
      obtain ⟨mid,post,prior,eq,lt⟩ := publication wide lane later next inv' track' sub' out diff
      obtain ⟨value,gt,event⟩ := g
      refine ⟨[],mid,post,value,prior,?_,gt,lt⟩
      rw [List.nil_append,event,eq]
    · obtain ⟨pre,mid,post,v,r,eq,lt,gt⟩ :=
        ih next inv' track' sub' (no_grant wide aligned old turn g) crossed out
      exact ⟨(a.action.run H).op :: pre,mid,post,v,r,by rw [eq,List.cons_append],lt,gt⟩

theorem measured_order (data : Measured js os job) (fields : fieldsOK job = true) :
    ∃ before mid after observed prior,
      selectOps js 4 job os = before ++ .poll 4 0 1966080 observed :: (mid ++
        .publish 4 1 1960841 prior :: after) ∧
      1966080 < observed ∧ 1960841 < prior := by
  have f := (DenseLaneBounds.Dense67a.fields_iff job).mp fields
  obtain ⟨_,_,_,best⟩ := DenseLaneBounds.Dense67a.measured_results data f
  obtain ⟨z,path,_,out,totals,_⟩ := measured_path data
  have wide : 16 < (input job).bits := by change 16 < job.key.bits; rw [data.bits]; decide
  have start : Limited 0 983040 (input job).initial := by
    intro x pos
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? pos)
    unfold reserve
    split
    · change 1 ≤ 983040
      decide
    · change 0 ≤ 983040
      decide
  have crossed : ¬ Limited 0 983040 z := by
    intro le
    have count : (z.lanes.map Lane.count)[0]? = some 1048576 := by
      rw [totals,f.counts]
      rfl
    rw [List.getElem?_map] at count
    cases atZero : z.lanes[0]? with
    | none => rw [atZero] at count; contradiction
    | some b =>
      rw [atZero,Option.map_some,Option.some.injEq] at count
      have limit := (reserve_le b).trans (le _ atZero)
      omega
  exact grant_before_publication (i := 0) (n := 983040) (j := 1) (k := 977801)
    (xs := recorded js job os) wide (by decide) (by decide) (by decide +kernel) path
    (DenseLocks.start _ _) (DenseMinimum.initial _ _ _) (DenseLaneBounds.track_start _ wide)
    (fun _ h => h) start crossed (out.trans best)

/-! ## Remaining probes on an original table -/

/-- Within this job every additional issue is exactly one new low
word. Neither a completion nor a pending ticket incurs a second fee. -/
theorem incremental (path : Path H c t c.initial ops es u s)
    (tail : Path H c u s more fs d z) : fee fs es = fs.length := by
  have before := paid path
  have after := paid (append path tail)
  have h := DenseCallerCharge.extend es fs
  rw [DenseLaneBounds.raw_card after,DenseLaneBounds.raw_card before,
    ← after.count,← before.count,List.length_append] at h
  exact (Nat.add_left_cancel h).symm

/-- One of the two priority endpoints contains the entire raw footprint,
even for a stopped extension. Their lengths are never added together.
This comparison is local to the fifth worker, before its finalizer. -/
theorem remaining {jobs : Masks.Jobs} {base : View} {extra : Words}
    (wide : 16 < c.bits)
    (all : ∀ S : Source, DenseLaneBounds.Modeled H m jobs base extra c w S)
    (path : Path H c t c.initial ops es u s) (tail : Path H c u s more fs d z) :
    let left := DenseLaneBounds.countsAt (priority 0) m jobs base extra H
    let right := DenseLaneBounds.countsAt (priority 1) m jobs base extra H
    fee fs es = fs.length ∧
    es.length + fs.length ≤ max left.sum right.sum ∧
    fs.length ≤ max left.sum right.sum - es.length ∧
    es.length + fs.length ≤ endIndex := by
  intro left right
  obtain ⟨_,rest,_,q,_,seg⟩ := extend_path wide (append path tail)
  have block := DenseLaneBounds.from_segment wide seg
  obtain ⟨_,sa,_⟩ := (all (priority 0)).1
  obtain ⟨_,sb,_⟩ := (all (priority 1)).1
  have eq := DenseMinimum.unique block.best sa.best
  rw [eq] at block
  have l0 : atLane (q.lanes.map Lane.count) 0 ≤ atLane left 0 :=
    DenseLaneBounds.full_upper block (by decide : 0 < 2) ((all (priority 0)).2 0 (by decide) rfl)
  have l1 : atLane (q.lanes.map Lane.count) 1 ≤ atLane right 1 :=
    DenseLaneBounds.full_upper block (by decide : 1 < 2) ((all (priority 1)).2 1 (by decide) rfl)
  have total := block.account.count
  rw [List.length_append,List.length_append,DenseLaneBounds.total_two block.len] at total
  have len0 : left.length = 2 := sa.len
  have len1 : right.length = 2 := sb.len
  have bound : es.length + fs.length ≤ max left.sum right.sum := by
    rw [DenseLaneBounds.total_two len0,DenseLaneBounds.total_two len1]
    have order : DenseLaneBounds.Within left right ∨ DenseLaneBounds.Within right left :=
      DenseLaneBounds.comparable sa sb
    unfold DenseLaneBounds.Within at order
    omega
  obtain ⟨_,zero⟩ := block.lanes 0 (by decide)
  obtain ⟨_,one⟩ := block.lanes 1 (by decide)
  have a0 := zero.1
  have a1 := one.1
  refine ⟨incremental path tail,bound,by omega,?_⟩
  unfold endIndex
  omega

/-- Both alternatives really are present at the empty worker prefix.
They do not depend on pending values, a seed-specific result or timing. -/
theorem first_probe (H : Oracle) (t : Nat) (bits : c.bits = 21) (lane : i < 2) :
    Next H c t [] (.probe i (addr i 0)) := by
  have wide : 16 < c.bits := by omega
  have mem : Command.poll i ∈ DensePhysicalPrefix.enabled c.initial := by
    rw [DenseLaneBounds.Dense67a.initial_menu c bits]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
  obtain ⟨a,go⟩ := ((menu wide (DenseLocks.start c t)).2.2.1 _).mp mem
  have path : Path H c t c.initial [(a.action.run H).op]
      (reads H c t c.initial a ++ []) (t+1) (a.action.run H).pool := .step go .stop
  simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at go
  obtain ⟨b,pos,_,_,out⟩ := go
  cases out
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? pos)
  refine ⟨_,_,_,path,?_⟩
  have lt : i < c.initial.lanes.length := (List.getElem?_eq_some_iff.mp pos).choose
  have allow : nonce c.width i 0 < c.initial.best := by
    rw [width wide]
    change nonce 2 i 0 < 2^64-1
    unfold nonce
    omega
  let y : Lane := ⟨if nonce c.width i 0 < c.initial.best then .ready else .done,0,none⟩
  refine ⟨y,?_,?_,rfl⟩
  · change (c.initial.lanes.set i y)[i]? = some y
    exact List.getElem?_set_self lt
  · exact ite_eq_left allow

theorem branching (H : Oracle) (t : Nat) (bits : c.bits = 21) :
    Next H c t [] (.probe 0 0) ∧ Next H c t [] (.probe 1 65536) :=
  ⟨first_probe H t bits (by decide : 0 < 2),first_probe H t bits (by decide : 1 < 2)⟩

/-- Fix a program and the causal external information at this tick.
For any implementation with that public prefix the same command is
selected. The announcement can be stepped using completion bits only.
Its possible current reads land in the same frontier for every table
extension. A later bit, issue result or report is never a selector input. -/
theorem causal_frontier (wide : 16 < c.bits) (path : Path H c t c.initial ops es u s)
    (S : Source) (hs : List DenseMix.Notice) :
    ∃ lst : List Ask, lst.length ≤ 2 ∧ fee (lst.map (observe H c)) es ≤ 8 ∧
      (∀ G : Oracle, DenseExposure.Same H G (seen es) → ∀ r, r ∈ lst ↔ Next G c t es r) ∧
      let choice := DenseCausalSchedule.act S hs u (hide s)
      (∀ (T : Source) (gs : List DenseMix.Notice),
        S.program = T.program → (∀ i ≤ u, S.timing i = T.timing i) →
        hs.map DenseCausalSchedule.clean = gs.map DenseCausalSchedule.clean →
        choice = DenseCausalSchedule.act T gs u (hide s)) ∧
      ((choice = .join ∧ DenseDriver.close c s = true ∧ Ask.verify s.best ∈ lst) ∨
       ∃ b v, choice = .worker b ∧ DenseDispatch.dispatch c 4 u s b = some v ∧
         ∀ G : Oracle,
          (∀ rest, DenseCausalSchedule.advance c.bits u hs (hide s) b
            (DenseDispatcher.disclose v.visible ++ rest) =
              some (DenseParallelFifth.push v.visible hs,hide (v.action.run G).pool,rest)) ∧
          (reads G c u s v = [] ∨ ∃ r ∈ lst, reads G c u s v = [observe G c r])) := by
  obtain ⟨lst,len,stable,cost,_⟩ := frontier wide path
  have self := stable H (fun _ _ => rfl)
  refine ⟨lst,len,cost,stable,?_⟩
  intro choice
  constructor
  · intro T gs prog times history
    exact DenseCausalSchedule.public_step (p := hide s) (q := hide s) prog times history rfl
  · rcases causal_turn S hs wide (safe_end path (DenseLocks.start _ _)).1 with
      ⟨done,eq⟩ | ⟨b,v,eq,go,turn⟩
    · exact .inl ⟨eq,done,(self _).mpr ⟨ops,u,s,path,done,rfl⟩⟩
    · refine .inr ⟨b,v,eq,go,?_⟩
      intro G
      refine ⟨DenseCausalSchedule.advance_eq G hs go,?_⟩
      rcases one_read (turn G) with empty | ⟨r,here,value⟩
      · exact .inl empty
      · exact .inr ⟨r,(self r).mpr ⟨ops,u,s,path,here⟩,value⟩

/-- A live ticket supplies its own enabled completion. They are
distinct even if the private words and success bits coincide. -/
theorem outstanding (wide : 16 < c.bits) (safe : Safe c t s) :
    s.pending.length ≤ (DensePhysicalPrefix.enabled s).length ∧ s.pending.length ≤ 2 := by
  let ids := s.pending.map Prod.fst
  have injective : Function.Injective Command.complete := by
    intro i j h
    exact Command.complete.inj h
  have nd : (ids.map Command.complete).Nodup := safe.tickets.map injective
  have sub : (ids.map Command.complete).toFinset ⊆
      (DensePhysicalPrefix.enabled s).toFinset := by
    intro b hb
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    change k ∈ s.pending.map Prod.fst at hk
    obtain ⟨⟨n,q⟩,h,rfl⟩ := List.mem_map.mp hk
    exact List.mem_toFinset.mpr (DenseEnabled.pending_enabled safe h)
  have le := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup nd,List.length_map] at le
  change (s.pending.map Prod.fst).length ≤ _ at le
  rw [List.length_map] at le
  exact ⟨le,le.trans (menu wide safe).1⟩

/-- Before verification is possible the whole frontier costs at most
two low words. Stopping remains possible even with an enabled command. -/
theorem probe_only (wide : 16 < c.bits) (path : Path H c t c.initial ops es u s)
    (openJob : ∀ w, ¬ Next H c t es (.verify w)) :
    ∃ lst : List Ask, lst.length ≤ 2 ∧ fee (lst.map (observe H c)) es ≤ 2 ∧
      ∀ G : Oracle, DenseExposure.Same H G (seen es) → ∀ r, r ∈ lst ↔ Next G c t es r := by
  obtain ⟨lst,len,stable,_,exactSet⟩ := frontier wide path
  let ns := s.lanes.map Lane.count
  let a0 := observe H c (upcoming ns 0)
  let a1 := observe H c (upcoming ns 1)
  have cost : fee ([a0] ++ [a1]) es ≤ 2 := by
    rw [DenseCallerCharge.add_fee]
    exact Nat.add_le_add (cost_probe H c es 0 (addr 0 (atLane ns 0)))
      (cost_probe H c (es ++ [a0]) 1 (addr 1 (atLane ns 1)))
  refine ⟨lst,len,Nat.le_trans ?_ cost,stable⟩
  apply DenseCallerCharge.reduce_fee
  intro cell mem
  obtain ⟨r,h,hc⟩ := (exactSet cell).mp mem
  cases r with
  | verify w => exact False.elim (openJob w h)
  | probe i n =>
    obtain ⟨lane,_,eq⟩ := only_next wide (counts wide path) h
    rw [eq] at hc
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact seen_of_mem (List.mem_append_left _ List.mem_cons_self) hc
    · exact seen_of_mem (List.mem_append_right _ List.mem_cons_self) hc


#print axioms PollEnvelope.width
#print axioms PollEnvelope.capacity
#print axioms PollEnvelope.partition
#print axioms PollEnvelope.chunk
#print axioms PollEnvelope.reads
#print axioms PollEnvelope.Turn
#print axioms PollEnvelope.turn_of_dispatch
#print axioms PollEnvelope.menu
#print axioms PollEnvelope.causal_turn
#print axioms PollEnvelope.Path
#print axioms PollEnvelope.safe_end
#print axioms PollEnvelope.account
#print axioms PollEnvelope.paid
#print axioms PollEnvelope.replay_step
#print axioms PollEnvelope.fits
#print axioms PollEnvelope.replay
#print axioms PollEnvelope.append
#print axioms PollEnvelope.closed_segment
#print axioms PollEnvelope.can_finish
#print axioms PollEnvelope.extend_path
#print axioms PollEnvelope.denied
#print axioms PollEnvelope.denied_exact
#print axioms PollEnvelope.reserve
#print axioms PollEnvelope.fence
#print axioms PollEnvelope.Limited
#print axioms PollEnvelope.Guarded
#print axioms PollEnvelope.guard_start
#print axioms PollEnvelope.guard_set
#print axioms PollEnvelope.reserve_le
#print axioms PollEnvelope.Grants
#print axioms PollEnvelope.no_grant
#print axioms PollEnvelope.grant_value
#print axioms PollEnvelope.guard_turn
#print axioms PollEnvelope.guard_path
#print axioms PollEnvelope.post_publication
#print axioms PollEnvelope.necessary_grant
#print axioms PollEnvelope.Ask
#print axioms PollEnvelope.observe
#print axioms PollEnvelope.available
#print axioms PollEnvelope.Next
#print axioms PollEnvelope.switch_table
#print axioms PollEnvelope.cylinder
#print axioms PollEnvelope.issue_step
#print axioms PollEnvelope.probe_path
#print axioms PollEnvelope.verify_slice
#print axioms PollEnvelope.tracked
#print axioms PollEnvelope.Counts
#print axioms PollEnvelope.counts
#print axioms PollEnvelope.included_count
#print axioms PollEnvelope.fixed_count
#print axioms PollEnvelope.upcoming
#print axioms PollEnvelope.only_next
#print axioms PollEnvelope.verify_driver
#print axioms PollEnvelope.verifier_unique
#print axioms PollEnvelope.room_after
#print axioms PollEnvelope.no_probe_end
#print axioms PollEnvelope.sibling_only
#print axioms PollEnvelope.cost_verify
#print axioms PollEnvelope.cost_probe
#print axioms PollEnvelope.cover_two
#print axioms PollEnvelope.seen_of_mem
#print axioms PollEnvelope.seen_of_sub
#print axioms PollEnvelope.frontier
#print axioms PollEnvelope.one_read
#print axioms PollEnvelope.advance
#print axioms PollEnvelope.read_split
#print axioms PollEnvelope.every_read
#print axioms PollEnvelope.paid_in
#print axioms PollEnvelope.root_in
#print axioms PollEnvelope.next_in
#print axioms PollEnvelope.prefix_union
#print axioms PollEnvelope.listed_union
#print axioms PollEnvelope.bare
#print axioms PollEnvelope.independent
#print axioms PollEnvelope.pending_wire
#print axioms PollEnvelope.of_moves
#print axioms PollEnvelope.of_scan
#print axioms PollEnvelope.interrupted
#print axioms PollEnvelope.stream_cut
#print axioms PollEnvelope.startAt
#print axioms PollEnvelope.recorded
#print axioms PollEnvelope.measured_path
#print axioms PollEnvelope.transcript
#print axioms PollEnvelope.snoc_split
#print axioms PollEnvelope.measured_next
#print axioms PollEnvelope.at_read
#print axioms PollEnvelope.checkCapture
#print axioms PollEnvelope.registered
#print axioms PollEnvelope.change_owner
#print axioms PollEnvelope.publication
#print axioms PollEnvelope.grant_before_publication
#print axioms PollEnvelope.measured_order
#print axioms PollEnvelope.incremental
#print axioms PollEnvelope.remaining
#print axioms PollEnvelope.first_probe
#print axioms PollEnvelope.branching
#print axioms PollEnvelope.causal_frontier
#print axioms PollEnvelope.outstanding
#print axioms PollEnvelope.probe_only

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.PollEnvelope
