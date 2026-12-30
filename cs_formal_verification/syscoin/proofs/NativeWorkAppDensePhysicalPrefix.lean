import NativeWorkAppDenseWorkers
import NativeWorkAppDenseMixCut
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseFifthDelivery
import NativeWorkAppDenseSixthBinding

/-!
A checked worker trace through the fourth report has no scheduling freedom
once the four input slots are determined. We compare the actual driver nodes,
including the values written into the probe packets. For the parallel job
we compare only contested commands, before processing the corresponding
observation. A fixed arbiter takes the absolute worker tick and the enabled
commands. No trace, job, oracle, nonce or pending answer is its input.

The arbitrary-table caller and its rejection path do not use a reader.
The release theorem separately identifies a stream on the generated wire.
A passing comparison cannot establish when an arbiter was chosen, that a
capture is complete in production, or that an independent submission came
from this producer. These are functional statements about the existing model.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePhysicalPrefix

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Observed (Observation Op)
open DenseWorkers (Job Pool State Holds)
open DenseDispatch (Command Input Oracle input concrete key forget)
open DenseDriver (Cursor Choice Node)
open DenseMix (Frame Notice)
open DenseMixTrace (posted)
open DenseParallelFifth (Route Physical Ready Selects opening fifthRows tick)
open DenseBatchPosting (Setup Receipt Rows Jobs Slot Arrival Returns)
open DenseSerial (waiting winner)
open DenseReceived (Verified Session)
open DenseFifthDelivery (baseView)
open NativeWorkSchedule (limit)

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed
attribute [local irreducible] DenseDispatch.concrete DenseMix.run DenseWorkers.inputs
attribute [local irreducible] DenseWorkers.done DenseWhir.replay DenseSerialFFT.columns
attribute [local irreducible] DenseIssuedRun.run DenseLaunch.gkr DenseJournal.search
attribute [local irreducible] DenseDepot.build DenseOutside.run DenseMixing.mix
attribute [local irreducible] DenseFifthDelivery.run DenseFramePath.request

variable {m sid t i n : Nat} {c : Input} {p z : Pool}
variable {js : Jobs} {j : Job} {os pre : List Observation} {ops : List Op}
variable {b : Setup} {r : Receipt} {f : Frame} {ks : List Words} {a : Seed}

/-! Determinism before the two-lane launch. -/

def Narrow (x : Cursor) : Prop :=
  match x.mode with
  | .live _ pool => pool.lanes.length = 1
  | _ => True

theorem one_lane {x y : Command} (width : p.lanes.length = 1)
    (hx : x ∈ DenseEnabled.choices p.lanes) (hy : y ∈ DenseEnabled.choices p.lanes) :
    x = y := by
  obtain ⟨u,l,left,cmd⟩ := DenseEnabled.mem.mp hx
  obtain ⟨v,k,right,other⟩ := DenseEnabled.mem.mp hy
  have lu := (List.getElem?_eq_some_iff.mp left).choose
  have lv := (List.getElem?_eq_some_iff.mp right).choose
  have same : u = v := by omega
  subst v
  have lane : l = k := Option.some.inj (left.symm.trans right)
  subst k
  exact Option.some.inj (cmd.symm.trans other)

theorem closed_empty (h : DenseDriver.close c p = true) :
    DenseEnabled.choices p.lanes = [] := by
  simp only [DenseDriver.close,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact DenseEnabled.empty.mpr h.1.2

theorem no_turn {x : Command} {w : DenseDispatch.Plan}
    (step : DenseDispatch.dispatch c sid t p x = some w)
    (stop : DenseDriver.close c p = true) : False := by
  have member := DenseEnabled.selected step
  rw [closed_empty stop] at member
  contradiction

/-- Launch commands agree by the slot of the recorded start. At a live
cursor there is at most one command, and it excludes a simultaneous join. -/
theorem unique_choice {x : Cursor} {u v : Node} {d e : Choice}
    (width : Narrow x)
    (left : DenseDriver.next x d = some u)
    (right : DenseDriver.next x e = some v)
    (l : DenseControl.erase (js.map input) (u.run concrete).recorded = some d)
    (h : DenseControl.erase (js.map input) (v.run concrete).recorded = some e) :
    d = e := by
  obtain ⟨now,k,mode⟩ := x
  cases mode with
  | idle =>
    cases d <;> cases e <;> simp only [DenseDriver.next] at left right <;> try contradiction
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at left right
    obtain ⟨_,_,e₁⟩ := left
    obtain ⟨_,_,e₂⟩ := right
    cases e₁
    cases e₂
    exact Option.some.inj (l.symm.trans h)
  | live cfg pool =>
    cases d <;> cases e <;> simp only [DenseDriver.next] at left right <;> try contradiction
    · obtain ⟨_,first,_⟩ := Option.map_eq_some_iff.mp left
      obtain ⟨_,second,_⟩ := Option.map_eq_some_iff.mp right
      exact congrArg Choice.worker (one_lane (p := pool) width (DenseEnabled.selected first)
        (DenseEnabled.selected second))
    · obtain ⟨_,first,_⟩ := Option.map_eq_some_iff.mp left
      simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at right
      obtain ⟨_,test,_⟩ := right
      split at test <;> try contradiction
      exact False.elim (no_turn first (by assumption))
    · obtain ⟨_,second,_⟩ := Option.map_eq_some_iff.mp right
      simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at left
      obtain ⟨_,test,_⟩ := left
      split at test <;> try contradiction
      exact False.elim (no_turn second (by assumption))
    · rfl
  | _ =>
    cases d <;> cases e <;> simp only [DenseDriver.next] at left right <;>
      first | contradiction | rfl

/-- A generated path. Its record is the actual output of each node.
There is no physical prefix parameter in the construction rules. -/
inductive Forced (js : Jobs) : Cursor → List Observation → Cursor → Prop where
  | nil {x : Cursor} : Forced js x [] x
  | cons {x : Cursor} {d : Choice} {u : Node} {tail : List Observation} {y : Cursor}
      (early : x.sid < 4) (width : Narrow x)
      (go : DenseDriver.next x d = some u)
      (row : DenseControl.erase (js.map input) (u.run concrete).recorded = some d)
      (more : Forced js (u.run concrete).state tail y) :
      Forced js x ((u.run concrete).recorded :: tail) y

theorem chain {x y w : Cursor} {xs ys : List Observation} (first : Forced js x xs y)
    (second : Forced js y ys w) : Forced js x (xs ++ ys) w := by
  induction first with
  | nil => exact second
  | cons early width go row _ ih => exact .cons early width go row (ih second)

theorem unique_prefix {x y : Cursor} {s q : State} {xs : List Observation}
    (good : ∀ j ∈ js, DenseControl.Authorized j)
    (path : Forced js x xs y) (last : y.sid = 4)
    (held : Holds js s) (cur : DenseControl.view s = x)
    (steps : os.foldlM DenseWorkers.advance s = some q)
    (id : q.sid = 4) (idle : q.status = .beginJob) : os = xs := by
  induction path generalizing s os with
  | nil =>
    by_contra ne
    have lt := DenseFifthDelivery.strictly_before steps ne idle
    have eq : s.sid = 4 := (congrArg Cursor.sid cur).trans last
    omega
  | @cons x d u tail y early width go row _ ih =>
    cases os with
    | nil =>
      have same : s = q := Option.some.inj steps
      have eq : s.sid = x.sid := congrArg Cursor.sid cur
      rw [same,id] at eq
      omega
    | cons o rest =>
      simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
      obtain ⟨w,one,more⟩ := steps
      obtain ⟨e,v,cmd,next,state,record,_⟩ := DenseControl.transition good held one
      rw [cur] at next
      rw [← record] at cmd
      have same := unique_choice width go next row cmd
      subst e
      have node := Option.some.inj (go.symm.trans next)
      subst v
      rw [← record]
      exact congrArg (List.cons _) (ih last ((DenseWorkers.advances one).jobs js held)
        state.symm more)

/-! Construct the path from the serial searches, with their original tickets. -/

theorem pair (js : Jobs) (t : Nat) (early : sid < 4)
    (bits : c.bits ≤ 16) (room : i < limit) :
    Forced js ⟨DenseSerial.ticket t i,sid,.live c (waiting c i)⟩
      ((DenseBatchPosting.tryRows concrete c sid t i).flatMap DenseMixTrace.events)
      ⟨DenseSerial.ticket t (i+1),sid,.live c (if DenseSerial.passes concrete c i then winner i else waiting c (i+1))⟩ := by
  rw [show DenseSerial.ticket t (i+1) = DenseSerial.ticket t i + 2 by unfold DenseSerial.ticket; omega]
  exact .cons early (by rfl) (DenseSerial.reserve bits room sid (DenseSerial.ticket t i)) rfl
    (.cons early (by rfl) (DenseSerial.deliver bits room sid (DenseSerial.ticket t i) (concrete (key c i) 0))
      rfl .nil)

theorem misses (t : Nat) (early : sid < 4) (bits : c.bits ≤ 16)
    (slot : Slot js sid c) (le : n ≤ limit) (miss : ∀ k < n, DenseSerial.passes concrete c k = false) :
    Forced js ⟨t,sid,.idle⟩ ((DenseBatchPosting.attempts concrete c sid t n).flatMap DenseMixTrace.events)
      ⟨DenseSerial.ticket t n,sid,.live c (waiting c n)⟩ := by
  induction n with
  | zero =>
    refine .cons early (by trivial) (DenseSerial.launch bits t sid) ?_ .nil
    change DenseControl.erase (js.map input) (.start sid) = some (.launch c)
    rewrite [DenseControl.erase,show (js.map input)[sid]? = some c from slot]
    rfl
  | succ n ih =>
    have next := pair js t early bits (i := n) le
    rw [miss n (Nat.lt_succ_self _),ite_eq_right (by decide : ¬ false = true)] at next
    rw [DenseBatchPosting.attempts,List.flatMap_append]
    exact chain (ih (by omega) (fun k lt => miss k (by omega))) next

theorem finish (js : Jobs) (t : Nat) (early : sid < 4)
    (room : n < limit) (hit : DenseSerial.passes concrete c n = true) :
    Forced js ⟨t,sid,.live c (winner n)⟩
      ((DenseBatchPosting.ending concrete c sid n).flatMap DenseMixTrace.events)
      ⟨t+3,sid+1,.idle⟩ := by
  let rep := DenseDriver.summary c (winner n)
  let d := List.ofFn (concrete (key c n))
  let read : Node := .verify (key c n) (DenseDriver.digest ⟨t+1,sid,.verify rep⟩ rep)
  have eq : (read.run concrete).state = ⟨t+2,sid,.publish rep d⟩ := by
    have test : HashRead.passes (concrete (key c n) 0) rep.cfg.bits = true := hit
    simp only [read,Node.run,DenseDriver.digest,test,↓reduceIte]
    rfl
  have digest : DenseDriver.next ⟨t+1,sid,.verify rep⟩ .digest = some read := rfl
  have publish : DenseDriver.next ⟨t+2,sid,.publish rep d⟩ .report =
      some (.skip ⟨⟨t+3,sid+1,.idle⟩,.report rep,.event (2*sid+1)⟩) := rfl
  refine .cons early (by rfl) (DenseSerial.join room c sid t) ?_
    (.cons early (by trivial) digest rfl ?_)
  · change DenseControl.erase (js.map input) (.event (2*sid)) = some .join
    rw [DenseControl.erase,ite_eq_left (show (2*sid)%2 = 0 by omega)]
  · rw [eq]
    refine .cons early (by trivial) publish ?_ .nil
    change DenseControl.erase (js.map input) (.event (2*sid+1)) = some .report
    rw [DenseControl.erase,ite_eq_right (show ¬ (2*sid+1)%2 = 0 by omega)]

theorem serial (t : Nat) (early : sid < 4) (bits : c.bits ≤ 16) (slot : Slot js sid c)
    (endAt : DenseSerial.EndAt concrete c n) (room : n < limit) :
    Forced js ⟨t,sid,.idle⟩
      ((DenseBatchPosting.serialRows concrete c sid t n).flatMap DenseMixTrace.events)
      ⟨t+2*n+6,sid+1,.idle⟩ := by
  have prior := misses t early bits slot endAt.bounded endAt.missed
  have last := pair js t early bits room
  have hit := endAt.hit room
  rw [hit,ite_eq_left rfl] at last
  have final := finish js (DenseSerial.ticket t (n+1)) early room hit
  rw [show DenseSerial.ticket t (n+1)+3 = t+2*n+6 by unfold DenseSerial.ticket; omega] at final
  rw [DenseBatchPosting.serialRows,DenseBatchPosting.attempts,List.flatMap_append,
    List.flatMap_append]
  exact chain (chain prior last) final

theorem generated (w : Returns b concrete r) (fits : DenseBatchPosting.inputs b concrete r js)
    (keys : List Words) :
    Forced js DenseDriver.boot ((DenseBatchPosting.rows b concrete r keys).flatMap DenseMixTrace.events)
      ⟨DenseBatchPosting.finalTime r,4,.idle⟩ := by
  obtain ⟨zero,one,two,three⟩ := fits
  rw [DenseBatchPosting.First,List.head?_eq_getElem?] at zero
  have slot : Slot js 0 (DenseLookup.initial b.start) := by
    rw [Slot,List.getElem?_map]
    exact zero
  have start : Forced js DenseDriver.boot
      ((DenseBatchPosting.startRows b concrete).flatMap DenseMixTrace.events) ⟨6,1,.idle⟩ := by
    rw [DenseBatchPosting.startRows,List.flatMap_append,DenseBatchPosting.regular_events,
      List.append_nil]
    exact serial 0 (by decide : 0 < 4) (show 0 ≤ 16 by decide) slot
      (DenseLookup.always concrete b.start) (by decide)
  obtain ⟨nEnd,nLt,_⟩ := DenseHarvest.returned (show 11 ≤ 16 by decide) w.batch
  obtain ⟨kEnd,kLt,_⟩ := DenseHarvest.returned (show 7 ≤ 16 by decide) w.fold
  obtain ⟨iEnd,iLt,_⟩ := DenseHarvest.returned (show 11 ≤ 16 by decide) w.outside
  have second := serial 6 (by decide : 1 < 4) (show 11 ≤ 16 by decide) one nEnd nLt
  have third := serial (DenseBatchPosting.batchTime r) (by decide : 2 < 4)
    (show 7 ≤ 16 by decide) two kEnd kLt
  have fourth := serial (DenseBatchPosting.foldTime r) (by decide : 3 < 4)
    (show 11 ≤ 16 by decide) three iEnd iLt
  simp only [DenseBatchPosting.rows,List.flatMap_append,DenseBatchPosting.regular_events,
    List.append_nil]
  exact chain (chain (chain start second) third) fourth

theorem exact_rows {q : State} {tail : List Observation}
    (good : ∀ j ∈ js, DenseControl.Authorized j)
    (steps : (pre ++ .start 4 :: tail).foldlM DenseWorkers.advance
      ({rest := js} : State) = some q)
    (w : Returns b concrete r) (fits : DenseBatchPosting.inputs b concrete r js)
    (keys : List Words) :
    pre = (DenseBatchPosting.rows b concrete r keys).flatMap DenseMixTrace.events := by
  simp only [List.foldlM_append,List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
  obtain ⟨s,first,_,launch,_⟩ := steps
  obtain ⟨idle,id⟩ := DenseFifthDelivery.start_state launch
  exact unique_prefix (s := {rest := js}) good (generated w fits keys) rfl rfl rfl first id idle

theorem last_event (b : Setup) (r : Receipt) (keys : List Words) :
    DenseMixTrace.ends (DenseBatchPosting.rows b concrete r keys) := by
  have last (front : Rows) (x y : DenseMixTrace.Row) (o : Observation) :
      DenseMixTrace.ends (front ++ [x,y,.worker o]) := by
    have h := DenseMixTrace.final_event (front ++ [x,y]) o
    rw [List.append_assoc] at h
    exact h
  unfold DenseBatchPosting.rows DenseBatchPosting.serialRows DenseBatchPosting.ending
  rw [← List.append_assoc]
  exact last _ _ _ _

/-! Only a race needs an external arbitration decision. This is a family
of fixed public policies. A clock-indexed preference tape is one instance.
The fallback is exactly the fallback of the registered parallel route. -/

abbrev Arbiter := Nat → List Command → Option Command

def pick (arb : Arbiter) : DenseBatchPosting.Selector :=
  fun _ now pool => arb now (DenseEnabled.choices pool.lanes)

def enabled (p : Pool) := DenseEnabled.choices (DenseNotices.hide p).lanes

theorem masked (p : Pool) : enabled p = DenseEnabled.choices p.lanes :=
  DenseEnabled.masked p.lanes

def permit (arb : Arbiter) (now : Nat) (xs : List Command) (actual : Command) : Bool :=
  if xs.length ≤ 1 then true else
    match DenseParallelFifth.turn (arb now xs) xs with
    | .worker cmd => decide (cmd = actual)
    | _ => false

theorem permitted (arb : Arbiter) (now : Nat) {xs : List Command} {actual : Command}
    (mem : actual ∈ xs) :
    permit arb now xs actual = true ↔
      DenseParallelFifth.turn (arb now xs) xs = .worker actual := by
  have ne : xs ≠ [] := by intro h; rw [h] at mem; contradiction
  obtain ⟨cmd,here,eq⟩ := DenseParallelFifth.turn_enabled (arb now xs) ne
  rw [permit,eq]
  split
  · rename_i small
    have same : cmd = actual := by
      cases xs with
      | nil => contradiction
      | cons x rest =>
        cases rest with
        | nil =>
          simp only [List.mem_singleton] at here mem
          exact here.trans mem.symm
        | cons y tail => simp only [List.length_cons] at small; omega
    rw [same]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  · simp only [decide_eq_true_eq,Choice.worker.injEq]

variable {route : Route m} {arb : Arbiter}

theorem decision (sel : route.select = pick arb) (hs : List Notice)
    {o : Op} {q : Pool} (moved : DenseWorkers.move j 4 t p o = some q) :
    permit arb t (enabled p) (forget o) = true ↔
      DenseParallelFifth.decision route hs t p = .worker (forget o) := by
  obtain ⟨_,step,_⟩ := DenseDispatch.reconstruct moved
  have mem : forget o ∈ enabled p := by rw [masked]; exact DenseEnabled.selected step
  rw [permitted arb t mem,DenseParallelFifth.decision,sel]
  change _ ↔ DenseParallelFifth.turn (arb t (enabled p)) (DenseEnabled.choices p.lanes) = _
  rw [masked]

/-- Even a change of the entire history or private packet contents has
no effect at a fixed tick if the public enabled commands are unchanged. -/
theorem same_choice (arb : Arbiter) (t : Nat) (hs gs : List Notice)
    {q : Pool} (same : enabled p = enabled q) :
    pick arb hs t p = pick arb gs t q ∧
    (∀ actual, permit arb t (enabled p) actual = permit arb t (enabled q) actual) := by
  have eq := (masked p).symm.trans (same.trans (masked q))
  exact ⟨congrArg (arb t) eq,fun actual =>
    congrArg (fun xs => permit arb t xs actual) same⟩

/-- The test uses only the command projection at a race. The worker
transition then checks the full packet, preserving its ticket and position.
The first non-work record ends the slice. It need not be an accepting event. -/
def inspect (arb : Arbiter) (j : Job) : Nat → Pool → List Observation → Bool
  | now,pool,.work o :: tail =>
    permit arb now (enabled pool) (forget o) &&
      match DenseWorkers.move j 4 now pool o with
      | none => false
      | some q => inspect arb j (now+1) q tail
  | _,_,_ => true

theorem denied (bad : inspect arb j t p os = false) (tail : List Observation) :
    inspect arb j t p (os ++ tail) = false := by
  induction os generalizing t p with
  | nil => contradiction
  | cons o rest ih =>
    cases o with
    | work op =>
      rw [List.cons_append,inspect]
      rw [inspect] at bad
      cases h : permit arb t (enabled p) (forget op) with
      | false => rfl
      | true =>
        rw [h,Bool.true_and] at bad
        rw [Bool.true_and]
        cases mv : DenseWorkers.move j 4 t p op with
        | none => rfl
        | some q =>
          rw [mv] at bad
          exact ih bad
    | _ => contradiction

def start4 : Observation → Bool
  | .start k => k == 4
  | _ => false

def seek (arb : Arbiter) (j : Job) : Nat → List Observation → Bool
  | _,[] => true
  | now,o :: rest =>
    if start4 o then inspect arb j (now+1) (input j).initial rest
    else seek arb j (now+1) rest

/-- An authorization check on the raw capture. True on an empty or
unfinished slice means no disagreement so far. Completion and provenance
are independent of this check. -/
def authorize (arb : Arbiter) (js : Jobs) (os : List Observation) : Bool :=
  match js[4]? with
  | some j => seek arb j 0 os
  | none => false

theorem seek_start {s q : State} (arb : Arbiter) (j : Job)
    (steps : pre.foldlM DenseWorkers.advance s = some q)
    (id : q.sid = 4) (idle : q.status = .beginJob) (tail : List Observation) :
    seek arb j s.tick (pre ++ .start 4 :: tail) =
      inspect arb j (q.tick+1) (input j).initial tail := by
  induction pre generalizing s with
  | nil =>
    cases Option.some.inj steps
    rfl
  | cons o rest ih =>
    have lt := DenseFifthDelivery.strictly_before steps (by simp) idle
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
    obtain ⟨w,one,more⟩ := steps
    have early : ¬ start4 o = true := by
      intro eq
      cases o with
      | start k =>
        have sk := (DenseFifthDelivery.start_state one).2
        have k4 : k = 4 := beq_iff_eq.mp eq
        omega
      | _ => contradiction
    rw [List.cons_append,seek,ite_eq_right early,← (DenseWorkers.advances one).tick]
    exact ih more

theorem seek_denied (bad : seek arb j t os = false) (tail : List Observation) :
    seek arb j t (os ++ tail) = false := by
  induction os generalizing t with
  | nil => contradiction
  | cons o rest ih =>
    rw [List.cons_append,seek]
    rw [seek] at bad
    split at bad
    · rename_i yes
      rw [ite_eq_left yes]
      exact denied bad tail
    · rename_i no
      rw [ite_eq_right no]
      exact ih bad

theorem rejection_persists (bad : authorize arb js os = false) (tail : List Observation) :
    authorize arb js (os ++ tail) = false := by
  unfold authorize at bad ⊢
  cases pos : js[4]? with
  | none => rfl
  | some job =>
    rw [pos] at bad
    exact seek_denied bad tail

/-- The scan checks the worker moves and terminal pool match. The
calculation needs no digest test or subsequent report. -/
theorem inspect_iff (sel : route.select = pick arb)
    (ok : DenseParallelFifth.scan j t p ops = some z) (hs : List Notice)
    (tail : List Observation) :
    inspect arb j t p (DenseParallelFifth.rows ops ++ .event 8 :: tail) = true ↔
      Selects route j hs t p ops := by
  induction ops generalizing t p hs with
  | nil => exact ⟨fun _ => True.intro,fun _ => rfl⟩
  | cons o rest ih =>
    rw [DenseParallelFifth.scan,Option.bind_eq_some_iff] at ok
    obtain ⟨q,moved,next⟩ := ok
    obtain ⟨v,step,update⟩ := DenseDispatch.reconstruct moved
    change inspect arb j t p (.work o :: (DenseParallelFifth.rows rest ++ .event 8 :: tail)) =
      true ↔ _
    rw [inspect,moved,Bool.and_eq_true,decision sel hs moved,Selects]
    refine and_congr_right fun _ => ?_
    constructor
    · intro yes w dispatch
      have same := Option.some.inj (dispatch.symm.trans step)
      subst w
      rw [update]
      exact (ih (hs := DenseParallelFifth.push v.visible hs) next).mp yes
    · intro all
      have yes := all v step
      rw [update] at yes
      exact (ih (hs := DenseParallelFifth.push v.visible hs) next).mpr yes

variable {endState : State}

theorem authorization (sel : route.select = pick arb)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some endState)
    (capture : Physical js os j pre ops a) (hs : List Notice) :
    authorize arb js os = true ↔
      Selects route j hs (pre.length+1) (input j).initial ops := by
  obtain ⟨tail,stream⟩ := capture.stream
  obtain ⟨_,checked⟩ := capture.checked
  rw [stream] at steps
  rw [List.foldlM_append] at steps
  obtain ⟨q,first,later⟩ := Option.bind_eq_some_iff.mp steps
  rw [List.foldlM_cons] at later
  obtain ⟨_,one,_⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨idle,id⟩ := DenseFifthDelivery.start_state one
  have time : q.tick = pre.length := (DenseWorkers.run first).tick.trans (Nat.zero_add _)
  have cut := seek_start arb j first id idle
    (DenseParallelFifth.rows ops ++ .event 8 :: .digest 8 j.digest :: .event 9 :: tail)
  rw [time] at cut
  rw [authorize,capture.pos,stream]
  change seek arb j 0 _ = true ↔ _
  rw [cut]
  exact inspect_iff sel checked hs _

/-- The converse to posting the parallel body. A worker row is a
comparison with the policy before its own response. -/
theorem posted_body (ok : DenseParallelFifth.scan j t p ops = some z)
    (cur : f.cursor = ⟨t,4,.live (input j) p⟩)
    (four : DenseParallelFifth.reports f.history = 4)
    (seen : DenseParallelFifth.view f.history = some (input j,t,DenseNotices.hide p))
    (fit : posted route.policy js (DenseParallelFifth.tailRows ops) f) :
    Selects route j f.history t p ops := by
  induction ops generalizing t p f with
  | nil => trivial
  | cons o rest ih =>
    rw [DenseParallelFifth.scan,Option.bind_eq_some_iff] at ok
    obtain ⟨q,mv,next⟩ := ok
    obtain ⟨v,step,result⟩ := DenseDispatch.reconstruct mv
    change posted route.policy js (.worker (.work o) :: DenseParallelFifth.tailRows rest) f at fit
    have eq := DenseParallelFifth.decision_eq route four seen
    have chosen : DenseParallelFifth.decision route f.history t p = .worker (forget o) := by
      have head := fit.1
      rw [eq] at head
      exact Option.some.inj head
    rw [chosen] at eq
    rw [DenseDrawPosted.worker_iff (f := f) (p := route.policy)
      (DenseParallelFifth.worker_next cur step) rfl eq,DenseParallelFifth.worker_frame] at fit
    rw [Selects]
    refine ⟨chosen,?_⟩
    intro w hw
    have same := Option.some.inj (hw.symm.trans step)
    subst w
    have pool : (v.action.run concrete).pool = q := congrArg DenseDispatch.Update.pool result
    rw [← pool] at next
    apply ih (f := DenseParallelFifth.afterTurn concrete (input j) t f v) next rfl
    · exact (DenseParallelFifth.reports_push v.visible f.history).trans four
    · change DenseParallelFifth.view (DenseParallelFifth.push v.visible f.history) = _
      rewrite [DenseParallelFifth.view_push _ seen,DenseNotices.receive_step concrete step]
      rfl
    · exact fit.2

theorem posted_turns (ready : Ready route f a) (cfg : input j = DenseParallelFifth.spec a)
    (ok : DenseParallelFifth.scan j (tick f.history+1) (input j).initial ops = some z)
    (fit : posted route.policy js (fifthRows ops) f) :
    Selects route j (opening f (input j)).history (tick f.history+1) (input j).initial ops := by
  rw [fifthRows,DenseDrawPosted.worker_iff (f := f) (p := route.policy)
    (DenseParallelFifth.launch_next ready) rfl (DenseParallelFifth.launch_choice ready)] at fit
  have body : posted route.policy js (DenseParallelFifth.tailRows ops) (opening f (input j)) := by
    rw [cfg]
    exact fit.2
  refine posted_body (f := opening f (input j)) ok rfl ready.four ?_ body
  rewrite [DenseNotices.initial]
  rfl

/-! The arbiter is an argument of the entire public call, before H.
The cap is logged on the arbitrary-table path, including rejected runs. -/

open DenseJournal (Call Checked nextCall)
open DenseParallelFifth (spec closed Started)
open DenseBatchPosting (publicRun)
open DenseAffineBase (leaves)
open scoped Classical

variable {jobs : Masks.Jobs} {v : View} {e ref calls reads actions : Words}
def run (arb : Arbiter) (m n : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) : Call Frame :=
  nextCall (publicRun m jobs v e (pick arb)) (DenseFifthDelivery.resume m n)

theorem checked (arb : Arbiter) (m n : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (room : v.tops.length + e.length + 128 ≤ m+10) :
    Checked m (run arb m n jobs v e) := by
  unfold run
  apply DenseJournal.compose (DenseBatchPosting.checked m jobs v e (pick arb) room)
  intro x
  rw [DenseFifthDelivery.resume]
  split
  · apply DenseJournal.compose (DenseMix.admitted _ _)
    intro y
    rw [DenseFifthDelivery.finish]
    split
    · exact DenseJournal.compose (DenseMix.admitted _ _) (fun _ => DenseMix.checked _ _ _)
    · exact DenseJournal.constant _ _
  · exact DenseJournal.constant _ _

theorem population (arb : Arbiter) (m n : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (room : v.tops.length + e.length + 128 ≤ m+10) :
    let p := run arb m n jobs v e
    (∑ path ∈ DenseJournal.paths m p, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (checked arb m n jobs v e room)

theorem stopped (arb : Arbiter) (m n : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (H : Oracle) (stop : DenseFifthDelivery.joined (publicRun m jobs v e (pick arb) H).value = false) :
    run arb m n jobs v e H = publicRun m jobs v e (pick arb) H := by
  simp only [run,nextCall,DenseFifthDelivery.resume,stop,Bool.false_eq_true,↓reduceIte,
    DenseJournal.fixed,List.append_nil]

/-- Charge the depot and the ordinary header as well as the mixed journal.
Here the entire caller stops at the join, before its full digest read. -/
theorem with_depot (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (H : Oracle) (eight : v.tops.length = 8) {last : Frame} {es : DensePrior.Log}
    (w : Returns (DenseBatchPosting.config jobs v e false H) H r)
    (eq : DenseMix.run (DenseBatchPosting.route m (DenseBatchPosting.config jobs v e false H) (pick arb)).policy
      DenseBatchPosting.budget DenseMix.boot H = ⟨last,DenseBatchPosting.log (DenseBatchPosting.config jobs v e false H) H r ++ es⟩) :
    publicRun m jobs v e (pick arb) H =
      ⟨last,(DenseDepot.build (leaves jobs) H).log ++
        ((DenseOutside.run (jobs 6) (DenseSavedCall.source jobs v H) e H).log ++ es)⟩ := by
  let b := DenseBatchPosting.config jobs v e false H
  have hdr : DenseBatchPosting.Header b H :=
    ⟨rfl,DenseGkrPosted.lead_size jobs v H eight⟩
  have bill := DenseBatchPosting.generated_bill hdr w rfl
  have pre : (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs v H) e H).log =
      .full (DenseLookup.header b.v e) (H (DenseLookup.header b.v e)) ::
        DenseBatchPosting.log b H r := bill
  have order := DenseBatchPosting.ordered DenseBatchPosting.budget m jobs v e (pick arb) H
  dsimp only at order
  rewrite [publicRun,order,eq,pre]
  rfl

/-- No submitted suffix, acceptance test or issued fifth result. Each
oracle may have a different launch time, seed, interleaving and outcome.
The only reachability hypothesis ends at the outside call. -/
theorem predict (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (eight : v.tops.length = 8) (top : Masks.TopOK v.tops = true)
    (room : 192 ≤ m+10) (H : Oracle) {seed : Seed}
    (launch : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs v H) e H).value = some seed) :
    let b := DenseBatchPosting.config jobs v e false H
    let ctl := DenseBatchPosting.route m b (pick arb)
    let c := spec seed
    ∃ r f keys ns records es k z,
      Returns b H r ∧ Arrival m b H r f keys ∧
      DenseBatchPosting.atFourth b f.history =
        some ((DenseOutside.run b.job b.v e H).value.words,seed) ∧
      ctl.policy f.history = .worker (.launch c) ∧
      Started ctl H f c ns records es k z ∧
      DenseBill.Account H c (z.lanes.map DenseWorkers.Lane.count) es ∧
      DenseMinimum.ResultOK H c es z.best ∧
      (∀ w, (records.map (DenseParallelFifth.hits w)).sum =
        (records.map (DenseParallelFifth.publications w)).sum) ∧
      let atJoin := closed c (opening f c) ns records k z
      let rep := DenseDriver.summary c z
      let root := key c z.best
      let bill := (DenseDepot.build (leaves jobs) H).log ++
        ((DenseOutside.run b.job b.v e H).log ++ es)
      publicRun m jobs v e (pick arb) H = ⟨atJoin,bill⟩ ∧
      ∀ n, (HashRead.passes (H root 0) 21 = true →
        run arb m n jobs v e H =
          ⟨DenseFifthDelivery.out H root atJoin (k+1) rep n,
            bill ++ DenseLinks.reads H root (n+1)⟩) ∧
        (HashRead.passes (H root 0) 21 = false →
          run arb m n jobs v e H =
            ⟨DenseFifthDelivery.received atJoin (k+1) rep (H root),
              bill ++ [.full root (H root)]⟩ ∧
          (run arb m n jobs v e H).value.cursor.mode = .rejected) := by
  intro b ctl c
  obtain ⟨r,f,keys,w,path,seen,emitted,_⟩ :=
    DenseBatchPosting.on_launch jobs v e H eight top room launch false (by simp)
  have seedEq : (DenseBatchPosting.output b H r).2 = seed := congrArg Prod.snd emitted
  have cmd := (DenseBatchPosting.at_fifth path (pick arb)).2.2.2
  have delivery := DenseBatchPosting.handoff path w (pick arb)
  dsimp only at delivery
  rw [seedEq] at cmd delivery
  obtain ⟨ns,records,es,k,z,walk,eq,account,best⟩ := delivery
  refine ⟨r,f,keys,ns,records,es,k,z,w,path,seen,cmd,walk,account,best,
    fun w => DenseParallelFifth.all_successes (f := f) (c := c) w
      (by change 16 < 21; decide) walk,?_⟩
  intro atJoin rep root bill
  have joined : publicRun m jobs v e (pick arb) H = ⟨atJoin,bill⟩ :=
    with_depot arb m jobs v e H eight w eq
  have cur : atJoin.cursor = ⟨k+1,4,.verify rep⟩ := rfl
  have live : atJoin.live = true := rfl
  have bits : rep.cfg.bits = 21 := rfl
  refine ⟨joined,?_⟩
  intro n
  rw [run,nextCall,joined]
  constructor
  · intro pass
    have yes := (DenseFifthDelivery.continued m n H cur live bits pass).1
    change (⟨(DenseFifthDelivery.resume m n atJoin H).value,
      bill ++ (DenseFifthDelivery.resume m n atJoin H).log⟩ : DenseJournal.Entry Frame) = _
    rewrite [yes]
    rfl
  · intro fail
    obtain ⟨no,reject⟩ := DenseFifthDelivery.rejected m n H cur live bits fail
    change (⟨(DenseFifthDelivery.resume m n atJoin H).value,
      bill ++ (DenseFifthDelivery.resume m n atJoin H).log⟩ : DenseJournal.Entry Frame) =
        _ ∧ (DenseFifthDelivery.resume m n atJoin H).value.cursor.mode = .rejected
    rw [no]
    exact ⟨rfl,reject⟩

/-! Receipt projection. This part compares a separately checked physical
stream. The measured time, row equality and authorization of the launch
itself are consequences. Only the conflicting turns are compared. -/

variable {u : DenseWhir.Fold} {s : Session} {st ev : List NC4.Sparse.Byte}
variable {count : Nat} {contest : DenseContest.Policy} {pkt : DenseSqueeze.Packet}

theorem align {base : DenseWhir.State} (arb : Arbiter)
    (plan : DenseWorkers.inputs base st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some endState)
    (done : DenseWorkers.done endState count = true)
    (w : Returns b concrete r) (path : Arrival m b concrete r f ks)
    (fits : DenseBatchPosting.inputs b concrete r js)
    (ready : Ready (DenseBatchPosting.route m b (pick arb)) f a)
    (capture : Physical js os j pre ops a) :
    let xs := DenseBatchPosting.rows b concrete r ks
    let ctl := DenseBatchPosting.route m b (pick arb)
    pre = xs.flatMap DenseMixTrace.events ∧ pre.length = DenseBatchPosting.finalTime r ∧
    f.records = pre ∧
    posted ctl.prior js xs DenseMix.boot ∧
    DenseMixCut.Fifth js (xs ++ fifthRows ops) j ∧
    (∃ rest, os = (xs ++ fifthRows ops).flatMap DenseMixTrace.events ++
      .digest 8 j.digest :: .event 9 :: .start 5 :: rest) ∧
    (authorize arb js os = true ↔ posted ctl.policy js (xs ++ fifthRows ops) DenseMix.boot) ∧
    (authorize arb js os = true → DenseFifthDelivery.Delivery ctl xs js j ops DenseBatchPosting.budget os) := by
  intro xs ctl
  obtain ⟨_,stream⟩ := capture.stream
  have split : pre = xs.flatMap DenseMixTrace.events := by
    have all := steps
    rw [stream] at all
    exact exact_rows (DenseControl.admitted plan steps done) all w fits ks
  subst pre
  obtain ⟨cut,boundary⟩ := DenseFifthDelivery.physical_cut plan steps done capture
  have old := (path.path.post rfl js fits []).mpr (by trivial)
  rw [List.append_nil] at old
  have init : DenseFifthDelivery.prior ctl xs = ⟨f,DenseBatchPosting.log b concrete r⟩ :=
    DenseBatchPosting.exact_run path.path
  have offered : ctl.offer (DenseFifthDelivery.prior ctl xs).value.history = some a := by
    rw [init]
    exact ready.offered
  obtain ⟨_,time,records,_⟩ := DenseFifthDelivery.entrance (r := ctl) cut old
    (fun _ _ => offered)
  rw [init] at time records
  have clock : tick f.history = (xs.flatMap DenseMixTrace.events).length := time
  have agree := authorization (route := ctl) (arb := arb) rfl steps capture
    (opening f (input j)).history
  have give (yes : authorize arb js os = true) :
      DenseFifthDelivery.Delivery ctl xs js j ops DenseBatchPosting.budget os := by
    have sched : DenseFifthDelivery.Scheduling ctl xs js j ops DenseBatchPosting.budget := by
      refine ⟨old,(DenseBatchPosting.at_fifth path (pick arb)).1,?_,
        DenseBatchPosting.room_for_fifth path w⟩
      rw [init]
      exact agree.mp yes
    exact DenseFifthDelivery.produce plan steps done capture sched (fun _ _ => offered)
  refine ⟨rfl,clock.symm.trans path.time.clock,records,old,cut,boundary,
    ⟨fun yes => (give yes).posts,?_⟩,give⟩
  intro fit
  have body := (DenseBatchPosting.strip path (pick arb) fits (fifthRows ops)).mp fit
  obtain ⟨_,ok⟩ := capture.checked
  apply agree.mpr
  rw [← clock] at ok ⊢
  exact posted_turns ready capture.cfg ok body

/-- An entry point for a raw worker stream, independent of any scheduling
decision. Keep the physical position, all lane counts and the entire
interleaving even when authorization fails. -/
theorem receive {tape : Words}
    (verified : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some endState)
    (done : DenseWorkers.done endState count = true)
    (w : Returns b concrete r) (fits : DenseBatchPosting.inputs b concrete r js)
    (keys : List Words) :
    let xs := DenseBatchPosting.rows b concrete r keys
    ∃ j ops, Physical js os j (xs.flatMap DenseMixTrace.events) ops (DenseFramePath.pre v e tape) ∧
      key (input j) (DenseWinners.winner j) = DenseFramePath.request v e tape ∧
      DenseMixCut.Fifth js (xs ++ fifthRows ops) j ∧
      (∀ (k : Nat) (job : Job), js[k]? = some job → ∀ lane,
        os.countP (DenseWorkers.issuedBy k lane) = (job.lengths[lane]?).getD 0) ∧
      (∀ target, ((DenseParallelFifth.rows ops).map (DenseParallelFifth.hits target)).sum =
        ((DenseParallelFifth.rows ops).map (DenseParallelFifth.publications target)).sum) ∧
      ∃ rest, os = (xs ++ fifthRows ops).flatMap DenseMixTrace.events ++
        .digest 8 j.digest :: .event 9 :: .start 5 :: rest := by
  intro xs
  obtain ⟨j,pre,ops,capture,addr,_⟩ := DenseParallelFifth.received verified plan steps done
  obtain ⟨_,stream⟩ := capture.stream
  have split : pre = xs.flatMap DenseMixTrace.events := by
    have all := steps
    rw [stream] at all
    exact exact_rows (DenseControl.admitted plan steps done) all w fits keys
  subst pre
  obtain ⟨cut,boundary⟩ := DenseFifthDelivery.physical_cut plan steps done capture
  have len := (DenseWorkers.inputs_index plan).2.2.2.1
  exact ⟨j,ops,capture,addr,cut,fun _ _ pos => DenseWorkers.report_exact steps done len pos,
    DenseParallelFifth.physical_successes capture,boundary⟩

open DenseKeptWire (wire)

/-- The selector is fixed outside the receipt. The two launch policies
are kept separate. On authorization the generated batch caller delivers
the physical prefix, and the staged release caller identifies the same
trace. Their logs and worker records agree at every continuation length. -/
theorem release (arb : Arbiter) (m : Nat) (localCap : Bool)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8) (room : 192 ≤ m+10)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs contest v e concrete).value = some pkt)
    (ys : Words)
    (h : Verified (baseView jobs v) e ref (wire jobs contest v e ++ ys) calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some endState)
    (done : DenseWorkers.done endState count = true) :
    let base := baseView jobs v
    let tape := wire jobs contest v e ++ ys
    let src := DenseFifthDelivery.source jobs base e
    let b := DenseBatchPosting.config jobs v e localCap concrete
    let ctl := DenseBatchPosting.route m b (pick arb)
    let staged := DenseFifthDelivery.route ctl.prior (pick arb) jobs base e ref src
    ∃ r f keys j ops,
      let xs := DenseBatchPosting.rows b concrete r keys
      let front := xs ++ fifthRows ops
      Returns b concrete r ∧ Arrival m b concrete r f keys ∧
      DenseBatchPosting.inputs b concrete r js ∧ DenseBatchPosting.Paid js r ∧
      DenseBatchPosting.atFourth b f.history = some (tape.take 9452,s.opening.s.seed) ∧
      tape.take 9452 = (DenseBatchPosting.output b concrete r).1 ∧
      s.opening.data = DenseBatchPosting.value b r ∧
      ctl.policy f.history = .worker (.launch (input j)) ∧
      Physical js os j (xs.flatMap DenseMixTrace.events) ops (DenseFramePath.pre base e tape) ∧
      f.records = xs.flatMap DenseMixTrace.events ∧ f.records.length = DenseBatchPosting.finalTime r ∧
      DenseMixCut.Fifth js front j ∧
      (∃ rest, os = front.flatMap DenseMixTrace.events ++ .digest 8 j.digest :: .event 9 :: .start 5 :: rest) ∧
      (∀ (k : Nat) (job : Job), js[k]? = some job → ∀ lane,
        os.countP (DenseWorkers.issuedBy k lane) = (job.lengths[lane]?).getD 0) ∧
      (∀ target, ((DenseParallelFifth.rows ops).map (DenseParallelFifth.hits target)).sum =
        ((DenseParallelFifth.rows ops).map (DenseParallelFifth.publications target)).sum) ∧
      posted ctl.policy js xs DenseMix.boot ∧
      (authorize arb js os = true ↔ posted ctl.policy js front DenseMix.boot) ∧
      (authorize arb js os = true →
        DenseFifthDelivery.Delivery ctl xs js j ops DenseBatchPosting.budget os ∧
        DenseFifthDelivery.Identified staged xs js j ops DenseBatchPosting.budget os jobs base e ref tape src s pkt ∧
        (∀ n,
          let actual := DenseFifthDelivery.run ctl.policy DenseBatchPosting.budget n concrete
          let registered := DenseFifthDelivery.run staged.policy DenseBatchPosting.budget n concrete
          actual.log = registered.log ∧ actual.value.records = registered.value.records) ∧
        DenseSixthBinding.generate (DenseSixthBinding.retained m jobs contest v e)
          (DenseSixthBinding.history ctl DenseBatchPosting.budget) =
          (DenseNextCommit.run m jobs contest v e concrete).value.map
            DenseNextCommit.Message.coeffs) := by
  intro base tape src b ctl staged
  obtain ⟨r,f,keys,w,path,seen,words,_,data,fits,paid,_,postedOld,_,ready,cmd⟩ :=
    DenseBatchPosting.receipt eight top room ok ys h plan localCap (pick arb)
  obtain ⟨j,pre,ops,capture,identify⟩ :=
    DenseFifthDelivery.release m top eight ok ys h plan steps done
  let xs := DenseBatchPosting.rows b concrete r keys
  have seed : DenseFramePath.pre base e tape = s.opening.s.seed := by
    rw [DenseFramePath.pre,DensePrefixCuts.seed base e tape (le_refl _)]
    exact (DensePrefixQuery.before h).2.2.2.1.symm
  have start : Ready ctl f (DenseFramePath.pre base e tape) := by
    rw [seed]
    exact ready
  have actual : ctl.policy f.history = .worker (.launch (input j)) := by
    rw [capture.cfg,seed]
    exact cmd
  obtain ⟨split,time,recEq,old,cut,boundary,iffPosted,deliver⟩ :=
    align arb plan steps done w path fits start capture
  have len := (DenseWorkers.inputs_index plan).2.2.2.1
  have got : Physical js os j (xs.flatMap DenseMixTrace.events) ops (DenseFramePath.pre base e tape) := by
    rw [← split]
    exact capture
  refine ⟨r,f,keys,j,ops,?_⟩
  intro rows front
  refine ⟨w,path,fits,paid,seen,words,data,actual,got,recEq.trans split,
    (congrArg List.length recEq).trans time,cut,boundary,
    fun _ _ pos => DenseWorkers.report_exact steps done len pos,
    DenseParallelFifth.physical_successes capture,postedOld,iffPosted,?_⟩
  intro yes
  have d := deliver yes
  have selected := (authorization (route := staged) (arb := arb) rfl steps capture
    (opening (DenseFifthDelivery.prior staged xs).value (input j)).history).mp yes
  have identified : DenseFifthDelivery.Identified staged xs js j ops DenseBatchPosting.budget os
      jobs base e ref tape src s pkt :=
    identify ctl.prior (pick arb) xs DenseBatchPosting.budget split.symm (last_event b r keys) old selected
      (DenseBatchPosting.room_for_fifth path w)
  refine ⟨d,identified,?_,DenseSixthBinding.computed d top eight ok ys h plan⟩
  intro n actualRun stagedRun
  obtain ⟨l₁,r₁,_⟩ := DenseFifthDelivery.ordered d n
  obtain ⟨l₂,r₂,_⟩ := DenseFifthDelivery.ordered identified.delivery n
  exact ⟨l₁.trans l₂.symm,r₁.trans r₂.symm⟩

/-! Before the fifth digest. No successful reader, completed job plan,
accepted suffix, submitted nonce or fifth-job authorization is required.
Only the four completed slots have a digest condition. -/

theorem next_tick {x : Cursor} {d : Choice} {v : Node}
    (go : DenseDriver.next x d = some v) :
    (v.run concrete).state.tick = x.tick + 1 := by
  unfold DenseDriver.next at go
  split at go <;> try contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at go
    obtain ⟨_,_,eq⟩ := go
    cases eq
    rfl
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp go
    rewrite [DenseDriver.worker_step]
    rfl
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at go
    obtain ⟨_,_,eq⟩ := go
    cases eq
    rfl
  · cases go
    rfl
  · cases go
    rfl

theorem elapsed {x y : Cursor} (path : Forced js x os y) :
    y.tick = x.tick + os.length := by
  induction path with
  | nil => rfl
  | cons _ _ go _ _ ih =>
    rw [List.length_cons,ih,next_tick go]
    omega

theorem first_four (fits : DenseBatchPosting.inputs b concrete r js) :
    DenseBatchPosting.inputs b concrete r (js.take 4) := by
  have slot {k : Nat} {cfg : Input} (lt : k < 4) (h : Slot js k cfg) :
      Slot (js.take 4) k cfg := by
    rw [Slot,List.getElem?_map,List.getElem?_take_of_lt lt]
    rw [Slot,List.getElem?_map] at h
    exact h
  obtain ⟨first,second,third,fourth⟩ := fits
  refine ⟨?_,slot (by decide : 1 < 4) second,slot (by decide : 2 < 4) third,
    slot (by decide : 3 < 4) fourth⟩
  rw [DenseBatchPosting.First,List.head?_eq_getElem?,List.getElem?_take_of_lt (by decide : 0 < 4)]
  rw [DenseBatchPosting.First,List.head?_eq_getElem?] at first
  exact first

def throughJoin (pre : List Observation) (ops : List Op) :=
  pre ++ .start 4 :: (DenseParallelFifth.rows ops ++ [.event 8])

theorem reject_join (policy : DenseMix.Policy m) (fuel time : Nat)
    (rep : DenseDriver.Report)
    (y : DenseJournal.Entry Frame)
    (run_eq : DenseMix.run policy fuel DenseMix.boot concrete = y)
    (cursor : y.value.cursor = ⟨time,4,.verify rep⟩) (alive : y.value.live = true)
    (bits : rep.cfg.bits = 21) (n : Nat)
    (fail : HashRead.passes (concrete (DenseFifthDelivery.root rep) 0) 21 = false) :
    DenseFifthDelivery.run policy fuel n concrete =
      ⟨DenseFifthDelivery.received y.value time rep (concrete (DenseFifthDelivery.root rep)),
        y.log ++ [.full (DenseFifthDelivery.root rep) (concrete (DenseFifthDelivery.root rep))]⟩ ∧
    (DenseFifthDelivery.run policy fuel n concrete).value.cursor.mode = .rejected := by
  have bad : HashRead.passes (concrete (DenseFifthDelivery.root rep) 0) rep.cfg.bits = false := by
    rw [bits]
    exact fail
  obtain ⟨no,rejected⟩ := DenseFifthDelivery.rejected m n concrete cursor alive bits bad
  rw [DenseFifthDelivery.run,nextCall,run_eq]
  change (⟨(DenseFifthDelivery.resume m n y.value concrete).value,
    y.log ++ (DenseFifthDelivery.resume m n y.value concrete).log⟩ : DenseJournal.Entry Frame) =
      _ ∧ (DenseFifthDelivery.resume m n y.value concrete).value.cursor.mode = .rejected
  rw [no]
  exact ⟨rfl,rejected⟩

theorem after_join (ctl : Route m) (k fuel : Nat) (room : DenseParallelFifth.fuel ≤ k)
    (y : DenseJournal.Entry Frame) (prev : DensePrior.Log)
    (run_eq : DenseMix.run ctl.policy fuel DenseMix.boot concrete = y)
    (split : y = DenseMixedRetry.pay prev (DenseMix.run ctl.policy k f concrete))
    (recEq : f.records = pre) (clock : tick f.history = pre.length)
    (bits : (DenseControl.report j).cfg.bits = 21)
    (sent : DenseParallelFifth.Delivered ctl f js j ops)
    (pos : js[4]? = some j)
    (scan : DenseParallelFifth.scan j (tick f.history+1) (input j).initial ops = some z)
    (chosen : Selects ctl j (opening f (input j)).history (tick f.history+1) (input j).initial ops) :
    let os := throughJoin pre ops
    let rep := DenseControl.report j
    let root := DenseFifthDelivery.root rep
    let time := pre.length+1+ops.length+1
    y.value.records = os ∧ y.value.cursor = ⟨time,4,.verify rep⟩ ∧
      y.log = prev ++ DenseParallelFifth.bill js ops ∧
      (∀ target, ((DenseParallelFifth.rows ops).map (DenseParallelFifth.hits target)).sum =
        ((DenseParallelFifth.rows ops).map (DenseParallelFifth.publications target)).sum) ∧
      ∀ n, HashRead.passes (concrete root 0) 21 = false →
        DenseFifthDelivery.run ctl.policy fuel n concrete =
          ⟨DenseFifthDelivery.received y.value time rep (concrete root),
            y.log ++ [.full root (concrete root)]⟩ ∧
        (DenseFifthDelivery.run ctl.policy fuel n concrete).value.cursor.mode = .rejected := by
  intro os rep root time
  obtain ⟨cur,_,live,_,records,bill⟩ := sent.run k room
  rw [clock] at cur
  rw [recEq] at records
  have projected := congrArg (fun e : DenseJournal.Entry Frame => e.value) split
  have state : y.value = (DenseMix.run ctl.policy k f concrete).value := projected
  have cursor : y.value.cursor = ⟨time,4,.verify rep⟩ := by rw [state]; exact cur
  have alive : y.value.live = true := by rw [state]; exact live
  have many : 16 < j.key.bits := by
    have eq : j.key.bits = 21 := bits
    omega
  obtain ⟨_,walk⟩ := DenseParallelFifth.reconstruct pos many scan chosen
  refine ⟨?_,cursor,?_,?_,?_⟩
  · rw [state,records]
    simp only [os,throughJoin,List.append_assoc,List.cons_append,List.nil_append]
  · have cost := congrArg (fun e : DenseJournal.Entry Frame => e.log) split
    exact cost.trans (congrArg (fun l => prev ++ l) bill)
  · exact fun target => DenseParallelFifth.all_successes (f := f) (c := input j)
      target many walk
  · exact reject_join ctl.policy fuel time rep y run_eq cursor alive bits

theorem observed_prefix {q : State} {t : Nat} {rs : List Observation}
    (path4 : Forced js DenseDriver.boot rs ⟨t,4,.idle⟩)
    (good : ∀ y ∈ js, DenseControl.Authorized y)
    (early : pre.foldlM DenseWorkers.advance ({rest := js} : State) = some q)
    (id : q.sid = 4) (idle : q.status = .beginJob)
    (records : f.records = DenseMix.boot.records ++ rs) (clock : tick f.history = t) :
    pre = rs ∧ f.records = pre ∧ tick f.history = pre.length := by
  have same := unique_prefix (s := {rest := js}) good path4 rfl rfl rfl early id idle
  have len : t = rs.length := (elapsed path4).trans (Nat.zero_add _)
  rw [same]
  exact ⟨rfl,records,clock.trans len⟩

theorem actual_prefix {q : State} (w : Returns b concrete r) (path : Arrival m b concrete r f ks)
    (fits : DenseBatchPosting.inputs b concrete r js)
    (good : ∀ y ∈ js.take 4, DenseControl.Authorized y)
    (early : pre.foldlM DenseWorkers.advance ({rest := js.take 4} : State) = some q)
    (id : q.sid = 4) (idle : q.status = .beginJob) :
    let xs := DenseBatchPosting.rows b concrete r ks
    pre = xs.flatMap DenseMixTrace.events ∧ f.records = pre ∧ tick f.history = pre.length := by
  exact observed_prefix (generated w (first_four fits) ks) good early id idle
    path.path.records path.time.clock

theorem actual_select {q : State} (eq : route.select = pick arb)
    (early : pre.foldlM DenseWorkers.advance ({rest := js.take 4} : State) = some q)
    (id : q.sid = 4) (idle : q.status = .beginJob)
    (pos : js[4]? = some j)
    (scan : DenseParallelFifth.scan j (pre.length+1) (input j).initial ops = some z)
    (hs : List Notice) :
    authorize arb js (throughJoin pre ops) = true ↔
      Selects route j hs (pre.length+1) (input j).initial ops := by
    have start := seek_start arb j early id idle (DenseParallelFifth.rows ops ++ [.event 8])
    have offset : q.tick = pre.length := (DenseWorkers.run early).tick.trans (Nat.zero_add _)
    rw [offset] at start
    rw [authorize,pos]
    change seek arb j 0 (pre ++ .start 4 :: (DenseParallelFifth.rows ops ++ [.event 8])) =
      true ↔ _
    rw [start]
    exact inspect_iff (route := route) (arb := arb) eq scan hs []

/-- Compare an already split, untrusted observation prefix at its natural
worker boundaries. Neither a length equation nor an equality with generated
rows is an input. The next request is authorized by the generated history. -/
theorem enough {x j n : Nat} (h : x + j ≤ n) : n - x + x = n ∧ j ≤ n - x := by omega

theorem through_joinAt {q : State} (fuel : Nat) (room : (DenseBatchPosting.rows b concrete r ks).length +
      DenseParallelFifth.fuel ≤ fuel) (arb : Arbiter)
    (w : Returns b concrete r) (path : Arrival m b concrete r f ks)
    (fits : DenseBatchPosting.inputs b concrete r js)
    (good : ∀ y ∈ js.take 4, DenseControl.Authorized y)
    (early : pre.foldlM DenseWorkers.advance ({rest := js.take 4} : State) = some q)
    (id : q.sid = 4) (idle : q.status = .beginJob)
    (pos : js[4]? = some j) (cfg : input j = spec (DenseBatchPosting.output b concrete r).2)
    (scan : DenseParallelFifth.scan j (pre.length+1) (input j).initial ops = some z) :
    let ctl := DenseBatchPosting.route m b (pick arb)
    let xs := DenseBatchPosting.rows b concrete r ks
    let os := throughJoin pre ops
    let y := DenseMix.run ctl.policy fuel DenseMix.boot concrete
    let rep := DenseControl.report j
    let root := DenseFifthDelivery.root rep
    let time := pre.length+1+ops.length+1
    pre = xs.flatMap DenseMixTrace.events ∧ f.records = pre ∧ tick f.history = pre.length ∧
    ctl.policy f.history = .worker (.launch (input j)) ∧
    (authorize arb js os = true ↔ posted ctl.policy js (xs ++ fifthRows ops) DenseMix.boot) ∧
    (authorize arb js os = true →
      DenseParallelFifth.Delivered ctl f js j ops ∧
      y.value.records = os ∧ y.value.cursor = ⟨time,4,.verify rep⟩ ∧
      y.log = DenseBatchPosting.log b concrete r ++ DenseParallelFifth.bill js ops ∧
      (∀ target, ((DenseParallelFifth.rows ops).map (DenseParallelFifth.hits target)).sum =
        ((DenseParallelFifth.rows ops).map (DenseParallelFifth.publications target)).sum) ∧
      ∀ n, HashRead.passes (concrete root 0) 21 = false →
        DenseFifthDelivery.run ctl.policy fuel n concrete =
          ⟨DenseFifthDelivery.received y.value time rep (concrete root),
            y.log ++ [.full root (concrete root)]⟩ ∧
        (DenseFifthDelivery.run ctl.policy fuel n concrete).value.cursor.mode = .rejected) := by
  intro ctl xs os y rep root time
  obtain ⟨same,recEq,clock⟩ := actual_prefix w path fits good early id idle
  have ready : Ready ctl f (DenseBatchPosting.output b concrete r).2 :=
    DenseBatchPosting.fourth_ready path.time path.clear path.actual m (pick arb)
  have cmd : ctl.policy f.history = .worker (.launch (input j)) := by
    rw [cfg]
    exact DenseParallelFifth.launch_choice ready
  have auth := actual_select (route := ctl) (arb := arb) rfl early id idle pos scan (opening f (input j)).history
  rw [← clock] at scan auth
  have give (yes : authorize arb js os = true) : DenseParallelFifth.Delivered ctl f js j ops :=
    DenseParallelFifth.deliver pos ready cfg scan (auth.mp yes)
  have post := DenseBatchPosting.strip path (pick arb) fits (fifthRows ops)
  refine ⟨same,recEq,clock,cmd,⟨fun yes => post.mpr (give yes).requested,
    fun fit => auth.mpr (posted_turns ready cfg scan (post.mp fit))⟩,?_⟩
  intro yes
  have split := (DenseBatchPosting.at_fifth path (pick arb)).2.2.1 (fuel-xs.length)
  rw [(enough room).1] at split
  exact ⟨give yes,after_join ctl (fuel-xs.length) fuel (enough room).2 y (DenseBatchPosting.log b concrete r)
    rfl split recEq clock (congrArg Input.bits cfg) (give yes) pos scan (auth.mp yes)⟩

theorem through_join {q : State} (arb : Arbiter)
    (w : Returns b concrete r) (path : Arrival m b concrete r f ks)
    (fits : DenseBatchPosting.inputs b concrete r js)
    (good : ∀ y ∈ js.take 4, DenseControl.Authorized y)
    (early : pre.foldlM DenseWorkers.advance ({rest := js.take 4} : State) = some q)
    (id : q.sid = 4) (idle : q.status = .beginJob)
    (pos : js[4]? = some j) (cfg : input j = spec (DenseBatchPosting.output b concrete r).2)
    (scan : DenseParallelFifth.scan j (pre.length+1) (input j).initial ops = some z) :
    let ctl := DenseBatchPosting.route m b (pick arb)
    let xs := DenseBatchPosting.rows b concrete r ks
    let os := throughJoin pre ops
    let y := DenseMix.run ctl.policy DenseBatchPosting.budget DenseMix.boot concrete
    let rep := DenseControl.report j
    let root := DenseFifthDelivery.root rep
    let time := pre.length+1+ops.length+1
    pre = xs.flatMap DenseMixTrace.events ∧ f.records = pre ∧ tick f.history = pre.length ∧
    ctl.policy f.history = .worker (.launch (input j)) ∧
    (authorize arb js os = true ↔ posted ctl.policy js (xs ++ fifthRows ops) DenseMix.boot) ∧
    (authorize arb js os = true →
      DenseParallelFifth.Delivered ctl f js j ops ∧
      y.value.records = os ∧ y.value.cursor = ⟨time,4,.verify rep⟩ ∧
      y.log = DenseBatchPosting.log b concrete r ++ DenseParallelFifth.bill js ops ∧
      (∀ target, ((DenseParallelFifth.rows ops).map (DenseParallelFifth.hits target)).sum =
        ((DenseParallelFifth.rows ops).map (DenseParallelFifth.publications target)).sum) ∧
      ∀ n, HashRead.passes (concrete root 0) 21 = false →
        DenseFifthDelivery.run ctl.policy DenseBatchPosting.budget n concrete =
          ⟨DenseFifthDelivery.received y.value time rep (concrete root),
            y.log ++ [.full root (concrete root)]⟩ ∧
        (DenseFifthDelivery.run ctl.policy DenseBatchPosting.budget n concrete).value.cursor.mode = .rejected) := by
  exact through_joinAt DenseBatchPosting.budget (DenseBatchPosting.room_for_fifth path w) arb w path fits good early id idle pos cfg scan

/-- Attach the exact worker and continuation records to the checked
public call. No cap shortcut occurs in this equality. -/
theorem public_trace (arb : Arbiter) (m n : Nat) (jobs : Masks.Jobs) (v : View)
    (e : Words) (H : Oracle) :
    let b := DenseBatchPosting.config jobs v e false H
    let ctl := DenseBatchPosting.route m b (pick arb)
    let y := DenseFifthDelivery.run ctl.policy DenseBatchPosting.budget n H
    let header := DenseLookup.header b.v e
    run arb m n jobs v e H =
      ⟨y.value,(DenseDepot.build (leaves jobs) H).log ++
        (.full header (H header) :: y.log)⟩ := by
  intro b ctl y header
  have order := DenseBatchPosting.ordered DenseBatchPosting.budget m jobs v e (pick arb) H
  dsimp only at order
  unfold y header ctl b
  rw [run,publicRun,DenseFifthDelivery.run]
  simp only [nextCall,order,List.append_assoc,List.cons_append]

/-- Specialize the release to the same logged-cap program counted by
population. The record equation includes the worker digest, report and
every subsequent draw in the requested continuation. -/
theorem registered (arb : Arbiter) (m : Nat)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8) (room : 192 ≤ m+10)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs contest v e concrete).value = some pkt)
    (ys : Words)
    (h : Verified (baseView jobs v) e ref (wire jobs contest v e ++ ys) calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some endState)
    (done : DenseWorkers.done endState count = true) (yes : authorize arb js os = true) :
    let b := DenseBatchPosting.config jobs v e false concrete
    let ctl := DenseBatchPosting.route m b (pick arb)
    let header := DenseLookup.header b.v e
    ∃ r f keys j ops,
      let xs := DenseBatchPosting.rows b concrete r keys
      let front := xs ++ fifthRows ops
      Returns b concrete r ∧ Arrival m b concrete r f keys ∧
      DenseFifthDelivery.Delivery ctl xs js j ops DenseBatchPosting.budget os ∧
      (∀ n,
        let rows := DenseFifthDelivery.recordRows front j concrete n
        let z := run arb m n jobs v e concrete
        z.log = (DenseDepot.build (leaves jobs) concrete).log ++
          (.full header (concrete header) :: rows.flatMap (DenseMixTrace.bill js)) ∧
        z.value.records = rows.flatMap DenseMixTrace.events ∧
        ∃ tail, os = z.value.records ++ .start 5 :: tail) := by
  intro b ctl header
  obtain ⟨r,f,keys,j,ops,w,path,_inputs,_paid,_seen,_words,_data,_launch,_capture,
    _records,_time,_cut,_boundary,_counts,_losses,_prior,_posting,give⟩ :=
    release arb m false top eight room ok ys h plan steps done
  have d := (give yes).1
  refine ⟨r,f,keys,j,ops,?_⟩
  intro xs front
  refine ⟨w,path,d,?_⟩
  intro n rows z
  obtain ⟨bill,records,_⟩ := DenseFifthDelivery.ordered d n
  obtain ⟨_,_,_,rest,_⟩ := DenseFifthDelivery.completed d n
  have eq := public_trace arb m n jobs v e concrete
  dsimp only at eq
  unfold z
  rw [eq]
  exact ⟨congrArg (fun l : DensePrior.Log => (DenseDepot.build (leaves jobs) concrete).log ++
    (.full header (concrete header) :: l)) bill,records,rest⟩

#print axioms Narrow
#print axioms one_lane
#print axioms closed_empty
#print axioms no_turn
#print axioms unique_choice
#print axioms chain
#print axioms unique_prefix
#print axioms pair
#print axioms misses
#print axioms finish
#print axioms serial
#print axioms generated
#print axioms exact_rows
#print axioms last_event
#print axioms pick
#print axioms enabled
#print axioms masked
#print axioms permit
#print axioms permitted
#print axioms decision
#print axioms same_choice
#print axioms inspect
#print axioms denied
#print axioms start4
#print axioms seek
#print axioms authorize
#print axioms seek_start
#print axioms seek_denied
#print axioms rejection_persists
#print axioms inspect_iff
#print axioms authorization
#print axioms posted_body
#print axioms posted_turns
#print axioms run
#print axioms checked
#print axioms population
#print axioms stopped
#print axioms with_depot
#print axioms predict
#print axioms align
#print axioms receive
#print axioms release
#print axioms next_tick
#print axioms elapsed
#print axioms first_four
#print axioms throughJoin
#print axioms reject_join
#print axioms after_join
#print axioms enough
#print axioms observed_prefix
#print axioms actual_prefix
#print axioms actual_select
#print axioms through_joinAt
#print axioms through_join
#print axioms public_trace
#print axioms registered

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePhysicalPrefix
