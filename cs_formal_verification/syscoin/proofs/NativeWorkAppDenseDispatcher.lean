import NativeWorkObservationWire
import NativeWorkAppCommitment
import NativeWorkAppDenseWorkers
import NativeWorkAppDenseWorkerStop
import NativeWorkAppDenseJobClock
import NativeWorkAppDenseControl
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseLocks
import NativeWorkAppDenseEnabled
import NativeWorkAppDenseNotices
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseFifthDelivery
import NativeWorkAppDensePhysicalPrefix
import NativeWorkAppDensePhysicalStream

/-!
FF09, bf7d2f0e91e5486c64325828ecd23bf735b0e6df. Two deterministic
full-round workers on the fifth job. See transcript/src/pow.rs
1077-1224, transcript/src/pow/audit/packets.rs 310-382 and
worker/src/lib.rs 415-422,454-463. The spawned lane is zero and the
calling lane is one. The order of smart_spawn calls does not order
lock acquisition. Hashing occurs outside ACTIVE. The Probe words in a
saved row include values patched only when Complete acquired the lock.

Fix a Calendar before varying H. It supplies relative readiness and
mutex availability at each absolute worker tick and priority on ties.
Only the kinds of the currently enabled operations index these inputs.
No worker observation, hash, result, seed, nonce, ticket or oracle is a
calendar argument. The ordering clocks below are abstract ranks,
with no conversion to elapsed CPU time, observations, read costs or fuel.

The local law models first eligible acquisition after synchronization,
with persistence of eligibility within a turn. It is an explicit
refinement condition for a physical scheduler. Neither Rust nor a
successful capture proves the law, the chosen input's provenance, or
progress. In particular logical eligibility to complete says nothing
about how far either CPU has progressed. A stopped prefix is retained.

The standalone dependency is the coordinator's PhysicalStream-checked.lean
imported as NativeWorkAppDensePhysicalStream (SHA-256
0577161691e4d695f3dd66db06967f2f3fdf22989259d2b7b20af32313f11852).

For server use, pass arbiter D to the same PhysicalStream streaming
reader and feed the same files in their original order. For the existing
"first" option see preset_first. On pure buffers check D src chunks
returns Option Audit. Only some a with a.agreed = true passes the full
comparison. Use interrupted or preview on a successful intermediate
Trace, including an incomplete next record. A malformed or incomplete input
is not a full pass. collect is a readback specification. The online loop
uses propose followed by answer, with a completion bit released only
after the choice to complete. Do not pass backpatched Probe flags early.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDispatcher

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Observed (Observation Op)
open DenseWorkers (Job Pool State Lane)
open DenseDispatch (Input Command Public Plan Oracle concrete input forget)
open DenseDriver (Choice Signal Exposure)
open DenseMix (Notice Frame)
open DenseLocks (Safe)
open DenseNotices (hide)
open DensePhysicalPrefix (Arbiter enabled)
open DensePhysicalStream (Decision Audit Sources Trace boot decisions)
open DenseParallelFifth (Route Walk Started tick opening spec)
open NativeWorkSchedule (nonce)

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed
attribute [local irreducible] DenseDispatch.concrete DenseWorkers.valid DenseWorkers.move
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done DenseWhir.replay
attribute [local irreducible] DenseMix.run DenseIssuedRun.run DenseSerialFFT.columns
attribute [local irreducible] DenseDepot.build DenseFifthDelivery.run DenseOutside.run

inductive Side where
  | spawned
  | caller
  deriving DecidableEq

def index : Side → Nat
  | .spawned => 0
  | .caller => 1

inductive Port where
  | poll
  | issue
  | finish
  | publish

def port : Command → Port
  | .poll _ => .poll
  | .issue _ => .issue
  | .complete _ => .finish
  | .publish _ => .publish

/-- Arrival can differ between a CPU returning from a hash and one
making a reservation. opened is the first available mutex opportunity. -/
structure Window where
  arrival : Side → Port → Nat
  opened : Nat
  priority : Side

abbrev Calendar := Nat → Window

def time (g : Window) (w : Side) (a : Port) := max g.opened (g.arrival w a)

def available (g : Window) (w : Side) (a : Port) (d : Nat) :=
  g.opened ≤ d ∧ g.arrival w a ≤ d

/-- The two first-entry conditions quantify over potential earlier
acquisitions. The last condition is applied only when both can enter. -/
def Acquires (g : Window) (a b : Port) (d : Nat) (w : Side) : Prop :=
  (match w with
   | .spawned => available g .spawned a d
   | .caller => available g .caller b d) ∧
  (∀ i < d, ¬ available g .spawned a i ∧ ¬ available g .caller b i) ∧
  (available g .spawned a d → available g .caller b d → w = g.priority)

def first (g : Window) (a b : Port) : Side :=
  if time g .spawned a < time g .caller b then .spawned
  else if time g .caller b < time g .spawned a then .caller
  else g.priority

theorem available_iff (g : Window) (w : Side) (a : Port) (d : Nat) :
    available g w a d ↔ time g w a ≤ d := by
  unfold available time
  exact max_le_iff.symm

theorem waiting (g : Window) (a b : Port) (d : Nat) :
    (∀ i < d, ¬ available g .spawned a i ∧ ¬ available g .caller b i) ↔
      d ≤ time g .spawned a ∧ d ≤ time g .caller b := by
  simp only [available_iff]
  constructor
  · intro h
    constructor
    · by_contra bad
      exact (h (time g .spawned a) (by omega)).1 le_rfl
    · by_contra bad
      exact (h (time g .caller b) (by omega)).2 le_rfl
  · intro h i lt
    constructor <;> omega

theorem acquires_iff (g : Window) (a b : Port) (d : Nat) (w : Side) :
    Acquires g a b d w ↔
      d = min (time g .spawned a) (time g .caller b) ∧ w = first g a b := by
  unfold Acquires
  rw [waiting]
  constructor
  · rintro ⟨here,⟨da,db⟩,tie⟩
    have attained : time g .spawned a ≤ d ∨ time g .caller b ≤ d := by
      cases w with
      | spawned => exact Or.inl ((available_iff g .spawned a d).mp here)
      | caller => exact Or.inr ((available_iff g .caller b d).mp here)
    refine ⟨le_antisymm (le_min da db) ?_,?_⟩
    · rcases attained with left | right
      · exact le_trans (min_le_left ..) left
      · exact le_trans (min_le_right ..) right
    · unfold first
      split
      · cases w with
        | spawned => rfl
        | caller =>
          have le := (available_iff g .caller b d).mp here
          omega
      · split
        · cases w with
          | caller => rfl
          | spawned =>
            have le := (available_iff g .spawned a d).mp here
            omega
        · apply tie <;> rw [available_iff] <;> omega
  · rintro ⟨rfl,rfl⟩
    have da : min (time g .spawned a) (time g .caller b) ≤ time g .spawned a := min_le_left ..
    have db : min (time g .spawned a) (time g .caller b) ≤ time g .caller b := min_le_right ..
    refine ⟨?_,⟨da,db⟩,?_⟩
    · by_cases lt : time g .spawned a < time g .caller b
      · simp only [first,ite_eq_left lt,Nat.min_eq_left lt.le]
        exact (available_iff g .spawned a _).mpr le_rfl
      · by_cases gt : time g .caller b < time g .spawned a
        · simp only [first,ite_eq_right lt,ite_eq_left gt,Nat.min_eq_right gt.le]
          exact (available_iff g .caller b _).mpr le_rfl
        · have eq : time g .spawned a = time g .caller b := by omega
          simp only [first,ite_eq_right lt,ite_eq_right gt]
          cases g.priority <;> simp [available_iff,eq]
    · intro left right
      rw [available_iff] at left right
      unfold first
      split
      · omega
      · split
        · omega
        · rfl

theorem granted (g : Window) (a b : Port) (w : Side) :
    (∃ d, Acquires g a b d w) ↔ w = first g a b := by
  constructor
  · rintro ⟨d,h⟩
    exact ((acquires_iff g a b d w).mp h).2
  · intro h
    exact ⟨_,(acquires_iff g a b _ w).mpr ⟨rfl,h⟩⟩

def commandOf (x y : Command) : Side → Command
  | .spawned => x
  | .caller => y

def arbiter (D : Calendar) : Arbiter := fun t menu =>
  match menu with
  | [x,y] => some (commandOf x y (first (D t) (port x) (port y)))
  | _ => none

def choose (D : Calendar) (t : Nat) (menu : List Command) : Choice :=
  DenseParallelFifth.turn (arbiter D t menu) menu

theorem two (D : Calendar) (t : Nat) (x y : Command) :
    choose D t [x,y] = .worker (commandOf x y (first (D t) (port x) (port y))) := by
  change DenseParallelFifth.turn
    (some (commandOf x y (first (D t) (port x) (port y)))) [x,y] = _
  cases first (D t) (port x) (port y) <;> simp [commandOf,DenseParallelFifth.turn]

theorem forced (D : Calendar) (t : Nat) (x : Command) :
    choose D t [x] = .worker x := rfl

theorem join (D : Calendar) (t : Nat) : choose D t [] = .join := rfl

/-- Entry ranks only compare two ports. Ticket and lane fields are
retained in the selected command, never used to break a tie. -/
theorem blind (D : Calendar) (t : Nat) {x y u v : Command}
    (left : port x = port u) (right : port y = port v) :
    ∃ w, choose D t [x,y] = .worker (commandOf x y w) ∧
      choose D t [u,v] = .worker (commandOf u v w) := by
  rw [two,two,left,right]
  exact ⟨_,rfl,rfl⟩

variable {D : Calendar} {m t k n i : Nat} {c : Input} {p z : Pool}
variable {x y cmd : Command} {v : Plan} {H : Oracle} {r : Route m}
variable {s u : State} {o : Observation} {os : List Observation} {js : List Job}
variable {hs : List Notice} {ns : List Signal} {es : List Exposure} {f : Frame}

def offer (p : Pool) (i : Nat) := p.lanes[i]?.bind (DenseEnabled.command i)

/-- The lower bound on menu length matters. A singleton may belong to
either CPU. On a race the filter preserves both physical lane positions. -/
theorem pair (width : p.lanes.length ≤ 2) (many : 1 < (enabled p).length) :
    ∃ x y, enabled p = [x,y] ∧ offer p 0 = some x ∧ offer p 1 = some y := by
  rw [DensePhysicalPrefix.masked,DenseEnabled.choices] at many ⊢
  change 1 < ((List.range p.lanes.length).filterMap (offer p)).length at many
  have len : p.lanes.length = 2 := by
    rcases (show p.lanes.length = 0 ∨ p.lanes.length = 1 ∨ p.lanes.length = 2 by
      omega) with nil | one | two
    · rw [nil] at many
      change 1 < 0 at many
      omega
    · rw [one,show List.range 1 = [0] by rfl] at many
      cases h : offer p 0 <;> simp [List.filterMap,h] at many
    · exact two
  change ∃ x y, (List.range p.lanes.length).filterMap (offer p) = [x,y] ∧
    offer p 0 = some x ∧ offer p 1 = some y
  rw [len,show List.range 2 = [0,1] by rfl] at many ⊢
  cases h0 : offer p 0 <;> cases h1 : offer p 1 <;>
    simp [List.filterMap,h0,h1] at many ⊢

/-- A completion names its absolute issue position. Look up the worker
in the masked pending queue, without reading the completed value. -/
def owner (pool : Pool) : Command → Option Nat
  | .poll w => some w
  | .publish w => some w
  | .issue w => some w.toNat
  | .complete ticket => (Observed.pop ticket pool.pending).map fun item => item.1.index

theorem owner_of_offer (safe : Safe c t p) (atLane : offer p i = some cmd) :
    owner (hide p) cmd = some i := by
  obtain ⟨lane,hit,ok⟩ := Option.bind_eq_some_iff.mp atLane
  have rule := safe.lanes i lane hit
  have bit := (DenseEnabled.bit_index safe hit).2
  cases phase : lane.phase with
  | poll | offer =>
    simp only [DenseEnabled.command,phase] at ok
    cases ok
    rfl
  | ready =>
    simp only [DenseEnabled.command,phase] at ok
    cases ok
    exact congrArg some bit
  | done => simp [DenseEnabled.command,phase] at ok
  | busy ticket word =>
    simp only [DenseEnabled.command,phase] at ok
    cases ok
    simp only [DenseLocks.Valid,phase] at rule
    obtain ⟨_,_,pkt,mem,idx,_⟩ := rule
    obtain ⟨rest,found⟩ := DenseLocks.find_ticket safe.tickets mem
    change (Observed.pop ticket (DenseNotices.blanks p.pending)).map
      (fun item => item.1.index) = some i
    rw [DenseNotices.removal found,Option.map_some]
    exact congrArg some idx

theorem ordered_menu (safe : Safe c t p) (many : 1 < (enabled p).length) :
    ∃ x y, enabled p = [x,y] ∧ owner (hide p) x = some 0 ∧
      owner (hide p) y = some 1 ∧ x ≠ y := by
  have width : p.lanes.length ≤ 2 := by
    rw [safe.width,Input.width]
    split <;> decide
  obtain ⟨a,b,menu,left,right⟩ := pair width many
  have one := owner_of_offer safe left
  have other := owner_of_offer safe right
  refine ⟨a,b,menu,one,other,?_⟩
  intro eq
  rw [eq,other] at one
  contradiction

/-! Two equivalent views of the synchronization test. The operational
one uses the worker owning the request. The log version needs only
absolute tick, ordered public menu and which entry was executed. -/

def atSide (x actual : Command) : Side :=
  if actual = x then .spawned else .caller

def grants (D : Calendar) (d : Decision) : Prop :=
  match d.menu with
  | [a,b] => ∃ delay, Acquires (D d.tick) (port a) (port b) delay (atSide a d.actual)
  | _ => False

def sync (D : Calendar) (t : Nat) (p : Pool) (cmd : Command) : Prop :=
  match enabled p with
  | [a,b] => ∃ d w, owner (hide p) cmd = some (index w) ∧
      Acquires (D t) (port a) (port b) d w
  | _ => True

theorem index_injective : Function.Injective index := by
  intro a b eq
  cases a <;> cases b <;> simp [index] at eq ⊢

theorem owner_at (hx : owner (hide p) x = some 0) (hy : owner (hide p) y = some 1)
    (ne : x ≠ y) (valid : cmd ∈ [x,y]) :
    owner (hide p) cmd = some (index (atSide x cmd)) := by
  rcases List.mem_cons.mp valid with eq | h
  · subst cmd
    rw [atSide,ite_eq_left rfl]
    exact hx
  · have eq := List.mem_singleton.mp h
    subst cmd
    rw [atSide,ite_eq_right (Ne.symm ne)]
    exact hy

theorem actual_side (ne : x ≠ y) (valid : cmd ∈ [x,y]) (w : Side) :
    atSide x cmd = w ↔ commandOf x y w = cmd := by
  rcases List.mem_cons.mp valid with eq | h
  · subst cmd
    cases w <;> simp [atSide,commandOf,Ne.symm ne]
  · have eq := List.mem_singleton.mp h
    subst cmd
    cases w <;> simp [atSide,commandOf,ne,Ne.symm ne]

theorem log_pair (D : Calendar) (t : Nat) (ne : x ≠ y) (valid : cmd ∈ [x,y]) :
    grants D ⟨t,[x,y],cmd⟩ ↔ choose D t [x,y] = .worker cmd := by
  change (∃ delay, Acquires (D t) (port x) (port y) delay (atSide x cmd)) ↔ _
  rw [granted,two,Choice.worker.injEq]
  exact actual_side ne valid _

theorem sync_pair (D : Calendar) (t : Nat)
    (menu : enabled p = [x,y]) (hx : owner (hide p) x = some 0)
    (hy : owner (hide p) y = some 1) (ne : x ≠ y) (valid : cmd ∈ [x,y]) :
    sync D t p cmd ↔ grants D ⟨t,[x,y],cmd⟩ := by
  have own := owner_at hx hy ne valid
  rw [sync,menu]
  change (∃ d w, owner (hide p) cmd = some (index w) ∧
    Acquires (D t) (port x) (port y) d w) ↔
      ∃ d, Acquires (D t) (port x) (port y) d (atSide x cmd)
  constructor
  · rintro ⟨d,w,h,law⟩
    have eq := index_injective (Option.some.inj (own.symm.trans h))
    exact ⟨d,by rw [eq]; exact law⟩
  · rintro ⟨d,law⟩
    exact ⟨d,_,own,law⟩

theorem sync_iff (D : Calendar) (safe : Safe c t p) (valid : cmd ∈ enabled p) :
    sync D t p cmd ↔ choose D t (enabled p) = .worker cmd := by
  by_cases many : 1 < (enabled p).length
  · obtain ⟨a,b,h,ha,hb,ne⟩ := ordered_menu safe many
    rw [h] at valid
    rw [sync_pair D t h ha hb ne valid,h]
    exact log_pair D t ne valid
  · have small : (enabled p).length ≤ 1 := by omega
    have no : sync D t p cmd := by
      unfold sync
      split
      · rename_i a b eq
        rw [eq] at small
        change 2 ≤ 1 at small
        omega
      · trivial
    have yes : choose D t (enabled p) = .worker cmd :=
      (DensePhysicalPrefix.permitted (arbiter D) t valid).mp
        (by rw [DensePhysicalPrefix.permit,ite_eq_left small])
    exact ⟨fun _ => yes,fun _ => no⟩

/-- Free histories can be used when comparing the same pre-step state.
The scheduler never consults the mixed caller's private past. -/
theorem selected (sel : r.select = DensePhysicalPrefix.pick (arbiter D)) (hs : List Notice)
    (safe : Safe c t p) (step : DenseDispatch.dispatch c 4 t p cmd = some v) :
    sync D t p cmd ↔ DenseParallelFifth.decision r hs t p = .worker cmd := by
  have valid : cmd ∈ enabled p := by
    rw [DensePhysicalPrefix.masked]
    exact DenseEnabled.selected step
  rw [sync_iff D safe valid,DenseParallelFifth.decision,sel]
  change _ ↔ DenseParallelFifth.turn (arbiter D t (enabled p))
    (DenseEnabled.choices p.lanes) = _
  rewrite [← DensePhysicalPrefix.masked p]
  rfl

/-- A local execution condition. Commands are arbitrary dispatchable
worker requests. Only a contention requires evidence of lock admission.
The terminal rule tests the actual close condition. -/
inductive CPUPath (D : Calendar) (H : Oracle) (c : Input) :
    Nat → Pool → List Signal → List Observation → List Exposure → Nat → Pool → Prop where
  | done {t : Nat} {s : Pool} (stop : DenseDriver.close c s = true) :
      CPUPath D H c t s [] [] [] t s
  | more {t last : Nat} {s z : Pool} {cmd : Command} {v : Plan}
      {notices : List Signal} {records : List Observation} {reads : List Exposure}
      (entry : sync D t s cmd)
      (step : DenseDispatch.dispatch c 4 t s cmd = some v)
      (tail : CPUPath D H c (t+1) (v.action.run H).pool notices records reads last z) :
      CPUPath D H c t s (.worker v.visible :: notices)
        (.work (v.action.run H).op :: records)
        ((DenseDriver.worker ⟨t,4,.live c s⟩ c v).see H ++ reads) last z

theorem refine_path (sel : r.select = DensePhysicalPrefix.pick (arbiter D)) (safe : Safe c t p)
    (hs : List Notice) (path : CPUPath D H c t p ns os es k z) :
    Walk r H c hs t p ns os es k z := by
  revert safe
  induction path generalizing hs with
  | done stop => exact fun _ => .done stop
  | more entry step _ ih =>
    intro safe
    exact .more ((selected sel hs safe step).mp entry) step
      (ih _ (DenseLocks.advance H safe step))

theorem realize (sel : r.select = DensePhysicalPrefix.pick (arbiter D)) (safe : Safe c t p)
    (path : Walk r H c hs t p ns os es k z) :
    CPUPath D H c t p ns os es k z := by
  induction path with
  | done stop => exact .done stop
  | more chosen step _ ih =>
    exact .more ((selected sel _ safe step).mpr chosen) step
      (ih (DenseLocks.advance H safe step))

theorem paths_iff (sel : r.select = DensePhysicalPrefix.pick (arbiter D)) (safe : Safe c t p) :
    CPUPath D H c t p ns os es k z ↔ Walk r H c hs t p ns os es k z :=
  ⟨refine_path sel safe hs,realize sel safe⟩

/-- A fixed input generates a live segment on every table under the
existing rank argument. This is a model existence statement only. -/
theorem progress (D : Calendar) (H : Oracle) (safe : Safe c t p) (multi : 16 < c.bits) :
    ∃ signals records reads last endPool,
      CPUPath D H c t p signals records reads last endPool := by
  let ctl : Route 0 := ⟨fun _ => .stop,fun _ => none,DensePhysicalPrefix.pick (arbiter D)⟩
  obtain ⟨signals,records,reads,last,endPool,path⟩ :=
    DenseParallelFifth.progress ctl H multi [] safe (DenseRank.rank c p) le_rfl
  exact ⟨signals,records,reads,last,endPool,realize (D := D) (r := ctl) rfl safe path⟩

/-! An online machine. Its feedback channel has only one bit per
completed probe, in completion order. Even the ticket and worker number
are calculated before that bit is requested. The blank seed below is
an unused field of the public lane configuration. No hash is evaluated. -/

def model (bits : Nat) : Input := ⟨⟨Array.replicate 8 0⟩,bits⟩

def disclose : Public → List Bool
  | .complete _ _ passed => [passed]
  | _ => []

def released : Signal → List Bool
  | .worker msg => disclose msg
  | _ => []

def strip : Public → Public
  | .complete ticket _ passed => .complete ticket 0 passed
  | msg => msg

theorem public_only (msg : Public) :
    DenseMix.publicSignal (.worker msg) = .worker (.worker (strip msg)) ∧
      disclose (strip msg) = disclose msg := by
  cases msg <;> exact ⟨rfl,rfl⟩

def announce (bits : Nat) (s : Pool) : Command → List Bool → Option (Public × List Bool)
  | .poll i,rest => do
    let lane ← s.lanes[i]?
    return (.poll i (nonce (model bits).width i lane.count) s.best,rest)
  | .publish i,rest => do
    let lane ← s.lanes[i]?
    let value ← lane.hit
    return (.publish i value s.best,rest)
  | .issue w,rest => do
    let lane ← s.lanes[w.toNat]?
    return (.issue w.toNat (nonce (model bits).width w.toNat lane.count),rest)
  | .complete ticket,passed::rest => some (.complete ticket 0 passed,rest)
  | .complete _,[] => none

/-- The public transition is determined by the incoming pool, command,
and the newly released bit in the completion case. -/
theorem announce_step (step : DenseDispatch.dispatch c 4 t p cmd = some v)
    (rest : List Bool) :
    announce c.bits (hide p) cmd (disclose v.visible ++ rest) =
      some (strip v.visible,rest) := by
  have width : (model c.bits).width = c.width := rfl
  cases cmd with
  | poll w =>
    simp only [DenseDispatch.dispatch,Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨lane,hit,_,_,eq⟩ := step
    cases eq
    simp only [announce,disclose,strip,List.nil_append,hide,List.getElem?_map,hit,
      Option.map_some,Bind.bind,Option.bind_some,pure,width,DenseNotices.clean_count]
  | publish w =>
    simp only [DenseDispatch.dispatch,Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨lane,hit,n,value,_,_,eq⟩ := step
    cases eq
    simp only [announce,disclose,strip,List.nil_append,hide,List.getElem?_map,hit,
      Option.map_some,Bind.bind,Option.bind_some,pure,DenseNotices.clean_hit,value]
  | issue w =>
    obtain ⟨lane,hit,_,_,rfl⟩ := DenseDispatch.issue step
    simp only [DenseDispatch.reservation,announce,disclose,strip,List.nil_append,hide,
      List.getElem?_map,hit,Option.map_some,Bind.bind,Option.bind_some,pure,width,
      DenseNotices.clean_count]
  | complete ticket =>
    obtain ⟨pkt,live,_,_,msg,_⟩ := DenseDispatch.delivered step
    rewrite [msg]
    rfl

theorem receive_public (c : Input) (t : Nat) (p : Pool) (msg : Public) :
    DenseNotices.receive (model c.bits) t p (strip msg) =
      DenseNotices.receive c t p msg := by
  cases msg <;> rfl

theorem command_of_dispatch (H : Oracle)
    (step : DenseDispatch.dispatch c 4 t p cmd = some v) :
    forget (v.action.run H).op = cmd := by
  cases cmd with
  | poll w =>
    simp only [DenseDispatch.dispatch,Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,eq⟩ := step
    cases eq
    rfl
  | publish w =>
    simp only [DenseDispatch.dispatch,Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,eq⟩ := step
    cases eq
    rfl
  | issue w =>
    obtain ⟨_,_,_,_,rfl⟩ := DenseDispatch.issue step
    rfl
  | complete ticket =>
    obtain ⟨_,_,_,_,_,give⟩ := DenseDispatch.delivered step
    rewrite [(give H).2]
    rfl

def propose (D : Calendar) (t : Nat) (s : Pool) : Choice :=
  choose D t (DenseEnabled.choices s.lanes)

theorem proposal (safe : Safe c t p) (entry : sync D t p cmd)
    (step : DenseDispatch.dispatch c 4 t p cmd = some v) :
    propose D t (hide p) = .worker cmd := by
  have mem : cmd ∈ enabled p := by
    rw [DensePhysicalPrefix.masked]
    exact DenseEnabled.selected step
  exact (sync_iff D safe mem).mp entry

theorem terminal (D : Calendar) (t : Nat) (stop : DenseDriver.close c p = true) :
    propose D t (hide p) = .join := by
  change choose D t (enabled p) = _
  rw [DensePhysicalPrefix.masked,DensePhysicalPrefix.closed_empty stop,join]

def answer (bits t : Nat) (s : Pool) (cmd : Command) (inputBits : List Bool) :
    Option (Pool × List Bool) := do
  let (msg,rest) ← announce bits s cmd inputBits
  let next ← DenseNotices.receive (model bits) t s msg
  return (next,rest)

theorem answered (H : Oracle) (step : DenseDispatch.dispatch c 4 t p cmd = some v)
    (rest : List Bool) :
    answer c.bits t (hide p) cmd (disclose v.visible ++ rest) =
      some (hide (v.action.run H).pool,rest) := by
  simp only [answer,announce_step step,Bind.bind,Option.bind_some,receive_public,
    DenseNotices.receive_step H step,pure]

/-- Evaluate exactly n successful worker turns. Completion can block
waiting for one bit. A join cannot be silently stepped over. -/
def runPrefix (D : Calendar) (bits : Nat) :
    Nat → Nat → Pool → List Bool → Option (Pool × List Bool)
  | 0,_,s,rest => some (s,rest)
  | n+1,t,s,rest =>
    match propose D t s with
    | .worker b => do
      let (q,more) ← answer bits t s b rest
      runPrefix D bits n (t+1) q more
    | _ => none

def erased : Observation → Choice
  | .work op => .worker (forget op)
  | _ => .join

def nextAt (os : List Observation) (i : Nat) : Choice :=
  (os[i]?.map erased).getD .join

def past (ns : List Signal) (i : Nat) := (ns.take i).flatMap released

/-- At index i these are exactly the earlier completion bits. The
conclusion holds for every unused suffix, including the empty suffix. -/
def Projects (D : Calendar) (bits start : Nat) (initial : Pool)
    (ns : List Signal) (os : List Observation) : Prop :=
  ∀ i ≤ os.length, ∃ s,
    (∀ tail, runPrefix D bits i start initial (past ns i ++ tail) = some (s,tail)) ∧
    propose D (start+i) s = nextAt os i

theorem projects (safe : Safe c t p) (path : CPUPath D H c t p ns os es k z) :
    Projects D c.bits t (hide p) ns os := by
  induction path with
  | @done now s stop =>
    intro i le
    have zero : i = 0 := Nat.eq_zero_of_le_zero le
    subst i
    exact ⟨hide s,fun _ => rfl,terminal D now stop⟩
  | @more now last s endPool b w signals records reads entry step tail ih =>
    have chosen := proposal safe entry step
    intro i le
    cases i with
    | zero =>
      refine ⟨hide s,fun _ => rfl,?_⟩
      change propose D now (hide s) = .worker (forget (w.action.run H).op)
      rw [command_of_dispatch H step,chosen]
    | succ i =>
      have lt : i ≤ records.length := Nat.le_of_succ_le_succ le
      obtain ⟨q,go,cmd⟩ := ih (DenseLocks.advance H safe step) i lt
      refine ⟨q,?_,?_⟩
      · intro extra
        have eq : past (.worker w.visible :: signals) (i+1) ++ extra =
            disclose w.visible ++ (past signals i ++ extra) := by
          simp only [past,List.take_succ_cons,List.flatMap_cons,released,List.append_assoc]
        rw [eq,runPrefix,chosen]
        simp only [Bind.bind,answered H step,Option.bind_some]
        exact go extra
      · rw [show now+i.succ = now+1+i by omega]
        exact cmd

/-- Use only the absolute first worker tick and the prior completion
stream. Neither the launch seed nor any later observation is required. -/
def forecast (D : Calendar) (bits start i : Nat) (replies : List Bool) : Option Choice := do
  let (s,_) ← runPrefix D bits i start (model bits).initial replies
  return propose D (start+i) s

theorem forecast_at (proj : Projects D c.bits t (hide c.initial) ns os)
    (le : i ≤ os.length) (extra : List Bool) :
    forecast D c.bits t i (past ns i ++ extra) = some (nextAt os i) := by
  obtain ⟨s,run,cmd⟩ := proj i le
  rw [DenseNotices.initial] at run
  have init : (model c.bits).initial = c.initial := rfl
  simp only [forecast,init,run,Bind.bind,Option.bind_some,pure,cmd]

theorem causal {G : Oracle} {otherInput : Input} {other : List Signal} {records : List Observation}
    {charges : List Exposure} {finish : Nat} {endPool : Pool}
    (a : CPUPath D H c t c.initial ns os es k z)
    (b : CPUPath D G otherInput t otherInput.initial other records charges finish endPool)
    (bits : c.bits = otherInput.bits)
    (left : i ≤ os.length) (right : i ≤ records.length)
    (same : past ns i = past other i) : nextAt os i = nextAt records i := by
  have one := forecast_at (c := c) (projects (DenseLocks.start _ _) a) left []
  have second := forecast_at (c := otherInput) (projects (DenseLocks.start _ _) b) right []
  rw [bits,same,second] at one
  exact (Option.some.inj one).symm

/-! Recover the owner invariant for arbitrary successful advance prefixes.
No report of this job, end-of-file condition or accepted digest is used. -/

def Linked (s : State) : Prop :=
  ∀ p, s.status = .active p →
    ∃ j jobs, s.rest = j::jobs ∧ Safe (input j) s.tick p

theorem link_step (old : Linked s)
    (one : DenseWorkers.advance s o = some u) : Linked u := by
  unfold DenseWorkers.advance at one
  split at one <;> try contradiction
  rename_i job tail rest
  split at one <;> try contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
    obtain ⟨_,_,eq⟩ := one
    cases eq
    intro pool live
    change DenseWorkers.Status.active job.initial = .active pool at live
    cases live
    exact ⟨job,tail,rest,DenseLocks.start (input job) (s.tick+1)⟩
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
    obtain ⟨v,moved,eq⟩ := one
    obtain ⟨j,js,h,safe⟩ := old pool st
    have head := (List.cons.inj (h.symm.trans rest)).1
    subst j
    obtain ⟨plan,step,result⟩ := DenseDispatch.reconstruct moved
    have next := DenseLocks.advance concrete safe step
    rw [result] at next
    have fields : u.status = .active v ∧ u.tick = s.tick + 1 ∧ u.rest = s.rest := by
      cases op <;> cases eq <;> exact ⟨rfl,rfl,rfl⟩
    intro y status
    rw [fields.1] at status
    cases status
    exact ⟨job,tail,fields.2.2.trans rest,by rw [fields.2.1]; exact next⟩
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
    obtain ⟨_,_,eq⟩ := one
    cases eq
    intro _ h
    contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
    obtain ⟨_,_,eq⟩ := one
    cases eq
    intro _ h
    contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at one
    obtain ⟨_,_,eq⟩ := one
    cases eq
    intro _ h
    contradiction

theorem linked (steps : os.foldlM DenseWorkers.advance (boot js) = some u) : Linked u := by
  have keep {s : State} {xs : List Observation} (start : Linked s)
      (h : xs.foldlM DenseWorkers.advance s = some u) : Linked u := by
    induction xs generalizing s with
    | nil =>
      cases Option.some.inj h
      exact start
    | cons x tail ih =>
      simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at h
      obtain ⟨v,one,more⟩ := h
      exact ih (link_step start one) more
  exact keep (s := boot js) (by intro _ h; contradiction) steps

variable {d : Decision} {reader : ObservationWire.Stream} {audit : Audit}
variable {bs : List NC4.Sparse.Byte} {src : Sources} {chunks : List (List NC4.Sparse.Byte)}

/-- This also works when the final buffer is cut in the middle of the
next record. Access to the actual command is only for the comparison. -/
theorem physical_pair (D : Calendar) (steps : os.foldlM DenseWorkers.advance (boot js) = some u)
    (member : d ∈ decisions (boot js) os) :
    ∃ x y, d.menu = [x,y] ∧ x ≠ y ∧ d.actual ∈ [x,y] := by
  obtain ⟨_,valid,_⟩ := DensePhysicalStream.race_choice (arbiter D) steps member
  obtain ⟨left,x,right,v,_,early,here⟩ := (DensePhysicalStream.locate steps).mp member
  unfold DensePhysicalStream.row at here
  split at here <;> try contradiction
  rename_i pool op st _obsEq
  split at here <;> try contradiction
  change d ∈ (if (enabled pool).length ≤ 1 then [] else
    [⟨v.tick,enabled pool,forget op⟩]) at here
  split at here <;> try contradiction
  rename_i many
  have eq := List.mem_singleton.mp here
  subst d
  obtain ⟨j,tail,_,safe⟩ := linked early pool st
  obtain ⟨a,b,menu,_,_,ne⟩ := ordered_menu safe (Nat.lt_of_not_ge many)
  change forget op ∈ enabled pool at valid
  rw [menu] at valid
  exact ⟨a,b,menu,ne,valid⟩

theorem physical_sync (D : Calendar)
    (steps : os.foldlM DenseWorkers.advance (boot js) = some u)
    (member : d ∈ decisions (boot js) os) :
    DensePhysicalStream.agrees (arbiter D) d = true ↔ grants D d := by
  obtain ⟨a,b,menu,ne,valid⟩ := physical_pair D steps member
  rw [(DensePhysicalStream.race_choice (arbiter D) steps member).2.2]
  change choose D d.tick d.menu = .worker d.actual ↔ grants D d
  cases d with
  | mk now xs actual =>
    change xs = [a,b] at menu
    subst xs
    exact (log_pair D now ne valid).symm

/-- The lane in the operational test is uniquely obtained from the
pre-step masked queue, including for two simultaneous completions. -/
theorem physical_owner (D : Calendar)
    (dec : ObservationWire.decode bs = some os)
    (steps : os.foldlM DenseWorkers.advance (boot js) = some u)
    (member : d ∈ decisions (boot js) os) :
    ∃ v pool op x y,
      ObservationWire.At bs d.tick (.work op) ∧
      (os.take d.tick).foldlM DenseWorkers.advance (boot js) = some v ∧
      v.tick = d.tick ∧ v.sid = 4 ∧ v.status = .active pool ∧
      d.menu = [x,y] ∧ x ≠ y ∧ d.actual = forget op ∧
      owner (hide pool) d.actual = some (index (atSide x d.actual)) ∧
      (grants D d ↔ sync D d.tick pool d.actual) := by
  obtain ⟨v,pool,op,hit,prior,now,id,mode,many,menu,actual⟩ :=
    (DensePhysicalStream.physical_row dec steps d).mp member
  obtain ⟨job,tail,_,safe⟩ := linked prior pool mode
  obtain ⟨x,y,h,hx,hy,ne⟩ := ordered_menu safe many
  have valid := (DensePhysicalStream.race_choice (arbiter D) steps member).2.1
  rw [menu,h] at valid
  refine ⟨v,pool,op,x,y,hit,prior,now,id,mode,menu.trans h,ne,actual,
    owner_at hx hy ne valid,?_⟩
  have pair := sync_pair D d.tick h hx hy ne valid
  rw [pair]
  unfold grants
  rw [menu,h]

def Laws (D : Calendar) (js : List Job) (os : List Observation) : Prop :=
  ∀ d ∈ decisions (boot js) os, grants D d

theorem law_iff (D : Calendar) (steps : os.foldlM DenseWorkers.advance (boot js) = some u) :
    (decisions (boot js) os).all (DensePhysicalStream.agrees (arbiter D)) = true ↔
      Laws D js os := by
  rw [List.all_eq_true]
  exact ⟨fun h d hd => (physical_sync D steps hd).mp (h d hd),
    fun h d hd => (physical_sync D steps hd).mpr (h d hd)⟩

theorem mismatch (D : Calendar) (steps : os.foldlM DenseWorkers.advance (boot js) = some u)
    (bad : ¬ Laws D js os) :
    ∃ d ∈ decisions (boot js) os, ¬ grants D d ∧
      DensePhysicalStream.agrees (arbiter D) d = false := by
  classical
  unfold Laws at bad
  obtain ⟨d,h⟩ := not_forall.mp bad
  obtain ⟨hd,no⟩ := not_imp.mp h
  refine ⟨d,hd,no,?_⟩
  cases eq : DensePhysicalStream.agrees (arbiter D) d with
  | false => rfl
  | true => exact False.elim (no ((physical_sync D steps hd).mp eq))

/-- No successful continuation is presupposed. The reader still carries
the entire outstanding queue and the counts from every issued packet. -/
theorem interrupted {job : Job} (slot : js[4]? = some job)
    (tr : Trace (arbiter D) js bs reader audit) :
    ∃ os, ObservationWire.Reached bs os reader ∧
      os.foldlM DenseWorkers.advance (boot js) = some audit.worker ∧
      (audit.agreed = true ↔ Laws D js os) ∧
      (audit.agreed = false → ∀ tail,
        DensePhysicalPrefix.authorize (arbiter D) js (os ++ tail) = false) ∧
      audit.worker.issued = (DenseWorkers.tickets 0 os).length ∧
      audit.worker.passed = ((DenseWorkers.tickets 0 os).map fun x => x.2.passed.toNat).sum ∧
      ∃ out : Observed.Pending, out.map Prod.fst = os.flatMap DenseWorkers.finishedAt ∧
        (DenseWorkers.tickets 0 os).Perm (out ++ DenseWorkers.live audit.worker) := by
  obtain ⟨os,wire,steps,_,_,reject,issues,hits,balance⟩ := DensePhysicalStream.unfinished slot tr
  obtain ⟨other,w,_,agree,_⟩ := DensePhysicalStream.prefix_data tr
  have same := congrArg Prod.fst (Option.some.inj (wire.1.symm.trans w.1))
  change os = other at same
  subst other
  exact ⟨os,wire,steps,by rw [agree,law_iff D steps],reject,issues,hits,balance⟩

/-- This is exactly the existing executable stream test with a compiled
calendar. No comparison output is used to construct the calendar. -/
def check (D : Calendar) (src : Sources) (chunks : List (List NC4.Sparse.Byte)) :=
  DensePhysicalStream.checkCapture (arbiter D) src chunks

theorem checked (ok : check D src chunks = some audit) :
    ∃ jobs adv os, DensePhysicalStream.readPlan src = some (jobs,adv) ∧
      ObservationWire.decode chunks.flatten = some os ∧
      os.foldlM DenseWorkers.advance (boot jobs) = some audit.worker ∧
      (audit.agreed = true ↔ Laws D jobs os) ∧
      (audit.agreed = false → ∃ d ∈ decisions (boot jobs) os, ¬ grants D d) := by
  obtain ⟨jobs,items,r,plan,tr,eof,_⟩ := DensePhysicalStream.capture (arb := arbiter D) ok
  obtain ⟨os,wire,steps,agree,_⟩ := DensePhysicalStream.prefix_data tr
  have law : audit.agreed = true ↔ Laws D jobs os := by rw [agree,law_iff D steps]
  refine ⟨jobs,items,os,plan,(ObservationWire.finish_iff wire).mp eof,steps,law,?_⟩
  intro bad
  have fail : ¬ Laws D jobs os := by
    intro h
    have yes := law.mpr h
    rw [bad] at yes
    contradiction
  obtain ⟨d,mem,no,_⟩ := mismatch D steps fail
  exact ⟨d,mem,no⟩

/-! Readback of the minimal feedback channel. The private log stores
the final packet at issue. Enqueue it at that absolute tick and do not
use its flag until pop succeeds at the corresponding completion. This
code is for correspondence only. forecast has no observation input. -/

def feedback (pending : Observed.Pending) (t : Nat) :
    Observation → Option (Observed.Pending × List Bool)
  | .work (.probe _ pkt) => some ((t,pkt)::pending,[])
  | .work (.complete ticket) => do
    let (pkt,tail) ← Observed.pop ticket pending
    return (tail,[pkt.passed])
  | .work _ => some (pending,[])
  | _ => none

def collect : Observed.Pending → Nat → List Observation → Option (List Bool)
  | _,_,[] => some []
  | pending,t,o::rest => do
    let (q,replies) ← feedback pending t o
    let more ← collect q (t+1) rest
    return replies ++ more

theorem feedback_step (H : Oracle)
    (step : DenseDispatch.dispatch c 4 t p cmd = some v) :
    feedback p.pending t (.work (v.action.run H).op) =
      some ((v.action.run H).pool.pending,disclose v.visible) := by
  cases cmd with
  | poll w =>
    simp only [DenseDispatch.dispatch,Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,eq⟩ := step
    cases eq
    rfl
  | publish w =>
    simp only [DenseDispatch.dispatch,Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,eq⟩ := step
    cases eq
    rfl
  | issue w =>
    obtain ⟨_,_,_,_,rfl⟩ := DenseDispatch.issue step
    rfl
  | complete ticket =>
    obtain ⟨pkt,live,pop,_,notice,give⟩ := DenseDispatch.delivered step
    rewrite [(give H).2,(give H).1,notice,feedback,pop]
    rfl

theorem collection (path : CPUPath D H c t p ns os es k z) (i : Nat) :
    collect p.pending t (os.take i) = some (past ns i) := by
  induction path generalizing i with
  | done stop => cases i <;> rfl
  | more entry step tail ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.take_succ_cons,collect,feedback_step H step,Bind.bind,Option.bind_some,
        ih,pure,past,List.flatMap_cons,released]

/-- Even a reader that knows every later row obtains the same next
choice from this strict prefix. The case i = length predicts the join. -/
def Predicts (D : Calendar) (bits start : Nat) (os : List Observation) :=
  ∀ i ≤ os.length, ∃ replies, collect [] start (os.take i) = some replies ∧
    ∀ extra, forecast D bits start i (replies ++ extra) = some (nextAt os i)

theorem prediction (path : CPUPath D H c t c.initial ns os es k z) :
    Predicts D c.bits t os := by
  intro i le
  exact ⟨past ns i,collection path i,
    forecast_at (c := c) (projects (DenseLocks.start _ _) path) le⟩

/-- Start with the separately fixed calendar and the existing reader
inputs. The local law is equivalent to the stream comparison. When it
holds we get a physical CPU path with the exact chronological charges.
Failure supplies a violated acquisition and excludes the compiled route. -/
theorem physical (ok : check D src chunks = some audit) :
    ∃ jobs items os job,
      DensePhysicalStream.readPlan src = some (jobs,items) ∧
      ObservationWire.decode chunks.flatten = some os ∧
      let left := os.take (DensePhysicalStream.base jobs 4)
      let body := DensePhysicalStream.selectOps jobs 4 job os
      let records := DenseParallelFifth.rows body
      let t := left.length+1
      let c := input job
      DensePhysicalStream.Cut jobs job left body ∧
      (audit.agreed = true ↔ Laws D jobs os) ∧
      (Laws D jobs os →
        Predicts D 21 t records ∧
        ∃ ns z, CPUPath D concrete c t c.initial ns records
          (records.flatMap (DenseControl.bill jobs)) (t+body.length) z) ∧
      (¬ Laws D jobs os →
        (∃ d ∈ decisions (boot jobs) os, ¬ grants D d) ∧
        ∀ {m : Nat} (route : Route m), route.select = DensePhysicalPrefix.pick (arbiter D) →
          ∀ hs, ¬ DenseParallelFifth.Selects route job hs t c.initial body) := by
  obtain ⟨jobs,items,reader,plan,tr,eof,done⟩ := DensePhysicalStream.capture (arb := arbiter D) ok
  obtain ⟨_,_,_,_,_,_,_,replay,pass⟩ := DensePhysicalStream.read_plan plan
  obtain ⟨os,job,dec,phys,_,_,_,_,_,sched⟩ :=
    DensePhysicalStream.received replay pass tr eof done
  obtain ⟨xs,wire,steps,agree,_⟩ := DensePhysicalStream.prefix_data tr
  have eq := (ObservationWire.finish_iff wire).mp eof
  rw [dec] at eq
  cases eq
  have law : audit.agreed = true ↔ Laws D jobs os := by rw [agree,law_iff D steps]
  obtain ⟨_,_,_,_,other,wireEq,_,clock,_⟩ := DensePhysicalStream.checked pass tr eof done
  rw [dec] at wireEq
  cases wireEq
  have pastJoin : 4 < audit.worker.sid := by
    rw [(DenseWorkers.closed done).2.2.1]
    decide
  obtain ⟨cut,_⟩ := DensePhysicalStream.fifth steps pastJoin phys.pos clock
  refine ⟨jobs,items,os,job,plan,dec,?_⟩
  intro left body records start cfg
  refine ⟨cut,law,?_,?_⟩
  · intro localLaw
    have bits : (input job).bits = 21 := congrArg Input.bits phys.cfg
    have wide : 16 < job.key.bits := by
      change job.key.bits = 21 at bits
      omega
    let ctl : Route 0 := ⟨fun _ => .stop,fun _ => none,DensePhysicalPrefix.pick (arbiter D)⟩
    obtain ⟨z,scan⟩ := phys.checked
    have selected' := (sched ctl rfl []).mp (law.mpr localLaw)
    obtain ⟨signals,path⟩ := DenseParallelFifth.reconstruct phys.pos wide scan selected'
    have cpu := realize (D := D) (r := ctl) rfl
      (DenseLocks.start (input job) (left.length+1)) path
    have online := prediction cpu
    rw [bits] at online
    exact ⟨online,signals,z,cpu⟩
  · intro no
    obtain ⟨d,hd,fail,_⟩ := mismatch D steps no
    exact ⟨⟨d,hd,fail⟩,fun route sel hs h => no (law.mp ((sched route sel hs).mpr h))⟩

/-! Use the same calendar for all tables. The outside launch, when
reached, can have a different tick and seed on each table. No accepted
suffix is needed for the prediction. -/

open DenseAffineBase (leaves)
open DenseBatchPosting (publicRun)
open DenseDispatch (key)
open DenseParallelFifth (closed)
open scoped Classical

theorem all_tables (D : Calendar) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (eight : v.tops.length = 8) (top : Masks.TopOK v.tops = true)
    (room : 192 ≤ m+10) (H : Oracle) {seed : Seed}
    (launch : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs v H) e H).value = some seed) :
    let b := DenseBatchPosting.config jobs v e false H
    let ctl := DenseBatchPosting.route m b (DensePhysicalPrefix.pick (arbiter D))
    let c := spec seed
    ∃ f : Frame, ∃ ns records es k z,
      ctl.policy f.history = .worker (.launch c) ∧
      CPUPath D H c (tick f.history+1) c.initial ns records es k z ∧
      Predicts D 21 (tick f.history+1) records ∧
      DenseBill.Account H c (z.lanes.map DenseWorkers.Lane.count) es ∧
      DenseMinimum.ResultOK H c es z.best ∧
      (∀ w, (records.map (DenseParallelFifth.hits w)).sum =
        (records.map (DenseParallelFifth.publications w)).sum) ∧
      let atJoin := closed c (opening f c) ns records k z
      let rep := DenseDriver.summary c z
      let root := key c z.best
      let bill := (DenseDepot.build (leaves jobs) H).log ++
        ((DenseOutside.run b.job b.v e H).log ++ es)
      publicRun m jobs v e (DensePhysicalPrefix.pick (arbiter D)) H = ⟨atJoin,bill⟩ ∧
      ∀ n, (HashRead.passes (H root 0) 21 = true →
        DensePhysicalPrefix.run (arbiter D) m n jobs v e H =
          ⟨DenseFifthDelivery.out H root atJoin (k+1) rep n,
            bill ++ DenseLinks.reads H root (n+1)⟩) ∧
        (HashRead.passes (H root 0) 21 = false →
          DensePhysicalPrefix.run (arbiter D) m n jobs v e H =
            ⟨DenseFifthDelivery.received atJoin (k+1) rep (H root),
              bill ++ [.full root (H root)]⟩ ∧
          (DensePhysicalPrefix.run (arbiter D) m n jobs v e H).value.cursor.mode = .rejected) := by
  intro b ctl c
  obtain ⟨receipt,frame,keys,signals,records,reads,last,endPool,_,_,_,cmd,path,
    account,best,losses,rest⟩ :=
    DensePhysicalPrefix.predict (arbiter D) m jobs v e eight top room H launch
  have cpu := realize (r := ctl) (D := D) rfl
    (DenseLocks.start c (tick frame.history+1)) path
  exact ⟨frame,signals,records,reads,last,endPool,cmd,cpu,prediction cpu,
    account,best,losses,rest⟩

theorem population (D : Calendar) (m n : Nat) (jobs : Masks.Jobs) (base : View) (e : Words)
    (room : base.tops.length + e.length + 128 ≤ m+10) :
    let call := DensePhysicalPrefix.run (arbiter D) m n jobs base e
    (∑ path ∈ DenseJournal.paths m call, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) ∧
    ∀ H, DenseFifthDelivery.joined (publicRun m jobs base e (DensePhysicalPrefix.pick (arbiter D)) H).value = false →
      call H = publicRun m jobs base e (DensePhysicalPrefix.pick (arbiter D)) H := by
  exact ⟨DensePhysicalPrefix.population (arbiter D) m n jobs base e room,
    DensePhysicalPrefix.stopped (arbiter D) m n jobs base e⟩

/-! Online use on an interrupted capture. In this section there is
no witness of a completed walk or any suffix after the current tick. -/

theorem no_return (steps : os.foldlM DenseWorkers.advance s = some u)
    (start : s.sid = 4) (wait : s.status = .waitDigest)
    (last : u.sid = 4) (live : u.status = .active z) : False := by
  have eq := congrArg List.length (DenseJobClock.numbered steps)
  simp only [List.length_append,List.length_range,DenseJobClock.index,start,wait,last,live] at eq
  omega

theorem active_body {j : Job} (rest : s.rest = j::js)
    (active : s.status = .active p) (id : s.sid = 4)
    (steps : os.foldlM DenseWorkers.advance s = some u)
    (last : u.sid = 4) (live : u.status = .active z)
    (yes : (decisions s os).all (DensePhysicalStream.agrees (arbiter D)) = true) :
    ∃ bits, collect p.pending s.tick os = some bits ∧
      ∀ extra, runPrefix D j.key.bits os.length s.tick (hide p) (bits ++ extra) =
        some (hide z,extra) := by
  induction os generalizing s p with
  | nil =>
    cases Option.some.inj steps
    rw [active] at live
    cases live
    exact ⟨[],rfl,fun _ => rfl⟩
  | cons o tail ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
    obtain ⟨v,one,more⟩ := steps
    have keep := one
    cases o <;> simp only [DenseWorkers.advance,rest,active,Bind.bind,pure,
      Option.bind_eq_some_iff] at one <;> try contradiction
    case event i =>
      obtain ⟨_,_,eq⟩ := one
      cases eq
      exact False.elim (no_return more id rfl last live)
    case work op =>
      obtain ⟨q,mv,eq⟩ := one
      rw [id] at mv
      have info : v.rest = j::js ∧ v.status = .active q ∧ v.sid = 4 ∧ v.tick = s.tick+1 := by
        cases op <;> cases eq <;> exact ⟨by rfl,rfl,id,rfl⟩
      obtain ⟨next,st,sid,now⟩ := info
      simp only [decisions,keep,List.all_append,Bool.and_eq_true] at yes
      obtain ⟨head,after⟩ := yes
      simp only [DensePhysicalStream.row,active,id,↓reduceIte,DensePhysicalStream.race_all] at head
      obtain ⟨plan,step,result⟩ := DenseDispatch.reconstruct mv
      have mem : forget op ∈ enabled p := by
        rw [DensePhysicalPrefix.masked]
        exact DenseEnabled.selected step
      have chosen : propose D s.tick (hide p) = .worker (forget op) :=
        (DensePhysicalPrefix.permitted (arbiter D) _ mem).mp head
      obtain ⟨bits,back,run⟩ := ih next st sid more after
      rw [now] at back run
      have fb := feedback_step concrete step
      rw [result] at fb
      change feedback p.pending s.tick (.work op) =
        some (q.pending,disclose plan.visible) at fb
      refine ⟨disclose plan.visible ++ bits,?_,?_⟩
      · simp only [collect,fb,Bind.bind,Option.bind_some,back,pure]
      · intro extra
        have out := answered concrete step (bits ++ extra)
        rw [result] at out
        change answer j.key.bits s.tick (hide p) (forget op)
          (disclose plan.visible ++ (bits ++ extra)) = some (hide q,bits ++ extra) at out
        simp only [List.length_cons,List.append_assoc,runPrefix,chosen,Bind.bind,out,
          Option.bind_some]
        exact run extra

/-- The observation offset of the fifth start comes from the prefix
that was already consumed. No future lane length is needed to forecast. -/
theorem active_start (steps : os.foldlM DenseWorkers.advance (boot js) = some u)
    (last : u.sid = 4) (live : u.status = .active z)
    (yes : (decisions (boot js) os).all (DensePhysicalStream.agrees (arbiter D)) = true) :
    ∃ pre body j bits, os = pre ++ .start 4 :: body ∧ js[4]? = some j ∧
      pre.length = DensePhysicalStream.base js 4 ∧
      u.tick = pre.length+1+body.length ∧ collect [] (pre.length+1) body = some bits ∧
      ∀ extra, forecast D j.key.bits (pre.length+1) body.length (bits ++ extra) =
        some (propose D u.tick (hide z)) := by
  obtain ⟨xs,ys,v,w,eq,h,_,jump,id,mode,tail⟩ :=
    DenseWorkerStop.boundary (k := 3) steps (Nat.zero_le 3) (by omega)
  let pre := xs ++ [Observation.event 7]
  have early : pre.foldlM DenseWorkers.advance (boot js) = some w := by
    unfold pre
    rw [List.foldlM_append]
    refine Option.bind_eq_some_iff.mpr ⟨_,h,?_⟩
    rw [List.foldlM_cons]
    exact Option.bind_eq_some_iff.mpr ⟨_,jump,rfl⟩
  have offset : w.tick = pre.length := (DenseWorkers.run early).tick.trans (Nat.zero_add _)
  have slot : w.sid = 4 := id
  have front := DensePhysicalStream.base_eq early slot mode
  have split : os = pre ++ ys := by
    rw [eq]
    simp only [pre,List.append_assoc,List.cons_append,List.nil_append]
  rw [split,DensePhysicalStream.append_decisions early,List.all_append,Bool.and_eq_true] at yes
  cases ys with
  | nil =>
    cases Option.some.inj tail
    rw [mode] at live
    contradiction
  | cons o body =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at tail
    obtain ⟨q,one,more⟩ := tail
    have keep := one
    unfold DenseWorkers.advance at one
    split at one <;> try contradiction
    rename_i job jobs rest
    rw [mode] at one
    cases o <;> simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at one <;>
      try contradiction
    rename_i k
    obtain ⟨_,guarded,stepped⟩ := one
    split at guarded <;> try contradiction
    rename_i test
    have tag : k = 4 := (beq_iff_eq.mp test).trans slot
    subst k
    have head : w.rest[0]? = some job := by rw [rest]; rfl
    rw [show w.rest = js.drop w.sid from (DenseWorkers.run early).jobs js rfl,
      List.getElem?_drop,Nat.add_zero,slot] at head
    have good := yes.2
    simp only [decisions,keep,List.all_append,Bool.and_eq_true] at good
    have fields : q.rest = job::jobs ∧ q.status = .active job.initial ∧
        q.sid = 4 ∧ q.tick = pre.length+1 := by
      rw [← Option.some.inj stepped]
      exact ⟨rest,rfl,slot,congrArg (fun n => n+1) offset⟩
    obtain ⟨rest',active,sid,time⟩ := fields
    obtain ⟨bits,back,run⟩ := active_body rest' active sid more last live good.2
    have duration := (DenseWorkers.run more).tick
    rw [time] at duration back run
    refine ⟨pre,body,job,bits,split,head,front,duration,back,?_⟩
    intro extra
    have init : (model job.key.bits).initial = hide job.initial := by
      change (model job.key.bits).initial = hide (input job).initial
      rewrite [DenseNotices.initial]
      rfl
    simp only [forecast,init,run,Bind.bind,Option.bind_some,pure,duration]

theorem preview (tr : Trace (arbiter D) js bs reader audit)
    (slot : audit.worker.sid = 4) (live : audit.worker.status = .active z)
    (ok : audit.agreed = true) :
    ∃ os pre body j bits, ObservationWire.Reached bs os reader ∧
      os = pre ++ .start 4 :: body ∧ js[4]? = some j ∧
      pre.length = DensePhysicalStream.base js 4 ∧
      audit.worker.tick = pre.length+1+body.length ∧
      collect [] (pre.length+1) body = some bits ∧
      ∀ extra, forecast D j.key.bits (pre.length+1) body.length (bits ++ extra) =
        some (propose D audit.worker.tick (hide z)) := by
  obtain ⟨os,wire,steps,agreed,_⟩ := DensePhysicalStream.prefix_data tr
  exact ⟨os,by
    obtain ⟨pre,body,j,bits,h⟩ := active_start steps slot live (agreed.symm.trans ok)
    exact ⟨pre,body,j,bits,wire,h⟩⟩

/-- For the very next successful worker transition after preview,
the reader's comparison is exactly the forecast test. It does not
need the rest of the buffer or an end-of-job marker. -/
theorem next_test (D : Calendar) {op : Op}
    (id : s.sid = 4) (mode : s.status = .active p)
    (step : DenseWorkers.advance s (.work op) = some u) :
    (DensePhysicalStream.row s (.work op)).all (DensePhysicalStream.agrees (arbiter D)) = true ↔
      propose D s.tick (hide p) = .worker (forget op) := by
  unfold DenseWorkers.advance at step
  split at step <;> try contradiction
  rw [mode] at step
  simp only [Bind.bind,pure,Option.bind_eq_some_iff] at step
  obtain ⟨_,moved,_⟩ := step
  obtain ⟨_,request,_⟩ := DenseDispatch.reconstruct moved
  have mem : forget op ∈ enabled p := by
    rw [DensePhysicalPrefix.masked]
    exact DenseEnabled.selected request
  simp only [DensePhysicalStream.row,mode,id,↓reduceIte,DensePhysicalStream.race_all]
  exact DensePhysicalPrefix.permitted (arbiter D) _ mem

/-! The driver's first preset delegates to the fallback. It coincides
with simultaneous availability and priority for the spawned lane on
a race. This equivalence does not establish which policy the CPU used. -/

def simultaneous (priority : Side) : Calendar := fun _ => ⟨fun _ _ => 0,0,priority⟩

theorem first_turn (t : Nat) (menu : List Command) :
    choose (simultaneous .spawned) t menu = DenseParallelFifth.turn none menu := by
  cases menu with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      cases ys with
      | nil => rewrite [two]; rfl
      | cons => rfl

theorem preset_first (tr : Trace (fun _ _ => none) js bs reader audit) :
    ∃ os, ObservationWire.Reached bs os reader ∧
      os.foldlM DenseWorkers.advance (boot js) = some audit.worker ∧
      (audit.agreed = true ↔ Laws (simultaneous .spawned) js os) := by
  obtain ⟨os,wire,steps,agree,_⟩ := DensePhysicalStream.prefix_data tr
  refine ⟨os,wire,steps,?_⟩
  rw [agree,List.all_eq_true]
  have localEq (d : Decision) (hd : d ∈ decisions (boot js) os) :
      DensePhysicalStream.agrees (fun _ _ => none) d = true ↔
        grants (simultaneous .spawned) d := by
    rw [← physical_sync (simultaneous .spawned) steps hd,
      (DensePhysicalStream.race_choice (fun _ _ => none) steps hd).2.2,
      (DensePhysicalStream.race_choice (arbiter (simultaneous .spawned)) steps hd).2.2]
    change DenseParallelFifth.turn none d.menu = .worker d.actual ↔
      choose (simultaneous .spawned) d.tick d.menu = .worker d.actual
    rw [first_turn]
  exact ⟨fun h d hd => (localEq d hd).mp (h d hd),
    fun h d hd => (localEq d hd).mpr (h d hd)⟩

/-! Registration is separate from scheduling. The producer supplies
its public view and retained wire. Their comparison with the owner and
tape is an ordinary data check, outside the scheduler. The tape suffix
is calculated, and the top geometry and top check come from readPlan. -/

open DenseKeptWire (wire)
open DenseFifthDelivery (baseView)
open DenseParallelFifth (fifthRows)
open DenseBatchPosting (Returns Arrival)

def attached (src : Sources) (expected : View) (front : Words) : Bool :=
  decide (App.decode src.owner = some expected ∧ src.tape.take front.length = front)

theorem registration {jobs : Masks.Jobs} {contest : DenseContest.Policy}
    {base : View} {pkt : DenseSqueeze.Packet} (m : Nat) (room : 192 ≤ m+10)
    (issued : DenseAnswerCut.issued
      (DenseIssuedRun.run jobs contest base src.challenges concrete).value = some pkt)
    (link : attached src (baseView jobs base) (wire jobs contest base src.challenges) = true)
    (ok : check D src chunks = some audit) :
    let b := DenseBatchPosting.config jobs base src.challenges false concrete
    let ctl := DenseBatchPosting.route m b (DensePhysicalPrefix.pick (arbiter D))
    let header := DenseLookup.header b.v src.challenges
    ∃ js adv os, DensePhysicalStream.readPlan src = some (js,adv) ∧
      ObservationWire.decode chunks.flatten = some os ∧
      (audit.agreed = true ↔ Laws D js os) ∧
      (Laws D js os → ∃ receipt frame keys job ops,
        let xs := DenseBatchPosting.rows b concrete receipt keys
        let front := xs ++ fifthRows ops
        Returns b concrete receipt ∧ Arrival m b concrete receipt frame keys ∧
        DenseFifthDelivery.Delivery ctl xs js job ops DenseBatchPosting.budget os ∧
        (∀ n,
          let rs := DenseFifthDelivery.recordRows front job concrete n
          let out := DensePhysicalPrefix.run (arbiter D) m n jobs base src.challenges concrete
          out.log = (DenseDepot.build (leaves jobs) concrete).log ++
            (.full header (concrete header) :: rs.flatMap (DenseMixTrace.bill js)) ∧
          out.value.records = rs.flatMap DenseMixTrace.events ∧
          ∃ tail, os = out.value.records ++ .start 5 :: tail)) := by
  intro b ctl header
  obtain ⟨js,items,r,plan,tr,eof,done⟩ := DensePhysicalStream.capture (arb := arbiter D) ok
  obtain ⟨owner,_,_,dec,_,_,top,replay,pass⟩ := DensePhysicalStream.read_plan plan
  unfold attached at link
  obtain ⟨own,front⟩ := of_decide_eq_true link
  have geom := (App.canonical_owner own).2.2.1
  unfold App.geometry at geom
  have eight : base.tops.length = 8 := (of_decide_eq_true geom).1
  have same := Option.some.inj (dec.symm.trans own)
  subst owner
  change Masks.TopOK base.tops = true at top
  let xs := wire jobs contest base src.challenges
  let ys := src.tape.drop xs.length
  have tape : src.tape = xs ++ ys := by
    have take : src.tape.take xs.length = xs := front
    exact (List.take_append_drop xs.length src.tape).symm.trans
      (congrArg (fun ws => ws ++ ys) take)
  rw [tape] at replay pass
  obtain ⟨os,decoded,give⟩ :=
    DensePhysicalStream.registered m top eight room issued ys replay pass tr eof done
  obtain ⟨other,read,steps,agree,_⟩ := DensePhysicalStream.prefix_data tr
  have eq := (ObservationWire.finish_iff read).mp eof
  rw [decoded] at eq
  cases eq
  have law : audit.agreed = true ↔ Laws D js os := by rw [agree,law_iff D steps]
  exact ⟨js,items,os,plan,decoded,law,fun h => give (law.mpr h)⟩

/-- Universal direction of the refinement. Generate the earlier frame
once on each table. Every complete sequence of synchronized local
transitions from that launch gives the registered caller's exact join
and ordered reads. No equality of paths, launch clock or posted prefix
is supplied, and the full verification read is still in the future. -/
theorem caller (D : Calendar) (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words)
    (eight : base.tops.length = 8) (top : Masks.TopOK base.tops = true)
    (room : 192 ≤ m+10) (H : Oracle) {seed : Seed}
    (launch : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs base H) e H).value = some seed) :
    let b := DenseBatchPosting.config jobs base e false H
    let ctl := DenseBatchPosting.route m b (DensePhysicalPrefix.pick (arbiter D))
    let c := spec seed
    ∃ f : Frame, DenseParallelFifth.Ready ctl f seed ∧
      ∀ signals records reads last endPool,
        CPUPath D H c (tick f.history+1) c.initial signals records reads last endPool →
        publicRun m jobs base e (DensePhysicalPrefix.pick (arbiter D)) H =
          ⟨closed c (opening f c) signals records last endPool,
            (DenseDepot.build (leaves jobs) H).log ++
            ((DenseOutside.run (jobs 6) (DenseSavedCall.source jobs base H) e H).log ++ reads)⟩ := by
  intro b ctl c
  obtain ⟨receipt,frame,keys,returns,arrival,seen,_⟩ :=
    DenseBatchPosting.on_launch jobs base e H eight top room launch false (by simp)
  have ready : DenseParallelFifth.Ready ctl frame seed :=
    DenseBatchPosting.fourth_ready arrival.time arrival.clear seen m (DensePhysicalPrefix.pick (arbiter D))
  refine ⟨frame,ready,?_⟩
  intro signals records reads last endPool path
  have walk : Started ctl H frame c signals records reads last endPool :=
    refine_path (r := ctl) rfl (DenseLocks.start c (tick frame.history+1))
      (opening frame c).history path
  let n := (DenseBatchPosting.rows b H receipt keys).length
  let left := DenseBatchPosting.budget - n
  have bound : n + DenseParallelFifth.fuel ≤ DenseBatchPosting.budget :=
    DenseBatchPosting.room_for_fifth arrival returns
  have enough : DenseParallelFifth.fuel ≤ left := by unfold left; omega
  have split : DenseBatchPosting.budget = left + n := by unfold left; omega
  have go := (DenseBatchPosting.at_fifth arrival (DensePhysicalPrefix.pick (arbiter D))).2.2.1 left
  have finish := DenseParallelFifth.run_from ready walk left enough
  have total : DenseMix.run ctl.policy DenseBatchPosting.budget DenseMix.boot H =
      ⟨closed c (opening frame c) signals records last endPool,
        DenseBatchPosting.log b H receipt ++ reads⟩ := by
    rewrite [split,go,finish]
    rfl
  exact DensePhysicalPrefix.with_depot (arbiter D) m jobs base e H eight returns total

/-- In the absence of a race law, even legality of both requests and
the entire same incoming pool do not force the next side. These are
two independent constant inputs, with no recourse to observations. -/
theorem two_legal (safe : Safe c t p) (many : 1 < (enabled p).length) :
    ∃ a b va vb, a ≠ b ∧ enabled p = [a,b] ∧
      DenseDispatch.dispatch c 4 t p a = some va ∧
      DenseDispatch.dispatch c 4 t p b = some vb ∧
      sync (simultaneous .spawned) t p a ∧ sync (simultaneous .caller) t p b ∧
      ∀ D, ¬ (sync D t p a ∧ sync D t p b) := by
  obtain ⟨a,b,menu,_,_,ne⟩ := ordered_menu safe many
  have left : a ∈ enabled p := by rw [menu]; exact List.mem_cons_self
  have right : b ∈ enabled p := by rw [menu]; simp
  have getPlan (cmd : Command) (mem : cmd ∈ enabled p) :
      ∃ v, DenseDispatch.dispatch c 4 t p cmd = some v := by
    rw [DensePhysicalPrefix.masked] at mem
    exact DenseEnabled.legal safe 4 mem
  obtain ⟨va,ha⟩ := getPlan a left
  obtain ⟨vb,hb⟩ := getPlan b right
  refine ⟨a,b,va,vb,ne,menu,ha,hb,?_,?_,?_⟩
  · rewrite [sync_iff _ safe left,menu,two]
    rfl
  · rewrite [sync_iff _ safe right,menu,two]
    rfl
  · rintro D ⟨u,v⟩
    exact ne (Choice.worker.inj (((sync_iff D safe left).mp u).symm.trans
      ((sync_iff D safe right).mp v)))

/-- Locality also holds in the dispatcher input. A calendar may be
specified as a whole function, but no earlier or later opportunity is
needed for an individual choice. -/
theorem same_window {E : Calendar} (same : D t = E t) (pool : Pool) :
    propose D t pool = propose E t pool := by
  unfold propose
  generalize DenseEnabled.choices pool.lanes = menu
  cases menu with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases ys with
      | nil => rw [two,two,same]
      | cons => rfl

theorem prefix_local {E : Calendar} (bits i t : Nat) (pool : Pool) (replies : List Bool)
    (eq : ∀ j, t ≤ j → j < t+i → D j = E j) :
    runPrefix D bits i t pool replies = runPrefix E bits i t pool replies := by
  induction i generalizing t pool replies with
  | zero => rfl
  | succ i ih =>
    have now := same_window (eq t le_rfl (by omega)) pool
    have tail (q : Pool) (rest : List Bool) :
        runPrefix D bits i (t+1) q rest = runPrefix E bits i (t+1) q rest :=
      ih (t+1) q rest (fun j lo hi => eq j (by omega) (by omega))
    rewrite [runPrefix,runPrefix,now]
    cases propose E t pool <;> try rfl
    simp only [tail]

theorem forecast_local {E : Calendar} (bits i t : Nat) (replies : List Bool)
    (eq : ∀ j, t ≤ j → j ≤ t+i → D j = E j) :
    forecast D bits t i replies = forecast E bits t i replies := by
  have early := prefix_local (D := D) (E := E) bits i t (model bits).initial replies
    (fun j lo hi => eq j lo hi.le)
  have now := same_window (eq (t+i) (Nat.le_add_right _ _) le_rfl)
  simp only [forecast,early,now]

#print axioms available_iff
#print axioms waiting
#print axioms acquires_iff
#print axioms granted
#print axioms two
#print axioms forced
#print axioms join
#print axioms blind
#print axioms pair
#print axioms owner_of_offer
#print axioms ordered_menu
#print axioms index_injective
#print axioms owner_at
#print axioms actual_side
#print axioms log_pair
#print axioms sync_pair
#print axioms sync_iff
#print axioms selected
#print axioms refine_path
#print axioms realize
#print axioms paths_iff
#print axioms progress
#print axioms public_only
#print axioms announce_step
#print axioms receive_public
#print axioms command_of_dispatch
#print axioms proposal
#print axioms terminal
#print axioms answered
#print axioms projects
#print axioms forecast_at
#print axioms causal
#print axioms link_step
#print axioms linked
#print axioms physical_pair
#print axioms physical_sync
#print axioms physical_owner
#print axioms law_iff
#print axioms mismatch
#print axioms interrupted
#print axioms checked
#print axioms feedback_step
#print axioms collection
#print axioms prediction
#print axioms physical
#print axioms all_tables
#print axioms population
#print axioms no_return
#print axioms active_body
#print axioms active_start
#print axioms preview
#print axioms next_test
#print axioms first_turn
#print axioms preset_first
#print axioms registration
#print axioms caller
#print axioms two_legal
#print axioms same_window
#print axioms prefix_local
#print axioms forecast_local
#print axioms first
#print axioms arbiter
#print axioms choose
#print axioms propose
#print axioms answer
#print axioms runPrefix
#print axioms forecast
#print axioms collect
#print axioms check
#print axioms simultaneous
#print axioms attached

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDispatcher
