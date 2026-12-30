import NativeWorkAppDenseQueryForecast
import NativeWorkAppDenseMixReceipt
import NativeWorkAppDenseBalance
import NativeWorkAppDenseGenReturn
import NativeWorkAppDenseIssuedRun
import NativeWorkAppDenseKeptWire

/-!
Public fourth return and first WHIR value commitment.

Only reports supply completed nonces. Only full worker digests supply
the three field challenges. The retained earlier messages stop at
the cap. No offer constructor takes a submitted proof, job list,
worker trace, later verifier states, or query result.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3600000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseQuerySender

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete low high)
open DenseReceived (Session Verified)
open DenseWorkers (Job Holds)
open DenseMix (Notice Frame Policy Instruction)
open DensePrefixRead (AtCut chunk)
open DenseBatch (gamma)
open DenseQueryForecast (Post snapshot prepare replies Launch Online)
open DenseHarvest (answer)

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed
attribute [local irreducible] DenseWhir.replay DenseWhir.front DenseWhir.foldOne
attribute [local irreducible] DenseWhir.gate DenseWhir.commit DenseShift.finish
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.advance DenseControl.view
attribute [local irreducible] DenseMix.run DenseMix.advance DenseDriver.run DenseDriver.next
attribute [local irreducible] DenseDriver.prepend DenseSegment.step DenseControl.expose
attribute [local irreducible] DenseBaseCall.run DenseQueryCall.run DenseOutside.run
attribute [local irreducible] DenseDepot.build DenseControl.report DenseProposal.produce
attribute [local irreducible] DenseLaunch.gkr DenseBranches.make DenseOutside.value
attribute [local irreducible] DensePrefixQuery.outside DensePrefixQuery.querySeed
attribute [local irreducible] DenseMixing.mix DenseProposal.packet DenseWhir.ordered
attribute [local irreducible] DenseFramePath.pre DenseFrameSlot.item DenseWhir.field

variable {v : View} {e ref tape calls reads actions : Words}
variable {u : DenseWhir.Fold} {s : Session}
variable {st ev : List NC4.Sparse.Byte} {js : List Job} {j : Job}
variable {m n : Nat} {p : Policy m} {rows : List DenseMixTrace.Row}
variable {jobs : Masks.Jobs}

def limbs (w : DenseWhir.Work) : Words := [w.lo,w.hi]

def digest (w : DenseWhir.Work) : Words :=
  List.ofFn (Statement.workSeed ⟨w.pre.toArray⟩ w.lo w.hi)

def paid (js : List Job) := (js.take 4).map fun a => limbs a.key

def full (js : List Job) := (js.take 4).map Job.digest

/-- Recover both nonce limbs and the full ordered reply of a one-block gate. -/
theorem one {x y : DenseWhir.State} {i bits : Nat} {d : Seed} {raw : Words}
    (atCut : AtCut tape i d x) (gate : DenseWhir.gate x bits 1 = some (raw,y)) :
    ∃ w, y.history = w :: x.history ∧ limbs w = chunk tape i 2 ∧ digest w = raw := by
  obtain ⟨a,b,_,t,_,_,_,history,_,draw⟩ := DenseWhir.work_step gate
  refine ⟨⟨List.ofFn x.seed,a,b,bits⟩,history,?_,?_⟩
  · rw [chunk,← atCut.2,t]
    rfl
  · have key : (⟨(List.ofFn x.seed).toArray⟩ : Seed).get = x.seed.get :=
      GkrReads.seed_get _
    have eq : Statement.workSeed ⟨(List.ofFn x.seed).toArray⟩ a b =
        Statement.workSeed x.seed a b := by
      simp only [Statement.workSeed,key]
    simp only [Gkr.draw,↓reduceIte,List.append_nil,Prod.mk.injEq] at draw
    simp only [digest,eq,draw.1]

theorem fold_history {a b : DenseWhir.Fold} {r : Elem}
    {x y : DenseWhir.State} {msg raw : Words}
    (step : DenseWhir.foldOne 7 (a,[]) = some (b,[r]))
    (com : DenseWhir.commit a.s 18 true = some (msg,x))
    (gate : DenseWhir.gate x 7 1 = some (raw,y)) :
    b.s.history = y.history := by
  unfold DenseWhir.foldOne at step
  cases shape : a.z with
  | nil => simp only [shape] at step; contradiction
  | cons z zs =>
    simp only [shape,Bind.bind,pure,Option.bind_eq_some_iff] at step
    obtain ⟨⟨_,_,_⟩,quad,last⟩ := step
    obtain ⟨_,_,_,_,c,_,_,g,_,_,kept,_⟩ := DenseWhir.quadratic_step quad
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (c.symm.trans com))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (g.symm.trans gate))
    cases last
    exact kept

theorem indexed {w : DenseWhir.Work} {i : Nat} (lt : i < 4)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (pos : u.s.history.reverse[i]? = some w) :
    (paid js)[i]? = some (limbs w) ∧ (full js)[i]? = some (digest w) := by
  rw [← (DenseWorkers.inputs_index plan).2.2.1,List.getElem?_map,
    Option.map_eq_some_iff] at pos
  obtain ⟨a,here,key⟩ := pos
  obtain ⟨_,out,seed⟩ := DenseWinners.passing plan here
  simp only [paid,full,List.getElem?_map,List.getElem?_take,lt,↓reduceIte,
    here,Option.map_some,out,seed,key,digest,and_self]

/-- The first job is lookup. The next three jobs are batch, fold and
outside. These are occurrence equalities, including repeated keys. -/
theorem slots (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) :
    (paid js)[1]? = some (chunk tape 9294 2) ∧
    (paid js)[2]? = some (chunk tape 9314 2) ∧
    (paid js)[3]? = some (chunk tape 9444 2) ∧
    (full js)[1]? = some (List.ofFn s.batchSeed) ∧
    (full js)[2]? = some (List.ofFn s.foldSeed) ∧
    (full js)[3]? = some s.opening.outside := by
  have start : AtCut tape 9294 s.gkr.layer.seed
      (DenseBatch.before v e s.lo s.hi s.gkr) :=
    ⟨rfl,(DenseGkr.checked_prefix (DenseWhir.from_prefix h.front)).2.2.1⟩
  obtain ⟨a,ha,na,da⟩ := one start h.batch.read
  obtain ⟨_,_,com,gate,_⟩ := h.draw.replay
  obtain ⟨b,hb,nb,db⟩ :=
    one (DensePrefixRead.frame (DensePrefixFold.batch_at h).2 com).2 gate
  obtain ⟨c,hc,nc,dc⟩ :=
    one (DensePrefixRead.frame (DensePrefixFold.folded h).2.2 h.receipt.header).2
      h.receipt.outside
  obtain ⟨xs,_,chain⟩ := DenseGates.rounds h.tail
  have post : s.post.s.history = s.opening.x.history := by
    rw [h.receipt.result,DenseShift.finish]
    exact h.receipt.draw.next.2.2.2
  have shape : u.s.history.reverse =
      [DenseGates.header v e s.lo s.hi,a,b,c,DenseFrameSlot.item v e tape] ++
        xs.map DenseGates.Site.work := by
    rw [DenseGates.history chain,post,DenseFrameSlot.added h,
      DenseGates.commit h.receipt.value,hc,DenseGates.commit h.receipt.header,
      fold_history h.fold com gate,hb,DenseGates.commit com,ha]
    rfl
  obtain ⟨a1,a2⟩ := indexed (i := 1) (w := a) (by decide) plan (by rw [shape]; rfl)
  obtain ⟨b1,b2⟩ := indexed (i := 2) (w := b) (by decide) plan (by rw [shape]; rfl)
  obtain ⟨c1,c2⟩ := indexed (i := 3) (w := c) (by decide) plan (by rw [shape]; rfl)
  exact ⟨a1.trans (congrArg some na),b1.trans (congrArg some nb),
    c1.trans (congrArg some nc),a2.trans (congrArg some da),
    b2.trans (congrArg some db),c2.trans (congrArg some dc)⟩

/-- A completed report reveals the previous winner. A join alone
does not add a report. In particular job five never supplies these limbs. -/
def reportOf : Notice → List Words
  | .worker (.report r) => [[low r.best,high r.best]]
  | _ => []

def reports (hs : List Notice) := hs.reverse.flatMap reportOf

def publishing : DenseDriver.Mode → List Words
  | .publish r _ => [[low r.best,high r.best]]
  | _ => []

theorem node {c : DenseDriver.Cursor} {a : DenseDriver.Choice}
    {x : DenseDriver.Node} (ok : DenseDriver.next c a = some x) :
    reportOf (DenseMix.publicSignal (x.run concrete).notice) = publishing c.mode := by
  cases c with
  | mk tick sid mode =>
    unfold DenseDriver.next at ok
    cases mode <;> cases a <;> dsimp only at ok <;> try contradiction
    · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,eq⟩ := ok
      cases eq
      rfl
    · obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [DenseDriver.worker_step]
      have hide (w : DenseDispatch.Public) :
          reportOf (DenseMix.publicSignal (.worker w)) = [] := by
        cases w <;> rfl
      exact hide z.visible
    · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,eq⟩ := ok
      cases eq
      rfl
    · cases ok
      rfl
    · cases ok
      rfl

variable {q t : DenseWorkers.State} {f : Frame}

def rest (q : DenseWorkers.State) := q.rest.map fun a => limbs a.key

theorem pop {o : Observation} (run : DenseWorkers.advance q o = some t) :
    publishing (DenseControl.view q).mode ++ rest t = rest q := by
  unfold DenseWorkers.advance at run
  split at run <;> try contradiction
  rename_i a tail left
  split at run <;> try contradiction
  · rename_i k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at run
    obtain ⟨_,_,eq⟩ := run
    cases eq
    rw [DenseControl.view,st]
    rfl
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at run
    obtain ⟨_,_,eq⟩ := run
    cases op <;> cases eq <;> rw [DenseControl.view,st,left] <;> simp [publishing,rest,left]
  · rename_i pool k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at run
    obtain ⟨_,_,eq⟩ := run
    cases eq
    rw [DenseControl.view,st,left]
    simp [publishing,rest,left]
  · rename_i k ws st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at run
    obtain ⟨_,_,eq⟩ := run
    cases eq
    rw [DenseControl.view,st,left]
    simp [publishing,rest,left]
  · rename_i k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at run
    obtain ⟨_,_,eq⟩ := run
    cases eq
    obtain ⟨lo,hi⟩ := DenseDispatch.split_nonce a.key.lo a.key.hi
    simp only [DenseControl.view,st,left,publishing,DenseControl.report,
      DenseWinners.winner,lo,hi,rest,List.map_cons,limbs,List.singleton_append]

def ReportsOK (js : List Job) (f : Frame) (q : DenseWorkers.State) :=
  reports f.history ++ rest q = js.map fun a => limbs a.key

theorem maintain {r : DenseMixTrace.Row} {a : Instruction m}
    (good : ∀ y ∈ js, DenseControl.Authorized y)
    (held : Holds js q) (cur : f.cursor = DenseControl.view q)
    (inv : ReportsOK js f q) (cmd : DenseMixTrace.requests js a r)
    (run : (DenseMixTrace.events r).foldlM DenseWorkers.advance q = some t) :
    ReportsOK js (DenseMix.advance f a concrete).value t := by
  cases a <;> cases r <;> simp only [DenseMixTrace.requests] at cmd
  · cases Option.some.inj run
    simp only [ReportsOK,DenseMix.advance,DenseJournal.nextCall,DenseJournal.fixed,
      DenseMix.regular,reports,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,reportOf,List.append_nil]
    exact inv
  · rename_i act o
    simp only [DenseMixTrace.events,List.foldlM_cons,List.foldlM_nil,Bind.bind,
      Option.bind_eq_some_iff] at run
    obtain ⟨_,oneStep,eq⟩ := run
    cases eq
    obtain ⟨_,x,er,ready,_,_,_⟩ := DenseControl.transition good held oneStep
    have jump := DenseControl.step (ctl := fun _ => some act) (pre := [])
      (cmd.trans er) ready 0
    have stop : ∀ y h, DenseDriver.run concrete (fun _ => some act) 0 y h =
        ({state := y,reason := .fuel} : DenseDriver.Result) := by
      intros
      rw [DenseDriver.run]
    have shown := node ready
    have step :
        reports (DenseMix.advance f (.worker act : Instruction m) concrete).value.history =
          reports f.history ++ publishing (DenseControl.view q).mode := by
      simp only [DenseMix.advance,DenseJournal.nextCall,DenseJournal.fixed,DenseMix.worker,
        cur,DenseSegment.step,jump,stop,DenseDriver.prepend,List.map_cons,List.map_nil,
        List.singleton_append,reports,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,shown]
    rw [ReportsOK,step,List.append_assoc,pop oneStep]
    exact inv

/-- This invariant holds also on a fuel-truncated run. -/
theorem prefixes (good : ∀ y ∈ js, DenseControl.Authorized y)
    (join : DenseMix.atJoin (DenseControl.view t) = true)
    (held : Holds js q) (cur : f.cursor = DenseControl.view q) (live : f.live = true)
    (inv : ReportsOK js f q)
    (run : (rows.flatMap DenseMixTrace.events).foldlM DenseWorkers.advance q = some t)
    (fit : DenseMixTrace.posted p js rows f) (k : Nat) :
    let y := (DenseMix.run p k f concrete).value
    ∃ z, Holds js z ∧ y.cursor = DenseControl.view z ∧ ReportsOK js y z := by
  induction rows generalizing q f k with
  | nil =>
    cases Option.some.inj run
    rw [DenseMixStop.stopped p k f (by rw [cur,join])]
    exact ⟨_,held,cur,inv⟩
  | cons r rs ih =>
    cases k with
    | zero =>
      rw [DenseMix.run]
      exact ⟨_,held,cur,inv⟩
    | succ k =>
      rw [DenseMix.run]
      split
      · obtain ⟨cmd,post⟩ := fit
        simp only [List.flatMap_cons,List.foldlM_append,Bind.bind,
          Option.bind_eq_some_iff] at run
        obtain ⟨w,step,tail⟩ := run
        obtain ⟨state,alive,_⟩ := DenseMixTrace.single good held cur live cmd step
        exact ih ((DenseWorkers.run step).jobs js held) state alive
          (maintain good held cur inv cmd step) tail post k
      · exact ⟨_,held,cur,inv⟩

theorem returned (cut : DenseMixCut.Fifth js rows j)
    (fit : DenseMixTrace.posted p js rows DenseMix.boot) (k : Nat)
    (sid : (DenseMix.run p k DenseMix.boot concrete).value.cursor.sid = 4) :
    reports (DenseMix.run p k DenseMix.boot concrete).value.history = paid js := by
  obtain ⟨z,run⟩ := cut.prefixRun
  obtain ⟨_,_,view⟩ := DenseMixCut.state cut.front run
  have join : DenseMix.atJoin (DenseControl.view z) = true := by
    rw [view,DenseMix.atJoin]
    rfl
  have init : DenseMix.boot.cursor = DenseControl.view ({rest := js} : DenseWorkers.State) := by
    rw [DenseMix.boot,DenseControl.view]
    rfl
  have zero : ReportsOK js DenseMix.boot ({rest := js} : DenseWorkers.State) := by
    rw [ReportsOK,DenseMix.boot]
    rfl
  obtain ⟨w,held,atState,inv⟩ := prefixes cut.good join (by rfl) init
    (by rw [DenseMix.boot]) zero run fit k
  rw [atState,DenseControl.view] at sid
  change w.sid = 4 at sid
  have left : w.rest = js.drop 4 := by rw [← sid]; exact held
  rw [ReportsOK,rest,left] at inv
  have splitJobs : (js.map fun a => limbs a.key) =
      paid js ++ ((js.drop 4).map fun a => limbs a.key) := by
    rw [paid,← List.map_append,List.take_append_drop]
  exact List.append_cancel_right (inv.trans splitJobs)

/-- Retain chronological notices through a specified report, inclusive. -/
def through : Nat → List Notice → List Notice
  | 0,_ => []
  | _+1,[] => []
  | k+1,x::xs => x :: through (k+1 - (reportOf x).length) xs

theorem through_append (xs ys : List Notice) (k : Nat)
    (enough : k ≤ (xs.flatMap reportOf).length) :
    through k (xs ++ ys) = through k xs := by
  induction xs generalizing k with
  | nil =>
    have z : k = 0 := by simpa using enough
    simp only [z,through]
  | cons x xs ih =>
    cases k with
    | zero => simp only [through]
    | succ k =>
      rw [List.flatMap_cons,List.length_append] at enough
      have le : k+1 - (reportOf x).length ≤ (xs.flatMap reportOf).length := by omega
      simp only [List.cons_append,through,ih _ le]

/-- Public inputs through the third report. In particular no fourth
probe, outside reply or fifth job can affect this projection. -/
def earlier (hs : List Notice) := (through 3 hs.reverse).reverse

theorem grows (f : Frame) (a : Instruction m) :
    ∃ more, (DenseMix.advance f a concrete).value.history = more ++ f.history := by
  cases a with
  | regular k _ =>
    refine ⟨[.regular k (DenseJournal.read k concrete).value],?_⟩
    simp only [DenseMix.advance,DenseJournal.nextCall,DenseJournal.fixed,DenseMix.regular,
      List.singleton_append]
  | worker a =>
    refine ⟨(DenseSegment.step f.cursor (some a) concrete).value.signals.map
      DenseMix.publicSignal,?_⟩
    simp only [DenseMix.advance,DenseJournal.nextCall,DenseJournal.fixed,DenseMix.worker]
  | stop =>
    rw [DenseMix.advance,DenseJournal.fixed]
    exact ⟨[],rfl⟩

theorem extension (p : Policy m) (f : Frame) (k n : Nat) (le : k ≤ n) :
    ∃ more, (DenseMix.run p n f concrete).value.history =
      more ++ (DenseMix.run p k f concrete).value.history := by
  induction n generalizing f k with
  | zero =>
    have z : k = 0 := by omega
    subst k
    exact ⟨[],rfl⟩
  | succ n ih =>
    cases k with
    | zero =>
      simp only [DenseMix.run]
      split
      · obtain ⟨as,first⟩ := grows f (p f.history)
        obtain ⟨bs,tail⟩ := ih (DenseMix.advance f (p f.history) concrete).value 0
          (Nat.zero_le _)
        simp only [DenseMix.run,DenseJournal.fixed] at tail
        refine ⟨bs ++ as,?_⟩
        simp only [DenseJournal.nextCall,DenseJournal.fixed,tail,first,List.append_assoc]
      · exact ⟨[],rfl⟩
    | succ k =>
      cases go : DenseMix.proceed f with
      | false =>
        refine ⟨[],?_⟩
        simp only [DenseMix.run,go,Bool.false_eq_true,↓reduceIte,List.nil_append]
      | true =>
        simp only [DenseMix.run,go,↓reduceIte,DenseJournal.nextCall]
        exact ih _ k (Nat.le_of_succ_le_succ le)

structure Prior where
  gkr : Words
  quadratic : Words
  cap : Words

abbrev Source := List Notice → Prior

/-- Each argument is an earlier message in its own right. No nonce
from a worker job after lookup is part of these messages. -/
def Prior.Read (a : Prior) (xs : Words) : Prop :=
  a.gkr = xs.take 9294 ∧ a.quadratic = chunk xs 9296 18 ∧ a.cap = chunk xs 9316 128

def body (a : Prior) (rs : List Words) : Words :=
  ((((a.gkr ++ rs[1]?.getD []) ++ a.quadratic) ++ rs[2]?.getD []) ++ a.cap) ++
    rs[3]?.getD []

/-- A legal sender can retain arbitrary fixed private state. It sees
the public transcript through report three and the three full digests.
The last argument is the outside digest, never a query digest. -/
abbrev Sender := List Notice → Words → Words → Words → Elem

def send (b : Sender) (hs : List Notice) (ds : List Words) : Words :=
  Ext.toList (b hs (ds[1]?.getD []) (ds[2]?.getD []) (ds[3]?.getD []))

def physical (job : Masks.Job) : Sender := fun _ batch fold out =>
  DenseOutside.value (DenseMixing.mix job (DenseWhir.field batch))
    (DenseWhir.field fold) ⟨out.toArray⟩

def packet (jobs : Masks.Jobs) (v : View) (e ref : Words)
    (src : Source) (b : Sender) (hs : List Notice) : Post :=
  let old := earlier hs
  prepare jobs v e ref (body (src old) ((reports hs).take 4)) (send b old) hs

def select (jobs : Masks.Jobs) (v : View) (e ref : Words)
    (src : Source) (b : Sender) : DenseMixChoice.Select :=
  fun hs => (packet jobs v e ref src b hs).offer

theorem six (b : Sender) (hs : List Notice) (ds : List Words) :
    (send b hs ds).length = 6 := List.length_ofFn

theorem physical_eq (job : Masks.Job) (hs : List Notice) (d a x : Seed) :
    physical job hs (List.ofFn d) (List.ofFn a) (List.ofFn x) =
      DenseOutside.value (DenseMixing.mix job (gamma d)) (gamma a) x := by
  have eq : (⟨(List.ofFn x).toArray⟩ : Seed).get = x.get := GkrReads.seed_get _
  simp only [physical,DenseOutside.value,gamma,eq]

theorem physical_good (job : Masks.Job) (hs : List Notice) (ds : List Words) :
    (send (physical job) hs ds).all canonical = true := by
  unfold send physical
  exact DenseParabola.limbs _ (DenseBoundary.valid _ _ _)

theorem reconstruct (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    {a : Prior} (r : a.Read tape) : body a (paid js) = tape.take 9446 := by
  obtain ⟨l,k,i,_⟩ := slots h plan
  rw [body,r.1,r.2.1,r.2.2,l,k,i]
  simp only [Option.getD_some]
  rw [DenseQueryForecast.splice]
  change (((tape.take 9296 ++ chunk tape 9296 18) ++ chunk tape 9314 2) ++
    chunk tape 9316 128) ++ chunk tape 9444 2 = _
  rw [DenseQueryForecast.splice]
  change ((tape.take 9314 ++ chunk tape 9314 2) ++ chunk tape 9316 128) ++
    chunk tape 9444 2 = _
  rw [DenseQueryForecast.splice]
  change (tape.take 9316 ++ chunk tape 9316 128) ++ chunk tape 9444 2 = _
  rw [DenseQueryForecast.splice]
  exact DenseQueryForecast.splice tape 9444 2

def received (s : Session) (b : Sender) (old : List Notice) :=
  Ext.toList (b old (List.ofFn s.batchSeed) (List.ofFn s.foldSeed) s.opening.outside)

theorem answered (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (b : Sender) (old : List Notice) :
    send b old (full js) = received s b old := by
  obtain ⟨_,_,_,a,c,d⟩ := slots h plan
  rw [send,a,c,d]
  rfl

def atTime (p : Policy m) (n : Nat) := (DenseMix.run p n DenseMix.boot concrete).value

def past (p : Policy m) (n : Nat) := earlier (atTime p n).history

theorem frozen (cut : DenseMixCut.Fifth js rows j)
    (fit : DenseMixTrace.posted p js rows DenseMix.boot) (fuel : rows.length ≤ n)
    {k : Nat} (lt : k < rows.length) (launch : Launch p js j (atTime p k)) :
    past p k = past p n := by
  have paidAt := returned cut fit k launch.2.1
  have long : 4 < js.length := (List.getElem?_eq_some_iff.mp cut.front.pos).choose
  have enough : 3 ≤ ((atTime p k).history.reverse.flatMap reportOf).length := by
    change 3 ≤ (reports (DenseMix.run p k DenseMix.boot concrete).value.history).length
    rw [paidAt,paid,List.length_map,List.length_take]
    omega
  unfold atTime at enough
  obtain ⟨more,eq⟩ := extension p DenseMix.boot k n (lt.le.trans fuel)
  rw [past,past,earlier,earlier,atTime,atTime,eq,List.reverse_append,
    through_append _ _ _ enough]

theorem packet_eq (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (jobs : Masks.Jobs)
    (src : Source) (b : Sender) {hs : List Notice}
    (prev : (src (earlier hs)).Read tape)
    (sent : received s b (earlier hs) = s.opening.data)
    (seen : replies hs = full js) (done : reports hs = paid js) :
    packet jobs v e ref src b hs = snapshot jobs v e tape := by
  have small : (paid js).length ≤ 4 := by
    rw [paid,List.length_map,List.length_take]
    exact Nat.min_le_left _ _
  simp only [packet,done,List.take_of_length_le small,reconstruct h plan prev]
  exact DenseQueryForecast.from_replies h plan jobs (send b (earlier hs))
    ((answered h plan b _).trans sent) seen

/-- Link the value message to the consumed action frame. -/
theorem action {x y : DenseWhir.State} {xs : Words} {k : Nat} {r : Bool}
    (com : DenseWhir.commit x k r = some (xs,y)) :
    x.c.actions.take (11+k) = GkrDigestSteps.commit x.c.prior (x.seed.get,xs) := by
  have len := (DenseWhir.commit_words com).2.1
  simp only [DenseWhir.commit,guard,pure,Bind.bind,Option.bind_eq_some_iff] at com
  obtain ⟨_,_,_,absorb,out⟩ := com
  simp only [Option.some.injEq,Prod.mk.injEq] at out
  have width : (GkrDigestSteps.commit x.c.prior (x.seed.get,xs)).length = 11+k := by
    simp [GkrDigestSteps.commit,len]
    omega
  rw [← width,← out.1]
  simp only [DenseGkr.Cursor.absorb] at absorb
  split at absorb
  · rename_i test
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).1
  · contradiction

/-- The two earlier openings are checked as independent action
frames. The headers carry prior read counts 52 and 54. -/
def earlierFrame (prior count : Nat) (key xs : Words) : Words :=
  ([0,BitVec.ofNat 32 prior,BitVec.ofNat 32 count] ++ key) ++ xs

theorem action_words {x y : DenseWhir.State} {xs : Words} {k : Nat} {r : Bool}
    (com : DenseWhir.commit x k r = some (xs,y)) :
    x.c.actions.take (11+k) = earlierFrame x.c.prior k (List.ofFn x.seed) xs := by
  rw [action com,GkrDigestSteps.commit,earlierFrame]
  simp only [(DenseWhir.commit_words com).2.1,List.append_assoc]

theorem prior_actions (h : Verified v e ref tape calls reads actions u s) :
    s.f.s.c.actions.take 29 = earlierFrame 52 18 (List.ofFn s.batchSeed) s.words ∧
    s.next.s.c.actions.take 139 =
      earlierFrame 54 128 (List.ofFn s.foldSeed) s.opening.cap := by
  obtain ⟨_,_,com,_,_⟩ := h.draw.replay
  have count : DenseFrameIndex.Index s.f.s 2 9296 52 :=
    DenseFrameIndex.gate
      (show DenseFrameIndex.Index (DenseBatch.before v e s.lo s.hi s.gkr) 1 9294 50 from
        ⟨rfl,h.batch.pos,h.batch.prior⟩) h.batch.read
  have afterFold : s.next.s.c.prior = 54 := (DenseFrameIndex.fold count h.fold).2.2
  have key := (DensePrefixFold.folded h).2.2.1.trans (DensePrefixFold.folded h).2.1.symm
  constructor
  · have eq := action_words com
    rw [h.batch.result,h.batch.state.2] at eq
    exact eq
  · have eq := action_words h.receipt.header
    rw [key,afterFold] at eq
    exact eq

/-- The GKR handoff and the two earlier public action receipts
suffice for the recorded source. No later tape extent is compared. -/
theorem from_actions (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (a : Prior)
    (head : a.gkr = tape.take 9294)
    (quadratic : s.f.s.c.actions.take 29 =
      earlierFrame 52 18 ((full js)[1]?.getD []) a.quadratic)
    (cap : s.next.s.c.actions.take 139 =
      earlierFrame 54 128 ((full js)[2]?.getD []) a.cap) :
    a.Read tape := by
  obtain ⟨_,_,_,b,f,_⟩ := slots h plan
  rw [b,Option.getD_some] at quadratic
  rw [f,Option.getD_some] at cap
  obtain ⟨q,c⟩ := prior_actions h
  have eq1 := quadratic.symm.trans q
  have eq2 := cap.symm.trans c
  unfold earlierFrame at eq1 eq2
  exact ⟨head,(List.append_cancel_left eq1).trans (DensePrefixFold.folded h).1,
    (List.append_cancel_left eq2).trans (DensePrefixQuery.before h).1⟩

def frame (digestWords data : Words) : Words :=
  ([0,56,6] ++ digestWords) ++ data

theorem observed (h : Verified v e ref tape calls reads actions u s) :
    s.opening.v.c.pos = 9446 ∧ s.opening.v.c.prior = 56 ∧
    s.opening.v.c.actions.take 17 = frame s.opening.outside s.opening.data ∧
    s.opening.s.c.actions = s.opening.v.c.actions.drop 17 ∧
    DenseFrameIndex.Index s.opening.s 4 9452 56 ∧
    DenseBoundary.remaining s.next [gamma s.foldSeed] s.opening.cap
      s.opening.outside s.opening.data s.opening.s = some s.post := by
  obtain ⟨_,size,_,_,_,pos,prior,_,next,_⟩ := DenseWhir.commit_words h.receipt.value
  have idx := DenseFrameIndex.before h
  have pr := prior.symm.trans idx.2.2
  have atPos := idx.2.1
  have data := action h.receipt.value
  obtain ⟨words,key,_⟩ :=
    DensePrefixRead.draw (DensePrefixRead.frame (DensePrefixFold.folded h).2.2
      h.receipt.header).2 h.receipt.outside
  have read : DenseBoundary.read s.next.s =
      some (s.opening.cap,s.opening.outside,s.opening.data,s.opening.s) := by
    simp only [DenseBoundary.read,h.receipt.header,h.receipt.outside,h.receipt.value,
      pure,Bind.bind,Option.bind_some]
  refine ⟨by omega,pr,?_,next,idx,
    (DenseBoundary.query_boundary s.next [gamma s.foldSeed] read).symm.trans h.update⟩
  change s.opening.v.c.actions.take (11+6) = _
  rw [data,pr,key,words,GkrDigestSteps.commit,frame]
  simp only [size,List.append_assoc]; rfl

/-- A compared public action contains an injective copy of the
message independent of the chaining operation. -/
theorem frame_payload {d z a : Words} (eq : frame d z = frame d a) : z = a := by
  unfold frame at eq
  exact List.append_cancel_left eq

theorem online (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (cut : DenseMixCut.Fifth js rows j) (fit : DenseMixTrace.posted p js rows DenseMix.boot)
    (fuel : rows.length ≤ n) (jobs : Masks.Jobs) (src : Source) (b : Sender)
    (prev : (src (past p n)).Read tape)
    (sent : received s b (past p n) = s.opening.data) :
    Online jobs v e tape js j p rows.length n (packet jobs v e ref src b) := by
  have posted := DenseQueryForecast.online h plan cut fit fuel jobs (send b (past p n))
    ((answered h plan b _).trans sent)
  obtain ⟨⟨k,lt,launch,_,_⟩,done,linked,root,values⟩ := posted
  have same := frozen cut fit fuel lt (k := k) launch
  have before : packet jobs v e ref src b (atTime p k).history = snapshot jobs v e tape :=
    packet_eq h plan jobs src b (by change (src (past p k)).Read tape; rw [same]; exact prev)
      (by change received s b (past p k) = _; rw [same]; exact sent)
      launch.2.2.2.1 (returned cut fit k launch.2.1)
  have sid : (atTime p n).cursor.sid = 4 := by
    rw [atTime,(DenseMixCut.align cut fit fuel).1]
  have after : packet jobs v e ref src b (atTime p n).history = snapshot jobs v e tape :=
    packet_eq h plan jobs src b prev sent (DenseQueryForecast.timeline cut fit fuel).1
      (returned cut fit n sid)
  have key := (DenseWorkerOffer.lookup h plan cut.front).1
  have spec : (snapshot jobs v e tape).spec = DenseDispatch.input j := by
    rw [DenseDispatch.input,(DenseWinners.passing plan cut.front.pos).2.2,key,
      DenseFrameSlot.item,snapshot,Post.spec,DenseFramePath.pre]
  have choose : p (atTime p k).history =
      .worker (.launch (packet jobs v e ref src b (atTime p k).history).spec) := by
    rw [before,spec]
    exact launch.2.2.2.2
  rw [done] at linked root values
  unfold atTime at after
  refine ⟨⟨k,lt,launch,before,choose⟩,after,?_,?_,?_⟩
  · rw [after]; exact linked
  · rw [after]; exact root
  · rw [after]; exact values

theorem matched {src : Source} {b : Sender}
    (onlineNow : Online jobs v e tape js j p rows.length n (packet jobs v e ref src b)) :
    DenseMixChoice.matchesPre
      (DenseMixChoice.proposed p (select jobs v e ref src b) n) jobs v e tape := by
  obtain ⟨_,eq,_⟩ := onlineNow
  change DenseMixChoice.matchesPre
    (packet jobs v e ref src b (DenseMix.run p n DenseMix.boot concrete).value.history).offer
      jobs v e tape
  rw [eq]
  simp only [DenseMixChoice.matchesPre,snapshot,List.take_take,Nat.min_self,and_self]

/-- Implementation of the public launch rule. All other instructions
remain under the original policy. -/
def route (p : Policy m) (choose : List Notice → Post) : Policy m := fun hs =>
  match p hs with
  | .worker (.launch c) =>
      if (replies hs).length = 4 then .worker (.launch (choose hs).spec)
      else .worker (.launch c)
  | a => a

theorem routed {hs : List Notice} {c : DenseDriver.Spec} {choose : List Notice → Post}
    (len : (replies hs).length = 4)
    (cmd : route p choose hs = .worker (.launch c)) :
    (choose hs).spec = c := by
  cases step : p hs with
  | regular => simp [route,step] at cmd
  | stop => simp [route,step] at cmd
  | worker a =>
    cases a <;> simp [route,step,len] at cmd
    exact cmd

/-- Exact residual at the chaining interface. The two inputs have
the same public outside digest. No injectivity hypothesis is used. -/
def Disagreement (s : Session) (xs : Words) :=
  xs.length = 6 ∧ s.opening.data.length = 6 ∧ xs ≠ s.opening.data ∧
    (Blake.hashes.chain ⟨s.opening.outside.toArray⟩ xs).get =
    (Blake.hashes.chain ⟨s.opening.outside.toArray⟩ s.opening.data).get

theorem spec_get (a b : Post) (eq : a.spec = b.spec) : a.seed.get = b.seed.get := by
  have h := congrArg (fun c : DenseDriver.Spec => c.seed.get) eq
  exact (GkrReads.seed_get a.seed.get).symm.trans (h.trans (GkrReads.seed_get b.seed.get))

theorem posted_chain (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (cut : DenseMixCut.Fifth js rows j) (fuel : rows.length ≤ n)
    (jobs : Masks.Jobs) (src : Source) (b : Sender) (base : Policy m)
    (fit : DenseMixTrace.posted (route base (packet jobs v e ref src b))
      js rows DenseMix.boot) :
    let q := route base (packet jobs v e ref src b)
    let a := received s b (past q n)
    a = s.opening.data ∨ Disagreement s a := by
  intro q a
  obtain ⟨_,k,lt,launch⟩ := DenseQueryForecast.timeline cut fit fuel
  have eq := frozen cut fit fuel lt (k := k) launch
  have seen : replies (atTime q k).history = full js := launch.2.2.2.1
  have long : 4 < js.length := (List.getElem?_eq_some_iff.mp cut.front.pos).choose
  have len : (replies (atTime q k).history).length = 4 := by
    rw [seen,full,List.length_map,List.length_take,Nat.min_eq_left long.le]
  have spec := routed (p := base) (choose := packet jobs v e ref src b) len launch.2.2.2.2
  have key := (DenseWorkerOffer.lookup h plan cut.front).1
  have actual : (snapshot jobs v e tape).spec = DenseDispatch.input j := by
    rw [DenseDispatch.input,(DenseWinners.passing plan cut.front.pos).2.2,key,
      DenseFrameSlot.item,snapshot,Post.spec,DenseFramePath.pre]
  have equality := spec_get _ _ (spec.trans actual.symm)
  have used : send b (earlier (atTime q k).history) (full js) = a :=
    (answered h plan b _).trans (congrArg (received s b) eq)
  have sixWords : a.length = 6 := List.length_ofFn
  have ds : (replies (atTime q k).history).take 4 = full js := by
    rw [List.take_of_length_le len.le,seen]
  have fourth : (full js)[3]? = some s.opening.outside := DenseQueryForecast.fourth h plan
  by_cases same : a = s.opening.data
  · exact .inl same
  refine .inr ⟨sixWords,(DenseWhir.commit_words h.receipt.value).2.1,same,?_⟩
  simp only [packet,prepare,ds,fourth,Option.getD_some,used,List.take_of_length_le sixWords.le,
    DenseQueryForecast.assemble,snapshot,DenseQueryForecast.outside_seed h] at equality
  exact equality

/-- Recorded controller. If a transported action is available the
second branch is excluded by direct byte equality (see action_match). -/
theorem recorded (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    {ts : List Nat} {os : List Observation} {ds : DenseDrawOrder.Advances}
    {tail : List DenseMixTrace.Row} (bound : DenseDrawProof.Bound js ts os ds rows tail j)
    (fuel : DenseDrawReceipt.tick ts 8 + 24 ≤ n)
    (jobs : Masks.Jobs) (src : Source) (b : Sender) (base : Policy m)
    (fit : DenseMixTrace.posted (route base (packet jobs v e ref src b)) js rows DenseMix.boot)
    (prev : (src (past (route base (packet jobs v e ref src b)) n)).Read tape) :
    let q := route base (packet jobs v e ref src b)
    Online jobs v e tape js j q rows.length n (packet jobs v e ref src b) ∨
      Disagreement s (received s b (past q n)) := by
  have cap := bound.mixedTime.trans_le fuel
  rcases posted_chain h plan bound.fifth cap jobs src b base fit with same | bad
  · exact .inl (online h plan bound.fifth fit cap jobs src b prev same)
  · exact .inr bad

/-- The recorded receipt retains all the original comparison alternatives.
No charge is assigned here to a disagreement or a cached visit. -/
theorem classified (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (cut : DenseMixCut.Fifth js rows j) (fuel : rows.length ≤ n)
    (jobs : Masks.Jobs) (src : Source) (b : Sender) (base : Policy m)
    (fit : DenseMixTrace.posted (route base (packet jobs v e ref src b)) js rows DenseMix.boot)
    (prev : (src (past (route base (packet jobs v e ref src b)) n)).Read tape)
    (clear : DenseKeptTransfer.clears s jobs) :
    let q := route base (packet jobs v e ref src b)
    Disagreement s (received s b (past q n)) ∨
    v.init ≠ DenseBaseError.capOf jobs ∨
    DenseBaseError.conflict jobs s.next (gamma s.foldSeed) s.opening ∨
    DenseDomain.restrict m concrete ∈ DenseWorkerCharge.losses m
      (DenseMixChoice.submit q (select jobs v e ref src b) n) := by
  rcases posted_chain h plan cut fuel jobs src b base fit with same | bad
  · exact .inr (DenseMixReceipt.classified h plan clear cut fit fuel
      (matched (rows := rows) (online h plan cut fit fuel jobs src b prev same)))
  · exact .inl bad

/-- The exact serialized value for the actual job and three digests. -/
def data (job : Masks.Job) (d a x : Seed) : Words :=
  Ext.toList (DenseOutside.value (DenseMixing.mix job (gamma d)) (gamma a) x)

def nonce (i : Nat) : Words := [low i,high i]

def encode (a : Prior) (i k l : Nat) (xs : Words) : Words :=
  (((((a.gkr ++ nonce i) ++ a.quadratic) ++ nonce k) ++ a.cap) ++ nonce l) ++ xs

/-- Only the inputs of the earlier stages are needed here. In particular
the intermediate cap has no dependence on the outside nonce or digest. -/
def messages (job : Masks.Job) (v : View) (e : Words) (z : Layer)
    (i : Nat) (d a : Seed) (H : DenseDispatch.Oracle) : Prior :=
  let t := DenseMixing.mix job (gamma d)
  ⟨(DenseLaunch.gkr job v e H).value.sent,
    DenseProposal.packet t (DenseOpening.resume v e z DenseProposal.blank i d),
    DenseQueryCall.cap t a H⟩

/-- Factor the actual output on every table where the pre-query
launch test succeeds. No query contest is run in this theorem. -/
theorem emitted {job : Masks.Job} {H : DenseDispatch.Oracle} {seed : Seed}
    (hit : DenseQueryCall.launch job (DenseOutside.run job v e H).value = some seed) :
    ∃ z i d k a l x,
      (DenseLaunch.gkr job v e H).value.status = .ready z ∧
      answer (DenseJournal.search ⟨z.seed,11⟩ H).value = some (i,d) ∧
      answer (DenseJournal.search (DenseProposal.work
        (DenseOpening.resume v e z DenseProposal.blank i d)
        (messages job v e z i d a H).quadratic) H).value = some (k,a) ∧
      answer (DenseQueryCall.outside (DenseMixing.mix job (gamma d)) a H).value = some (l,x) ∧
      DenseSignal.read z (DenseOutside.run job v e H).value = some ⟨z,i,d,k,a,l,x⟩ ∧
      (DenseOutside.run job v e H).value.words =
        encode (messages job v e z i d a H) i k l (data job d a x) ∧
      Blake.hashes.chain x (data job d a x) = seed := by
  obtain ⟨z,i,d,k,a,l,x,ready,first,second,third,eq⟩ := DenseBacktrack.launch hit
  have bs : (DenseProposal.produce job v e H).value.batch.bind answer = some (i,d) := by
    rw [DenseProposal.issued ready first]
    exact first
  have fs : (DenseProposal.produce job v e H).value.fold.bind answer = some (k,a) := by
    rw [DenseProposal.issued ready first]
    exact second
  refine ⟨z,i,d,k,a,l,x,ready,first,second,third,
    DenseSignal.retained bs fs third z,?_,eq⟩
  have sent := DenseOutside.issued bs fs
  rw [sent,DenseProposal.issued ready first]
  have returnedFold : answer (DenseJournal.search (DenseProposal.work
      (DenseOpening.resume v e z DenseProposal.blank i d)
      (DenseProposal.packet (DenseMixing.mix job (gamma d))
        (DenseOpening.resume v e z DenseProposal.blank i d))) H).value = some (k,a) := second
  unfold DenseQueryCall.outside DenseQueryCall.cap at third
  simp only [DenseProposal.sent,returnedFold,DenseProposal.appendNonce,DenseOutside.suffix,
    third,messages,encode,DenseQueryCall.cap,data,nonce,List.append_assoc,
    List.cons_append,List.nil_append]

theorem prior_stable {job : Masks.Job} {H G : DenseDispatch.Oracle}
    (room : (DenseLookup.header v e).length ≤ m+10) (leaf : 192 ≤ m+10)
    (agree : DenseExposure.Same H G
      (DenseExposure.seen (DenseOutside.run job v e H).log)) :
    DenseOutside.run job v e G = DenseOutside.run job v e H :=
  (DenseJournal.agrees (DenseOutside.checked job room leaf) H G).mpr agree

def Sized (a : Prior) : Prop :=
  a.gkr.length = 9294 ∧ a.quadratic.length = 18 ∧ a.cap.length = 128

theorem pieces (a : Prior) (size : Sized a) (i k l : Nat)
    (xs ys : Words) (sixWords : xs.length = 6) :
    let w := encode a i k l xs ++ ys
    a.Read w ∧ chunk w 9294 2 = nonce i ∧ chunk w 9314 2 = nonce k ∧
    chunk w 9444 2 = nonce l ∧ chunk w 9446 6 = xs := by
  intro w
  let b := a.gkr ++ nonce i
  let c := b ++ a.quadratic
  let d := c ++ nonce k
  let f := d ++ a.cap
  let g := f ++ nonce l
  have width (n : Nat) : (nonce n).length = 2 := rfl
  have lb : b.length = 9296 := by
    unfold b
    rw [List.length_append,size.1,width]
  have lc : c.length = 9314 := by
    unfold c
    rw [List.length_append,lb,size.2.1]
  have ld : d.length = 9316 := by
    unfold d
    rw [List.length_append,lc,width]
  have lf : f.length = 9444 := by
    unfold f
    rw [List.length_append,ld,size.2.2]
  have lg : g.length = 9446 := by
    unfold g
    rw [List.length_append,lf,width]
  have xs0 : w = g ++ (xs ++ ys) := List.append_assoc g xs ys
  have xs1 : w = f ++ (nonce l ++ xs ++ ys) := by
    rw [xs0]
    unfold g
    simp only [List.append_assoc]
  have xs2 : w = d ++ (a.cap ++ nonce l ++ xs ++ ys) := by
    rw [xs1]
    unfold f
    simp only [List.append_assoc]
  have xs3 : w = c ++ (nonce k ++ a.cap ++ nonce l ++ xs ++ ys) := by
    rw [xs2]
    unfold d
    simp only [List.append_assoc]
  have xs4 : w = b ++ (a.quadratic ++ nonce k ++ a.cap ++ nonce l ++ xs ++ ys) := by
    rw [xs3]
    unfold c
    simp only [List.append_assoc]
  have xs5 : w = a.gkr ++ (nonce i ++ a.quadratic ++ nonce k ++ a.cap ++ nonce l ++ xs ++ ys) := by
    rw [xs4]
    unfold b
    simp only [List.append_assoc]
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [xs5,List.take_left' size.1]
  · rw [chunk,xs4,← lb,List.drop_left]
    simp only [List.append_assoc,List.take_left' size.2.1]
  · rw [chunk,xs2,← ld,List.drop_left]
    simp only [List.append_assoc,List.take_left' size.2.2]
  · rw [chunk,xs5,← size.1,List.drop_left]
    simp only [List.append_assoc,List.take_left' (width i)]
  · rw [chunk,xs3,← lc,List.drop_left]
    simp only [List.append_assoc,List.take_left' (width k)]
  · rw [chunk,xs1,← lf,List.drop_left]
    simp only [List.append_assoc,List.take_left' (width l)]
  · rw [chunk,xs0,← lg,List.drop_left,List.take_left' sixWords]

/-- Deterministic projection of the three work results from the
corresponding earlier openings of the emitted message stream. -/
theorem decoded {a : Prior} {z : Layer} {d r x : Seed} {i k l : Nat}
    (h : Verified v e ref tape calls reads actions u s)
    (size : Sized a) (prev : a.Read tape)
    (bn : chunk tape 9294 2 = nonce i) (fnc : chunk tape 9314 2 = nonce k)
    (oc : chunk tape 9444 2 = nonce l)
    (layer : DensePrefixOnly.recover v e a.gkr = z)
    (bs : d = Statement.workSeed z.seed (low i) (high i))
    (fs : r = Statement.workSeed (Blake.hashes.chain d a.quadratic) (low k) (high k))
    (os : x = Statement.workSeed (Blake.hashes.chain r a.cap) (low l) (high l)) :
    s.batchSeed = d ∧ s.foldSeed = r ∧ s.opening.outside = List.ofFn x := by
  have eq : tape.take 9294 = a.gkr.take 9294 := by
    rw [List.take_of_length_le size.1.le,prev.1]
  have recover := (DensePrefixProject.local_to_prefix v e eq).trans layer
  have b : DensePrefixFold.batch v e tape = d := by
    rw [DensePrefixFold.batch,DensePrefixRead.work,recover,bn,bs]; rfl
  have f : DensePrefixFold.foldKey v e tape = r := by
    rw [DensePrefixFold.foldKey,DensePrefixFold.preFold,DensePrefixRead.absorb,b,
      ← prev.2.1,DensePrefixRead.work,fnc,fs]; rfl
  have o : DensePrefixQuery.outside v e tape = x := by
    rw [DensePrefixQuery.outside,DensePrefixRead.absorb,f,← prev.2.2,
      DensePrefixRead.work,oc,os]; rfl
  exact ⟨(DensePrefixFold.batch_at h).1.trans b,(DensePrefixFold.folded h).2.1.trans f,
    (DensePrefixQuery.before h).2.1.trans (congrArg (fun z : Seed => List.ofFn z) o)⟩

/-- Retain only the GKR message, quadratic and cap from the original
prefix. On a failed earlier return the prefix log is still retained. -/
def retain (xs cap : Words) : Prior :=
  ⟨xs.take 9294,chunk xs 9296 18,cap⟩

def stageCall (job : Masks.Job) (v : View) (e : Words) : DenseJournal.Call Prior :=
  DenseJournal.nextCall (DenseProposal.produce job v e) fun r =>
    match r.batch.bind answer,r.fold.bind answer with
    | some (_,d),some (_,a) =>
      DenseJournal.nextCall (DenseBranches.make (DenseMixing.mix job (gamma d)) (gamma a))
        fun cap => DenseJournal.fixed (retain r.words cap)
    | _,_ => DenseJournal.fixed ⟨[],[],[]⟩

def staged (job : Masks.Job) (v : View) (e : Words) (H : DenseDispatch.Oracle) : Prior :=
  (stageCall job v e H).value

theorem checked (job : Masks.Job)
    (room : (DenseLookup.header v e).length ≤ m+10) (leaf : 192 ≤ m+10) :
    DenseJournal.Checked m (stageCall job v e) := by
  unfold stageCall
  apply DenseJournal.compose (DenseProposal.checked job room)
  intro r
  split
  · exact DenseJournal.compose (DenseBranches.checked _ _ leaf)
      (fun _ => DenseJournal.constant ..)
  · exact DenseJournal.constant ..

/-- The earlier computation is a prefix of the existing journal.
The remaining log is precisely the fourth search, including misses. -/
theorem stage_parts {job : Masks.Job} {H : DenseDispatch.Oracle} {i k : Nat} {d a : Seed}
    (bs : (DenseProposal.produce job v e H).value.batch.bind answer = some (i,d))
    (fs : (DenseProposal.produce job v e H).value.fold.bind answer = some (k,a)) :
    let t := DenseMixing.mix job (gamma d)
    let c := DenseBranches.make t (gamma a) H
    let r := DenseProposal.produce job v e H
    stageCall job v e H = ⟨retain r.value.words c.value,r.log ++ c.log⟩ := by
  simp only [stageCall,DenseJournal.nextCall,DenseJournal.fixed,bs,fs,List.append_nil]

theorem stage_log {job : Masks.Job} {H : DenseDispatch.Oracle} {seed : Seed}
    (hit : DenseQueryCall.launch job (DenseOutside.run job v e H).value = some seed) :
    ∃ d a, (DenseOutside.run job v e H).log =
      (stageCall job v e H).log ++
        (DenseQueryCall.outside (DenseMixing.mix job (gamma d)) a H).log := by
  simp only [DenseQueryCall.launch,Bind.bind,pure] at hit
  obtain ⟨⟨i,d⟩,bs,r⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨k,a⟩,fs,_⟩ := Option.bind_eq_some_iff.mp r
  rw [DenseBacktrack.prior] at bs fs
  refine ⟨d,a,?_⟩
  rw [DenseOutside.issued bs fs,stage_parts bs fs]
  simp only [List.append_assoc,DenseQueryCall.outside,DenseQueryCall.cap]

theorem retained {xs ys : Words} (cap : Words) (i k : Nat) (x : xs.length = 9294)
    (y : ys.length = 18) :
    retain (((xs ++ nonce i) ++ ys) ++ nonce k) cap = ⟨xs,ys,cap⟩ := by
  have size : (xs ++ nonce i).length = 9296 := by
    rw [List.length_append,x]
    rfl
  have head : ((((xs ++ nonce i) ++ ys) ++ nonce k).take 9294) = xs := by
    rw [List.append_assoc,List.append_assoc,List.take_left' x]
  rw [retain,head,chunk,← size,List.append_assoc,List.drop_left,List.take_left' y]

theorem prefix_fields {entry : DenseJournal.Entry DenseProposal.Output}
    {xs ys : Words} {i k : Nat} {d a : Seed} {w r : DenseDriver.Result}
    {l : DensePrior.Log}
    (issued : entry = ⟨⟨DenseProposal.sent xs ys i r,some w,some r⟩,l⟩)
    (first : answer w = some (i,d)) (second : answer r = some (k,a)) :
    entry.value.batch.bind answer = some (i,d) ∧
    entry.value.fold.bind answer = some (k,a) ∧
    entry.value.words = ((xs ++ nonce i) ++ ys) ++ nonce k := by
  subst entry
  refine ⟨first,second,?_⟩
  simp only [DenseProposal.sent,second,DenseProposal.appendNonce,nonce]

theorem staged_eq {job : Masks.Job} {H : DenseDispatch.Oracle} {z : Layer}
    {i k : Nat} {d a : Seed}
    (ready : (DenseLaunch.gkr job v e H).value.status = .ready z)
    (first : answer (DenseJournal.search ⟨z.seed,11⟩ H).value = some (i,d))
    (second : answer (DenseJournal.search (DenseProposal.work
      (DenseOpening.resume v e z DenseProposal.blank i d)
      (messages job v e z i d a H).quadratic) H).value = some (k,a))
    (width : (DenseLaunch.gkr job v e H).value.sent.length = 9294) :
    staged job v e H = messages job v e z i d a H := by
  simp only [messages] at second ⊢
  obtain ⟨bs,fs,sentEq⟩ := prefix_fields (DenseProposal.issued ready first) first second
  simp only [staged,stage_parts bs fs,sentEq,DenseQueryCall.cap]
  exact retained _ i k width (DenseProposal.width _ _)

theorem exact_quadratic (h : Verified v e ref tape calls reads actions u s)
    (jobs : Masks.Jobs) (z : Layer) (i : Nat) (d : Seed)
    (recover : DensePrefixOnly.recover v e tape = z)
    (key : s.batchSeed = d)
    (msg : chunk tape 9296 18 = DenseProposal.packet (DenseMixing.mix (jobs 6) (gamma d))
      (DenseOpening.resume v e z DenseProposal.blank i d)) :
    DenseFirstRound.quadratic s jobs = 0 := by
  rw [← DensePrefixForms.second h jobs (n := 9314) (le_refl _)]
  dsimp only [DensePrefixForms.quadratic]
  rw [DensePrefixCuts.layer v e tape (by decide),recover,
    DensePrefixCuts.previous v e tape (by decide),← (DensePrefixFold.batch_at h).1,key,
    DensePrefixRead.restrict_chunk tape (i := 9296) (n := 18) (le_refl 9314),
    msg,DenseProposal.packet,DenseParabola.generated,DenseMixing.value,DenseQuadratic.honest]
  simp only [DenseOpening.resume,DenseOpening.initial,DenseQuadratic.lines,add_zero,sub_self]

/-- The outside producer, followed by an arbitrary suffix. This is
a theorem about the producer's output type. The reader is applied to
that output, with independent auxiliary streams. -/
theorem producer (jobs : Masks.Jobs) {seed : Seed}
    (top : Masks.TopOK v.tops = true) (wide : (DenseCausal.lead v).length = 138)
    (hit : DenseQueryCall.launch (jobs 6) (DenseOutside.run (jobs 6) v e concrete).value =
      some seed) (ys : Words)
    (h : Verified v e ref ((DenseOutside.run (jobs 6) v e concrete).value.words ++ ys)
      calls reads actions u s) :
    (staged (jobs 6) v e concrete).Read
        ((DenseOutside.run (jobs 6) v e concrete).value.words ++ ys) ∧
    (∀ old, received s (physical (jobs 6)) old = s.opening.data) ∧
    s.opening.s.seed = seed ∧ DenseFirstRound.quadratic s jobs = 0 := by
  obtain ⟨z,i,d,k,a,l,x,ready,bs,fs,os,_,wire,seedEq⟩ := emitted hit
  let pre := messages (jobs 6) v e z i d a concrete
  have start := DenseLaunch.through v e jobs concrete top wide
  rw [DensePassage.Reaches,ready] at start
  have size : Sized pre :=
    ⟨start.1,DenseProposal.width (DenseMixing.mix (jobs 6) (gamma d))
      (DenseOpening.resume v e z DenseProposal.blank i d),
      DenseHandoff.size (DenseMixing.mix (jobs 6) (gamma d)) a⟩
  have seg := pieces pre size i k l (data (jobs 6) d a x) ys List.length_ofFn
  rw [← wire] at seg
  obtain ⟨prev,bn,fnc,oc,val⟩ := seg
  have layer : DensePrefixOnly.recover v e pre.gkr = z :=
    (DenseGenReturn.complete (jobs := jobs) top wide ready).2.2
  have batch := (DenseHarvest.concrete_return (show 11 ≤ 16 by decide) bs).1
  have fold : a = Statement.workSeed (Blake.hashes.chain d pre.quadratic)
      (low k) (high k) :=
    (DenseHarvest.concrete_return (show 7 ≤ 16 by decide) fs).1
  have outside : x = Statement.workSeed (Blake.hashes.chain a pre.cap)
      (low l) (high l) :=
    (DenseHarvest.concrete_return (show 11 ≤ 16 by decide) os).1
  obtain ⟨d1,d2,d3⟩ := decoded h size prev bn fnc oc layer batch fold outside
  have words := (DensePrefixQuery.before h).2.2.1.trans val
  refine ⟨?_,?_,?_,?_⟩
  · rw [staged_eq ready bs fs start.1]
    exact prev
  · intro old
    rw [received,d1,d2,d3,physical_eq,words]; rfl
  · have key := (DensePrefixQuery.before h).2.2.2.1
    have preKey := DenseQueryForecast.outside_seed h
    rw [DenseFramePath.pre,DensePrefixCuts.seed v e _ (le_refl 9452)] at preKey
    rw [key,preKey,d3,words,DenseQueryForecast.rechain,seedEq]
  · have prefixEq : ((DenseOutside.run (jobs 6) v e concrete).value.words ++ ys).take 9294 =
        pre.gkr.take 9294 := by rw [List.take_of_length_le size.1.le,prev.1]
    exact exact_quadratic h jobs z i d
      ((DensePrefixProject.local_to_prefix v e prefixEq).trans layer) d1 prev.2.1.symm

def wire (f : DensePaths.Leaves) (a : DenseContest.Policy) (job : Masks.Job)
    (base : View) (e : Words) :=
  DenseBaseCall.transmitted (DenseBaseCall.run f a job base e concrete).value

def startView (f : DensePaths.Leaves) (base : View) :=
  DenseBaseCall.input base (DenseDepot.build f concrete).value

/-- Obtain the suffix by projection, without requiring query success. -/
theorem tail_exists (f : DensePaths.Leaves) (a : DenseContest.Policy) (job : Masks.Job)
    (base : View) (e ys : Words) {seed : Seed}
    (hit : DenseQueryCall.launch job
      (DenseOutside.run job (startView f base) e concrete).value = some seed) :
    ∃ zs, wire f a job base e ++ ys =
      (DenseOutside.run job (startView f base) e concrete).value.words ++ zs := by
  have cut := (DenseBaseCall.chronology f a job base e concrete).1
  unfold startView at hit
  rw [DenseQueryCall.issued a hit] at cut
  unfold wire DenseBaseCall.transmitted startView
  rw [cut]
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

/-- For a receiver of the actual emitted wire there is no six-word
posting premise and no equality of a 9,452-word tape cut. -/
theorem generated (jobs : Masks.Jobs) (f : DensePaths.Leaves) (a : DenseContest.Policy)
    (base : View) (e ys : Words) {seed : Seed}
    (top : Masks.TopOK base.tops = true)
    (wide : (DenseCausal.lead (startView f base)).length = 138)
    (hit : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (startView f base) e concrete).value = some seed)
    (h : Verified (startView f base) e ref (wire f a (jobs 6) base e ++ ys)
      calls reads actions u s) :
    (staged (jobs 6) (startView f base) e concrete).Read
      (wire f a (jobs 6) base e ++ ys) ∧
    (∀ old, received s (physical (jobs 6)) old = s.opening.data) ∧
    s.opening.s.seed = seed ∧ DenseFirstRound.quadratic s jobs = 0 := by
  obtain ⟨zs,eq⟩ := tail_exists f a (jobs 6) base e ys hit
  rw [eq] at h ⊢
  exact producer (v := startView f base) jobs top wide hit zs h

/-- The six words erase the outside error when compared to the
same physical job. The comparison is not inferred from the cap. -/
theorem zero (h : Verified v e ref tape calls reads actions u s)
    (jobs : Masks.Jobs) {old : List Notice}
    (sent : received s (physical (jobs 6)) old = s.opening.data) :
    DenseFirstRound.outside s jobs = 0 := by
  have out := (DensePrefixQuery.before h).2.1
  rw [received,out,physical_eq] at sent
  rw [DenseFirstRound.outside,DenseAffineBase.discrepancy,DenseShift.err,
    ← sent,out,DenseBalance.back,DenseOutside.correct,DenseMixing.value,
    DenseFirstRound.targetTable,DenseBaseEval.table]
  exact sub_self _

theorem carry (h : Verified v e ref tape calls reads actions u s)
    (jobs : Masks.Jobs) (z : DenseFirstRound.outside s jobs = 0) :
    v.init ≠ DenseBaseError.capOf jobs ∨
    DenseBaseError.conflict jobs s.next (gamma s.foldSeed) s.opening ∨
    (DenseBaseError.agree jobs s.opening ∧
      DenseAffineBase.gap (DenseFirstRound.targetTable s jobs) s.post =
        DenseAffineBase.gap (DenseFirstRound.targetTable s jobs) s.next ∧
      ¬ DenseKeptTransfer.clears s jobs) := by
  rcases DenseFirstRound.compare h jobs with cap | bad | ⟨agree,eq⟩
  · exact .inl cap
  · exact .inr (.inl bad)
  · rw [DenseFirstRound.equation,DenseFirstRound.balance h jobs,z,zero_mul,add_zero] at eq
    exact .inr (.inr ⟨agree,eq,fun clear => clear.1 (eq.symm.trans clear.2)⟩)

attribute [local irreducible] NativeSampler.support DenseFirstRound.atFold

theorem empty_constant (y : L) (n : Nat) :
    DensePrefixSets.exceptional n (Polynomial.C y) = ∅ := by
  rw [DensePrefixSets.exceptional]
  split
  · rename_i test
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro xs mem
    rw [NativeSampler.Residue.PolynomialMass.hits,Finset.mem_filter] at mem
    have root := mem.2
    rw [Polynomial.eval_C] at root
    exact test.1 (by rw [root,map_zero])
  · rfl

theorem empty (h : Verified v e ref tape calls reads actions u s)
    (jobs : Masks.Jobs) (z : DenseFirstRound.outside s jobs = 0) :
    DensePrefixSets.atQuery jobs v e tape = ∅ := by
  rw [DensePrefixSets.atQuery,DensePrefixForms.third h jobs,DenseBaseLoss.line,z,
    map_zero,zero_mul,add_zero,empty_constant]

/-- The physical strategy on an independently submitted wire. No
agreement of the GKR message, quadratic or cap with a generated prefix
is needed to exclude cancellation outside the three stated cases. -/
theorem recorded_physical (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (cut : DenseMixCut.Fifth js rows j) (fuel : rows.length ≤ n)
    (jobs : Masks.Jobs) (src : Source) (base : Policy m)
    (fit : DenseMixTrace.posted (route base (packet jobs v e ref src (physical (jobs 6))))
      js rows DenseMix.boot)
    (clear : DenseKeptTransfer.clears s jobs) :
    let q := route base (packet jobs v e ref src (physical (jobs 6)))
    Disagreement s (received s (physical (jobs 6)) (past q n)) ∨
      v.init ≠ DenseBaseError.capOf jobs ∨
      DenseBaseError.conflict jobs s.next (gamma s.foldSeed) s.opening := by
  rcases posted_chain h plan cut fuel jobs src (physical (jobs 6)) base fit with sent | bad
  · rcases carry h jobs (zero h jobs sent) with cap | conflict | ⟨_,_,keep⟩
    · exact .inr (.inl cap)
    · exact .inr (.inr conflict)
    · exact (keep clear).elim
  · exact .inl bad

/-- This exact action comparison may be made against an independent
public emission. The frame is built from public replies, never by
copying the right-hand side of the comparison. -/
def emitAction (b : Sender) (hs : List Notice) : Words :=
  let ds := (replies hs).take 4
  frame (ds[3]?.getD []) (send b (earlier hs) ds)

theorem action_match (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (b : Sender)
    {hs : List Notice} (seen : replies hs = full js) :
    emitAction b hs = s.opening.v.c.actions.take 17 ↔
      received s b (earlier hs) = s.opening.data := by
  have small : (full js).length ≤ 4 := by
    rw [full,List.length_map,List.length_take]
    exact Nat.min_le_left _ _
  have out : (full js)[3]? = some s.opening.outside := DenseQueryForecast.fourth h plan
  simp only [emitAction,seen,List.take_of_length_le small,out,Option.getD_some,
    answered h plan,(observed h).2.2.1]
  exact ⟨frame_payload,congrArg (frame s.opening.outside)⟩

/-- No new forecast is chosen at the join. The same pre-launch
message is visible to the launch selector and to the receipt reduction. -/
theorem controller (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (cut : DenseMixCut.Fifth js rows j) (fit : DenseMixTrace.posted p js rows DenseMix.boot)
    (fuel : rows.length ≤ n) (jobs : Masks.Jobs) (src : Source) (b : Sender)
    (prev : (src (past p n)).Read tape)
    (sent : received s b (past p n) = s.opening.data) :
    Online jobs v e tape js j p rows.length n (packet jobs v e ref src b) ∧
    DenseMixChoice.matchesPre
      (DenseMixChoice.proposed p (select jobs v e ref src b) n) jobs v e tape ∧
    (∃ k < rows.length,
      Launch p js j (atTime p k) ∧
      emitAction b (atTime p k).history = s.opening.v.c.actions.take 17 ∧
      (packet jobs v e ref src b (atTime p k).history).seed = s.opening.s.seed ∧
      packet jobs v e ref src b (atTime p k).history =
        packet jobs v e ref src b (atTime p n).history) := by
  have ok := online h plan cut fit fuel jobs src b prev sent
  refine ⟨ok,matched (rows := rows) ok,?_⟩
  obtain ⟨⟨k,lt,launch,start,_⟩,last,_⟩ := ok
  have same := frozen cut fit fuel lt (k := k) launch
  have pre : (snapshot jobs v e tape).seed = s.opening.s.seed := by
    change DenseFramePath.pre v e tape = _
    rw [DenseFramePath.pre,DensePrefixCuts.seed v e tape (le_refl 9452)]
    exact (DensePrefixQuery.before h).2.2.2.1.symm
  refine ⟨k,lt,launch,(action_match h plan b launch.2.2.2.1).mpr ?_,
    (congrArg Post.seed start).trans pre,start.trans last.symm⟩
  change received s b (past p k) = _
  rw [same,sent]

/-- Receiver of the generated component with arbitrary subsequent tape.
The only policy hypothesis concerns the actions of the mixed execution.
The sender is computed even when the comparison job differs. -/
theorem generated_controller (jobs comparison : Masks.Jobs)
    (f : DensePaths.Leaves) (a : DenseContest.Policy) (base : View) (e ys : Words)
    {seed : Seed} (top : Masks.TopOK base.tops = true)
    (wide : (DenseCausal.lead (startView f base)).length = 138)
    (hit : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (startView f base) e concrete).value = some seed)
    (h : Verified (startView f base) e ref (wire f a (jobs 6) base e ++ ys)
      calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (cut : DenseMixCut.Fifth js rows j) (fit : DenseMixTrace.posted p js rows DenseMix.boot)
    (fuel : rows.length ≤ n) :
    let v := startView f base
    let xs := wire f a (jobs 6) base e ++ ys
    let src : Source := fun _ => staged (jobs 6) v e concrete
    let b := physical (jobs 6)
    s.opening.s.seed = seed ∧
    Online comparison v e xs js j p rows.length n (packet comparison v e ref src b) ∧
    DenseMixChoice.matchesPre
      (DenseMixChoice.proposed p (select comparison v e ref src b) n) comparison v e xs ∧
    (∃ k < rows.length, Launch p js j (atTime p k) ∧
      emitAction b (atTime p k).history = s.opening.v.c.actions.take 17 ∧
      (packet comparison v e ref src b (atTime p k).history).seed = seed ∧
      packet comparison v e ref src b (atTime p k).history =
        packet comparison v e ref src b (atTime p n).history) := by
  intro v xs src b
  obtain ⟨prev,sent,key,_⟩ := generated jobs f a base e ys top wide hit h
  obtain ⟨ok,matchPre,k,lt,launch,check,pre,last⟩ :=
    controller h plan cut fit fuel comparison src b prev (sent _)
  exact ⟨key,ok,matchPre,k,lt,launch,check,pre.trans key,last⟩

/-- The same-job case needs no assumption on the public policy for the
algebraic result. Even a zero constant has empty exceptional set since
the existing classifier requires a nonzero polynomial. -/
theorem generated_no_loss (jobs : Masks.Jobs) (f : DensePaths.Leaves)
    (a : DenseContest.Policy) (base : View) (e ys : Words) {seed : Seed}
    (top : Masks.TopOK base.tops = true)
    (wide : (DenseCausal.lead (startView f base)).length = 138)
    (hit : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (startView f base) e concrete).value = some seed)
    (h : Verified (startView f base) e ref (wire f a (jobs 6) base e ++ ys)
      calls reads actions u s) :
    DenseFirstRound.outside s jobs = 0 ∧
    DensePrefixSets.atQuery jobs (startView f base) e (wire f a (jobs 6) base e ++ ys) = ∅ ∧
    DenseFirstRound.quadratic s jobs = 0 ∧ ¬ DenseKeptTransfer.clears s jobs ∧
    ((startView f base).init ≠ DenseBaseError.capOf jobs ∨
      DenseBaseError.conflict jobs s.next (gamma s.foldSeed) s.opening ∨
      (DenseBaseError.agree jobs s.opening ∧
        DenseAffineBase.gap (DenseFirstRound.targetTable s jobs) s.post =
          DenseAffineBase.gap (DenseFirstRound.targetTable s jobs) s.next ∧
        ¬ DenseKeptTransfer.clears s jobs)) := by
  obtain ⟨_,sent,_,quad⟩ := generated jobs f a base e ys top wide hit h
  have z := zero h jobs (sent [])
  have start := DenseFirstRound.balance h jobs
  rw [DenseFirstRound.atFold,quad,Polynomial.eval_zero] at start
  exact ⟨z,empty h jobs z,quad,fun clear => clear.1 start.symm,carry h jobs z⟩

/-- Specialize directly to the registered serial-column producer.
Its own issued packet implies a successful outside return. The packet
is only evidence for that implication, never an input to the sender. -/
theorem issued {a : DenseContest.Policy} {pkt : DenseSqueeze.Packet}
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs a v e concrete).value = some pkt)
    (ys : Words)
    (h : Verified (DenseBaseComplete.view (DenseSerialFFT.columns jobs) v)
      e ref (DenseKeptWire.wire jobs a v e ++ ys) calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (cut : DenseMixCut.Fifth js rows j) (fit : DenseMixTrace.posted p js rows DenseMix.boot)
    (fuel : rows.length ≤ n) :
    let view := DenseBaseComplete.view (DenseSerialFFT.columns jobs) v
    let src : Source := fun _ => staged (jobs 6) view e concrete
    let xs := DenseKeptWire.wire jobs a v e ++ ys
    let b := physical (jobs 6)
    Online jobs view e xs js j p rows.length n (packet jobs view e ref src b) ∧
    DenseMixChoice.matchesPre
      (DenseMixChoice.proposed p (select jobs view e ref src b) n) jobs view e xs ∧
    DenseVisitLabels.values (DenseMixChoice.proposed p (select jobs view e ref src b) n) = ∅ ∧
    DenseFirstRound.outside s jobs = 0 ∧
    DenseFirstRound.quadratic s jobs = 0 ∧
    ¬ DenseKeptTransfer.clears s jobs := by
  intro view src xs b
  obtain ⟨r,w,x,success⟩ := DenseIssuedRun.necessary ok
  obtain ⟨bs,fs⟩ := DenseSavedCall.produced success
  have hit := DenseQueryCall.launched bs fs success.outside
  have width := DenseBaseComplete.length (DenseSerialFFT.columns jobs) eight
  have top' : Masks.TopOK view.tops = true := top
  have fixed : startView (DenseAffineBase.leaves jobs) view = view := rfl
  have width' : (DenseCausal.lead (startView (DenseAffineBase.leaves jobs) view)).length = 138 := by
    rw [fixed]
    exact width
  have hit' : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (startView (DenseAffineBase.leaves jobs) view) e concrete).value =
        some (DenseQueryCall.seed (DenseMixing.mix (jobs 6) (gamma r.d)) r.s r.b) := by
    rw [fixed]
    exact hit
  have h' : Verified (startView (DenseAffineBase.leaves jobs) view) e ref
      (wire (DenseAffineBase.leaves jobs) a (jobs 6) view e ++ ys)
      calls reads actions u s := by
    rw [fixed]
    exact h
  have oneStep := generated_controller jobs jobs (DenseAffineBase.leaves jobs)
    a view e ys top' width' hit' h' plan cut fit fuel
  have nextStep := generated_no_loss jobs (DenseAffineBase.leaves jobs)
    a view e ys top' width' hit' h'
  rw [fixed] at oneStep nextStep
  obtain ⟨_,linked,pre,_⟩ := oneStep
  obtain ⟨z,noneHere,quad,keep,_⟩ := nextStep
  refine ⟨linked,pre,?_,z,quad,keep⟩
  obtain ⟨_,last,_⟩ := linked
  change DenseVisitLabels.values
    (packet jobs view e ref src b (DenseMix.run p n DenseMix.boot concrete).value.history).offer = ∅
  change packet jobs view e ref src b (DenseMix.run p n DenseMix.boot concrete).value.history =
    snapshot jobs view e xs at last
  rw [last,DenseQueryForecast.forecast_values]
  exact noneHere

#print axioms one
#print axioms fold_history
#print axioms indexed
#print axioms slots
#print axioms node
#print axioms pop
#print axioms maintain
#print axioms prefixes
#print axioms returned
#print axioms through_append
#print axioms grows
#print axioms extension
#print axioms six
#print axioms physical_eq
#print axioms physical_good
#print axioms reconstruct
#print axioms answered
#print axioms frozen
#print axioms packet_eq
#print axioms action
#print axioms action_words
#print axioms prior_actions
#print axioms from_actions
#print axioms observed
#print axioms frame_payload
#print axioms online
#print axioms matched
#print axioms routed
#print axioms spec_get
#print axioms posted_chain
#print axioms recorded
#print axioms classified
#print axioms emitted
#print axioms prior_stable
#print axioms pieces
#print axioms decoded
#print axioms checked
#print axioms stage_parts
#print axioms stage_log
#print axioms retained
#print axioms prefix_fields
#print axioms staged_eq
#print axioms exact_quadratic
#print axioms producer
#print axioms tail_exists
#print axioms generated
#print axioms zero
#print axioms carry
#print axioms empty_constant
#print axioms empty
#print axioms recorded_physical
#print axioms action_match
#print axioms controller
#print axioms generated_controller
#print axioms generated_no_loss
#print axioms issued

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseQuerySender
