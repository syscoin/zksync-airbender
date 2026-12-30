import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseBatchReturn
import NativeWorkAppDenseQuerySender
import NativeWorkAppDenseParallelFifth
import NativeWorkAppDenseMixLaunch

/-!
Jobs 2, 3, 4 in the registered standalone sender. The policy sees only
a fixed physical input, the earlier depot/header result and reverse
public notices. No nonce, cut chosen after execution, tape, endpoint
or verification record is an argument of the policy.

The logged cap has an ordinary instruction for each tree visit.
The local cap evaluates the fixed concrete function and gives the
worker/regular row format of the existing capture. The latter
specialization is proved only at the concrete function.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 720000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBatchPosting

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
attribute [local instance] pPrime quadFact cubicFact
open Observed (Observation)
open DenseDispatch (Oracle Input Command concrete key)
open DenseDriver (Node Choice)
open DenseMix (Notice Policy Instruction Frame)
open DenseDrawBoot (continueWith)
open DenseMixTrace (posted)
open DenseHarvest (answer)
open DenseParallelFifth (tick reports Earlier)
open DenseMixedRetry (pay notices result probe probes jobLog)
open DenseJournal (nextCall)
open DenseBatch (gamma)
open NativeWorkSchedule (limit)
open DenseDrawPolicy (signals)
open DenseSerial (waiting winner)
open scoped Classical
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete
attribute [local irreducible] DenseMix.run DenseJournal.search DenseLaunch.gkr
attribute [local irreducible] DenseDepot.build DenseSerialFFT.columns DenseWhir.front
attribute [local irreducible] DenseBranches.make DenseQueryCall.run DenseOutside.run
attribute [local irreducible] DenseProposal.produce DenseMixing.mix DenseOutside.value
attribute [local irreducible] DenseProposal.packet DenseGkr.plan
attribute [local irreducible] DenseWhir.replay DenseWorkers.inputs DenseBaseCall.run

abbrev Rows := List DenseMixTrace.Row
abbrev Jobs := List DenseWorkers.Job
abbrev Condition := Jobs → Prop
abbrev Selector := List Notice → Nat → DenseWorkers.Pool → Option Command

variable {m : Nat} {H : Oracle} {c : Input} {i n sid t : Nat}
variable {f g u : Frame} {p : Policy m} {A : Condition}
variable {xs ys : Rows} {L M : DensePrior.Log}

/-- One chronological segment. The worker-slot check is needed only
for posting on the recorded command format. The execution equation
and the early-history result do not depend on that check. -/
structure Span (p : Policy m) (H : Oracle) (A : Condition) (f g : Frame)
    (xs : Rows) (L : DensePrior.Log) : Prop where
  run : ∀ k, DenseMix.run p (k+xs.length) f H = pay L (DenseMix.run p k g H)
  early : ∀ (r : DenseParallelFifth.Route m), r.prior = p → ∀ k,
    Earlier r H k g → Earlier r H (k+xs.length) f
  records : g.records = f.records ++ xs.flatMap DenseMixTrace.events
  post : H = concrete → ∀ js, A js → ∀ tail,
    posted p js (xs ++ tail) f ↔ posted p js tail g

theorem empty (p : Policy m) (H : Oracle) (A : Condition) (f : Frame) :
    Span p H A f f [] [] :=
  ⟨fun _ => rfl,fun _ _ _ h => h,(List.append_nil _).symm,fun _ _ _ _ => Iff.rfl⟩

theorem join (a : Span p H A f g xs L) (b : Span p H A g u ys M) :
    Span p H A f u (xs ++ ys) (L ++ M) := by
  have len (k : Nat) : k + (xs ++ ys).length = k + ys.length + xs.length := by
    rw [List.length_append]
    omega
  constructor
  · intro k
    rw [len,a.run,b.run,DenseMixedRetry.pay_pay]
  · intro r eq k h
    rw [len]
    exact a.early r eq _ (b.early r eq k h)
  · rw [b.records,a.records,List.flatMap_append,List.append_assoc]
  · intro same js valid tail
    rw [List.append_assoc,a.post same js valid,b.post same js valid]

theorem exact_run (h : Span p H A f g xs L) :
    DenseMix.run p xs.length f H = ⟨g,L⟩ := by
  have e := h.run 0
  rw [Nat.zero_add,DenseMix.run,DenseJournal.fixed,pay,List.append_nil] at e
  exact e

theorem worker {a : Choice} {node : Node} {o : Observation}
    (go : DenseMix.proceed f = true) (old : reports f.history ≠ 4)
    (cmd : p f.history = .worker a) (yes : DenseDriver.next f.cursor a = some node)
    (record : (node.run H).recorded = o)
    (matchRow : ∀ js, A js →
      some a = DenseControl.erase (js.map DenseDispatch.input) o) :
    Span p H A f (continueWith H f node) [.worker o] (node.see H) := by
  constructor
  · intro k
    exact DenseDrawBoot.step H k go cmd yes
  · intro r eq k h
    have moved : (DenseMix.advance f (.worker a : Instruction m) H).value =
        continueWith H f node := by
      have one := DenseSerial.step H (ctl := fun _ => some a)
        (pre := []) (cmd := a) rfl yes 0
      change DenseMix.worker f (DenseDriver.run H (fun _ => some a) 1 f.cursor []) = _
      rw [one,DenseDriver.run]
      rfl
    change Earlier r H (k+1) f
    rw [Earlier,eq,cmd,moved]
    exact ⟨Or.inl old,h⟩
  · exact congrArg (fun o => f.records ++ [o]) record
  · intro same js valid tail
    subst H
    exact DenseDrawPosted.worker_ok (js := js) (tail := tail) (o := o) (p := p) (f := f) yes rfl cmd (matchRow js valid)

theorem ordinary {k : Words} {len : k.length ≤ m+10}
    (go : DenseMix.proceed f = true) (old : reports f.history ≠ 4)
    (cmd : p f.history = .regular k len) :
    Span p H A f (DenseDrawPolicy.push H f k) [.regular k] [.full k (H k)] := by
  constructor
  · intro n
    change DenseMix.run p (n+1) f H = _
    rw [DenseMix.run,ite_eq_left go,cmd]
    rfl
  · intro r eq n h
    change Earlier r H (n+1) f
    rw [Earlier,eq,cmd]
    exact ⟨Or.inl old,h⟩
  · exact (List.append_nil _).symm
  · intro same js _ tail
    subst H
    rw [List.singleton_append,posted,cmd]
    change (k = k ∧ posted _ _ _ (DenseDrawPolicy.push concrete f k)) ↔ _
    rw [eq_self,true_and]

/-- Transfer a verified posting to the actual fifth route. The spent
commands, including every unsuccessful attempt, stay in place. -/
theorem route_post {r : DenseParallelFifth.Route m} {js : Jobs}
    (old : Earlier r concrete xs.length f) (ok : posted r.prior js xs f) :
    posted r.policy js xs f := by
  induction xs generalizing f with
  | nil => trivial
  | cons row rows ih =>
    rw [List.length_cons,Earlier] at old
    have eq : r.policy f.history = r.prior f.history := by
      rcases old.1 with ne | ⟨noneSeen,noneOffered⟩
      · rw [DenseParallelFifth.Route.policy,ite_eq_right ne]
      · by_cases h : reports f.history = 4
        · simp only [DenseParallelFifth.Route.policy,h,↓reduceIte,noneSeen,noneOffered]
        · rw [DenseParallelFifth.Route.policy,ite_eq_right h]
    rw [posted,eq]
    rw [posted] at ok
    exact ⟨ok.1,ih old.2 ok.2⟩

/-! A cap program. No hash values occur in its state before a reply. -/

inductive Cap where
  | done (ws : Words)
  | ask (k : Words) (next : Seed → Cap)

abbrev Continue := Words → Cap

def rootCall (k : Words) (next : Continue) : Cap :=
  .ask k (fun d => next (List.ofFn d))

def tree (leaf : DensePaths.Leaves) : Nat → Nat → Continue → Cap
  | 0, j, next => rootCall (leaf j) next
  | h+1, j, next =>
    tree leaf h (2*j) fun a =>
    tree leaf h (2*j+1) fun b =>
    rootCall (a.take 8 ++ b.take 8) next

def forest (leaf : DensePaths.Leaves) (h : Nat) : List Nat → Continue → Cap
  | [], next => next []
  | j::js, next =>
    tree leaf h j fun a => forest leaf h js (fun b => next (a ++ b))

inductive Fed (m : Nat) (H : Oracle) : Cap → Cap → List Words → Prop where
  | nil (q : Cap) : Fed m H q q []
  | ask (k : Words) (next : Seed → Cap) (ok : k.length ≤ m+10) :
      Fed m H (.ask k next) (next (DenseJournal.read k H).value) [k]
  | join {a b c : Cap} {ks ls : List Words} (x : Fed m H a b ks) (y : Fed m H b c ls) :
      Fed m H a c (ks ++ ls)

def Computes (m : Nat) (H : Oracle) (q : Continue → Cap) (z : DenseJournal.Entry Words) :=
  ∀ next, ∃ ks, Fed m H (q next) (next z.value) ks ∧ z.log = DenseDrawPolicy.ledger H ks

theorem single (H : Oracle) (k : Words) (ok : k.length ≤ m+10) :
    Computes m H (rootCall k) (DenseBranches.hash k H) :=
  fun next => ⟨[k],.ask k (fun d => next (List.ofFn d)) ok,rfl⟩

theorem tree_calls {leaf : DensePaths.Leaves} (width : ∀ j, (leaf j).length = 192)
    (room : 192 ≤ m+10) (H : Oracle) (h j : Nat) :
    Computes m H (tree leaf h j) (DenseBranches.node leaf h j H) := by
  induction h generalizing j with
  | zero =>
    intro next
    rw [tree,DenseBranches.node]
    exact single H _ (by rw [width]; exact room) next
  | succ h ih =>
    intro next
    let a := DenseBranches.node leaf h (2*j) H
    let b := DenseBranches.node leaf h (2*j+1) H
    let k := a.value.take 8 ++ b.value.take 8
    have fit : k.length ≤ m+10 := by
      simp only [k,List.length_append,List.length_take]
      omega
    obtain ⟨as',fa,la⟩ := ih (2*j) (fun x =>
      tree leaf h (2*j+1) (fun y => rootCall (x.take 8 ++ y.take 8) next))
    obtain ⟨bs,fb,lb⟩ := ih (2*j+1) (fun y => rootCall (a.value.take 8 ++ y.take 8) next)
    obtain ⟨cs,fc,lc⟩ := single H k fit next
    rw [tree,DenseBranches.node]
    refine ⟨as' ++ (bs ++ cs),.join fa (.join fb fc),?_⟩
    change a.log ++ (b.log ++ (DenseBranches.hash k H).log) = _
    change a.log = _ at la
    change b.log = _ at lb
    rw [la,lb,lc]
    simp only [DenseDrawPolicy.ledger,List.map_append]

theorem forest_calls {leaf : DensePaths.Leaves} (width : ∀ j, (leaf j).length = 192)
    (room : 192 ≤ m+10) (H : Oracle) (h : Nat) (js : List Nat) :
    Computes m H (forest leaf h js) (DenseBranches.forest leaf h js H) := by
  induction js with
  | nil => exact fun next => ⟨[],.nil (next []),rfl⟩
  | cons j js ih =>
    intro next
    let a := DenseBranches.node leaf h j H
    let b := DenseBranches.forest leaf h js H
    obtain ⟨ks,fa,la⟩ := tree_calls width room H h j
      (fun x => forest leaf h js (fun y => next (x ++ y)))
    obtain ⟨ls,fb,lb⟩ := ih (fun y => next (a.value ++ y))
    rw [forest,DenseBranches.forest]
    refine ⟨ks ++ ls,.join fa fb,?_⟩
    change a.log ++ (b.log ++ []) = _
    change a.log = _ at la
    change b.log = _ at lb
    rw [List.append_nil,la,lb]
    simp only [DenseDrawPolicy.ledger,List.map_append]

/-! Public transitions. A checkpoint is reconstructed by peeling the
newest completed job. The masked completion word is never inspected. -/

structure Setup where
  job : Masks.Job
  v : View
  e : Words
  start : Seed
  inlineCap : Bool

structure Won where
  before : List Notice
  nonce : Nat
  digest : Seed

def peel : List Notice → Option (List Notice)
  | .worker (.launch _) :: hs => some hs
  | .worker (.worker _) :: hs => peel hs
  | _ => none

def lastJob : List Notice → Option Won
  | .worker (.report _) :: .worker (.digest ds) :: .worker (.join n) :: hs =>
    (peel hs).map (fun pre => ⟨pre,n,⟨ds.toArray⟩⟩)
  | _ => none

structure Batch where
  gkr : Words
  n : Nat
  d : Seed
  q : Words
  work : Input

structure Folded where
  batch : Batch
  k : Nat
  a : Seed

def makeBatch (b : Setup) (ws : Words) (z : Layer) (n : Nat) (d : Seed) : Batch :=
  let f := DenseOpening.resume b.v b.e z DenseProposal.blank n d
  let q := DenseProposal.packet (DenseMixing.mix b.job (gamma d)) f
  ⟨ws,n,d,q,DenseProposal.work f q⟩

def batchAt (b : Setup) (hs : List Notice) : Option Batch := do
  let w ← lastJob hs
  let o ← DenseGkrPosted.report b.job b.v b.e w.before
  match o.status with
  | .stopped .. => none
  | .ready z => return makeBatch b o.sent z w.nonce w.digest

def initialCap (b : Setup) (y : Folded) : Cap :=
  let t := DenseMixing.mix b.job (gamma y.batch.d)
  if b.inlineCap then .done (DenseCanopy.first t (gamma y.a))
  else forest (DenseStripes.leaf t (gamma y.a)) 16 (List.range 16) Cap.done

def atFold (b : Setup) (hs : List Notice) : Option (Folded × Cap) := do
  let w ← lastJob hs
  let prior ← batchAt b w.before
  let y : Folded := ⟨prior,w.nonce,w.digest⟩
  return (y,initialCap b y)

def atCap (b : Setup) : List Notice → Option (Folded × Cap)
  | .regular _ d :: hs => do
    let (y,q) ← atCap b hs
    match q with
    | .done _ => none
    | .ask _ next => return (y,next d)
  | hs => atFold b hs

def earlierWords (y : Folded) (ws : Words) : DenseQuerySender.Prior :=
  ⟨y.batch.gkr,y.batch.q,ws⟩

def emit (b : Setup) (y : Folded) (ws : Words) (i : Nat) (x : Seed) : Words × Seed :=
  let value := DenseQuerySender.data b.job y.batch.d y.a x
  (DenseQuerySender.encode (earlierWords y ws) y.batch.n y.k i value,
    Blake.hashes.chain x value)

def atFourth (b : Setup) (hs : List Notice) : Option (Words × Seed) := do
  let w ← lastJob hs
  let (y,q) ← atCap b w.before
  match q with
  | .ask .. => none
  | .done ws => return emit b y ws w.nonce w.digest

def capCmd (m : Nat) (y : Folded) : Cap → Instruction m
  | .done ws => .worker (.launch (DenseOutside.work y.a ws))
  | .ask k _ => if h : k.length ≤ m+10 then .regular k h else .stop

def afterJob (m : Nat) (b : Setup) (hs : List Notice) : Instruction m :=
  if reports hs = 2 then
    match batchAt b hs with
    | some x => .worker (.launch x.work)
    | none => .stop
  else if reports hs = 3 then
    match atCap b hs with
    | some (y,q) => capCmd m y q
    | none => .stop
  else .stop

def respond (m : Nat) (b : Setup) : Policy m
  | .worker (.launch _) :: _ => .worker (.worker (.issue 0))
  | .worker (.worker (.issue _ _)) :: hs => .worker (.worker (.complete (tick hs)))
  | .worker (.worker (.complete _ _ true)) :: _ => .worker .join
  | .worker (.worker (.complete _ _ false)) :: .worker (.worker (.issue _ i)) :: _ =>
    if i+1 < limit then .worker (.worker (.issue 0)) else .stop
  | .worker (.join _) :: _ => .worker .digest
  | .worker (.digest _) :: _ => .worker .report
  | hs => afterJob m b hs

def prior (m : Nat) (b : Setup) : Policy m :=
  DenseGkrPosted.route (DenseGkrPosted.caller m b.start b.job b.v b.e) (respond m b)

def route (m : Nat) (b : Setup) (select : Selector) : DenseParallelFifth.Route m :=
  ⟨prior m b,fun hs => (atFourth b hs).map Prod.snd,select⟩

theorem ticks (hs : List Notice) : (signals hs).length = tick hs := by
  induction hs with
  | nil => rfl
  | cons x hs ih => cases x with
    | regular => exact ih
    | worker => exact congrArg Nat.succ ih

variable {b : Setup}

theorem later (b : Setup) (m : Nat) {hs : List Notice} (late : 6 < tick hs) :
    prior m b hs = respond m b hs :=
  DenseGkrPosted.route_later (DenseGkrPosted.caller m b.start b.job b.v b.e)
    (respond m b) hs (by rw [ticks]; exact late)

theorem progress (H : Oracle) (c : Input) (t : Nat) (hs : List Notice) (i : Nat) :
    tick (notices H c t hs i) = tick hs + 2*i + 1 ∧
    reports (notices H c t hs i) = reports hs ∧
    peel (notices H c t hs i) = some hs := by
  induction i with
  | zero => simp [notices,tick,reports,peel]
  | succ i ih =>
    simp only [notices,tick,reports,peel,ih.1,ih.2.1,ih.2.2,and_true]
    omega

theorem recovered {d : Seed} (bits : c.bits ≤ 16)
    (hit : answer (DenseJournal.search c H).value = some (n,d))
    (t sid : Nat) (f : Frame) :
    lastJob (result H c t sid f n).history = some ⟨f.history,n,d⟩ := by
  have eq := (DenseHarvest.returned bits hit).2.2.2.1
  simp only [result,lastJob,(progress H c t f.history (n+1)).2.2,
    Option.map_some,DenseHarvest.seed,eq]

structure At (f : Frame) (t sid : Nat) : Prop where
  cur : f.cursor = ⟨t,sid,.idle⟩
  live : f.live = true
  clock : tick f.history = t
  count : reports f.history = sid
  late : 6 ≤ t

theorem advance (h : At f t sid) (H : Oracle) (c : Input) (n : Nat) :
    At (result H c t sid f n) (t+2*n+6) (sid+1) := by
  have info := progress H c t f.history (n+1)
  refine ⟨DenseMixedRetry.result_cursor ..,rfl,?_,?_,by omega⟩
  · simp only [result,tick,info.1,h.clock]
    omega
  · simp only [result,reports,info.2.1,h.count]

theorem fold_decision {x : Batch} (h : At f t 2)
    (late : 6 < t) (seen : batchAt b f.history = some x)
    (last : ∃ rep hs, f.history = .worker (.report rep) :: hs) :
    prior m b f.history = .worker (.launch x.work) := by
  obtain ⟨rep,hs,eq⟩ := last
  have after : respond m b f.history = afterJob m b f.history := by rw [eq]; rfl
  rw [later b m (hs := f.history) (by rw [h.clock]; exact late),after,afterJob,
    ite_eq_left h.count,seen]

/-! A serial segment, including the low-word probes which fail.
The only job-list requirement concerns the launch at its actual slot. -/

def Slot (js : Jobs) (sid : Nat) (c : Input) :=
  (js.map DenseDispatch.input)[sid]? = some c

def tryRows (H : Oracle) (c : Input) (sid t i : Nat) : Rows :=
  [.worker (.work (.probe sid (DenseSerial.packet c i (H (key c i) 0)))),
   .worker (.work (.complete (DenseSerial.ticket t i)))]

def attempts (H : Oracle) (c : Input) (sid t : Nat) : Nat → Rows
  | 0 => [.worker (.start sid)]
  | i+1 => attempts H c sid t i ++ tryRows H c sid t i

def ending (H : Oracle) (c : Input) (sid n : Nat) : Rows :=
  [.worker (.event (2*sid)),.worker (.digest (2*sid) (List.ofFn (H (key c n)))),
   .worker (.event (2*sid+1))]

def serialRows (H : Oracle) (c : Input) (sid t n : Nat) :=
  attempts H c sid t (n+1) ++ ending H c sid n

theorem attempts_length (H : Oracle) (c : Input) (sid t i : Nat) :
    (attempts H c sid t i).length = 2*i+1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [attempts,List.length_append,ih]
    change _ + 2 = _
    omega

theorem serial_length (H : Oracle) (c : Input) (sid t n : Nat) :
    (serialRows H c sid t n).length = 2*n+6 := by
  rw [serialRows,List.length_append,attempts_length]
  change _ + 3 = _
  omega

structure Start (m : Nat) (b : Setup) (A : Condition) (f : Frame)
    (t sid : Nat) (c : Input) : Prop extends At f t sid where
  early : sid < 4
  bits : c.bits ≤ 16
  launch : prior m b f.history = .worker (.launch c)
  slot : ∀ js, A js → Slot js sid c

theorem start_job (h : Start m b A f t sid c) (H : Oracle) :
    Span (prior m b) H A f (DenseMixedRetry.active H c t sid f 0 (waiting c 0))
      (attempts H c sid t 0) (probes H c 0) := by
  have step := DenseSerial.launch h.bits t sid
  rw [← h.cur] at step
  have go : DenseMix.proceed f = true := by rw [DenseMix.proceed,h.live,h.cur]; rfl
  have old : reports f.history ≠ 4 := by rw [h.count]; exact Nat.ne_of_lt h.early
  refine worker (o := .start sid) go old h.launch step rfl ?_
  intro js ok
  rw [DenseControl.erase,show (js.map DenseDispatch.input)[sid]? = some c from h.slot js ok]
  rfl

theorem next_issue (h : Start m b A f t sid c) (miss : ∀ j < i, DenseSerial.passes H c j = false)
    (room : i < limit) :
    prior m b (notices H c t f.history i) = .worker (.worker (.issue 0)) := by
  have late := h.late
  rw [later b m (hs := notices H c t f.history i) (by rw [(progress H c t f.history i).1,h.clock]; omega)]
  cases i with
  | zero => rfl
  | succ i =>
    simp only [notices,miss i (Nat.lt_succ_self _),respond,ite_eq_left room]

theorem attempt (h : Start m b A f t sid c)
    (miss : ∀ j < i, DenseSerial.passes H c j = false) (room : i < limit) :
    Span (prior m b) H A
      (DenseMixedRetry.active H c t sid f i (waiting c i))
      (DenseMixedRetry.active H c t sid f (i+1) (if DenseSerial.passes H c i then winner i else waiting c (i+1)))
      (tryRows H c sid t i) [probe H c i] := by
  let x := DenseMixedRetry.active H c t sid f i (waiting c i)
  let nd := DenseSerial.issue c sid i (DenseSerial.ticket t i)
  let y := continueWith H x nd
  have first : prior m b x.history = .worker (.worker (.issue 0)) :=
    next_issue h miss room
  have clock : tick x.history = DenseSerial.ticket t i :=
    (progress H c t f.history i).1.trans (by rw [h.clock]; rfl)
  have old : reports x.history ≠ 4 := by
    change reports (notices H c t f.history i) ≠ 4
    rw [(progress ..).2.1,h.count]
    exact Nat.ne_of_lt h.early
  have second : prior m b y.history = .worker (.worker (.complete (DenseSerial.ticket t i))) := by
    have late := h.late
    change prior m b (.worker (.worker (.issue 0 i)) :: x.history) = _
    rw [later b m (hs := .worker (.worker (.issue 0 i)) :: x.history) (by rw [tick,clock]; unfold DenseSerial.ticket; omega),respond,clock]
  have a := worker (H := H) (A := A) (f := x) (node := nd)
    (o := .work (.probe sid (DenseSerial.packet c i (H (key c i) 0))))
    rfl old first (DenseSerial.reserve h.bits room sid (DenseSerial.ticket t i)) rfl (fun _ _ => rfl)
  have d := worker (H := H) (A := A) (f := y) (o := .work (.complete (DenseSerial.ticket t i)))
    rfl old second (DenseSerial.deliver h.bits room sid (DenseSerial.ticket t i) (H (key c i) 0))
    rfl (fun _ _ => rfl)
  exact join a d

theorem prefix_jobs (h : Start m b A f t sid c) (n : Nat) (le : n ≤ limit)
    (miss : ∀ i < n, DenseSerial.passes H c i = false) :
    Span (prior m b) H A f (DenseMixedRetry.active H c t sid f n (waiting c n))
      (attempts H c sid t n) (probes H c n) := by
  induction n with
  | zero => exact start_job h H
  | succ n ih =>
    have step := attempt h (H := H) (i := n) (fun i lt => miss i (by omega)) le
    rw [miss n (Nat.lt_succ_self _),ite_eq_right (by decide : ¬ false = true)] at step
    rw [attempts,DenseMixedRetry.probes_succ]
    exact join (ih (by omega) (fun i lt => miss i (by omega))) step


theorem finish_job (h : Start m b A f t sid c)
    (won : n < limit) (hit : DenseSerial.passes H c n = true) :
    Span (prior m b) H A (DenseMixedRetry.active H c t sid f (n+1) (winner n))
      (result H c t sid f n) (ending H c sid n) [.full (key c n) (H (key c n))] := by
  let last := DenseSerial.ticket t (n+1)
  let x := DenseMixedRetry.active H c t sid f (n+1) (winner n)
  let rep := DenseDriver.summary c (winner n)
  let j : Node := .skip ⟨⟨last+1,sid,.verify rep⟩,.join n,.event (2*sid)⟩
  let y := continueWith H x j
  let v : Node :=
    .verify (key c n) (DenseDriver.digest ⟨last+1,sid,.verify rep⟩ rep)
  let d := List.ofFn (H (key c n))
  let z := continueWith H y
    (.skip ⟨⟨last+2,sid,.publish rep d⟩,.digest d,.digest (2*sid) d⟩)
  have info := progress H c t f.history (n+1)
  have old : reports x.history ≠ 4 := by
    change reports (notices H c t f.history (n+1)) ≠ 4
    rw [info.2.1,h.count]
    exact Nat.ne_of_lt h.early
  have lx : 6 < tick x.history := by
    change 6 < tick (notices H c t f.history (n+1))
    rw [info.1,h.clock]
    have := h.late
    omega
  have ly : 6 < tick y.history := Nat.lt_succ_of_lt lx
  have lz : 6 < tick z.history := Nat.lt_succ_of_lt ly
  have cj : prior m b x.history = .worker .join := by
    rw [later b m lx]
    change respond m b (notices H c t f.history (n+1)) = _
    simp only [notices,hit,respond]
  have cd : prior m b y.history = .worker .digest := later b m ly
  have cr : prior m b z.history = .worker .report := later b m lz
  have gy : DenseMix.proceed y = true := by
    have ne : (sid == 4) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h.early)
    exact congrArg (fun q : Bool => true && !q) ne
  have publish : continueWith H y v = z := by
    have good : HashRead.passes (H (key c n) 0) rep.cfg.bits = true := hit
    simp only [v,z,d,continueWith,Node.run,DenseDriver.digest,good,↓reduceIte]
  have nr : DenseDriver.next z.cursor .report =
      some (.skip ⟨⟨last+3,sid+1,.idle⟩,.report rep,.event (2*sid+1)⟩) := rfl
  have a := worker (H := H) (A := A) (f := x) (node := j) (o := .event (2*sid))
    rfl old cj (DenseSerial.join won c sid last) rfl (fun _ _ => by
      rw [DenseControl.erase,ite_eq_left (show (2*sid)%2 = 0 by omega)])
  have u' := worker (H := H) (A := A) (f := y) (node := v) (o := .digest (2*sid) d)
    gy old cd rfl rfl (fun _ _ => rfl)
  have e := worker (H := H) (A := A) (f := z) (o := .event (2*sid+1))
    rfl old cr nr rfl (fun _ _ => by
      rw [DenseControl.erase,ite_eq_right (show ¬ (2*sid+1)%2 = 0 by omega)])
  rw [publish] at u'
  exact join a (join u' e)

theorem serial {d : Seed} (h : Start m b A f t sid c)
    (success : answer (DenseJournal.search c H).value = some (n,d)) :
    Span (prior m b) H A f (result H c t sid f n)
      (serialRows H c sid t n) (jobLog H c n) := by
  obtain ⟨atEnd,won,_⟩ := DenseHarvest.returned h.bits success
  have pre := prefix_jobs h n atEnd.bounded atEnd.missed
  have last := attempt h atEnd.missed won
  have hit := atEnd.hit won
  rw [hit,ite_eq_left rfl] at last
  rw [serialRows,attempts,jobLog,DenseMixedRetry.probes_succ]
  exact join (join pre last) (finish_job h won hit)

/-- At exhaustion there is no join, digest, report or next launch.
Stopping retains all earlier observations. -/
theorem exhausted (h : Start m b A f t sid c)
    (fail : answer (DenseJournal.search c H).value = none) :
    let z := DenseMixedRetry.active H c t sid f limit (waiting c limit)
    Span (prior m b) H A f z (attempts H c sid t limit) (probes H c limit) ∧
    prior m b z.history = .stop ∧
    ∀ k, (DenseMix.run (prior m b) (k+1) z H).log = [] ∧
      (DenseMix.run (prior m b) (k+1) z H).value.history = z.history := by
  intro z
  have miss := (DenseHarvest.exhausted h.bits fail).1
  have stop : prior m b z.history = .stop := by
    have late : 6 < tick z.history := by
      change 6 < tick (notices H c t f.history limit)
      rw [(progress H c t f.history limit).1,h.clock]
      have := h.late
      omega
    rw [later b m late]
    change respond m b (notices H c t f.history limit) = _
    have pos : 0 < limit := by decide
    have endEq : limit - 1 + 1 = limit := by omega
    have nextStop (j : Nat) (eq : j+1 = limit) :
        respond m b (notices H c t f.history (j+1)) = .stop := by
      rw [notices,miss j (by omega),respond,ite_eq_right (show ¬ j+1 < limit by omega)]
    have eq := nextStop _ endEq
    rw [endEq] at eq
    exact eq
  exact ⟨prefix_jobs h limit (Nat.le_refl _) miss,stop,
    DenseGkrPosted.stopped_rest _ _ _ rfl stop⟩

/-! Cap progress is measured in ordinary visits. Worker time stays fixed. -/

structure AtCap (b : Setup) (f : Frame) (t : Nat) (y : Folded) (q : Cap) : Prop
    extends At f t 3 where
  past : 6 < t
  seen : atCap b f.history = some (y,q)
  front : ∀ j, respond j b f.history = afterJob j b f.history

variable {y : Folded} {q q' : Cap} {ks : List Words}

theorem cap_choice (m : Nat) (h : AtCap b f t y q) :
    prior m b f.history = capCmd m y q := by
  have late : 6 < tick f.history := by rw [h.clock]; exact h.past
  rw [later b m (hs := f.history) late,h.front,afterJob,h.count,
    ite_eq_right (by decide : ¬ (3:Nat) = 2),ite_eq_left rfl,h.seen]

theorem feed (A : Condition) (path : Fed m H q q' ks) (h : AtCap b f t y q) :
    ∃ g, Span (prior m b) H A f g (ks.map DenseMixTrace.Row.regular)
      (DenseDrawPolicy.ledger H ks) ∧ AtCap b g t y q' := by
  induction path generalizing f with
  | nil q => exact ⟨f,empty _ _ _ _,h⟩
  | ask k next ok =>
    have cmd := cap_choice m h
    rw [capCmd,dite_eq_left ok] at cmd
    have go : DenseMix.proceed f = true := by rw [DenseMix.proceed,h.live,h.cur]; rfl
    have old : reports f.history ≠ 4 := by rw [h.count]; decide
    refine ⟨DenseDrawPolicy.push H f k,ordinary go old cmd,⟨?_,h.past,?_,fun _ => rfl⟩⟩
    · exact ⟨h.cur,h.live,h.clock,h.count,h.late⟩
    · change atCap b (.regular k (DenseJournal.read k H).value :: f.history) = _
      simp only [atCap,h.seen,Bind.bind,Option.bind_some,pure]
  | join a d ih ig =>
    obtain ⟨g,one,mid⟩ := ih h
    obtain ⟨z,two,last⟩ := ig mid
    refine ⟨z,?_,last⟩
    rw [List.map_append]
    simpa only [DenseDrawPolicy.ledger,List.map_append] using join one two

def mixed (b : Setup) (y : Folded) := DenseMixing.mix b.job (gamma y.batch.d)
def capWords (b : Setup) (y : Folded) (H : Oracle) :=
  DenseQueryCall.cap (mixed b y) y.a H

def capLog (b : Setup) (y : Folded) (H : Oracle) : DensePrior.Log :=
  if b.inlineCap then [] else (DenseBranches.make (mixed b y) (gamma y.a) H).log

def visits (b : Setup) : Nat := if b.inlineCap then 0 else 2097136

theorem cap_fed (y : Folded) (room : 192 ≤ m+10) (mode : b.inlineCap = true → H = concrete) :
    ∃ ks, Fed m H (initialCap b y) (.done (capWords b y H)) ks ∧
      DenseDrawPolicy.ledger H ks = capLog b y H := by
  by_cases localMode : b.inlineCap = true
  · have eq := mode localMode
    subst H
    simp only [initialCap,capWords,DenseQueryCall.cap,capLog,localMode,
      (DenseBranches.commitment (mixed b y) (gamma y.a)).1]
    exact ⟨[],.nil _,rfl⟩
  · let t := mixed b y
    obtain ⟨keys,steps,log⟩ := forest_calls (DenseStripes.width t (gamma y.a))
      room H 16 (List.range 16) Cap.done
    simp only [initialCap,capWords,DenseQueryCall.cap,capLog,localMode,
      DenseBranches.make]
    exact ⟨keys,steps,log.symm⟩

theorem cap_path (A : Condition) (h : AtCap b f t y (initialCap b y))
    (room : 192 ≤ m+10) (mode : b.inlineCap = true → H = concrete) :
    ∃ g ks, Span (prior m b) H A f g (List.map DenseMixTrace.Row.regular ks)
      (capLog b y H) ∧ AtCap b g t y (.done (capWords b y H)) ∧ ks.length = visits b := by
  obtain ⟨keys,steps,log⟩ := cap_fed y room mode
  obtain ⟨g,path,last⟩ := feed A steps h
  rw [log] at path
  refine ⟨g,keys,path,last,?_⟩
  have len := congrArg List.length log
  rw [DenseDrawPolicy.ledger,List.length_map,capLog] at len
  unfold visits
  split
  · rename_i eq
    rw [ite_eq_left eq,List.length_nil] at len
    exact len
  · rename_i eq
    rw [ite_eq_right eq] at len
    exact len.trans (DenseBranches.total _ _ _).2

/-! The only extracted values at reports are the joined nonce and
the subsequent full digest. The previous public suspension is restored
by peeling back to its launch, including every missed ticket. -/

def sent (b : Setup) (H : Oracle) := (DenseLaunch.gkr b.job b.v b.e H).value

def batchInput (z : Layer) : Input := ⟨z.seed,11⟩

def fromBatch (b : Setup) (H : Oracle) (z : Layer) (n : Nat) (d : Seed) :=
  makeBatch b (sent b H).sent z n d

theorem batch_seen {z : Layer} {d : Seed}
    (seen : DenseGkrPosted.report b.job b.v b.e f.history = some (sent b H))
    (ready : (sent b H).status = .ready z)
    (win : answer (DenseJournal.search (batchInput z) H).value = some (n,d)) :
    batchAt b (result H (batchInput z) 6 1 f n).history = some (fromBatch b H z n d) := by
  have priorJob := recovered (by change 11 ≤ 16; decide : (batchInput z).bits ≤ 16) win 6 1 f
  rw [batchAt,priorJob]
  simp only [Bind.bind,Option.bind_some,seen,ready,pure,fromBatch]

theorem fold_seen {x : Batch} {d : Seed} (h : At f t 2)
    (seen : batchAt b f.history = some x)
    (bits : x.work.bits ≤ 16)
    (win : answer (DenseJournal.search x.work H).value = some (n,d)) :
    let u := Folded.mk x n d
    AtCap b (result H x.work t 2 f n) (t+2*n+6) u (initialCap b u) := by
  intro u
  refine ⟨advance h H _ n,by have := h.late; omega,?_,fun _ => rfl⟩
  change atFold b (result H x.work t 2 f n).history = _
  rw [atFold,recovered bits win t 2 f]
  simp only [Bind.bind,Option.bind_some,seen,pure,u]

def outsideInput (y : Folded) (ws : Words) := DenseOutside.work y.a ws

theorem outside_seen {ws : Words} {d : Seed}
    (seen : atCap b f.history = some (y,.done ws))
    (win : answer (DenseJournal.search (outsideInput y ws) H).value = some (n,d)) (t : Nat) :
    atFourth b (result H (outsideInput y ws) t 3 f n).history = some (emit b y ws n d) := by
  have bits : (outsideInput y ws).bits ≤ 16 := by change 11 ≤ 16; decide
  rw [atFourth,recovered bits win t 3 f]
  simp only [Bind.bind,Option.bind_some,seen,pure]

theorem fourth_ready {d : Seed} {ws : Words}
    (h : At f t 4) (clear : DenseParallelFifth.view f.history = none)
    (seen : atFourth b f.history = some (ws,d)) (m : Nat) (select : Selector) :
    DenseParallelFifth.Ready (route m b select) f d := by
  refine ⟨by rw [h.clock,h.cur],h.live,h.count,clear,?_⟩
  change (atFourth b f.history).map Prod.snd = _
  rw [seen]
  rfl

/-! Lift the generated suspension from boot. A short guarded GKR
run ends at its actual suspension length, never at an assumed 24. -/

theorem monotone (hs tail : List Notice) :
    tick tail ≤ tick (hs ++ tail) ∧ reports tail ≤ reports (hs ++ tail) := by
  induction hs with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons x hs ih =>
    rw [List.cons_append]
    cases x with
    | regular => exact ih
    | worker a =>
      cases a <;> simp only [tick,reports] <;> omega

theorem grow (m : Nat) (f : Frame) (a : Instruction m) (H : Oracle) :
    tick f.history ≤ tick (DenseMix.advance f a H).value.history ∧
    reports f.history ≤ reports (DenseMix.advance f a H).value.history := by
  cases a with
  | regular => exact ⟨le_rfl,le_rfl⟩
  | stop => exact ⟨le_rfl,le_rfl⟩
  | worker a =>
    exact monotone ((DenseSegment.step f.cursor (some a) H).value.signals.map
      DenseMix.publicSignal) f.history

/-- Transfer through both routing tests. Only their clock and report
counts at the end of the earlier execution are used. -/
theorem lift_boot (q laterCtl : Policy m) (n : Nat) (f : Frame) (H : Oracle)
    (go : DenseMix.proceed (DenseMix.run q n f H).value = true)
    (small : tick (DenseMix.run q n f H).value.history ≤ 6)
    (few : reports (DenseMix.run q n f H).value.history < 4) :
    let u := DenseGkrPosted.route q laterCtl
    tick f.history ≤ 6 ∧ reports f.history < 4 ∧
    (∀ k, DenseMix.run u (k+n) f H =
      pay (DenseMix.run q n f H).log (DenseMix.run u k (DenseMix.run q n f H).value H)) ∧
    (∀ r : DenseParallelFifth.Route m, r.prior = u → ∀ k,
      Earlier r H k (DenseMix.run q n f H).value → Earlier r H (k+n) f) := by
  induction n generalizing f with
  | zero =>
    rw [DenseMix.run] at small few ⊢
    exact ⟨small,few,fun _ => rfl,fun _ _ _ h => h⟩
  | succ n ih =>
    let u := DenseGkrPosted.route q laterCtl
    let d := DenseMix.advance f (q f.history) H
    have live := DenseMixedRetry.initial_live q (n+1) f H go
    rw [DenseMixedRetry.next_frame q f H n live] at go small few ⊢
    obtain ⟨lt,lr,rest,before⟩ := ih d.value go small few
    have inc := grow m f (q f.history) H
    have low := Nat.le_trans inc.1 lt
    have early := Nat.lt_of_le_of_lt inc.2 lr
    have eq : u f.history = q f.history := by
      rw [show u = DenseGkrPosted.route q laterCtl from rfl,DenseGkrPosted.route,ticks,
        ite_eq_left low]
    refine ⟨low,early,?_,?_⟩
    · intro k
      rw [Nat.add_succ,DenseMixedRetry.next_frame u f H (k+n) live,eq]
      change pay d.log (DenseMix.run u (k+n) d.value H) = _
      rw [rest,DenseMixedRetry.pay_pay]
      rfl
    · intro r same k h
      rw [Nat.add_succ,Earlier,same]
      change _ ∧ Earlier r H (k+n) (DenseMix.advance f (u f.history) H).value
      rw [eq]
      exact ⟨Or.inl (Nat.ne_of_lt early),before r same k h⟩

def setup (job : Masks.Job) (v : View) (e : Words) (inlineCap : Bool) (H : Oracle) :
    Setup := ⟨job,v,e,DenseGkrPosted.initial v e H,inlineCap⟩

def script (b : Setup) (H : Oracle) :=
  DenseGkrPosted.build b.job b.v b.e (DenseGkrPosted.publicKey b.start H)

def startFrame (b : Setup) (H : Oracle) := DenseGkrPosted.reached b.start (script b H) H

def startRows (b : Setup) (H : Oracle) : Rows :=
  (DenseDrawBoot.after b.start H).records.map DenseMixTrace.Row.worker ++
    (DenseGkrPosted.keys H (script b H)).map DenseMixTrace.Row.regular

def startLog (b : Setup) (H : Oracle) :=
  DenseDrawBoot.lookupLog b.start H ++ DenseDrawPolicy.ledger H (DenseGkrPosted.keys H (script b H))

def Header (b : Setup) (H : Oracle) :=
  b.start = DenseGkrPosted.initial b.v b.e H ∧ (DenseCausal.lead b.v).length = 138

def First (b : Setup) (js : Jobs) :=
  js.head?.map DenseDispatch.input = some (DenseLookup.initial b.start)

theorem count_push (H : Oracle) (f : Frame) (ks : List Words) :
    tick (ks.foldl (DenseDrawPolicy.push H) f).history = tick f.history ∧
    reports (ks.foldl (DenseDrawPolicy.push H) f).history = reports f.history := by
  induction ks generalizing f with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih => exact ih (DenseDrawPolicy.push H f k)

theorem start_length (b : Setup) (H : Oracle) :
    (startRows b H).length = (DenseGkrPosted.keys H (script b H)).length + 6 := by
  rw [startRows,List.length_append,List.length_map,List.length_map,Nat.add_comm]
  rfl

theorem start_port (h : Header b H) :
    At (startFrame b H) 6 1 ∧
    DenseGkrPosted.report b.job b.v b.e (startFrame b H).history = some (sent b H) := by
  obtain ⟨rep,cur,live,_⟩ := DenseGkrPosted.handoff b.start b.job b.v b.e H
  have count := count_push H (DenseDrawBoot.after b.start H) (DenseGkrPosted.keys H (script b H))
  refine ⟨⟨cur,live,count.1,count.2,le_rfl⟩,?_⟩
  rw [sent,DenseGkrPosted.journal]
  unfold startFrame script
  rw [h.1] at rep ⊢
  exact rep

theorem regular_events (xs : List Words) :
    (xs.map DenseMixTrace.Row.regular).flatMap DenseMixTrace.events = [] := by
  induction xs with
  | nil => rfl
  | cons k ks ih => exact ih

set_option maxHeartbeats 3500000 in
theorem boot (m : Nat) (h : Header b H) :
    Span (prior m b) H (First b) DenseMix.boot (startFrame b H) (startRows b H) (startLog b H) := by
  let q := DenseGkrPosted.caller m b.start b.job b.v b.e
  have info := (start_port h).1
  have e : DenseMix.run q (startRows b H).length DenseMix.boot H =
      ⟨startFrame b H,startLog b H⟩ := by
    have x := DenseGkrPosted.execute m b.start b.job b.v b.e H h.2 0
    dsimp only at x
    rw [Nat.add_zero] at x
    rw [DenseMix.run,DenseJournal.fixed,List.append_nil] at x
    rw [start_length]
    exact x
  have go : DenseMix.proceed (startFrame b H) = true := by
    rw [DenseMix.proceed,info.cur,info.live]; rfl
  obtain ⟨_,_,run,early⟩ := lift_boot q (respond m b) (startRows b H).length DenseMix.boot H
    (by rw [e]; exact go) (by rw [e]; exact info.clock.le)
    (by rw [e]; exact Nat.lt_of_le_of_lt info.count.le (by decide : 1 < 4))
  rw [e] at run early
  refine ⟨run,early,?_,?_⟩
  · rw [startRows,List.flatMap_append,regular_events,List.append_nil]
    exact (DenseDrawPolicy.pushAll H (DenseDrawBoot.after b.start H)
      (DenseGkrPosted.keys H (script b H))).2.2.2.1
  intro same js first tail
  subst H
  rw [startRows,List.append_assoc]
  have x := DenseGkrPosted.posted_exact m (respond m b) b.job b.v b.e h.2 js tail
  dsimp only at x
  unfold prior startFrame script
  rw [h.1]
  exact x.trans (and_iff_right (by rw [← h.1]; exact first))

theorem choice (m : Nat) (h : Header b H) :
    prior m b (startFrame b H).history = DenseGkrPosted.requestBatch m (sent b H) := by
  obtain ⟨info,seen⟩ := start_port h
  rw [prior,DenseGkrPosted.route,ticks,info.clock,ite_eq_left (Nat.le_refl _),
    DenseGkrPosted.caller,seen]

theorem stopped (m : Nat) (h : Header b H)
    (stop : ∀ z, (sent b H).status ≠ .ready z) (k : Nat) :
    let f := startFrame b H
    let z := DenseMix.run (prior m b) (k+1+(startRows b H).length) DenseMix.boot H
    z.log = startLog b H ∧ z.value.history = f.history := by
  have cmd := choice m h
  have halt : prior m b (startFrame b H).history = .stop := by
    rw [cmd,DenseGkrPosted.requestBatch]
    cases hs : (sent b H).status with
    | ready z => exact False.elim (stop z hs)
    | stopped => rfl
  have f := (start_port h).1
  have go : DenseMix.proceed (startFrame b H) = true := by rw [DenseMix.proceed,f.cur,f.live]; rfl
  have tail := DenseGkrPosted.stopped_rest _ H _ go halt k
  dsimp only
  rw [(boot m h).run,pay,tail.1,List.append_nil]
  exact ⟨rfl,tail.2⟩

/-! Chronological composition. The result record indexes a proof about
the run. It occurs in neither policy nor the setup passed to it. -/

abbrev Receipt := DenseSignal.Result

def folded (b : Setup) (H : Oracle) (r : Receipt) : Folded :=
  ⟨fromBatch b H r.l r.n r.d,r.k,r.s⟩

def second (r : Receipt) := batchInput r.l
def third (b : Setup) (H : Oracle) (r : Receipt) := (folded b H r).batch.work
def fourth (b : Setup) (H : Oracle) (r : Receipt) :=
  outsideInput (folded b H r) (capWords b (folded b H r) H)

def output (b : Setup) (H : Oracle) (r : Receipt) :=
  emit b (folded b H r) (capWords b (folded b H r) H) r.i r.b

def inputs (b : Setup) (H : Oracle) (r : Receipt) (js : Jobs) :=
  First b js ∧ Slot js 1 (second r) ∧ Slot js 2 (third b H r) ∧ Slot js 3 (fourth b H r)

structure Returns (b : Setup) (H : Oracle) (r : Receipt) : Prop where
  ready : (sent b H).status = .ready r.l
  batch : answer (DenseJournal.search (second r) H).value = some (r.n,r.d)
  fold : answer (DenseJournal.search (third b H r) H).value = some (r.k,r.s)
  outside : answer (DenseJournal.search (fourth b H r) H).value = some (r.i,r.b)

def batchTime (r : Receipt) := 6 + 2*r.n + 6
def foldTime (r : Receipt) := batchTime r + 2*r.k + 6
def finalTime (r : Receipt) := foldTime r + 2*r.i + 6

def rows (b : Setup) (H : Oracle) (r : Receipt) (keys : List Words) : Rows :=
  (((startRows b H ++ serialRows H (second r) 1 6 r.n) ++
    serialRows H (third b H r) 2 (batchTime r) r.k) ++ keys.map DenseMixTrace.Row.regular) ++
    serialRows H (fourth b H r) 3 (foldTime r) r.i

def log (b : Setup) (H : Oracle) (r : Receipt) : DensePrior.Log :=
  (((startLog b H ++ jobLog H (second r) r.n) ++ jobLog H (third b H r) r.k) ++
    capLog b (folded b H r) H) ++ jobLog H (fourth b H r) r.i

theorem restrict (a : Span p H A f g xs L) {B : Condition}
    (sub : ∀ js, B js → A js) : Span p H B f g xs L :=
  ⟨a.run,a.early,a.records,fun eq js ok => a.post eq js (sub js ok)⟩

theorem begin_batch (m : Nat) (h : Header b H) {z : Layer}
    (ready : (sent b H).status = .ready z)
    (slot : ∀ js, A js → Slot js 1 (batchInput z)) :
    Start m b A (startFrame b H) 6 1 (batchInput z) := by
  refine ⟨(start_port h).1,by decide,show (11:Nat) ≤ 16 by decide,?_,slot⟩
  rw [choice m h,DenseGkrPosted.requestBatch,ready]
  rfl

theorem begin_fold (m : Nat) (h : Header b H) {z : Layer} {d : Seed}
    (ready : (sent b H).status = .ready z)
    (win : answer (DenseJournal.search (batchInput z) H).value = some (n,d))
    (slot : ∀ js, A js → Slot js 2 (fromBatch b H z n d).work) :
    let g := result H (batchInput z) 6 1 (startFrame b H) n
    Start m b A g (6+2*n+6) 2 (fromBatch b H z n d).work ∧
      batchAt b g.history = some (fromBatch b H z n d) := by
  intro g
  have port := start_port h
  have atG := advance port.1 H (batchInput z) n
  have seen := batch_seen port.2 ready win
  exact ⟨⟨atG,by decide,show (7:Nat) ≤ 16 by decide,
    fold_decision atG (by omega) seen ⟨_,_,rfl⟩,slot⟩,seen⟩

theorem begin_outside (m : Nat) {ws : Words} (h : AtCap b f t y (.done ws))
    (slot : ∀ js, A js → Slot js 3 (outsideInput y ws)) :
    Start m b A f t 3 (outsideInput y ws) :=
  ⟨h.toAt,by decide,show (11:Nat) ≤ 16 by decide,cap_choice m h,slot⟩

variable {r : Receipt}

theorem through_fold (m : Nat) (h : Header b H)
    (ready : (sent b H).status = .ready r.l)
    (bs : answer (DenseJournal.search (second r) H).value = some (r.n,r.d))
    (fs : answer (DenseJournal.search (third b H r) H).value = some (r.k,r.s)) :
    ∃ g, Span (prior m b) H (inputs b H r) DenseMix.boot g
        ((startRows b H ++ serialRows H (second r) 1 6 r.n) ++
          serialRows H (third b H r) 2 (batchTime r) r.k)
        ((startLog b H ++ jobLog H (second r) r.n) ++ jobLog H (third b H r) r.k) ∧
      AtCap b g (foldTime r) (folded b H r) (initialCap b (folded b H r)) := by
  have a := restrict (boot m h) (B := inputs b H r) (fun _ ok => ok.1)
  have first := begin_batch m h ready (A := inputs b H r) (fun _ ok => ok.2.1)
  obtain ⟨next,seen⟩ := begin_fold m h ready bs (A := inputs b H r) (fun _ ok => ok.2.2.1)
  exact ⟨_,join (join a (serial first bs)) (serial next fs),
    fold_seen next.toAt seen next.bits fs⟩

theorem clock_length (h : Header b H) (ready : (sent b H).status = .ready r.l)
    (keys : List Words) :
    (rows b H r keys).length = finalTime r + 24 + keys.length := by
  have num : (DenseGkrPosted.keys H (script b H)).length = 24 := by
    rw [script,h.1]
    exact DenseGkrPosted.ready_count _ _ _ _ h.2 ready
  simp only [rows,List.length_append,List.length_map,start_length,num,serial_length,
    finalTime,foldTime,batchTime]
  omega

structure Arrival (m : Nat) (b : Setup) (H : Oracle) (r : Receipt)
    (f : Frame) (keys : List Words) : Prop where
  path : Span (prior m b) H (inputs b H r) DenseMix.boot f (rows b H r keys) (log b H r)
  visits_eq : keys.length = visits b
  fuel : (rows b H r keys).length = finalTime r + 24 + visits b
  time : At f (finalTime r) 4
  clear : DenseParallelFifth.view f.history = none
  actual : atFourth b f.history = some (output b H r)

theorem arrive (h : Header b H) (w : Returns b H r) (room : 192 ≤ m+10)
    (mode : b.inlineCap = true → H = concrete) :
    ∃ f keys, Arrival m b H r f keys := by
  obtain ⟨g,path,seen⟩ := through_fold (r := r) m h w.ready w.batch w.fold
  obtain ⟨z,keys,cap,last,len⟩ := cap_path (inputs b H r) seen room mode
  have next := begin_outside m last (A := inputs b H r) (fun _ ok => ok.2.2.2)
  refine ⟨result H (fourth b H r) (foldTime r) 3 z r.i,keys,
    ⟨join (join path cap) (serial next w.outside),len,?_,advance last.toAt H _ r.i,rfl,?_⟩⟩
  · rw [clock_length (r := r) h w.ready,len]
  · exact outside_seen last.seen w.outside (foldTime r)

theorem at_fifth (a : Arrival m b H r f ks) (sel : Selector) :
    let ctl := route m b sel
    let n := (rows b H r ks).length
    Earlier ctl H n DenseMix.boot ∧
    DenseParallelFifth.Ready ctl (DenseMix.run ctl.prior n DenseMix.boot H).value
      (output b H r).2 ∧
    (∀ k, DenseMix.run ctl.policy (k+n) DenseMix.boot H =
      pay (log b H r) (DenseMix.run ctl.policy k f H)) ∧
    ctl.policy f.history = .worker (.launch (DenseParallelFifth.spec (output b H r).2)) := by
  intro ctl n
  have early : Earlier ctl H n DenseMix.boot := by
    have e := a.path.early ctl rfl 0 (by rw [Earlier]; trivial)
    rw [Nat.zero_add] at e
    exact e
  have ready : DenseParallelFifth.Ready ctl f (output b H r).2 :=
    fourth_ready a.time a.clear a.actual m sel
  have eq : DenseMix.run ctl.prior n DenseMix.boot H = ⟨f,log b H r⟩ := exact_run a.path
  have go : DenseMix.proceed (DenseMix.run ctl.prior n DenseMix.boot H).value = true := by
    rw [eq]
    change DenseMix.proceed f = true
    rw [DenseMix.proceed,a.time.live,a.time.cur]; rfl
  refine ⟨early,by rw [eq]; exact ready,?_,DenseParallelFifth.launch_choice ready⟩
  intro k
  rw [DenseParallelFifth.splice ctl H n k _ early go,eq]

theorem posting (a : Arrival m b concrete r f ks) (sel : Selector)
    {js : Jobs} (bound : inputs b concrete r js) :
    posted (route m b sel).policy js (rows b concrete r ks) DenseMix.boot := by
  have valid := (a.path.post rfl js bound []).mpr (by trivial)
  rw [List.append_nil] at valid
  exact route_post (at_fifth a sel).1 valid

/-! Worker identities on the registered generated wire. Recover the
whole launch seed, including its array size, not just the eight lanes. -/

open DenseReceived (Verified Session)
open DensePrefixRead (chunk)
open DenseDispatch (low high)

variable {jobs : Masks.Jobs} {v : View} {e ref tape calls reads actions : Words}
  {u' : DenseWhir.Fold} {s : Session} {js : Jobs} {st ev : List NC4.Sparse.Byte}

theorem normalized (d : Seed) (sz : d.words.size = 8) :
    Seed.mk (List.ofFn d.get).toArray = d := by
  have arr : Array.ofFn d.get = d.words := by
    apply Array.ext
    · rw [Array.size_ofFn,sz]
    intro j _ hj
    rw [Array.getElem_ofFn,Seed.get,Array.getElem?_eq_getElem hj,Option.getD_some]
  rw [List.toArray_ofFn,arr]

theorem last_standard (ks : List DenseGkr.Kind) (l : Layer) (ws : Words) :
    (DensePrefixOnly.run Blake.hashes (ks ++ [.standard 8 34]) l ws).seed.words.size = 8 := by
  induction ks generalizing l ws with
  | nil =>
    rw [List.nil_append,DensePrefixOnly.run,DensePrefixOnly.run,DensePrefixOnly.layer]
    exact GkrReads.chain_size _ _
  | cons k ks ih =>
    rw [List.cons_append,DensePrefixOnly.run]
    exact ih _ _

theorem recovered_width (v : View) (e ws : Words) :
    (DensePrefixOnly.recover v e ws).seed.words.size = 8 := by
  have last : DenseGkr.plan = (DenseGkr.plan.take 22) ++ [.standard 8 34] := by
    decide +kernel
  rw [DensePrefixOnly.recover,last]
  exact last_standard _ _ _

theorem bind_slot (plan : DenseWorkers.inputs u'.s st ev = some js)
    (lt : i < 5) (sz : c.seed.words.size = 8)
    (loc : (((js.take 5).map DenseWorkers.Job.key).map DenseMixLaunch.shape)[i]? =
      some (DenseMixLaunch.spec c)) :
    Slot js i c := by
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_take_of_lt lt] at loc
  rw [Slot,List.getElem?_map]
  cases pos : js[i]? with
  | none => rw [pos] at loc; contradiction
  | some j =>
    rw [pos,Option.map_some,Option.map_some] at loc
    have seed := (DenseWinners.passing plan pos).2.2
    have info : (j.key.pre,j.key.bits) = (List.ofFn c.seed.get,c.bits) := Option.some.inj loc
    obtain ⟨pre,bits⟩ := Prod.mk.inj info
    rw [Option.map_some,DenseDispatch.input,seed,pre,bits,normalized c.seed sz]

def messages (b : Setup) (H : Oracle) (r : Receipt) :=
  DenseQuerySender.messages b.job b.v b.e r.l r.n r.d r.s H

def value (b : Setup) (r : Receipt) :=
  DenseQuerySender.data b.job r.d r.s r.b

theorem output_eq (b : Setup) (H : Oracle) (r : Receipt) :
    output b H r =
    (DenseQuerySender.encode (messages b H r) r.n r.k r.i (value b r),
      Blake.hashes.chain r.b (value b r)) := rfl

theorem emitted {seed : Seed}
    (hit : DenseQueryCall.launch b.job (DenseOutside.run b.job b.v b.e H).value = some seed) :
    ∃ r, Returns b H r ∧
      output b H r = ((DenseOutside.run b.job b.v b.e H).value.words,seed) := by
  obtain ⟨z,i,d,k,a,l,x,ready,bs,fs,os,_,wire,eq⟩ := DenseQuerySender.emitted hit
  refine ⟨⟨z,i,d,k,a,l,x⟩,⟨ready,bs,fs,os⟩,?_⟩
  rw [wire,← eq]
  rfl

theorem sizes (jobs : Masks.Jobs) (h : Header b H)
    (job : b.job = jobs 6) (top : Masks.TopOK b.v.tops = true) (w : Returns b H r) :
    DenseQuerySender.Sized (messages b H r) := by
  have start := DenseLaunch.through b.v b.e jobs H top h.2
  have ready : (DenseLaunch.gkr b.job b.v b.e H).value.status = .ready r.l := w.ready
  rw [← job,DensePassage.Reaches,ready] at start
  exact ⟨start.1,DenseProposal.width (mixed b (folded b H r))
    (DenseOpening.resume b.v b.e r.l DenseProposal.blank r.n r.d),
    (DenseBranches.total (mixed b (folded b H r)) (gamma r.s) H).1⟩

theorem prefix_words (size : DenseQuerySender.Sized (messages b H r)) :
    (output b H r).1.length = 9452 ∧ (value b r).length = 6 := by
  have six : (value b r).length = 6 := List.length_ofFn
  rw [output_eq]
  refine ⟨?_,six⟩
  simp [DenseQuerySender.encode,DenseQuerySender.nonce,size.1,size.2.1,size.2.2,six]

def Paid (js : Jobs) (r : Receipt) : Prop :=
  (DenseQuerySender.paid js)[1]? = some (DenseQuerySender.nonce r.n) ∧
  (DenseQuerySender.paid js)[2]? = some (DenseQuerySender.nonce r.k) ∧
  (DenseQuerySender.paid js)[3]? = some (DenseQuerySender.nonce r.i) ∧
  (DenseQuerySender.full js)[1]? = some (List.ofFn r.d) ∧
  (DenseQuerySender.full js)[2]? = some (List.ofFn r.s) ∧
  (DenseQuerySender.full js)[3]? = some (List.ofFn r.b)

theorem slots (jobs : Masks.Jobs) (h : Header b concrete)
    (job : b.job = jobs 6) (top : Masks.TopOK b.v.tops = true) (w : Returns b concrete r)
    (ys : Words)
    (ok : Verified b.v b.e ref ((output b concrete r).1 ++ ys) calls reads actions u' s)
    (plan : DenseWorkers.inputs u'.s st ev = some js) :
    inputs b concrete r js ∧ Slot js 4 (DenseParallelFifth.spec (output b concrete r).2) ∧
    s.opening.data = value b r ∧ s.opening.s.seed = (output b concrete r).2 ∧ Paid js r := by
  let a := messages b concrete r
  let xs := (output b concrete r).1 ++ ys
  have size : DenseQuerySender.Sized a := sizes jobs h job top w
  have seg := DenseQuerySender.pieces a size r.n r.k r.i (value b r) ys List.length_ofFn
  have wire : (output b concrete r).1 = DenseQuerySender.encode a r.n r.k r.i (value b r) := rfl
  dsimp only at seg
  rw [← wire] at seg
  obtain ⟨prev,bn,fnc,oc,val⟩ := seg
  have layer : DensePrefixOnly.recover b.v b.e a.gkr = r.l := by
    have ready : (DenseLaunch.gkr (jobs 6) b.v b.e concrete).value.status = .ready r.l := by
      rw [← job]
      exact w.ready
    have port := (DenseGenReturn.complete (jobs := jobs) top h.2 ready).2.2
    rw [← job] at port
    exact port
  have eq : xs.take 9294 = a.gkr.take 9294 := by
    rw [List.take_of_length_le size.1.le]
    exact prev.1.symm
  have recov := (DensePrefixProject.local_to_prefix b.v b.e eq).trans layer
  have bs : r.d = Statement.workSeed r.l.seed (low r.n) (high r.n) :=
    (DenseHarvest.concrete_return (show 11 ≤ 16 by decide) w.batch).1
  have fs : r.s = Statement.workSeed (Blake.hashes.chain r.d a.quadratic) (low r.k) (high r.k) :=
    (DenseHarvest.concrete_return (show 7 ≤ 16 by decide) w.fold).1
  have os : r.b = Statement.workSeed (Blake.hashes.chain r.s a.cap) (low r.i) (high r.i) :=
    (DenseHarvest.concrete_return (show 11 ≤ 16 by decide) w.outside).1
  have bt : DensePrefixFold.batch b.v b.e xs = r.d := by
    rw [DensePrefixFold.batch,DensePrefixRead.work,recov,bn,bs]; rfl
  have pf : DensePrefixFold.preFold b.v b.e xs = Blake.hashes.chain r.d a.quadratic := by
    rw [DensePrefixFold.preFold,DensePrefixRead.absorb,bt,← prev.2.1]
  have fd : DensePrefixFold.foldKey b.v b.e xs = r.s := by
    rw [DensePrefixFold.foldKey,pf,DensePrefixRead.work,fnc,fs]; rfl
  have ot : DensePrefixRead.absorb (DensePrefixFold.foldKey b.v b.e xs) xs 9316 128 =
      Blake.hashes.chain r.s a.cap := by
    rw [DensePrefixRead.absorb,fd,← prev.2.2]
  have od : DensePrefixQuery.outside b.v b.e xs = r.b := by
    rw [DensePrefixQuery.outside,ot,DensePrefixRead.work,oc,os]; rfl
  have qt : DensePrefixQuery.querySeed b.v b.e xs = (output b concrete r).2 := by
    rw [DensePrefixQuery.querySeed,DensePrefixRead.absorb,od,val]
    rfl
  have index : ((js.take 5).map DenseWorkers.Job.key).map DenseMixLaunch.shape =
      (DenseMixLaunch.seeds b.v b.e (xs.take 9452)).map DenseMixLaunch.spec :=
    DenseMixLaunch.first_five ok plan
  rw [DenseMixLaunch.earlier b.v b.e xs 9452 (le_refl _),DenseMixLaunch.seeds,
    DensePrefixCuts.layer b.v b.e xs (le_refl _),
    DensePrefixCuts.coefficients b.v b.e xs (le_refl _),
    DensePrefixCuts.cap b.v b.e xs (le_refl _),DensePrefixCuts.seed b.v b.e xs (le_refl _),
    recov,pf,ot,qt,← DenseGkrPosted.initial_eq,← h.1] at index
  have size0 : b.start.words.size = 8 := by
    rw [h.1,DenseGkrPosted.initial_eq,DenseGkr.incoming]
    exact DenseCascade.ordinary_size _
  have size1 : r.l.seed.words.size = 8 := by
    rw [← layer]
    exact recovered_width _ _ _
  have one : Slot js 0 (DenseLookup.initial b.start) :=
    bind_slot (c := DenseLookup.initial b.start) plan (by decide : 0 < 5) size0 (by rw [index]; rfl)
  have first : First b js := by
    rw [Slot,List.getElem?_map] at one
    rw [First,List.head?_eq_getElem?]
    exact one
  have secondOk : Slot js 1 (second r) :=
    bind_slot (c := second r) plan (by decide : 1 < 5) size1 (by rw [index]; rfl)
  have thirdOk : Slot js 2 (third b concrete r) :=
    bind_slot (c := third b concrete r) plan (by decide : 2 < 5) (GkrReads.chain_size r.d a.quadratic) (by rw [index]; rfl)
  have fourthOk : Slot js 3 (fourth b concrete r) :=
    bind_slot (c := fourth b concrete r) plan (by decide : 3 < 5) (GkrReads.chain_size r.s a.cap) (by rw [index]; rfl)
  have fifthOk : Slot js 4 (DenseParallelFifth.spec (output b concrete r).2) := by
    have sz : (output b concrete r).2.words.size = 8 := GkrReads.chain_size r.b (value b r)
    have fifth : Slot js 4 ⟨(output b concrete r).2,21⟩ :=
      bind_slot (c := ⟨(output b concrete r).2,21⟩) plan (by decide : 4 < 5) sz (by rw [index]; rfl)
    rw [DenseParallelFifth.spec,normalized _ sz]
    exact fifth
  have valEq := (DensePrefixQuery.before ok).2.2.1.trans val
  have seedEq := (DensePrefixQuery.before ok).2.2.2.1
  obtain ⟨batchSeen,foldSeen,outSeen⟩ :=
    DenseQuerySender.decoded ok size prev bn fnc oc layer bs fs os
  have paid := DenseQuerySender.slots ok plan
  rw [bn,fnc,oc,batchSeen,foldSeen,outSeen] at paid
  exact ⟨⟨first,secondOk,thirdOk,fourthOk⟩,fifthOk,valEq,seedEq.trans qt,paid⟩

/-! Fixed fuel, including the charged cap. No winning index or
success test is used to choose the mixed-call budget. -/

def budget : Nat := 30 + 3*(2*limit+6) + 2097136 + DenseParallelFifth.fuel

private theorem room_arith {i j k n v : Nat} (a : i < n) (b : j < n) (c : k < n)
    (size : v ≤ 2097136) :
    6 + 2*i + 6 + 2*j + 6 + 2*k + 6 + 24 + v ≤ 30 + 3*(2*n+6) + 2097136 := by
  omega

theorem room_for_fifth (a : Arrival m b H r f ks) (w : Returns b H r) :
    (rows b H r ks).length + DenseParallelFifth.fuel ≤ budget := by
  have n := (DenseHarvest.returned (show 11 ≤ 16 by decide) w.batch).2.1
  have k := (DenseHarvest.returned (show 7 ≤ 16 by decide) w.fold).2.1
  have i := (DenseHarvest.returned (show 11 ≤ 16 by decide) w.outside).2.1
  rw [a.fuel]
  exact Nat.add_le_add_right (room_arith n k i (v := visits b) (by unfold visits; split <;> decide)) _

theorem handoff (a : Arrival m b H r f ks) (w : Returns b H r) (sel : Selector) :
    let ctl := route m b sel
    let c := DenseParallelFifth.spec (output b H r).2
    ∃ notices' records reads k z,
      DenseParallelFifth.Started ctl H f c notices' records reads k z ∧
      DenseMix.run ctl.policy budget DenseMix.boot H =
        ⟨DenseParallelFifth.closed c (DenseParallelFifth.opening f c) notices' records k z,
          log b H r ++ reads⟩ ∧
      DenseBill.Account H c (z.lanes.map DenseWorkers.Lane.count) reads ∧
      DenseMinimum.ResultOK H c reads z.best := by
  intro ctl c
  obtain ⟨old,ready,_⟩ := at_fifth a sel
  have z := DenseParallelFifth.from_boot ctl H (rows b H r ks).length budget
    old ready (room_for_fifth a w)
  have eq : DenseMix.run ctl.prior (rows b H r ks).length DenseMix.boot H =
      ⟨f,log b H r⟩ := exact_run a.path
  rw [eq] at z
  exact z

open DenseAffineBase (leaves)

def config (jobs : Masks.Jobs) (base : View) (e : Words) (localCap : Bool) (H : Oracle) :=
  setup (jobs 6) (DenseSavedCall.source jobs base H) e localCap H

/-- On the original ordinary table, generate the initial cap, then
read the header, then run the routed controller. Includes failed paths. -/
def publicWith (bound m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words) (sel : Selector) :=
  nextCall (DenseDepot.build (leaves jobs)) fun img =>
    let view := DenseBaseCall.input base img
    nextCall (DenseJournal.read (DenseLookup.header view e)) fun seed =>
      DenseMix.run (route m ⟨jobs 6,view,e,seed,false⟩ sel).policy bound DenseMix.boot

def publicRun := publicWith budget

theorem checked (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words) (sel : Selector)
    (room : base.tops.length + e.length + 128 ≤ m+10) :
    DenseJournal.Checked m (publicRun m jobs base e sel) := by
  unfold publicRun publicWith
  apply DenseJournal.compose (DenseDepot.checked (m := m) (f := leaves jobs)
    (DenseGather.width (DenseSerialFFT.columns jobs)) (by omega))
  intro img
  refine DenseJournal.compose (DenseJournal.ordinary ?_) ?_
  · simp only [DenseLookup.header,DenseBaseCall.input,List.length_append,List.length_take]
    omega
  · intro seed
    exact DenseMix.checked ..

theorem all_tables (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words) (sel : Selector)
    (room : base.tops.length + e.length + 128 ≤ m+10) :
    let p := publicRun m jobs base e sel
    (∑ path ∈ DenseJournal.paths m p, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (checked m jobs base e sel room)

private theorem with_header {α : Type} (x : DenseJournal.Call α)
    (k : α → Words) (g : α → Seed → DenseJournal.Call Frame) (H : Oracle) :
    let a := x H
    let d := k a.value
    let y := g a.value (DenseJournal.read d H).value H
    nextCall x (fun w => nextCall (DenseJournal.read (k w)) (g w)) H =
      ⟨y.value,a.log ++ (.full d (H d) :: y.log)⟩ := rfl

theorem ordered (bound m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words)
    (sel : Selector) (H : Oracle) :
    let b := config jobs base e false H
    let pre := DenseLookup.header b.v e
    let z := DenseMix.run (route m b sel).policy bound DenseMix.boot H
    publicWith bound m jobs base e sel H =
      ⟨z.value,(DenseDepot.build (leaves jobs) H).log ++ (.full pre (H pre) :: z.log)⟩ := by
  dsimp only [publicWith,config,setup,DenseSavedCall.source,DenseGkrPosted.initial]
  have eq := with_header (DenseDepot.build (leaves jobs))
    (fun img => DenseLookup.header (DenseBaseCall.input base img) e)
    (fun img seed => DenseMix.run
      (route m ⟨jobs 6,DenseBaseCall.input base img,e,seed,false⟩ sel).policy
      bound DenseMix.boot) H
  dsimp only at eq
  exact eq

theorem on_launch (jobs : Masks.Jobs) (base : View) (e : Words) (H : Oracle)
    (eight : base.tops.length = 8) (top : Masks.TopOK base.tops = true)
    (room : 192 ≤ m+10) {d : Seed}
    (hit : DenseQueryCall.launch (jobs 6)
      (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs base H) e H).value = some d)
    (localCap : Bool) (mode : localCap = true → H = concrete) :
    let b := config jobs base e localCap H
    ∃ r f keys, Returns b H r ∧ Arrival m b H r f keys ∧
      atFourth b f.history = some ((DenseOutside.run b.job b.v e H).value.words,d) ∧
      output b H r = ((DenseOutside.run b.job b.v e H).value.words,d) ∧
      (output b H r).1.length = 9452 ∧ (value b r).length = 6 := by
  intro b
  have hdr : Header b H := ⟨rfl,DenseGkrPosted.lead_size jobs base H eight⟩
  obtain ⟨r,w,eq⟩ := emitted (b := b) hit
  obtain ⟨f,keys,path⟩ := arrive hdr w room mode
  exact ⟨r,f,keys,w,path,path.actual.trans (congrArg some eq),eq,
    prefix_words (sizes jobs hdr rfl top w)⟩

variable {a : DenseContest.Policy} {pkt : DenseSqueeze.Packet} {base : View}

/-- The six words and the seed are already emitted on the mixed side
before a single fifth-worker step. The independent submitted tail is
used only in the receipt projection below. -/
theorem issued (eight : base.tops.length = 8) (top : Masks.TopOK base.tops = true)
    (room : 192 ≤ m+10)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs a base e H).value = some pkt)
    (localCap : Bool) (mode : localCap = true → H = concrete) :
    let b := config jobs base e localCap H
    ∃ r f keys, Returns b H r ∧ Arrival m b H r f keys ∧
      (output b H r).1.length = 9452 ∧ (value b r).length = 6 ∧
      (output b H r).1 = (DenseOutside.run b.job b.v e H).value.words ∧
      DenseQueryCall.launch b.job (DenseOutside.run b.job b.v e H).value = some (output b H r).2 := by
  intro b
  obtain ⟨z,w,x,success⟩ := DenseIssuedRun.necessary ok
  obtain ⟨bs,fs⟩ := DenseSavedCall.produced success
  have hit := DenseQueryCall.launched bs fs success.outside
  obtain ⟨r,f,keys,win,path,_,eq,length,six⟩ :=
    on_launch jobs base e H eight top room hit localCap mode
  exact ⟨r,f,keys,win,path,length,six,congrArg Prod.fst eq,
    hit.trans (congrArg (fun p : Words × Seed => some p.2) eq.symm)⟩

/-- The prefix of the generated wire is a conclusion. In particular,
there is no posting premise for any of the first four workers. -/
theorem receipt (eight : base.tops.length = 8) (top : Masks.TopOK base.tops = true)
    (room : 192 ≤ m+10)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs a base e concrete).value = some pkt)
    (ys : Words)
    (verified : Verified (DenseBaseComplete.view (DenseSerialFFT.columns jobs) base)
      e ref (DenseKeptWire.wire jobs a base e ++ ys) calls reads actions u' s)
    (plan : DenseWorkers.inputs u'.s st ev = some js)
    (localCap : Bool) (sel : Selector) :
    let b := config jobs base e localCap concrete
    let tape := DenseKeptWire.wire jobs a base e ++ ys
    ∃ r f keys, Returns b concrete r ∧ Arrival m b concrete r f keys ∧
      atFourth b f.history = some (tape.take 9452,s.opening.s.seed) ∧
      tape.take 9452 = (output b concrete r).1 ∧
      chunk tape 9446 6 = value b r ∧ s.opening.data = value b r ∧
      inputs b concrete r js ∧ Paid js r ∧ Slot js 4 (DenseParallelFifth.spec s.opening.s.seed) ∧
      posted (route m b sel).policy js (rows b concrete r keys) DenseMix.boot ∧
      Earlier (route m b sel) concrete (rows b concrete r keys).length DenseMix.boot ∧
      DenseParallelFifth.Ready (route m b sel) f s.opening.s.seed ∧
      (route m b sel).policy f.history =
        .worker (.launch (DenseParallelFifth.spec s.opening.s.seed)) := by
  intro b tape
  obtain ⟨r,f,keys,w,path,size,_,wire,hit⟩ :=
    issued eight top room ok localCap (fun _ => rfl)
  have hdr : Header b concrete := ⟨rfl,DenseGkrPosted.lead_size jobs base concrete eight⟩
  let view := DenseBaseComplete.view (DenseSerialFFT.columns jobs) base
  obtain ⟨tail,cut⟩ := DenseQuerySender.tail_exists (leaves jobs) a (jobs 6) view e ys
    (seed := (output b concrete r).2) hit
  have decomp : tape = (output b concrete r).1 ++ tail := by
    rw [wire]
    exact cut
  have words : tape.take 9452 = (output b concrete r).1 := by
    rw [decomp,← size,List.take_left]
  have read : Verified b.v b.e ref ((output b concrete r).1 ++ tail) calls reads actions u' s := by
    rw [← decomp]
    exact verified
  obtain ⟨fits,fifth,val,seed,paid⟩ := slots jobs hdr rfl top w tail read plan
  have found : chunk tape 9446 6 = value b r :=
    (DensePrefixQuery.before verified).2.2.1.symm.trans val
  have ready := fourth_ready path.time path.clear path.actual m sel
  refine ⟨r,f,keys,w,path,?_,words,found,val,fits,paid,?_,posting path sel fits,
    (at_fifth path sel).1,?_,?_⟩
  · rw [path.actual,words,seed]
  · rw [seed]
    exact fifth
  · rw [seed]
    exact ready
  · rw [seed]
    exact DenseParallelFifth.launch_choice ready

/-- Offer read from this policy's suspension. Both fields are in the
same public result before the fifth worker is launched. -/
def forecast (jobs : Masks.Jobs) (b : Setup) (hs : List Notice) : Option DenseQueryForecast.Post :=
  (atFourth b hs).map fun q => ⟨q.2,⟨jobs,b.v,b.e,q.1⟩⟩

theorem forecast_eq (jobs : Masks.Jobs) (sel : Selector)
    (ok : Verified b.v b.e ref tape calls reads actions u' s)
    (seen : atFourth b f.history = some (tape.take 9452,s.opening.s.seed))
    (ready : DenseParallelFifth.Ready (route m b sel) f s.opening.s.seed) :
    let post := DenseQueryForecast.snapshot jobs b.v b.e tape
    forecast jobs b f.history = some post ∧
      (route m b sel).policy f.history = .worker (.launch post.spec) := by
  have seed : DenseFramePath.pre b.v b.e tape = s.opening.s.seed := by
    rw [DenseFramePath.pre,DensePrefixCuts.seed b.v b.e tape (le_refl _)]
    exact (DensePrefixQuery.before ok).2.2.2.1.symm
  simp only [forecast,seen,Option.map_some,DenseQueryForecast.snapshot,seed]
  exact ⟨trivial,DenseParallelFifth.launch_choice ready⟩

/-- For a live prefix, posting any additional recorded rows reduces
to posting them at exactly its final frame. -/
theorem suffix {xs : Rows} (p : Policy m) (js : Jobs) (tail : Rows)
    (yes : posted p js xs f)
    (live : DenseMix.proceed (DenseMix.run p xs.length f concrete).value = true) :
    posted p js (xs ++ tail) f ↔
      posted p js tail (DenseMix.run p xs.length f concrete).value := by
  induction xs generalizing f with
  | nil => rw [List.nil_append,List.length_nil,DenseMix.run]; rfl
  | cons x xs ih =>
    rw [List.length_cons] at live ⊢
    have go := DenseMixedRetry.initial_live p _ f concrete live
    rw [DenseMixedRetry.next_frame _ _ _ _ go] at live ⊢
    rw [posted] at yes
    rw [List.cons_append,posted,and_iff_right yes.1]
    exact ih yes.2 live

theorem strip (a : Arrival m b concrete r f ks) (sel : Selector)
    (valid : inputs b concrete r js) (tail : Rows) :
    let p := (route m b sel).policy
    posted p js (rows b concrete r ks ++ tail) DenseMix.boot ↔ posted p js tail f := by
  intro p
  have path : DenseMix.run p (rows b concrete r ks).length DenseMix.boot concrete =
      ⟨f,log b concrete r⟩ := by
    have z := (at_fifth a sel).2.2.1 0
    rw [Nat.zero_add,DenseMix.run,DenseJournal.fixed,pay,List.append_nil] at z
    exact z
  have go : DenseMix.proceed (DenseMix.run p (rows b concrete r ks).length
      DenseMix.boot concrete).value = true := by
    rw [path]
    change DenseMix.proceed f = true
    rw [DenseMix.proceed,a.time.live,a.time.cur]; rfl
  have eq := suffix p js tail (posting a sel valid) go
  rw [path] at eq
  exact eq

/-- Direct adapter to the independent fourth-return proof. Its fit
obligation is now only the suffix, starting from the computed frame.
The global event/authorization check is kept intact. -/
theorem query_sender (eight : base.tops.length = 8) (top : Masks.TopOK base.tops = true)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs a base e concrete).value = some pkt)
    (ys : Words)
    (verified : Verified (DenseBaseComplete.view (DenseSerialFFT.columns jobs) base)
      e ref (DenseKeptWire.wire jobs a base e ++ ys) calls reads actions u' s)
    (plan : DenseWorkers.inputs u'.s st ev = some js)
    (localCap : Bool) (sel : Selector) {j : DenseWorkers.Job} {tail : Rows}
    (path : Arrival m (config jobs base e localCap concrete) concrete r f ks)
    (valid : inputs (config jobs base e localCap concrete) concrete r js)
    (cut : DenseMixCut.Fifth js (rows (config jobs base e localCap concrete) concrete r ks ++ tail) j)
    (rest : posted (route m (config jobs base e localCap concrete) sel).policy js tail f)
    (fuel : (rows (config jobs base e localCap concrete) concrete r ks ++ tail).length ≤ n) :
    let b := config jobs base e localCap concrete
    let view := DenseBaseComplete.view (DenseSerialFFT.columns jobs) base
    let src : DenseQuerySender.Source := fun _ => DenseQuerySender.staged (jobs 6) view e concrete
    let tape := DenseKeptWire.wire jobs a base e ++ ys
    DenseQueryForecast.Online jobs view e tape js j (route m b sel).policy
      (rows b concrete r ks ++ tail).length n
      (DenseQuerySender.packet jobs view e ref src (DenseQuerySender.physical (jobs 6))) := by
  have fit := (strip path sel valid tail).mpr rest
  exact (DenseQuerySender.issued top eight ok ys verified plan cut fit fuel).1

/-! Compare the actual chronological bill to the pre-existing sender.
The ordinary cap is present here in full. No cancellation of equal
queries and no reordering of work probes is used. -/

theorem prefix_bill (H : Oracle) (c : Input) (z : DenseDriver.Result) (i n : Nat) :
    probes H c i ++ (DenseSerial.Run.prefixOf H c 0 0 z i n).reads =
      probes H c (i+n) ++ z.reads := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have eq := ih (i+1)
    rw [DenseMixedRetry.probes_succ,List.append_assoc,List.singleton_append,
      show i+1+n = i+(n+1) by omega] at eq
    rw [DenseSerial.Run.prefixOf]
    exact eq

theorem bill_at (bits : c.bits ≤ 16) (endAt : DenseSerial.EndAt H c n) :
    (DenseJournal.search c H).log =
      if n < limit then jobLog H c n else probes H c n := by
  have entries : (DenseJournal.search c H).log = (DenseJournal.search c H).value.reads := by
    rw [DenseJournal.search]
  rw [entries,DenseHarvest.computed bits endAt]
  let z := DenseSerial.Run.ending H c 0 0 n
  have eq := prefix_bill H c z 0 n
  rw [Nat.zero_add] at eq
  change (DenseSerial.Run.prefixOf H c 0 0 z 0 n).reads = _
  have payEq : (DenseSerial.Run.prefixOf H c 0 0 z 0 n).reads =
      probes H c n ++ z.reads := eq
  rw [payEq]
  by_cases less : n < limit
  · rw [ite_eq_left less,jobLog,DenseMixedRetry.probes_succ,List.append_assoc]
    unfold z
    rw [DenseSerial.Run.ending,ite_eq_left less]
    rfl
  · rw [ite_eq_right less]
    unfold z
    rw [DenseSerial.Run.ending,ite_eq_right less]
    exact List.append_nil _

theorem bill_win {d : Seed} (bits : c.bits ≤ 16)
    (win : answer (DenseJournal.search c H).value = some (n,d)) :
    (DenseJournal.search c H).log = jobLog H c n := by
  obtain ⟨endAt,lt,_⟩ := DenseHarvest.returned bits win
  rw [bill_at bits endAt,ite_eq_left lt]

theorem bill_stop (bits : c.bits ≤ 16)
    (miss : answer (DenseJournal.search c H).value = none) :
    (DenseJournal.search c H).log = probes H c limit := by
  have last : DenseSerial.EndAt H c limit :=
    ⟨le_rfl,(DenseHarvest.exhausted bits miss).1,fun lt => False.elim (Nat.lt_irrefl _ lt)⟩
  rw [bill_at bits last,ite_eq_right (Nat.lt_irrefl _)]

private theorem log_join (pre : DenseDriver.Exposure) (aa bb cc dd ee : DensePrior.Log) :
    (((pre :: aa) ++ bb) ++ cc) ++ (dd ++ ee) =
      pre :: ((((aa ++ bb) ++ cc) ++ dd) ++ ee) := by
  simp only [List.cons_append,List.append_assoc]

private theorem bill_header (h : Header b H) :
    (DenseLaunch.gkr b.job b.v b.e H).log =
      .full (DenseLookup.header b.v b.e) (H (DenseLookup.header b.v b.e)) :: startLog b H := by
  simp only [DenseGkrPosted.journal,startLog,script,h.1,DenseGkrPosted.generated]

private theorem bill_proposal (w : Returns b H r) :
    (DenseProposal.produce b.job b.v b.e H).log =
      ((DenseLaunch.gkr b.job b.v b.e H).log ++ (DenseJournal.search (second r) H).log) ++
        (DenseJournal.search (third b H r) H).log := by
  have ready : (DenseLaunch.gkr b.job b.v b.e H).value.status = .ready r.l := w.ready
  rw [DenseProposal.issued (n := r.n) (d := r.d) ready w.batch]
  dsimp only [second,third,batchInput,folded,fromBatch,makeBatch]

private theorem bill_outside {r : Receipt}
    (bs : (DenseProposal.produce b.job b.v b.e H).value.batch.bind answer = some (r.n,r.d))
    (fs : (DenseProposal.produce b.job b.v b.e H).value.fold.bind answer = some (r.k,r.s)) :
    (DenseOutside.run b.job b.v b.e H).log = (DenseProposal.produce b.job b.v b.e H).log ++
      ((DenseBranches.make (mixed b (folded b H r)) (gamma r.s) H).log ++
      (DenseJournal.search (fourth b H r) H).log) := by
  rw [DenseOutside.issued bs fs]
  dsimp only [fourth,outsideInput,capWords,DenseQueryCall.cap,mixed,folded,fromBatch,makeBatch]

private theorem paid_returns (w : Returns b H r) :
    let q := DenseProposal.produce b.job b.v b.e H
    q.value.batch.bind answer = some (r.n,r.d) ∧ q.value.fold.bind answer = some (r.k,r.s) := by
  have ready : (DenseLaunch.gkr b.job b.v b.e H).value.status = .ready r.l := w.ready
  exact DenseSavedCall.project (DenseProposal.issued ready w.batch) w.batch w.fold

private theorem paid_batch (w : Returns b H r) :
    (DenseJournal.search (second r) H).log = jobLog H (second r) r.n :=
  bill_win (show (second r).bits ≤ 16 by change 11 ≤ 16; decide) w.batch

private theorem paid_fold (w : Returns b H r) :
    (DenseJournal.search (third b H r) H).log = jobLog H (third b H r) r.k :=
  bill_win (show (third b H r).bits ≤ 16 by change 7 ≤ 16; decide) w.fold

private theorem paid_final (w : Returns b H r) :
    (DenseJournal.search (fourth b H r) H).log = jobLog H (fourth b H r) r.i :=
  bill_win (show (fourth b H r).bits ≤ 16 by change 11 ≤ 16; decide) w.outside

theorem generated_bill (h : Header b H) (w : Returns b H r)
    (charged : b.inlineCap = false) :
    let pre := DenseLookup.header b.v b.e
    (DenseOutside.run b.job b.v b.e H).log = .full pre (H pre) :: log b H r := by
  intro pre
  obtain ⟨bs,fs⟩ := paid_returns w
  have first := bill_proposal w
  have start := bill_header h
  have all := bill_outside (b := b) (r := r) bs fs
  rw [all,first,start,paid_batch w,paid_fold w,paid_final w]
  have capLogEq : capLog b (folded b H r) H =
      (DenseBranches.make (mixed b (folded b H r)) (gamma r.s) H).log := by
    simp only [capLog,charged,Bool.false_eq_true,↓reduceIte,folded]
  rw [log,capLogEq]
  exact log_join (.full pre (H pre)) (startLog b H) (jobLog H (second r) r.n)
    (jobLog H (third b H r) r.k)
    (DenseBranches.make (mixed b (folded b H r)) (gamma r.s) H).log
    (jobLog H (fourth b H r) r.i)

theorem bill_through_four (h : Header b H) (w : Returns b H r)
    (charged : b.inlineCap = false) (a : Arrival m b H r f ks) (sel : Selector) :
    let head := DenseLookup.header b.v b.e
    let z := DenseMix.run (route m b sel).policy (rows b H r ks).length DenseMix.boot H
    z.value = f ∧ .full head (H head) :: z.log = (DenseOutside.run b.job b.v b.e H).log := by
  have mid := (at_fifth a sel).2.2.1 0
  rw [Nat.zero_add,DenseMix.run,DenseJournal.fixed,pay,List.append_nil] at mid
  dsimp only
  rw [mid,generated_bill h w charged]
  exact ⟨rfl,rfl⟩

#print axioms empty
#print axioms join
#print axioms exact_run
#print axioms worker
#print axioms ordinary
#print axioms route_post
#print axioms single
#print axioms tree_calls
#print axioms forest_calls
#print axioms ticks
#print axioms later
#print axioms progress
#print axioms recovered
#print axioms advance
#print axioms fold_decision
#print axioms attempts_length
#print axioms serial_length
#print axioms start_job
#print axioms next_issue
#print axioms attempt
#print axioms prefix_jobs
#print axioms finish_job
#print axioms serial
#print axioms exhausted
#print axioms cap_choice
#print axioms feed
#print axioms cap_fed
#print axioms cap_path
#print axioms batch_seen
#print axioms fold_seen
#print axioms outside_seen
#print axioms fourth_ready
#print axioms monotone
#print axioms grow
#print axioms lift_boot
#print axioms count_push
#print axioms start_length
#print axioms start_port
#print axioms regular_events
#print axioms boot
#print axioms choice
#print axioms stopped
#print axioms restrict
#print axioms begin_batch
#print axioms begin_fold
#print axioms begin_outside
#print axioms through_fold
#print axioms clock_length
#print axioms arrive
#print axioms at_fifth
#print axioms posting
#print axioms normalized
#print axioms last_standard
#print axioms recovered_width
#print axioms bind_slot
#print axioms output_eq
#print axioms emitted
#print axioms sizes
#print axioms prefix_words
#print axioms slots
#print axioms room_for_fifth
#print axioms handoff
#print axioms checked
#print axioms all_tables
#print axioms ordered
#print axioms on_launch
#print axioms issued
#print axioms receipt
#print axioms forecast_eq
#print axioms suffix
#print axioms strip
#print axioms query_sender
#print axioms prefix_bill
#print axioms bill_at
#print axioms bill_win
#print axioms bill_stop
#print axioms generated_bill
#print axioms bill_through_four

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseBatchPosting
