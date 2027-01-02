import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDensePhysicalStream
import NativeWorkActionReadback
import NativeWorkAppDenseArrival
import NativeWorkAppDenseCorrespond
import NativeWorkAppDenseGenReturn
import NativeWorkAppDenseFoldSeries
import NativeWorkAppDenseParabola
import NativeWorkAppDenseRetainedPrior
import NativeWorkAppDensePrefixQuery

/-!
FF09. Registered prefix and sixth action readback.

One registered standalone recording. Prepare the small files with
ActionReadback and process each chunk with the physical inspector.
The tape cursor is computable on an independent submission. Rebuild
the generated base from earlier records and four paid responses.
Reduce an optional file of pre-coefficient evaluations separately.
File names and markers cannot establish producer provenance.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorReadback

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf)
open Blocks.Concrete CPU.Bridge.Sequence
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open Observed (Observation Op)
open DenseWorkers (Job State Pool)
open DenseWhir (Fold Term)
open DenseDispatch (Input input concrete key Command Oracle)
open DenseReceived (Session Verified)
open DensePhysicalStream (Audit Trace readChunks beginAudit)
open DensePhysicalPrefix (Arbiter authorize)
open DenseRegisteredPrior (Capture Checked Review Opened)
open DenseFifthDelivery (baseView)
open DenseWinners (winner)
open DenseVectors (Col)
open Ext (Elem)

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseDispatch.concrete DenseMix.run DenseJournal.search
attribute [local irreducible] DenseDepot.build DenseSerialFFT.columns DenseLaunch.gkr
attribute [local irreducible] DenseBranches.make DenseMixing.mix DenseOutside.value
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseQueryCall.run
attribute [local irreducible] DenseContest.search DenseBaseCall.run DenseSqueeze.packet
attribute [local irreducible] DenseFifthDelivery.run DenseNextCommit.run DenseWhir.replay
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done DenseWorkers.advance
attribute [local irreducible] DenseRank.cost DenseBatchPosting.budget
attribute [local irreducible] DenseWhir.front DenseWhir.update DenseWhir.foldOne
attribute [local irreducible] DenseWhir.ordered DensePrefixOnly.recover DenseDriver.run

variable {x : ActionReadback.Data} {p : ActionReadback.Prepared} {bs : ActionReadback.Bytes}
variable {es : List ConcreteActions.Event} {os : List Observation} {js : List Job}
variable {a : Capture} {u : Fold} {s : Session} {stop : State} {j k : Job}
variable {arb : Arbiter} {audit : Audit} {reader : ObservationWire.Stream}
variable {jobs : Masks.Jobs} {m : Nat}

def capture (x : ActionReadback.Data) (bs : ActionReadback.Bytes) : Capture :=
  ⟨x.owner,x.challenges,ActionReadback.reference x,x.proof,x.requests,x.reads,x.actions,
    bytesOf x.memStarts,bytesOf x.memEvents,bytesOf x.starts,bytesOf x.events,bs⟩

def sources (x : ActionReadback.Data) : DensePhysicalStream.Sources :=
  ⟨x.owner,x.memStarts,x.memEvents,x.challenges,x.products,x.proof,x.requests,
    x.reads,x.actions,x.starts,x.events,x.advances⟩

theorem same_plan (h : ActionReadback.Bound x p es) :
    DensePhysicalStream.readPlan (sources x) = some (p.jobs,p.draws) := by
  obtain ⟨r,mem,ok⟩ := h.entry.memory
  obtain ⟨top,draw⟩ := Bool.and_eq_true_iff.mp ok
  have rep := h.entry.replay
  unfold ActionReadback.reference at rep
  simp only [DensePhysicalStream.readPlan,sources,DensePhysicalStream.reference,
    h.entry.owner,mem,draw,top,rep,h.clock,Bind.bind,guard,↓reduceIte,pure,Option.bind_some]

/-- Only the 192 words for slot six from the product file are the
reference of this component. They occupy tape positions 138 to 329.
Neither the product frame nor the submitted transcript is a recording
of all the suffix evaluations made by the prover. -/
theorem product_slice (h : ActionReadback.Bound x p es) :
    (x.proof.drop 138).take 192 = (x.products.drop (192*6)).take 192 ∧
      x.proof.take 136 = p.view.tops ++ p.view.init := by
  obtain ⟨_,verified⟩ := DenseReceived.extract h.entry.replay
  have rep := DenseWhir.from_prefix verified.front
  have frame := (DenseGkr.checked_prefix rep).1
  simp only [DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at rep
  obtain ⟨_,start,_⟩ := rep
  obtain ⟨_,_,lead,_⟩ := DenseGkr.checked_front start
  exact ⟨frame,lead⟩

theorem inspected {y : ActionReadback.Result} (h : ActionReadback.Evidence x bs y es os) :
    (capture x bs).inspect = some (y.plan.fold,y.plan.jobs,os,y.last.worker) := by
  have parsed := (App.canonical_owner h.bound.entry.owner).2.2.2.2
  have ended : DenseWorkers.done y.last.worker os.length = true := by
    rw [h.measured.count]
    exact h.measured.done
  have accept : (capture x bs).accept = true := h.bound.registration
  simp only [Capture.inspect,accept]
  simp only [capture,parsed,h.bound.entry.replay,h.bound.jobs,h.measured.decode,
    h.measured.replay,ended,Bind.bind,Option.bind_some,guard,↓reduceIte,pure]

structure Measured (arb : Arbiter) (x : ActionReadback.Data) (p : ActionReadback.Prepared)
    (bs : ActionReadback.Bytes) (reader : ObservationWire.Stream) (audit : Audit)
    (es : List ConcreteActions.Event) (os : List Observation) : Prop where
  actions : ActionReadback.Evidence x bs ⟨p,⟨reader,audit.worker⟩⟩ es os
  physical : DensePhysicalStream.readPlan (sources x) = some (p.jobs,p.draws)
  inspected : (capture x bs).inspect = some (p.fold,p.jobs,os,audit.worker)
  agreed : audit.agreed = authorize arb p.jobs os
  races : audit.races = (DensePhysicalStream.decisions (DensePhysicalStream.boot p.jobs) os).length
  records : (DenseControl.expose p.jobs os concrete).records = os
  reads : (DenseControl.expose p.jobs os concrete).reads = os.flatMap (DenseControl.bill p.jobs)

theorem joined (prep : ActionReadback.prepare x = some p)
    (trace : Trace arb p.jobs bs reader audit) (eof : ObservationWire.finish reader = true)
    (done : DenseWorkers.done audit.worker reader.count = true) :
    ∃ es os, Measured arb x p bs reader audit es os := by
  obtain ⟨events,h⟩ := ActionReadback.prepared prep
  obtain ⟨obs,ev⟩ := ActionReadback.measured (c := ⟨reader,audit.worker⟩) h
    (DensePhysicalStream.segments trace) (Bool.and_eq_true_iff.mpr ⟨eof,done⟩)
  obtain ⟨_,_,_,_,ys,dec,_,_,_,_,_,agree,races,records,reads,_⟩ :=
    DensePhysicalStream.checked h.clock trace eof done
  have eq : ys = obs := Option.some.inj (dec.symm.trans ev.measured.decode)
  subst ys
  exact ⟨events,obs,ev,same_plan h,inspected ev,agree,races,records,reads⟩

theorem files {raw : ActionReadback.Raw} {chunks : List ActionReadback.Bytes}
    (decoded : ActionReadback.unpack raw = some x)
    (prep : ActionReadback.prepare x = some p)
    (stream : readChunks arb ObservationWire.initial (beginAudit p.jobs) chunks =
      some (reader,audit))
    (endOK : (ObservationWire.finish reader && DenseWorkers.done audit.worker reader.count) = true) :
    raw = x.map bytesOf ∧
      ∃ events obs, Measured arb x p chunks.flatten reader audit events obs := by
  have trace := DensePhysicalStream.read_chunks (.start (js := p.jobs)) stream
  rw [List.nil_append] at trace
  obtain ⟨eof,done⟩ := Bool.and_eq_true_iff.mp endOK
  exact ⟨ActionReadback.unpack_iff.mp decoded,joined prep trace eof done⟩

/-! Compute the end of the base opening from the ordered queries. -/

def queryRaw (v : View) (e tape : Words) : Words :=
  (Gkr.draw Blake.hashes (DensePrefixRead.work
    (DensePrefixQuery.querySeed v e tape) tape 9452) 31).1

def width (v : View) (e tape : Words) : Nat :=
  DenseTapeCut.count DenseBoundary.base
    (DenseWhir.ordered DenseBoundary.base (queryRaw v e tape)) []

def offset (x : ActionReadback.Data) := 9454 + width (App.parse x.owner) x.challenges x.proof

def actionBody (x : ActionReadback.Data) := ((x.actions.drop 17148).take 29).drop 11

def tapeBody (x : ActionReadback.Data) := (x.proof.drop (offset x)).take 18

def observed (x : ActionReadback.Data) : Bool := decide (actionBody x = tapeBody x)

theorem cursor {v : View} {e ref tape calls reads actions : Words}
    (h : Verified v e ref tape calls reads actions u s) :
    let n := width v e tape
    s.opening.raw = queryRaw v e tape ∧
      (tape.drop 9454).take n = DenseWireShift.cut DenseBoundary.base s.opening ∧
      tape.drop (9454+n) = s.post.s.c.tape := by
  intro n
  obtain ⟨_,before,_,draw⟩ := DensePrefixQuery.checked h
  have raw : s.opening.raw = queryRaw v e tape := congrArg Prod.fst draw
  obtain ⟨len,wire,_,_⟩ := DenseWireShift.bytes (DenseWireShift.base h.receipt)
  have sz : (DenseWireShift.cut DenseBoundary.base s.opening).length = n := by
    rw [len,raw]
    all_goals rfl
  refine ⟨raw,?_,?_⟩
  · rw [← before,wire,← sz,List.take_left]
  · rw [← List.drop_drop,← before,wire,← sz,List.drop_left]

theorem recorded (h : Measured arb x p bs reader audit es os) :
    ∃ s j k, Checked (capture x bs) p.fold s p.jobs os audit.worker ∧
      Opened (App.parse x.owner) x.challenges x.reads x.actions p.fold s p.jobs os j k ∧
      x.proof.drop (offset x) = s.post.s.c.tape ∧
      actionBody x = DenseRegisteredPrior.opened s ∧ observed x = true ∧
      ∃ rest, x.proof.drop (offset x + 18) = k.key.lo :: k.key.hi :: rest := by
  obtain ⟨z,b,d,c,seen,_⟩ := DenseRegisteredPrior.standalone_capture h.inspected
  have tail : x.proof.drop (offset x) = z.post.s.c.tape := (cursor c.verified).2.2
  have body : actionBody x = DenseRegisteredPrior.opened z := seen.body
  refine ⟨z,b,d,c,seen,tail,body,?_,?_⟩
  · rw [observed,decide_eq_true_eq,body,tapeBody,tail]
    all_goals rfl
  · rw [← List.drop_drop,tail]
    exact seen.nonce

/-! Extract answers from the actual jobs. No search runs in the reader.
The comparison contest is the total public caller of DenseCaller with
its existing fuel. Its decision rule is fixed before the seed is known.
The first launch is supplied by force, so only the width matters for
recovering the public pool thereafter. -/

def reply (j : Job) : Seed := ⟨j.digest.toArray⟩

theorem serial (c : Checked a u s js os stop) {i : Nat} {cfg : Input}
    (pos : js[i]? = some j) (bound : cfg.bits ≤ 16) (same : input j = cfg) :
    DenseHarvest.answer (DenseJournal.search cfg concrete).value =
      some (winner j,reply j) := by
  subst cfg
  obtain ⟨auth,past⟩ := DenseArrival.every c.plan c.steps c.done j (List.mem_of_getElem? pos)
  rw [DenseHarvest.outcome bound (past bound).1,ite_eq_left auth.2.1,reply,auth.2.2.1,
    DenseHarvest.seed]

open DenseDriver (Signal Exposure)

def shape21 : Input := ⟨⟨#[]⟩,21⟩

def contest (t : Nat) (policy : DenseCaller.Policy) : DenseContest.Policy :=
  ⟨t,DenseRank.cost+4,DenseCaller.control shape21 t policy⟩

theorem same_pool (d : Seed) (t : Nat) (xs : List Signal) :
    DenseNotices.recover shape21 t xs = DenseNotices.recover ⟨d,21⟩ t xs := by
  have step : DenseNotices.receive shape21 = DenseNotices.receive ⟨d,21⟩ := by
    funext i q msg
    cases msg <;> rfl
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | launch z => cases tail <;> rfl
    | worker msg => simp only [DenseNotices.recover,ih,step]
    | _ => rfl

theorem execution {cfg : Input} (bits : cfg.bits = 21)
    (t : Nat) (policy : DenseCaller.Policy) :
    (DenseContest.search cfg (contest t policy) concrete).value =
      DenseCaller.execute concrete cfg t 4 policy := by
  obtain ⟨d,n⟩ := cfg
  change n = 21 at bits
  subst n
  have force : DenseContest.force ⟨d,21⟩ (contest t policy) =
      DenseCaller.control ⟨d,21⟩ t policy := by
    funext xs
    cases xs with
    | nil => rfl
    | cons hd tl =>
      change DenseCaller.control shape21 t policy (hd::tl) = _
      unfold DenseCaller.control
      rw [same_pool d]
      all_goals cases hd <;> rfl
  rw [DenseContest.search,force]
  all_goals rfl

theorem strip {H : Oracle} {cfg : Input} {sid t last : Nat} {q z : Pool}
    {ns : List Signal} {reads : List Exposure}
    (path : DenseCaller.Segment H cfg sid t q ns os reads last z) (tail : List Signal) :
    DenseHarvest.finish (ns ++ tail) = DenseHarvest.finish tail := by
  induction path with
  | done => rfl
  | more _ _ ih => rw [List.cons_append,DenseHarvest.finish,ih]

theorem parallel (c : Checked a u s js os stop) {cfg : Input}
    (pos : js[4]? = some j) (bits : cfg.bits = 21) (same : input j = cfg)
    (t : Nat) (policy : DenseCaller.Policy) :
    DenseHarvest.answer (DenseContest.search cfg (contest t policy) concrete).value =
      some (winner j,reply j) := by
  subst cfg
  obtain ⟨auth,past⟩ := DenseCorrespond.every c.plan c.steps c.done j (List.mem_of_getElem? pos)
  have multi : 16 < (input j).bits := by rw [bits]; decide
  obtain ⟨ns,_,reads,last,z,path,eq⟩ :=
    DenseCaller.all_tables concrete policy multi auth.1 t 4
  have least := DenseMinimum.closed multi path (DenseLocks.start _ _)
    (DenseMinimum.initial _ _ _) (es := reads) (fun _ h => h)
  have best := DenseMinimum.unique least (past multi)
  have pass : HashRead.passes (concrete (key (input j) (winner j)) 0) (input j).bits = true :=
    auth.2.2.2
  rw [execution bits,eq]
  simp only [DenseHarvest.answer,DenseCaller.before,List.cons_append,DenseHarvest.finish,
    strip path,DenseCaller.terminal,best,pass,↓reduceIte,reply,auth.2.2.1]

/-! Choose by the supplied arbiter at the same absolute tick, including
the fallback to the first command on an absent or ineligible choice. -/

def indexOfCmd (w : Command) : List Command → Nat
  | [] => 0
  | d :: ds => if d = w then 0 else indexOfCmd w ds + 1

theorem findCmd {w : Command} {xs : List Command} (h : w ∈ xs) :
    xs[indexOfCmd w xs]? = some w := by
  induction xs with
  | nil => contradiction
  | cons d ds ih =>
    by_cases same : d = w
    · subst d
      rw [indexOfCmd,ite_eq_left rfl]
      all_goals rfl
    · rw [indexOfCmd,ite_eq_right same,List.getElem?_cons_succ]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm same))

def indexChoice (pref : Option Command) (xs : List Command) :=
  match pref with
  | none => 0
  | some w => if w ∈ xs then indexOfCmd w xs else 0

theorem atIndex (pref : Option Command) (xs : List Command) :
    DenseCaller.choose (indexChoice pref xs) xs = DenseParallelFifth.turn pref xs := by
  cases pref with
  | none => rfl
  | some w =>
    by_cases h : w ∈ xs
    · rw [indexChoice,ite_eq_left h,DenseParallelFifth.turn,ite_eq_left h]
      cases xs with
      | nil => contradiction
      | cons d ds =>
        rw [DenseCaller.choose,findCmd h]
        all_goals rfl
    · rw [indexChoice,ite_eq_right h,DenseParallelFifth.turn,ite_eq_right h]

def pickIndex (arb : Arbiter) : DenseCaller.Policy := fun _ t q =>
  let xs := DenseEnabled.choices q.lanes
  indexChoice (arb t xs) xs

theorem walk_run {t last start fuel : Nat} {route : DenseParallelFifth.Route m}
    {H : Oracle} {cfg : Input} {hs : List DenseMix.Notice} {q z : Pool}
    {ns pre : List Signal} {reads : List Exposure}
    (sel : route.select = DensePhysicalPrefix.pick arb)
    (multi : 16 < cfg.bits) (h : DenseParallelFifth.Walk route H cfg hs t q ns os reads last z)
    (safe : DenseLocks.Safe cfg t q)
    (seen : DenseNotices.recover cfg start pre = some (t,DenseNotices.hide q))
    (enough : DenseRank.rank cfg q + 4 ≤ fuel) :
    DenseDriver.run H (DenseCaller.control cfg start (pickIndex arb)) fuel ⟨t,4,.live cfg q⟩ pre =
      DenseCaller.before ns os reads (DenseCaller.terminal H cfg 4 last z) := by
  induction h generalizing pre fuel with
  | done closed =>
    have go : DenseCaller.control cfg start (pickIndex arb) pre = some .join := by
      rw [DenseCaller.decision _ seen,(DenseEnabled.join safe multi).mp closed]
      all_goals rfl
    obtain ⟨n,eq⟩ : ∃ n, fuel = n+4 := ⟨fuel-4,by omega⟩
    rw [eq,DenseCaller.close H _ closed go]
    all_goals rfl
  | @more xs i k pool endPool b w signals records log chosen step _ ih =>
    have go : DenseCaller.control cfg start (pickIndex arb) pre = some (.worker b) := by
      rw [DenseCaller.decision _ seen,← chosen,DenseParallelFifth.decision,sel]
      change some (DenseCaller.choose (indexChoice (arb i (DensePhysicalPrefix.enabled pool))
        (DensePhysicalPrefix.enabled pool)) (DenseEnabled.choices pool.lanes)) =
        some (DenseParallelFifth.turn (arb i (DensePhysicalPrefix.enabled pool))
          (DenseEnabled.choices pool.lanes))
      rw [DensePhysicalPrefix.masked,atIndex]
    have next : DenseDriver.next ⟨i,4,.live cfg pool⟩ (.worker b) =
        some (DenseDriver.worker ⟨i,4,.live cfg pool⟩ cfg w) := by
      simp only [DenseDriver.next,step,Option.map_some]
    have dec := DenseRank.decreases H multi safe step
    cases fuel with
    | zero => omega
    | succ f =>
      have tail := ih (pre := .worker w.visible :: pre) (fuel := f)
        (DenseLocks.advance H safe step) (DenseNotices.more H seen step) (by omega)
      rw [DenseSerial.step H go next]
      simp only [DenseDriver.prepend,DenseDriver.worker_step,DenseDriver.change,tail,
        DenseCaller.before,List.cons_append,List.append_assoc]

theorem contest_log (cfg : Input) (pol : DenseContest.Policy) :
    (DenseContest.search cfg pol concrete).log =
      (DenseContest.search cfg pol concrete).value.reads := by
  unfold DenseContest.search
  rfl

private theorem launch_run (cfg : Input) (t fuel : Nat) (pol : DenseCaller.Policy)
    (bound : cfg.bits ≤ 32) (ns : List Signal) (rows : List Observation)
    (reads : List Exposure) (last : Nat) (z : Pool)
    (tail : DenseDriver.run concrete (DenseCaller.control cfg t pol) fuel
        ⟨t+1,4,.live cfg cfg.initial⟩ [.launch cfg] =
      DenseCaller.before ns rows reads (DenseCaller.terminal concrete cfg 4 last z)) :
    (DenseDriver.run concrete (DenseCaller.control cfg t pol) (fuel+1)
        ⟨t,4,.idle⟩ []).reads =
      reads ++ [.full (key cfg z.best) (concrete (key cfg z.best))] := by
  have first : DenseCaller.control cfg t pol [] = some (.launch cfg) := rfl
  have next : DenseDriver.next ⟨t,4,.idle⟩ (.launch cfg) =
      some (.skip ⟨⟨t+1,4,.live cfg cfg.initial⟩,.launch cfg,.start 4⟩) := by
    simp only [DenseDriver.next,bound,guard,Bind.bind,pure]
    all_goals rfl
  rw [DenseSerial.step concrete first next]
  simp only [DenseDriver.Node.run,DenseDriver.prepend,DenseDriver.Node.see,List.nil_append]
  rw [tail]
  rfl

theorem log_at {route : DenseParallelFifth.Route m} {pre : List Observation}
    {seed : Seed} {ops : List Op}
    (sel : route.select = DensePhysicalPrefix.pick arb)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop)
    (ph : DenseParallelFifth.Physical js os j pre ops seed)
    (yes : authorize arb js os = true) :
    (DenseContest.search (input j) (contest pre.length (pickIndex arb)) concrete).log =
      DenseRegisteredPrior.fifthLog js ops (key (input j) (winner j)) := by
  have bits : (input j).bits = 21 := by
    rw [ph.cfg]
    all_goals rfl
  have multi : 16 < (input j).bits := by rw [bits]; decide
  have select := (DensePhysicalPrefix.authorization sel steps ph []).mp yes
  obtain ⟨z,checked⟩ := ph.checked
  obtain ⟨ns,walk⟩ := DenseParallelFifth.reconstruct ph.pos multi checked select
  have best := (DenseParallelFifth.matched multi (DenseParallelFifth.scan_close checked)).2.2.2.2.1
  let cfg := input j
  let t := pre.length
  have enough : DenseRank.rank cfg cfg.initial + 4 ≤ DenseRank.cost + 4 := by
    rw [DenseRank.initial multi]
  have tail := walk_run sel multi walk (DenseLocks.start cfg (t+1))
    (DenseNotices.begin_search cfg t) enough
  have reads := launch_run cfg t (DenseRank.cost + 4) (pickIndex arb)
    ph.auth.1 _ _ _ _ _ tail
  rw [best] at reads
  rw [contest_log,execution bits]
  exact reads

/-! A row contains the two restrictions at the *same* suffix. Only
the six raw limbs of each evaluation matter. The relation contains
neither an asserted coefficient nor an equality to the submitted tape. -/

def PairAt (t : Col) (ps : List Elem) (ws : Words) : Prop :=
  (Ext.get ws 0).raw = (DenseVectors.evaluate (fun bits => t (false::bits)) ps).raw ∧
  (Ext.get ws 1).raw = (DenseVectors.evaluate (fun bits => t (true::bits)) ps).raw

def term (ws : Words) (z w : Elem) :=
  DenseParabola.coeff (Ext.get ws 0) (Ext.get ws 1) z w

theorem pair_term {t : Col} {ps : List Elem} {ws : Words}
    (h : PairAt t ps ws) (z w : Elem) : term ws z w = DenseParabola.mainTerm t ps z w := by
  let left := DenseVectors.evaluate (fun bits => t (false::bits)) ps
  let right := DenseVectors.evaluate (fun bits => t (true::bits)) ps
  have sub : Ext.sub (Ext.get ws 1) (Ext.get ws 0) = Ext.sub right left := by
    simp only [Ext.sub,h.1,h.2,left,right]
  have mul (b : Elem) : Ext.mul (Ext.get ws 0) b = Ext.mul left b := by
    simp only [Ext.mul,Ext.fst2,Ext.snd2,Ext.trd2,h.1,left]
  unfold term DenseParabola.mainTerm DenseParabola.coeff
  simp only [sub,mul]
  all_goals rfl

/-! Files in the generated directory used by inspect_app_standalone_generated.
Only the cap and outside evaluation are taken from outside.le32.
The fold input belongs to the earlier 7-bit gate. -/

structure Archive where
  gkr : Words
  foldInput : Words
  outside : Words
  paths : Words

def Archive.cap (g : Archive) := (g.outside.drop 9316).take 128
def Archive.value (g : Archive) := (g.outside.drop 9446).take 6

def branch (row : Words) : DenseLeaf.Branch :=
  ⟨row.take 64,(List.range 20).map fun i => (row.drop (64+8*i)).take 8⟩

def branches : Nat → Words → List DenseLeaf.Branch
  | 0,_ => []
  | n+1,ws => branch (ws.take 224) :: branches n (ws.drop 224)

def Archive.full (g : Archive) := branches 328 g.paths

def Archive.view (g : Archive) (v : View) : View :=
  {v with init := (g.gkr.drop 8).take 128}

structure Four where
  batch : Job
  fold : Job
  outside : Job
  query : Job

def locate (js : List Job) : Option Four := do
  let b ← js[1]?
  let f ← js[2]?
  let o ← js[3]?
  let q ← js[4]?
  return ⟨b,f,o,q⟩

variable {g : Archive} {d : Four}

theorem positions (h : locate js = some d) :
    js[1]? = some d.batch ∧ js[2]? = some d.fold ∧
      js[3]? = some d.outside ∧ js[4]? = some d.query := by
  simp only [locate,Bind.bind,pure,Option.bind_eq_some_iff] at h
  obtain ⟨b,hb,f,hf,o,ho,q,hq,eq⟩ := h
  cases eq
  exact ⟨hb,hf,ho,hq⟩

def receipt (g : Archive) (d : Four) (v : View) (e : Words) : DenseSignal.Result :=
  ⟨DensePrefixOnly.recover (g.view v) e g.gkr,winner d.batch,reply d.batch,
    winner d.fold,reply d.fold,winner d.outside,reply d.outside⟩

def early (g : Archive) (r : DenseSignal.Result) : Words :=
  DenseParabola.packet (DenseParabola.combine
    (term g.foldInput (r.l.point.headD Ext.zero) Ext.one) ⟨Ext.zero,Ext.zero,Ext.zero⟩)

def priorWords (g : Archive) (r : DenseSignal.Result) :=
  DenseQuerySender.encode ⟨g.gkr,early g r,g.cap⟩ r.n r.k r.i g.value

def query (d : Four) := DenseSqueeze.packet concrete (winner d.query) (reply d.query)

def payload (g : Archive) (d : Four) :=
  DensePruning.emit (query d).order g.full []

def matchesInput (j : Job) (cfg : Input) : Bool :=
  decide (j.seed.words = cfg.seed.words ∧ j.key.bits = cfg.bits)

theorem matches_iff (j : Job) (cfg : Input) :
    matchesInput j cfg = true ↔ input j = cfg := by
  rw [matchesInput,decide_eq_true_eq]
  have aux (l r : Seed) : l.words = r.words ↔ l = r := by
    cases l
    cases r
    simp only [Seed.mk.injEq]
  cases cfg
  simp only [input,Input.mk.injEq,aux]

def compatible (g : Archive) (d : Four) (r : DenseSignal.Result) : Bool :=
  matchesInput d.batch ⟨r.l.seed,11⟩ &&
  matchesInput d.fold ⟨Blake.hashes.chain r.d (early g r),7⟩ &&
  matchesInput d.outside (DenseOutside.work r.s g.cap) &&
  matchesInput d.query (DenseRace.spec (Blake.hashes.chain r.b g.value))

/-- No comparison with the submitted proof or actions occurs here. -/
def rebuild (g : Archive) (d : Four) (v : View) (e : Words) : Option Words := do
  guard (g.gkr.length == 9294 && g.foldInput.length == 36 &&
    g.outside.length == 9452 && g.paths.length == 328*224)
  let r := receipt g d v e
  guard (compatible g d r)
  guard (DenseSupply.check (g.view v).init (query d).order g.full)
  let ws ← payload g d
  return priorWords g r ++ DenseQuerySender.nonce (winner d.query) ++ ws

def content (v source : View) (tape ws : Words) : Bool :=
  decide (v = source ∧ tape.take ws.length = ws ∧ ws.take 9454 = tape.take 9454)

def associate (x : ActionReadback.Data) (g : Archive) (d : Four) : Option Bool := do
  let v := App.parse x.owner
  let ws ← rebuild g d v x.challenges
  return content v (g.view v) x.proof ws

/-! Producer boundary. These are four earlier postings and the addressed
data of each full branch. The layer, owner cap, status, nonces, scores,
work results, pruned payload and sixth message are absent from the
certificate. The same masked job is used throughout. -/

structure Origin (jobs : Masks.Jobs) (g : Archive) (d : Four) (v : View) (e : Words) : Prop where
  script : g.gkr =
    (DenseGkrPosted.complete (jobs 6) (baseView jobs v) e
      (DenseGkrPosted.result concrete
        (DenseGkrPosted.generated (jobs 6) (baseView jobs v) e concrete))).sent
  ends : let r := receipt g d v e
    PairAt (DenseSavedCall.mix jobs r) r.l.point.tail g.foldInput
  foldedCap : let r := receipt g d v e
    g.cap = DenseQueryCall.cap (DenseSavedCall.mix jobs r) r.s concrete
  sample : let r := receipt g d v e
    g.value = Ext.toList (DenseOutside.value (DenseSavedCall.mix jobs r) (DenseBatch.gamma r.s) r.b)
  leaves : g.full = (query d).order.map (DenseSupply.branch (DenseAffineBase.leaves jobs))

variable {v : View} {e : Words}

theorem sent (h : Origin jobs g d v e) :
    g.gkr = (DenseLaunch.gkr (jobs 6) (baseView jobs v) e concrete).value.sent := by
  rw [DenseGkrPosted.journal]
  exact h.script

theorem cap_slice (tops cap rest : Words) (ht : tops.length = 8) (hc : cap.length = 128) :
    (((tops ++ cap) ++ rest).drop 8).take 128 = cap := by
  rw [List.append_assoc,List.drop_left' ht,← hc,List.take_left]

theorem header (h : Origin jobs g d v e)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8) (len : g.gkr.length = 9294) :
    g.view v = baseView jobs v ∧
    (DenseLaunch.gkr (jobs 6) (baseView jobs v) e concrete).value.status =
      .ready (receipt g d v e).l := by
  let src := baseView jobs v
  have size : (DenseCausal.lead src).length = 138 := DenseGkrPosted.lead_size jobs v concrete eight
  have reached := DenseLaunch.through src e jobs concrete top size
  have sentEq : g.gkr = (DenseLaunch.gkr (jobs 6) src e concrete).value.sent := sent h
  rw [sentEq] at len
  unfold DensePassage.Reaches at reached
  cases state : (DenseLaunch.gkr (jobs 6) src e concrete).value.status with
  | stopped i why =>
    rw [state] at reached
    exact False.elim ((Nat.ne_of_lt reached) len)
  | ready z =>
    obtain ⟨ws,tail,_,lead,_⟩ := DenseGenConnect.whole (jobs := jobs) size state
    have hc : src.init.length = 128 := by
      change (DenseBaseComplete.view (DenseSerialFFT.columns jobs) v).init.length = 128
      rw [DenseBaseComplete.initial]
      exact (DenseDepot.count _ _).1
    have cap : (g.gkr.drop 8).take 128 = src.init := by
      rw [sentEq,lead,DenseCausal.lead,List.append_assoc (src.tops ++ src.init),
        List.append_assoc (src.tops ++ src.init)]
      exact cap_slice _ _ _ eight hc
    have view : g.view v = src := by
      rw [Archive.view,cap]
      all_goals rfl
    have layer := (DenseGenReturn.complete (v := src) (jobs := jobs) top size state).2.2
    have recEq : (receipt g d v e).l = z := by
      change DensePrefixOnly.recover (g.view v) e g.gkr = z
      rw [view,sentEq,layer]
    refine ⟨view,?_⟩
    rw [recEq]

theorem early_eq (h : Origin jobs g d v e) :
    let r := receipt g d v e
    early g r = DenseProposal.packet (DenseSavedCall.mix jobs r)
      (DenseSavedCall.start (baseView jobs v) e r) := by
  intro r
  have pair : PairAt (DenseSavedCall.mix jobs r) r.l.point.tail g.foldInput := h.ends
  rw [early,pair_term pair]
  all_goals rfl

theorem prior_eq (h : Origin jobs g d v e) :
    let r := receipt g d v e
    priorWords g r =
      (DenseBatchPosting.output (DenseRegisteredPrior.setup jobs v e) concrete r).1 := by
  intro r
  have cap : g.cap = DenseQueryCall.cap (DenseSavedCall.mix jobs r) r.s concrete := h.foldedCap
  have val : g.value = Ext.toList
      (DenseOutside.value (DenseSavedCall.mix jobs r) (DenseBatch.gamma r.s) r.b) := h.sample
  rw [priorWords,early_eq h,sent h,cap,val,DenseBatchPosting.output_eq]
  all_goals rfl

theorem selected (h : Origin jobs g d v e) :
    payload g d = DenseRetainedPrior.opening jobs (DenseRetainedPrior.image jobs concrete)
      (query d).raw := by
  rw [payload,h.leaves,← DenseRetrieval.supplied]
  all_goals rfl

/-! The four checks compare seeds and widths before applying the
worker theorems. They do not compare an assumed answer with a winner. -/

theorem earned (c : Checked a u s js os stop) (loc : locate js = some d)
    (h : Origin jobs g d (App.parse a.owner) a.e)
    (len : g.gkr.length = 9294)
    (valid : compatible g d (receipt g d (App.parse a.owner) a.e) = true)
    (t : Nat) (policy : DenseCaller.Policy) :
    let v := App.parse a.owner
    let r := receipt g d v a.e
    DenseSavedCall.Success jobs (contest t policy) (DenseSavedCall.source jobs v concrete)
      a.e concrete r (winner d.query) (reply d.query) := by
  intro view r
  obtain ⟨hb,hf,ho,hq⟩ := positions loc
  obtain ⟨_,ready⟩ := header h c.top (DenseGkrPosted.front_room c.verified.front).1 len
  simp only [compatible,Bool.and_eq_true_iff,matches_iff] at valid
  obtain ⟨⟨⟨batch,fold⟩,outside⟩,last⟩ := valid
  have cfgFold : input d.fold = DenseSavedCall.work jobs (baseView jobs view) a.e r := by
    rw [early_eq h] at fold
    exact fold
  have cap : g.cap = DenseQueryCall.cap (DenseSavedCall.mix jobs r) r.s concrete := h.foldedCap
  have val : g.value = Ext.toList
      (DenseOutside.value (DenseSavedCall.mix jobs r) (DenseBatch.gamma r.s) r.b) := h.sample
  rw [cap] at outside
  rw [val] at last
  refine ⟨ready,?_,?_,?_,?_⟩
  · exact serial c hb (cfg := ⟨r.l.seed,11⟩) (by decide : 11 ≤ 16) batch
  · exact serial c hf (cfg := DenseSavedCall.work jobs (baseView jobs view) a.e r)
      (by decide : 7 ≤ 16) cfgFold
  · exact serial c ho (cfg := DenseOutside.work r.s
      (DenseQueryCall.cap (DenseSavedCall.mix jobs r) r.s concrete)) (by decide : 11 ≤ 16) outside
  · exact parallel c hq (cfg := DenseSavedCall.spec jobs r) rfl last t policy

theorem rebuilt (c : Checked a u s js os stop) (loc : locate js = some d)
    (h : Origin jobs g d (App.parse a.owner) a.e) {ws : Words}
    (ok : rebuild g d (App.parse a.owner) a.e = some ws)
    (t : Nat) (policy : DenseCaller.Policy) :
    let v := App.parse a.owner
    g.view v = baseView jobs v ∧
      ws = DenseKeptWire.wire jobs (contest t policy) v a.e ∧
      DenseSavedCall.Success jobs (contest t policy) (DenseSavedCall.source jobs v concrete)
        a.e concrete (receipt g d v a.e) (winner d.query) (reply d.query) := by
  intro view
  simp only [rebuild,Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,sizes,_,valid,_,_,data,emit,eq⟩ := ok
  split at sizes <;> try contradiction
  rename_i lens
  split at valid <;> try contradiction
  rename_i okInputs
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at lens
  have len : g.gkr.length = 9294 := lens.1.1.1
  have eight := (DenseGkrPosted.front_room c.verified.front).1
  have win := earned c loc h len okInputs t policy
  obtain ⟨_,ys,op,sentEq,_⟩ := DenseRetainedPrior.wire win c.top eight false
  have equal : data = ys := Option.some.inj (emit.symm.trans ((selected h).trans op))
  refine ⟨(header h c.top eight len).1,?_,win⟩
  have wire : DenseKeptWire.wire jobs (contest t policy) view a.e =
      priorWords g (receipt g d view a.e) ++ DenseQuerySender.nonce (winner d.query) ++ ys := by
    rw [prior_eq h]
    exact sentEq
  rw [wire,← equal]
  exact (Option.some.inj eq).symm

/-- Both Boolean answers transfer. A rejected or missing archive is
reported separately. The caller and its start tick are arbitrary. -/
theorem association (c : Checked (capture x bs) u s js os stop) (loc : locate js = some d)
    (h : Origin jobs g d (App.parse x.owner) x.challenges)
    {result : Bool} (test : associate x g d = some result)
    (t : Nat) (policy : DenseCaller.Policy) :
    (capture x bs).sourceOK jobs (contest t policy) (App.parse x.owner) = result := by
  simp only [associate,Bind.bind,pure,Option.bind_eq_some_iff] at test
  obtain ⟨ws,built,eq⟩ := test
  obtain ⟨view,wire,_⟩ := rebuilt c loc h built t policy
  have base : g.view (App.parse x.owner) = baseView jobs (App.parse x.owner) := view
  have body : ws = DenseKeptWire.wire jobs (contest t policy) (App.parse x.owner)
      x.challenges := wire
  have cmp := Option.some.inj eq
  rw [base,body] at cmp
  exact cmp

/-! Converse for a correctly sized producer archive. A mismatch in a
job input cannot conceal a true source match. Recover those inputs from
the verified submission under a hypothetical match, then identify each
serial result by the actual paid occurrence. -/

def sized (g : Archive) : Bool :=
  g.gkr.length == 9294 && g.foldInput.length == 36 &&
    g.outside.length == 9452 && g.paths.length == 328*224

theorem from_slot {i : Nat} {cfg : Input}
    (pos : js[i]? = some j) (slot : DenseBatchPosting.Slot js i cfg) :
    input j = cfg := by
  rw [DenseBatchPosting.Slot,List.getElem?_map,pos,Option.map_some] at slot
  exact Option.some.inj slot

theorem recover_slots (c : Checked a u s js os stop) (loc : locate js = some d)
    {pol : DenseContest.Policy} (v : View)
    (view : App.parse a.owner = baseView jobs v)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (front : a.tape = DenseKeptWire.wire jobs pol v a.e ++ a.tail jobs pol v)
    {z : DenseSignal.Result} {n : Nat} {y : Seed}
    (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      a.e concrete z n y) :
    let b := DenseRegisteredPrior.setup jobs v a.e
    input d.batch = DenseBatchPosting.second z ∧
    input d.fold = DenseBatchPosting.third b concrete z ∧
    input d.outside = DenseBatchPosting.fourth b concrete z ∧
    input d.query = DenseSavedCall.spec jobs z := by
  intro b
  obtain ⟨_,data,_,wire,_⟩ := DenseRetainedPrior.wire win top eight false
  have split : DenseKeptWire.wire jobs pol v a.e =
      (DenseBatchPosting.output b concrete z).1 ++ DenseQuerySender.nonce n ++ data := wire
  rw [split,List.append_assoc,List.append_assoc] at front
  have read := c.verified
  rw [view,front] at read
  have hdr : DenseBatchPosting.Header b concrete :=
    ⟨rfl,DenseGkrPosted.lead_size jobs v concrete eight⟩
  obtain ⟨⟨_,one,two,three⟩,four,_⟩ := DenseBatchPosting.slots jobs hdr rfl top
    (DenseRetainedPrior.returns win false) _ read c.plan
  obtain ⟨hb,hf,ho,hq⟩ := positions loc
  refine ⟨from_slot hb one,from_slot hf two,from_slot ho three,?_⟩
  have last := from_slot hq four
  have size : (DenseBatchPosting.output b concrete z).2.words.size = 8 :=
    GkrReads.chain_size z.b (DenseBatchPosting.value b z)
  rw [DenseParallelFifth.spec,DenseBatchPosting.normalized _ size] at last
  exact last

theorem must_align (c : Checked a u s js os stop) (loc : locate js = some d)
    (h : Origin jobs g d (App.parse a.owner) a.e)
    (len : g.gkr.length = 9294) {pol : DenseContest.Policy}
    (src : a.sourceOK jobs pol (App.parse a.owner) = true) :
    compatible g d (receipt g d (App.parse a.owner) a.e) = true := by
  let v := App.parse a.owner
  let b := DenseRegisteredPrior.setup jobs v a.e
  let recpt := receipt g d v a.e
  have eight : v.tops.length = 8 := (DenseGkrPosted.front_room c.verified.front).1
  obtain ⟨view,front,large⟩ := DenseRegisteredPrior.source_fields c.verified src
  obtain ⟨_,hit⟩ := (DenseRegisteredPrior.issued_iff c.top eight).mpr large
  obtain ⟨z,n,y,win,_⟩ := DenseIssuedRun.iff_issued.mp hit
  obtain ⟨one,two,three,four⟩ := recover_slots c loc v view c.top eight front win
  obtain ⟨hb,hf,ho,_⟩ := positions loc
  have ready := (header h c.top eight len).2
  have layer : recpt.l = z.l := DenseStages.Status.ready.inj (ready.symm.trans win.ready)
  have first : (recpt.n,recpt.d) = (z.n,z.d) :=
    Option.some.inj ((serial c hb (cfg := DenseBatchPosting.second z)
      (by decide : 11 ≤ 16) one).symm.trans win.batch)
  have second : (recpt.k,recpt.s) = (z.k,z.s) :=
    Option.some.inj ((serial c hf (cfg := DenseBatchPosting.third b concrete z)
      (by decide : 7 ≤ 16) two).symm.trans win.fold)
  have third : (recpt.i,recpt.b) = (z.i,z.b) :=
    Option.some.inj ((serial c ho (cfg := DenseBatchPosting.fourth b concrete z)
      (by decide : 11 ≤ 16) three).symm.trans win.outside)
  have same : recpt = z := by
    have ext (l r : DenseSignal.Result) (a : l.l = r.l) (b : (l.n,l.d) = (r.n,r.d))
        (f : (l.k,l.s) = (r.k,r.s)) (o : (l.i,l.b) = (r.i,r.b)) : l = r := by
      cases l
      cases r
      simp only [Prod.mk.injEq] at b f o
      rw [DenseSignal.Result.mk.injEq]
      exact ⟨a,b.1,b.2,f.1,f.2,o.1,o.2⟩
    exact ext recpt z layer first second third
  subst z
  simp only [compatible,Bool.and_eq_true_iff,matches_iff]
  refine ⟨⟨⟨one,?_⟩,?_⟩,?_⟩
  · rw [early_eq h]
    exact two
  · rw [h.foldedCap]
    exact three
  · rw [h.sample]
    exact four

theorem can_rebuild (c : Checked a u s js os stop) (loc : locate js = some d)
    (h : Origin jobs g d (App.parse a.owner) a.e)
    (format : sized g = true)
    (valid : compatible g d (receipt g d (App.parse a.owner) a.e) = true)
    (t : Nat) (policy : DenseCaller.Policy) :
    rebuild g d (App.parse a.owner) a.e =
      some (DenseKeptWire.wire jobs (contest t policy) (App.parse a.owner) a.e) := by
  have lens := format
  simp only [sized,Bool.and_eq_true_iff,beq_iff_eq] at lens
  have len := lens.1.1.1
  have eight := (DenseGkrPosted.front_room c.verified.front).1
  have view := (header h c.top eight len).1
  have paths : DenseSupply.check (g.view (App.parse a.owner)).init (query d).order g.full = true := by
    rw [view,h.leaves,baseView,DenseBaseComplete.initial]
    exact DenseSupply.ordered (DenseDepot.bound (DenseAffineBase.leaves jobs)) (query d)
  have win := earned c loc h len valid t policy
  obtain ⟨_,data,op,sentEq,_⟩ := DenseRetainedPrior.wire win c.top eight false
  have pay : payload g d = some data := (selected h).trans op
  unfold sized at format
  simp only [rebuild,format,valid,paths,pay,guard,↓reduceIte,Bind.bind,pure,Option.bind_some]
  rw [prior_eq h]
  exact congrArg some sentEq.symm

theorem association_iff (c : Checked (capture x bs) u s js os stop) (loc : locate js = some d)
    (h : Origin jobs g d (App.parse x.owner) x.challenges) (format : sized g = true)
    (t : Nat) (policy : DenseCaller.Policy) :
    associate x g d = some true ↔
      (capture x bs).sourceOK jobs (contest t policy) (App.parse x.owner) = true := by
  constructor
  · intro test
    exact association c loc h test t policy
  · intro src
    have lens := format
    simp only [sized,Bool.and_eq_true_iff,beq_iff_eq] at lens
    have valid := must_align c loc h lens.1.1.1 src
    have present : ∃ result, associate x g d = some result := by
      have ok : rebuild g d (App.parse x.owner) x.challenges =
          some (DenseKeptWire.wire jobs (contest t policy) (App.parse x.owner) x.challenges) :=
        can_rebuild c loc h format valid t policy
      unfold associate
      simp only [ok,Bind.bind,pure,Option.bind_some]
      exact ⟨_,rfl⟩
    obtain ⟨result,test⟩ := present
    have yes := (association c loc h test t policy).symm.trans src
    exact test.trans (congrArg some yes)

/-! The optional file is 330 ordered pairs, one main pair followed by
one per accumulated term in Fold.entries order. Each row is the two
Ext6 values at false and true, six raw LE32 limbs apiece. No sorting,
combining equal abscissas, skipping zero weights or using a later nonce. -/

def extras : List Term → Words → DenseParabola.Coeff
  | [],_ => ⟨Ext.zero,Ext.zero,Ext.zero⟩
  | h::hs,ws => DenseParabola.combine (term ws h.base h.coeff) (extras hs (ws.drop 12))

def extraRows (t : Col) (n : Nat) : List Term → Words → Prop
  | [],ws => ws = []
  | h::hs,ws =>
    PairAt t (DenseParabola.squares (Ext.mul h.base h.base) n) ws ∧
      extraRows t n hs (ws.drop 12)

def EvaluationRows (t : Col) (f : Fold) (ws : Words) : Prop :=
  ws.length = 12*(1+f.entries.length) ∧ PairAt t f.z.tail ws ∧
    extraRows t f.z.tail.length f.entries (ws.drop 12)

def reduceRows (f : Fold) (ws : Words) : Words :=
  DenseParabola.packet (DenseParabola.combine
    (term ws (f.z.headD Ext.zero) f.scale) (extras f.entries (ws.drop 12)))

theorem extra_terms {t : Col} {n : Nat} {xs : List Term} {ws : Words}
    (h : extraRows t n xs ws) : extras xs ws = DenseParabola.extras t n xs := by
  induction xs generalizing ws with
  | nil => rfl
  | cons y ys ih =>
    rw [extraRows] at h
    rw [extras,DenseParabola.extras,pair_term h.1,ih h.2]

theorem coefficients {t : Col} {f : Fold} {ws : Words} (h : EvaluationRows t f ws) :
    reduceRows f ws = DenseProposal.packet t f := by
  rw [reduceRows,pair_term h.2.1,extra_terms h.2.2]
  all_goals rfl

/-- Replay through the base update only. The return type carries
the two challenges which identify the column in the producer contract. -/
structure Cut where
  batch : Seed
  alpha : Elem
  post : Fold

def readCut (x : ActionReadback.Data) : Option Cut := do
  let v := App.parse x.owner
  let g ← DenseWhir.front v x.challenges (ActionReadback.reference x) x.proof
    x.requests x.reads x.actions
  let lo ← x.proof[136]?
  let hi ← x.proof[137]?
  let f ← DenseWhir.begin? v x.challenges lo hi g
  let (z,as) ← DenseWhir.foldOne 7 (f,[])
  let post ← DenseWhir.update DenseBoundary.base z as
  return ⟨f.s.seed,as.headD Ext.zero,post⟩

def AtCut (jobs : Masks.Jobs) (cut : Cut) (ws : Words) : Prop :=
  EvaluationRows (DenseHolds.column jobs (DenseBatch.gamma cut.batch) cut.alpha) cut.post ws

def Provenance (jobs : Masks.Jobs) (x : ActionReadback.Data) (ws : Words) : Prop :=
  ∀ cut, readCut x = some cut → AtCut jobs cut ws

def predict (x : ActionReadback.Data) (ws : Words) : Option Words := do
  let cut ← readCut x
  guard (ws.length == 12*(1+cut.post.entries.length))
  return reduceRows cut.post ws

def compareSix (x : ActionReadback.Data) (ws : Words) : Option Bool := do
  let cs ← predict x ws
  return decide (actionBody x = cs)

abbrev Received (x : ActionReadback.Data) (u : Fold) (s : Session) :=
  Verified (App.parse x.owner) x.challenges (ActionReadback.reference x) x.proof
    x.requests x.reads x.actions u s

theorem read_cut (h : Received x u s) :
    readCut x = some ⟨s.batchSeed,DenseBatch.gamma s.foldSeed,s.post⟩ := by
  simp only [readCut,h.front,h.low,h.high,h.begin_,h.fold,h.update,h.batch.result,
    Bind.bind,Option.bind_some,pure,List.headD_cons]

theorem row_count (h : Received x u s) :
    s.post.entries.length = 329 ∧ s.post.z.tail.length = 22 := by
  have count := DenseFoldSeries.added (DenseWireShift.base h.receipt)
  rw [(DenseReceived.fields h).2.2.2] at count
  refine ⟨count,?_⟩
  rw [List.length_tail,(DenseReceived.updated h).1]

private theorem at_session (s : Session) (jobs : Masks.Jobs) (ws : Words) :
    AtCut jobs ⟨s.batchSeed,DenseBatch.gamma s.foldSeed,s.post⟩ ws →
      EvaluationRows (DenseNextCommit.column s jobs) s.post ws := by
  unfold AtCut DenseNextCommit.column
  exact fun e => e

theorem predicted (h : Received x u s) {ws : Words} (rows : Provenance jobs x ws) :
    ws.length = 3960 ∧ predict x ws = some (DenseNextCommit.candidate s jobs).coeffs := by
  have r := rows ⟨s.batchSeed,DenseBatch.gamma s.foldSeed,s.post⟩ (read_cut h)
  have cert := at_session s jobs ws r
  have size := cert.1
  rw [(row_count h).1] at size
  refine ⟨size,?_⟩
  rw [DenseNextCommit.candidate_eq h]
  simp only [predict,read_cut h,Bind.bind,Option.bind_some,cert.1,beq_self_eq_true,guard,
    ↓reduceIte,pure,coefficients cert]
  all_goals rfl

theorem candidate_test (h : Received x u s) {ws : Words} (rows : Provenance jobs x ws) :
    compareSix x ws = some (decide (actionBody x = (DenseNextCommit.candidate s jobs).coeffs)) := by
  simp only [compareSix,(predicted h rows).2,Bind.bind,Option.bind_some,pure]

/-! Exact serialization contract for the extra file. The reference
function describes what the producer must export. It is never called
by the file checker. The second row and following rows use successive
squares beginning at base squared, in Fold.entries order. -/

def pairWords (t : Col) (ps : List Elem) : Words :=
  DensePackets.pack [DenseVectors.evaluate (fun bits => t (false::bits)) ps,
    DenseVectors.evaluate (fun bits => t (true::bits)) ps]

def extraWords (t : Col) (n : Nat) : List Term → Words
  | [] => []
  | h::hs => pairWords t (DenseParabola.squares (Ext.mul h.base h.base) n) ++ extraWords t n hs

def evaluationFile (t : Col) (f : Fold) :=
  pairWords t f.z.tail ++ extraWords t f.z.tail.length f.entries

theorem row_size (t : Col) (ps : List Elem) : (pairWords t ps).length = 12 := by
  rw [pairWords,DensePackets.length]
  all_goals rfl

theorem pair_read (t : Col) (ps : List Elem) (tail : Words) :
    PairAt t ps (pairWords t ps ++ tail) := by
  constructor <;> rw [Ext.get,Ext.packed_raw] <;> funext i <;> fin_cases i <;> rfl

theorem extra_file (t : Col) (n : Nat) (xs : List Term) :
    (extraWords t n xs).length = 12*xs.length ∧ extraRows t n xs (extraWords t n xs) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons y ys ih =>
    rw [extraWords,List.length_append,row_size,ih.1,List.length_cons,extraRows]
    refine ⟨by omega,pair_read _ _ _,?_⟩
    rw [List.drop_left' (row_size _ _)]
    exact ih.2

theorem serialized (t : Col) (f : Fold) : EvaluationRows t f (evaluationFile t f) := by
  have tail := extra_file t f.z.tail.length f.entries
  unfold EvaluationRows evaluationFile
  rw [List.length_append,row_size,tail.1]
  refine ⟨by omega,pair_read _ _ _,?_⟩
  rw [List.drop_left' (row_size _ _)]
  exact tail.2

theorem export_contract (h : Received x u s) (jobs : Masks.Jobs) :
    let ws := evaluationFile (DenseNextCommit.column s jobs) s.post
    Provenance jobs x ws ∧ ws.length = 3960 ∧
      predict x ws = some (DenseNextCommit.candidate s jobs).coeffs := by
  intro ws
  have cert : Provenance jobs x ws := by
    intro cut got
    rw [read_cut h] at got
    cases got
    exact serialized _ _
  exact ⟨cert,predicted h cert⟩

/-! A separate policy test is unnecessary for this specific comparison
controller. Its launch tick is the exact length of the first four jobs,
which is fixed by the public worker reports. A disagreement with the
arbiter remains a disagreement even when the same nonce wins. -/

def comparison (arb : Arbiter) (js : List Job) : DenseContest.Policy :=
  contest (DensePhysicalStream.base js 4) (pickIndex arb)

theorem tick_of {pre : List Observation} {ops : List Op} {seed : Seed}
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop)
    (ph : DenseParallelFifth.Physical js os j pre ops seed) :
    pre.length = DensePhysicalStream.base js 4 := by
  obtain ⟨tail,eq⟩ := ph.stream
  rw [eq,List.foldlM_append] at steps
  obtain ⟨v,early,later⟩ := Option.bind_eq_some_iff.mp steps
  rw [List.foldlM_cons] at later
  obtain ⟨_,one,_⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨idle,id⟩ := DenseFifthDelivery.start_state one
  exact DensePhysicalStream.base_eq early id idle

theorem schedule {pre : List Observation} {ops : List Op} {seed : Seed}
    {route : DenseParallelFifth.Route m} (sel : route.select = DensePhysicalPrefix.pick arb)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop)
    (ph : DenseParallelFifth.Physical js os j pre ops seed)
    (yes : authorize arb js os = true) :
    DenseRegisteredPrior.compareSchedule (comparison arb js) js os = true := by
  have exactOps := DenseRegisteredPrior.fifth_exact steps ph
  have log := log_at sel steps ph yes
  rw [tick_of steps ph] at log
  rw [DenseRegisteredPrior.compareSchedule,ph.pos,exactOps]
  change DenseRegisteredPrior.sameSchedule (comparison arb js) js j ops = true
  rw [DenseRegisteredPrior.sameSchedule,comparison,log,decide_eq_true_eq]

variable {r : DenseSignal.Result} {ks : List Words} {f : DenseMix.Frame} {ops : List Op}
variable {w : Nat} {dig : Seed} {msg : DenseNextCommit.Message}

/-- Use the exact comparison and caller from RegisteredPrior. -/
abbrev BoundReview (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs)
    (x : ActionReadback.Data) (bs : ActionReadback.Bytes) (u : Fold) (s : Session)
    (js : List Job) (os : List Observation) (j k : Job) (r : DenseSignal.Result)
    (ks : List Words) (f : DenseMix.Frame) (ops : List Op) (w : Nat) (dig : Seed)
    (msg : DenseNextCommit.Message) : Prop :=
  Review arb m jobs (comparison arb js) (App.parse x.owner) x.challenges
    (ActionReadback.reference x) x.proof x.requests x.reads x.actions
    ((capture x bs).tail jobs (comparison arb js) (App.parse x.owner)) u s js os
    j k r ks f ops w dig msg

private theorem retained_test (a : Capture) (jobs : Masks.Jobs)
    (pol : DenseContest.Policy) (v : View) (arb : Arbiter) (m : Nat)
    (msg : DenseNextCommit.Message)
    (kept : (DenseRegisteredPrior.prior arb m jobs v a.e concrete).value.2 = some msg) :
    a.wordsOK arb m jobs pol v = DenseRegisteredPrior.compare18 (a.tail jobs pol v) msg := by
  rw [Capture.wordsOK,kept]

private theorem decide_test {s : Session} {msg : DenseNextCommit.Message} {action ys : Words}
    {ok : Bool} (eq : action = DenseRegisteredPrior.opened s)
    (tailEq : s.post.s.c.tape = ys)
    (test : ok = DenseRegisteredPrior.compare18 ys msg) :
    decide (action = msg.coeffs) = ok := by
  rw [eq,test,DenseRegisteredPrior.compare18,DenseRegisteredPrior.opened,tailEq]

theorem sixth_test
    (c : Checked (capture x bs) u s js os stop)
    (rev : BoundReview arb m jobs x bs u s js os j k r ks f ops w dig msg)
    {ws : Words} (rows : Provenance jobs x ws) :
    let ok := (capture x bs).wordsOK arb m jobs (comparison arb js) (App.parse x.owner)
    predict x ws = some msg.coeffs ∧ compareSix x ws = some ok ∧
    (ok = true ↔ DenseRegisteredPrior.actionAt x.actions = msg.action) ∧
    (ok = false → actionBody x ≠ msg.coeffs ∧ tapeBody x ≠ msg.coeffs) := by
  intro ok
  have read : Received x u s := c.verified
  have made := (predicted read rows).2
  rw [rev.compared.candidate] at made
  have eq : actionBody x = DenseRegisteredPrior.opened s := rev.openedAt.body
  have body : tapeBody x = DenseRegisteredPrior.opened s := by
    rw [tapeBody,offset,(cursor read).2.2]
    all_goals rfl
  have test : ok = DenseRegisteredPrior.compare18
      ((capture x bs).tail jobs (comparison arb js) (App.parse x.owner)) msg := by
    exact retained_test (capture x bs) jobs (comparison arb js) (App.parse x.owner)
      arb m msg rev.retained
  refine ⟨made,?_,?_,?_⟩
  · rw [candidate_test read rows,rev.compared.candidate]
    exact congrArg some (decide_test eq rev.compared.tail test)
  · rw [test]
    exact rev.compared.test
  · intro miss
    rw [test] at miss
    have bad := (rev.compared.mismatch miss).2
    rw [eq,body]
    exact ⟨bad,bad⟩

/-- No supplied success, delivery, schedule signature, physical slice
or mask-to-owner equality. The two file comparisons have separate
roles. A source match suffices for the provenance and ordered log
theorems even if the independent sixth comparison fails or is absent. -/
theorem registered (m : Nat) (space : 192 ≤ m+10)
    (meas : Measured arb x p bs reader audit es os)
    (loc : locate p.jobs = some d) (h : Origin jobs g d (App.parse x.owner) x.challenges)
    (test : associate x g d = some true) :
    let v := App.parse x.owner
    let pol := comparison arb p.jobs
    let a := capture x bs
    a.sourceOK jobs pol v = true ∧
    ∃ s j k r ks f ops w dig msg,
      Checked a p.fold s p.jobs os audit.worker ∧
      BoundReview arb m jobs x bs p.fold s p.jobs os j k r ks f ops w dig msg ∧
      d.query = j ∧
      DensePhysicalStream.commands p.jobs 4 j os = ops.map DenseDispatch.forget ∧
      (∀ ws, Provenance jobs x ws →
        predict x ws = some msg.coeffs ∧
        compareSix x ws = some (a.wordsOK arb m jobs pol v) ∧
        (compareSix x ws = some true ↔ DenseRegisteredPrior.actionAt x.actions = msg.action) ∧
        (compareSix x ws = some false → actionBody x ≠ msg.coeffs ∧ tapeBody x ≠ msg.coeffs)) ∧
      (audit.agreed = true →
        DenseRegisteredPrior.compareSchedule pol p.jobs os = true ∧
        (DenseNextCommit.run m jobs pol v x.challenges concrete).log =
          (DenseRegisteredPrior.run arb m jobs v x.challenges concrete).log ∧
        (∀ ws, Provenance jobs x ws → compareSix x ws = some true →
          let z := DensePhysicalPrefix.run arb m 31 jobs v x.challenges concrete
          let t := DenseFifthDelivery.clock (DenseRegisteredPrior.rows jobs v x.challenges r ks) ops
          msg.work = input k ∧
          (∃ rest, x.proof.drop (offset x) = msg.coeffs ++ k.key.lo :: k.key.hi :: rest) ∧
          DenseRegisteredPrior.run arb m jobs v x.challenges concrete =
            ⟨DenseFifthDelivery.launched z.value (t+2) (input k),z.log⟩ ∧
          key msg.work (winner k) = DenseLinks.rootInput
            (DenseRegisteredPrior.nextSeed s) k.key.lo k.key.hi ∧
          k.digest = List.ofFn (Statement.workSeed msg.work.seed k.key.lo k.key.hi))) := by
  intro view pol cap
  obtain ⟨_,checked⟩ := DenseRegisteredPrior.inspect meas.inspected
  have src : cap.sourceOK jobs pol view = true :=
    association checked loc h test (DensePhysicalStream.base p.jobs 4) (pickIndex arb)
  obtain ⟨session,job,next,recpt,keys,frame,acts,n,seed,message,c,rev,_,_,_,give⟩ :=
    DenseRegisteredPrior.registered arb m space meas.inspected src
  have bound : BoundReview arb m jobs x bs p.fold session p.jobs os job next recpt keys
      frame acts n seed message := rev
  have same : d.query = job :=
    Option.some.inj ((positions loc).2.2.2.symm.trans rev.physical.pos)
  have cmd := (DensePhysicalStream.canonical c.steps rev.physical).2.2
  refine ⟨src,session,job,next,recpt,keys,frame,acts,n,seed,message,c,bound,same,cmd,?_,?_⟩
  · intro ws rows
    obtain ⟨made,eq,iffFrame,no⟩ := sixth_test c bound rows
    refine ⟨made,eq,?_,?_⟩
    · rw [eq,Option.some.injEq]
      exact iffFrame
    · rw [eq,Option.some.injEq]
      exact no
  · intro agreed
    have yes : authorize arb p.jobs os = true := meas.agreed.symm.trans agreed
    have paid := schedule (route := DenseRegisteredPrior.route arb m jobs view x.challenges)
      (arb := arb) rfl c.steps rev.physical yes
    refine ⟨paid,(give yes).1.mp paid,?_⟩
    intro ws rows pass z t
    have eq := (sixth_test c bound rows).2.1
    have ok := Option.some.inj (eq.symm.trans pass)
    obtain ⟨_,nonce,spec,start,addr,hash⟩ := (give yes).2 ok
    have read : Received x p.fold session := c.verified
    refine ⟨spec,?_,start,addr,hash⟩
    rw [offset,(cursor read).2.2,rev.compared.tail]
    exact nonce

#print axioms same_plan
#print axioms product_slice
#print axioms inspected
#print axioms joined
#print axioms files
#print axioms cursor
#print axioms recorded
#print axioms serial
#print axioms same_pool
#print axioms execution
#print axioms strip
#print axioms parallel
#print axioms findCmd
#print axioms atIndex
#print axioms walk_run
#print axioms contest_log
#print axioms log_at
#print axioms pair_term
#print axioms positions
#print axioms matches_iff
#print axioms sent
#print axioms cap_slice
#print axioms header
#print axioms early_eq
#print axioms prior_eq
#print axioms selected
#print axioms earned
#print axioms rebuilt
#print axioms association
#print axioms from_slot
#print axioms recover_slots
#print axioms must_align
#print axioms can_rebuild
#print axioms association_iff
#print axioms extra_terms
#print axioms coefficients
#print axioms read_cut
#print axioms row_count
#print axioms predicted
#print axioms candidate_test
#print axioms row_size
#print axioms pair_read
#print axioms extra_file
#print axioms serialized
#print axioms export_contract
#print axioms tick_of
#print axioms schedule
#print axioms sixth_test
#print axioms registered

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorReadback
