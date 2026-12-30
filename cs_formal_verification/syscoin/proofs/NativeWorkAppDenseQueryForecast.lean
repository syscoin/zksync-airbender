import NativeWorkAppDenseDrawProof
import NativeWorkAppDenseWorkerOffer

/-!
Recover the first query forecast before the fifth launch.
The fourth worker digest is the outside response. The six committed
value words conclude the forecast. The query nonce is attached only
at the join. Regular reads and probe completions do not advance the
worker digest ordinal.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3600000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseQueryForecast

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
open DenseDispatch (concrete input)
open DenseReceived (Session Verified)
open DenseWorkers (Job Holds)
open DenseMix (Notice Frame Policy Instruction)
open DensePrefixRead (chunk)
open DenseVisitLabels (Offer values)

attribute [local irreducible] Blake.hashes Statement.hash
attribute [local irreducible] DenseWhir.replay DenseWhir.front
attribute [local irreducible] DenseWhir.gate DenseWhir.commit DenseShift.finish
attribute [local irreducible] DensePrefixQuery.querySeed DensePrefixQuery.outside
attribute [local irreducible] DenseFramePath.pre DenseFrameSlot.item
attribute [local irreducible] DensePrefixForms.affine DensePrefixSets.atQuery
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.advance DenseControl.view
attribute [local irreducible] DenseMix.run DenseMix.advance DenseDriver.run DenseDriver.next
attribute [local irreducible] DenseDriver.prepend DenseSegment.step DenseControl.expose
attribute [local irreducible] DenseBaseCall.run DenseQueryCall.run DenseOutside.run
attribute [local irreducible] DenseDepot.build DenseControl.report

variable {v : View} {e ref tape calls reads actions : Words}
variable {u : DenseWhir.Fold} {s : Session}
variable {st ev : List NC4.Sparse.Byte} {js : List Job} {j : Job}
variable {m : Nat} {p : Policy m} {rows : List DenseMixTrace.Row}

/-- A pre-launch offer has no query nonce. -/
structure Post where
  seed : Seed
  offer : Offer

/-- Use the same eight-word seed representation as DenseWorkers.jobs. -/
def Post.spec (z : Post) : DenseDriver.Spec :=
  ⟨⟨(List.ofFn z.seed).toArray⟩,21⟩

/-- The proof-only projection used for the comparison. -/
def snapshot (jobs : Masks.Jobs) (v : View) (e xs : Words) : Post :=
  ⟨DenseFramePath.pre v e xs,⟨jobs,v,e,xs.take 9452⟩⟩

/-- Supply the product frame separately. The body ends immediately
after the two outside nonce words. The outside digest is the chaining
value for the six subsequently committed words. -/
def assemble (jobs : Masks.Jobs) (v : View) (e ref xs d data : Words) : Post :=
  let body := (xs.take 138 ++ ref) ++ chunk xs 330 9116
  ⟨Blake.hashes.chain ⟨d.toArray⟩ data,⟨jobs,v,e,body ++ data⟩⟩

theorem splice (xs : Words) (i n : Nat) :
    xs.take i ++ chunk xs i n = xs.take (i+n) := by
  rw [chunk,List.take_add]

theorem chain_get (x y : Seed) (data : Words) (eq : x.get = y.get) :
    Blake.hashes.chain x data = Blake.hashes.chain y data := by
  unfold Blake.hashes
  dsimp only
  rw [eq]

theorem rechain (d : Seed) (data : Words) :
    Blake.hashes.chain ⟨(List.ofFn d).toArray⟩ data = Blake.hashes.chain d data := by
  apply chain_get
  exact GkrReads.seed_get d.get

theorem body_words (h : Verified v e ref tape calls reads actions u s) :
    ((tape.take 9446).take 138 ++ ref) ++ chunk (tape.take 9446) 330 9116 =
      tape.take 9446 := by
  have prod : chunk tape 138 192 = ref :=
    (DenseGkr.checked_prefix (DenseWhir.from_prefix h.front)).1
  rw [List.take_take,Nat.min_eq_left (show 138 ≤ 9446 by decide),
    DensePrefixRead.restrict_chunk tape (i := 330) (n := 9116) (le_refl 9446),
    ← prod,splice]
  exact splice tape 330 9116

theorem outside_seed (h : Verified v e ref tape calls reads actions u s) :
    DenseFramePath.pre v e tape =
      Blake.hashes.chain ⟨s.opening.outside.toArray⟩ s.opening.data := by
  obtain ⟨_,d,a,_⟩ := DensePrefixQuery.before h
  rw [DenseFramePath.pre,DensePrefixCuts.seed v e tape (le_refl 9452),
    DensePrefixQuery.querySeed,DensePrefixRead.absorb,d,a,rechain]

theorem rebuild (h : Verified v e ref tape calls reads actions u s)
    (jobs : Masks.Jobs) :
    assemble jobs v e ref (tape.take 9446) s.opening.outside s.opening.data =
      snapshot jobs v e tape := by
  have data := (DensePrefixQuery.before h).2.2.1
  have words : tape.take 9446 ++ s.opening.data = tape.take 9452 := by
    rw [data]
    exact splice tape 9446 6
  simp only [assemble,snapshot,body_words h,outside_seed h,words]

theorem same_cut (jobs : Masks.Jobs) (v : View) (e : Words) {x y : Words}
    (eq : x.take 9452 = y.take 9452) :
    snapshot jobs v e x = snapshot jobs v e y := by
  simp only [snapshot,DenseFramePath.pre,eq]

theorem suffix (jobs : Masks.Jobs) (v : View) (e xs ys : Words)
    (len : xs.length = 9452) :
    snapshot jobs v e (xs ++ ys) = snapshot jobs v e xs := by
  apply same_cut
  rw [List.take_left' len,List.take_of_length_le len.le]

theorem forecast_values (jobs : Masks.Jobs) (v : View) (e xs : Words) :
    values (snapshot jobs v e xs).offer =
      DensePrefixSets.atQuery jobs v e xs := by
  simp only [snapshot,values,DensePrefixSets.atQuery,List.take_take,Nat.min_self]

/-- The compared polynomial, exact seed and bounded exceptional set
are obtained without the query nonce or any opening data. -/
theorem replay (ok : DenseWhir.replay v e ref tape calls reads actions = some u) :
    ∃ s, Verified v e ref tape calls reads actions u s ∧
      DenseFrameIndex.Index s.opening.s 4 9452 56 ∧
      9454 ≤ tape.length ∧ chunk tape 138 192 = ref ∧
      s.opening.data = chunk tape 9446 6 ∧
      ∀ jobs : Masks.Jobs,
        let z := snapshot jobs v e tape
        z = assemble jobs v e ref (tape.take 9446) s.opening.outside s.opening.data ∧
        s.opening.s.seed = z.seed ∧
        DensePrefixForms.affine jobs v e z.offer.words = DenseBaseLoss.line s jobs ∧
        (values z.offer).card ≤ 729 ∧
        DensePrefixCommon.Result s v jobs (DenseBaseLoss.line s jobs) (values z.offer) := by
  obtain ⟨t,h⟩ := DenseReceived.extract ok
  obtain ⟨_,_,data,seed,_⟩ := DensePrefixQuery.before h
  refine ⟨t,h,DenseFrameIndex.before h,(DensePrefixQuery.checked h).1,
    (DenseGkr.checked_prefix (DenseWhir.from_prefix h.front)).1,data,?_⟩
  intro jobs z
  have val : values z.offer = DensePrefixSets.atQuery jobs v e tape :=
    forecast_values jobs v e tape
  refine ⟨(rebuild h jobs).symm,?_,DensePrefixForms.third h jobs,?_,?_⟩
  · change t.opening.s.seed = DenseFramePath.pre v e tape
    rw [DenseFramePath.pre,DensePrefixCuts.seed v e tape (le_refl 9452)]
    exact seed
  · rw [val]
    exact (DensePrefixSets.sizes jobs v e tape).2.2
  · rw [val,← DensePrefixForms.third h jobs]
    exact DensePrefixCommon.transfer h jobs

/-- Work ordinal three is the outside digest, even if another
occurrence happens to have exactly the same digest words. -/
theorem fourth (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) :
    ((js.take 4).map Job.digest)[3]? = some s.opening.outside := by
  obtain ⟨lo,hi,_,_,_,_,_,added,_,draw⟩ := DenseWhir.work_step h.receipt.outside
  obtain ⟨_,_,_,_,_,_,_,_,_,keep⟩ := DenseWhir.commit_words h.receipt.value
  have n := (DenseFrameIndex.before h).1
  rw [keep,added,List.length_cons] at n
  have len : s.opening.u.history.reverse.length = 3 := by
    rw [List.length_reverse]
    omega
  obtain ⟨_,_,chain⟩ := DenseGates.rounds h.tail
  have post : s.post.s.history = s.opening.x.history := by
    rw [h.receipt.result,DenseShift.finish]
    exact h.receipt.draw.next.2.2.2
  have pos : u.s.history.reverse[3]? =
      some ⟨List.ofFn s.opening.u.seed,lo,hi,11⟩ := by
    rw [DenseGates.history chain,post,DenseFrameSlot.added h,keep,added,
      List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
      List.getElem?_append_right len.le,len]
    simp only [Nat.sub_self,List.singleton_append,List.getElem?_cons_zero]
  rw [← (DenseWorkers.inputs_index plan).2.2.1,List.getElem?_map,
    Option.map_eq_some_iff] at pos
  obtain ⟨a,atJob,key⟩ := pos
  obtain ⟨_,digest,src⟩ := DenseWinners.passing plan atJob
  have same : a.seed.get = s.opening.u.seed.get := by
    rw [src,key]
    exact GkrReads.seed_get _
  have work : Statement.workSeed a.seed a.key.lo a.key.hi =
      Statement.workSeed s.opening.u.seed lo hi := by
    simp only [Statement.workSeed,key,same]
  simp only [Gkr.draw,↓reduceIte,List.append_nil,Prod.mk.injEq] at draw
  simp only [List.getElem?_map,List.getElem?_take,show 3 < 4 by decide,
    ↓reduceIte,atJob,Option.map_some,digest,work,draw.1]

/-- Retain only issued full worker replies, in occurrence order. -/
def replyOf : Notice → List Words
  | .worker (.digest d) => [d]
  | _ => []

def replies (ns : List Notice) := ns.reverse.flatMap replyOf

/-- The supplier receives only the first four full worker replies.
Its result contributes at most the six outside value words.
Neither the fifth nonce nor its reply is an argument. -/
def prepare (jobs : Masks.Jobs) (v : View) (e ref body : Words)
    (send : List Words → Words) (ns : List Notice) : Post :=
  let ds := (replies ns).take 4
  assemble jobs v e ref body (ds[3]?.getD []) ((send ds).take 6)

theorem later (jobs : Masks.Jobs) (v : View) (e ref body : Words)
    (send : List Words → Words) (ns more : List Notice)
    (len : 4 ≤ (replies ns).length) :
    prepare jobs v e ref body send (more ++ ns) =
      prepare jobs v e ref body send ns := by
  have eq : replies (more ++ ns) = replies ns ++ replies more := by
    simp only [replies,List.reverse_append,List.flatMap_append]
  simp only [prepare,eq,List.take_append_of_le_length len]

theorem from_replies (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (jobs : Masks.Jobs) (send : List Words → Words)
    (sent : send ((js.take 4).map Job.digest) = s.opening.data)
    {ns : List Notice} (seen : replies ns = (js.take 4).map Job.digest) :
    prepare jobs v e ref (tape.take 9446) send ns = snapshot jobs v e tape := by
  have len : ((js.take 4).map Job.digest).length ≤ 4 := by
    rw [List.length_map,List.length_take]
    exact Nat.min_le_left _ _
  have six := (DenseWhir.commit_words h.receipt.value).2.1
  simp only [prepare,seen,List.take_of_length_le len,fourth h plan,Option.getD_some,
    sent,List.take_of_length_le six.le]
  exact rebuild h jobs

/-- The driver's public digest notice and its physical observation
carry exactly the same digest payload. Masking a completion never
turns it into a full digest notice. -/
theorem visible {c : DenseDriver.Cursor} {a : DenseDriver.Choice}
    {x : DenseDriver.Node} (ready : DenseDriver.next c a = some x) :
    replyOf (DenseMix.publicSignal (x.run concrete).notice) =
      DenseWinners.digestOf (x.run concrete).recorded := by
  unfold DenseDriver.next at ready
  split at ready <;> try contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ready
    obtain ⟨_,_,eq⟩ := ready
    cases eq
    rfl
  · obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp ready
    rw [DenseDriver.worker_step]
    have hide (w : DenseDispatch.Public) :
        replyOf (DenseMix.publicSignal (.worker w)) = [] := by
      cases w <;> rfl
    exact hide z.visible
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ready
    obtain ⟨_,_,eq⟩ := ready
    cases eq
    rfl
  · cases ready
    rfl
  · cases ready
    rfl

/-- The unexposed suffix is solely a proof invariant. It is not an
input to the policy or to prepare. -/
def Queue (js : List Job) (f : Frame) (q : DenseWorkers.State) : Prop :=
  replies f.history ++ DenseWinners.pending q = js.map Job.digest

variable {f : Frame} {q t : DenseWorkers.State}

theorem preserve {r : DenseMixTrace.Row} {a : Instruction m}
    (good : ∀ y ∈ js, DenseControl.Authorized y)
    (held : Holds js q) (cur : f.cursor = DenseControl.view q)
    (inv : Queue js f q) (cmd : DenseMixTrace.requests js a r)
    (run : (DenseMixTrace.events r).foldlM DenseWorkers.advance q = some t) :
    Queue js (DenseMix.advance f a concrete).value t := by
  cases a <;> cases r <;> simp only [DenseMixTrace.requests] at cmd
  · cases Option.some.inj run
    simp only [Queue,DenseMix.advance,DenseJournal.nextCall,DenseJournal.fixed,
      DenseMix.regular,replies,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,replyOf,List.append_nil]
    exact inv
  · rename_i act o
    simp only [DenseMixTrace.events,List.foldlM_cons,List.foldlM_nil,Bind.bind,
      Option.bind_eq_some_iff] at run
    obtain ⟨_,one,eq⟩ := run
    cases eq
    obtain ⟨_,node,er,ready,_,recEq,_⟩ := DenseControl.transition good held one
    have jump := DenseControl.step (ctl := fun _ => some act) (pre := [])
      (cmd.trans er) ready 0
    have stop : ∀ x h, DenseDriver.run concrete (fun _ => some act) 0 x h =
        ({state := x,reason := .fuel} : DenseDriver.Result) := by
      intros
      rw [DenseDriver.run]
    have see := visible ready
    rw [recEq] at see
    have issued :
        replies (DenseMix.advance f (.worker act : Instruction m) concrete).value.history =
          replies f.history ++ DenseWinners.digestOf o := by
      simp only [DenseMix.advance,DenseJournal.nextCall,DenseJournal.fixed,DenseMix.worker,
        cur,DenseSegment.step,jump,stop,DenseDriver.prepend,List.map_cons,List.map_nil,
        List.singleton_append,replies,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,see]
    rw [Queue,issued,List.append_assoc,← DenseWinners.digest_step one]
    exact inv

theorem delivered (held : Holds js q) (inv : Queue js f q) (sid : q.sid = 4)
    (phase : q.status = .beginJob ∨ q.status = .waitDigest) :
    replies f.history = (js.take 4).map Job.digest := by
  have rest : q.rest = js.drop 4 := by
    rw [← sid]
    exact held
  have pending : DenseWinners.pending q = (js.drop 4).map Job.digest := by
    rcases phase with h | h <;> simp only [DenseWinners.pending,h,rest]
  have splitJobs : js.map Job.digest =
      (js.take 4).map Job.digest ++ (js.drop 4).map Job.digest := by
    rw [← List.map_append,List.take_append_drop]
  rw [Queue,pending] at inv
  exact List.append_cancel_right (inv.trans splitJobs)

/-- The fourth report may already have been emitted, while the
fifth worker has yet to receive its launch command. -/
def Early (q : DenseWorkers.State) :=
  q.sid < 4 ∨ q.sid = 4 ∧ q.status = .beginJob

theorem boundary {r : DenseMixTrace.Row} (before : Early q)
    (run : (DenseMixTrace.events r).foldlM DenseWorkers.advance q = some t) :
    Early t ∨ q.sid = 4 ∧ q.status = .beginJob ∧ r = .worker (.start 4) := by
  cases r with
  | regular k =>
    cases Option.some.inj run
    exact .inl before
  | worker o =>
    simp only [DenseMixTrace.events,List.foldlM_cons,List.foldlM_nil,Bind.bind,
      Option.bind_eq_some_iff] at run
    obtain ⟨_,one,eq⟩ := run
    cases eq
    rcases before with lt | ⟨sid,mode⟩
    · left
      rcases DenseWorkerStop.increment one with same | ⟨inc,st,_⟩
      · exact .inl (by omega)
      · exact or_iff_not_imp_left.mpr fun no => ⟨by omega,st⟩
    · refine .inr ⟨sid,mode,?_⟩
      unfold DenseWorkers.advance at one
      split at one <;> try contradiction
      rw [mode] at one
      cases o <;> simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at one <;>
        try contradiction
      obtain ⟨_,test,_⟩ := one
      split at test <;> try contradiction
      rename_i check
      rw [beq_iff_eq.mp check,sid]

def Launch (p : Policy m) (js : List Job) (j : Job) (f : Frame) : Prop :=
  f.live = true ∧ f.cursor.sid = 4 ∧ f.cursor.mode = .idle ∧
    replies f.history = (js.take 4).map Job.digest ∧
    p f.history = .worker (.launch (input j))

/-- Locate the public action immediately before the fifth launch and
retain the digest projection at the later join. The fuel is supplied
once, and regular actions leave the worker clock unchanged. -/
theorem walk (good : ∀ y ∈ js, DenseControl.Authorized y) (pos : js[4]? = some j)
    (wait : t.status = .waitDigest) (sid : t.sid = 4)
    (join : DenseMix.atJoin (DenseControl.view t) = true)
    (held : Holds js q) (cur : f.cursor = DenseControl.view q) (live : f.live = true)
    (inv : Queue js f q)
    (run : (rows.flatMap DenseMixTrace.events).foldlM DenseWorkers.advance q = some t)
    (last : DenseMixTrace.ends rows) (fit : DenseMixTrace.posted p js rows f)
    (n : Nat) (fuel : rows.length ≤ n) :
    replies (DenseMix.run p n f concrete).value.history = (js.take 4).map Job.digest ∧
    (Early q → ∃ k < rows.length, Launch p js j (DenseMix.run p k f concrete).value) := by
  induction rows generalizing q f n with
  | nil =>
    cases Option.some.inj run
    rw [DenseMixStop.stopped p n f (by rw [cur,join])]
    refine ⟨delivered held inv sid (.inr wait),?_⟩
    rintro (lt | ⟨_,mode⟩)
    · omega
    · rw [wait] at mode
      contradiction
  | cons r rs ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      obtain ⟨need,last⟩ := last
      obtain ⟨cmd,fit⟩ := fit
      have go : DenseMix.proceed f = true := by
        rw [DenseMix.proceed,live,cur,DenseMixStop.before run need wait sid]
        rfl
      simp only [List.flatMap_cons,List.foldlM_append,Bind.bind,
        Option.bind_eq_some_iff] at run
      obtain ⟨w,one,tail⟩ := run
      obtain ⟨state,alive,_⟩ := DenseMixTrace.single good held cur live cmd one
      have queue := preserve good held cur inv cmd one
      obtain ⟨done,more⟩ := ih ((DenseWorkers.run one).jobs js held) state alive queue
        tail last fit n (Nat.le_of_succ_le_succ fuel)
      constructor
      · rw [DenseMix.run,ite_eq_left go]
        exact done
      intro early
      rcases boundary early one with prior | ⟨id,mode,rfl⟩
      · obtain ⟨k,lt,here⟩ := more prior
        refine ⟨k+1,Nat.succ_lt_succ lt,?_⟩
        rw [DenseMix.run,ite_eq_left go]
        exact here
      · refine ⟨0,Nat.zero_lt_succ _,?_⟩
        rw [DenseMix.run]
        change Launch p js j f
        refine ⟨live,?_,?_,delivered held inv id (.inl mode),?_⟩
        · rw [cur,DenseControl.view]
          exact id
        · simp only [cur,DenseControl.view,mode]
        · cases act : p f.history <;> simp only [act,DenseMixTrace.requests,DenseControl.erase,
            List.getElem?_map,pos,Option.map_some,Option.some.injEq] at cmd
          rw [cmd]

theorem timeline (cut : DenseMixCut.Fifth js rows j)
    (fit : DenseMixTrace.posted p js rows DenseMix.boot) {n : Nat} (fuel : rows.length ≤ n) :
    replies (DenseMix.run p n DenseMix.boot concrete).value.history =
        (js.take 4).map Job.digest ∧
    ∃ k < rows.length, Launch p js j (DenseMix.run p k DenseMix.boot concrete).value := by
  obtain ⟨w,run⟩ := cut.prefixRun
  obtain ⟨wait,id,view⟩ := DenseMixCut.state cut.front run
  have join : DenseMix.atJoin (DenseControl.view w) = true := by
    rw [view,DenseMix.atJoin]
    rfl
  have start : DenseMix.boot.cursor = DenseControl.view ({rest := js} : DenseWorkers.State) := by
    rw [DenseMix.boot,DenseControl.view]
    rfl
  have initial : Queue js DenseMix.boot ({rest := js} : DenseWorkers.State) := by
    simp only [Queue,DenseMix.boot,replies,List.reverse_nil,List.flatMap_nil,
      DenseWinners.pending,List.nil_append]
  obtain ⟨done,point⟩ := walk cut.good cut.front.pos wait id join (by rfl) start
    (by rw [DenseMix.boot]) initial run cut.last fit n fuel
  exact ⟨done,point (.inl (by change 0 < 4; decide))⟩

/-- Attach the winner only after the public join. The supplied
forecast was computed without access to this cursor. -/
def attachNonce (z : Post) (f : Frame) : Offer :=
  DenseWorkerOffer.propose z.offer.jobs z.offer.view z.offer.external z.offer.words
    {state := f.cursor,reason := .fuel}

def Online (jobs : Masks.Jobs) (v : View) (e tape : Words) (js : List Job)
    (j : Job) (p : Policy m) (limit fuel : Nat) (choose : List Notice → Post) : Prop :=
  let z := snapshot jobs v e tape
  let endFrame := (DenseMix.run p fuel DenseMix.boot concrete).value
  (∃ k < limit,
    let f := (DenseMix.run p k DenseMix.boot concrete).value
    Launch p js j f ∧ choose f.history = z ∧
    p f.history = .worker (.launch (choose f.history).spec)) ∧
  choose endFrame.history = z ∧
  DenseVisitReceipt.Matches (attachNonce (choose endFrame.history) endFrame) jobs v e tape ∧
  DenseVisitChain.root (attachNonce (choose endFrame.history) endFrame) =
    DenseCharges.chosen j ∧
  values (attachNonce (choose endFrame.history) endFrame) = values z.offer

theorem online (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (cut : DenseMixCut.Fifth js rows j) (fit : DenseMixTrace.posted p js rows DenseMix.boot)
    {n : Nat} (fuel : rows.length ≤ n)
    (jobs : Masks.Jobs) (send : List Words → Words)
    (sent : send ((js.take 4).map Job.digest) = s.opening.data) :
    Online jobs v e tape js j p rows.length n
      (prepare jobs v e ref (tape.take 9446) send) := by
  obtain ⟨endSeen,k,lt,launch⟩ := timeline cut fit fuel
  let choose := prepare jobs v e ref (tape.take 9446) send
  let start := (DenseMix.run p k DenseMix.boot concrete).value
  let last := (DenseMix.run p n DenseMix.boot concrete).value
  let old := DenseControl.expose (js.take 5) (rows.flatMap DenseMixTrace.events) concrete
  have atStart : choose start.history = snapshot jobs v e tape :=
    from_replies h plan jobs send sent launch.2.2.2.1
  have atEnd : choose last.history = snapshot jobs v e tape :=
    from_replies h plan jobs send sent endSeen
  have key := (DenseWorkerOffer.lookup h plan cut.front).1
  have spec : (snapshot jobs v e tape).spec = input j := by
    rw [DenseDispatch.input,(DenseWinners.passing plan cut.front.pos).2.2,key,
      DenseFrameSlot.item,snapshot,Post.spec,DenseFramePath.pre]
  have choice : p start.history = .worker (.launch (choose start.history).spec) := by
    rw [atStart,spec]
    exact launch.2.2.2.2
  have cursor : last.cursor = old.state :=
    (DenseMixCut.align cut fit fuel).1.trans cut.front.mode.symm
  have eq : attachNonce (choose last.history) last =
      DenseWorkerOffer.propose jobs v e (tape.take 9452) old := by
    rw [atEnd]
    simp only [attachNonce,snapshot,DenseWorkerOffer.propose,DenseWorkerOffer.nonce,cursor]
  have linked :
      DenseVisitReceipt.Matches (attachNonce (choose last.history) last) jobs v e tape ∧
      DenseVisitChain.root (attachNonce (choose last.history) last) =
        DenseCharges.chosen j := by
    rw [eq]
    exact DenseWorkerOffer.matches_offer h plan cut.front jobs
  have stable :
      values (attachNonce (choose last.history) last) =
        values (snapshot jobs v e tape).offer :=
    (DenseVisitReceipt.project linked.1).2.trans (forecast_values jobs v e tape).symm
  exact ⟨⟨k,lt,launch,atStart,choice⟩,atEnd,linked.1,linked.2,stable⟩

/-- Specialize to the six actual committed words. This is a
fixed-prefix reconstruction and makes no provenance assertion
about how an arbitrary submitter selected those six words. -/
theorem recorded (ok : DenseWhir.replay v e ref tape calls reads actions = some u)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    {ts : List Nat} {os : List Observation} {ds : DenseDrawOrder.Advances}
    {tail : List DenseMixTrace.Row} (bound : DenseDrawProof.Bound js ts os ds rows tail j)
    (fit : DenseMixTrace.posted p js rows DenseMix.boot)
    {n : Nat} (fuel : DenseDrawReceipt.tick ts 8 + 24 ≤ n) (jobs : Masks.Jobs) :
    Online jobs v e tape js j p rows.length n
      (prepare jobs v e ref (tape.take 9446) (fun _ => chunk tape 9446 6)) := by
  obtain ⟨z,h⟩ := DenseReceived.extract ok
  exact online h plan bound.fifth fit (bound.mixedTime.trans_le fuel) jobs
    (fun _ => chunk tape 9446 6) (DensePrefixQuery.before h).2.2.1.symm

/-- The generated caller has the same prefix boundary. This result
requires the outside return, but requires neither a winning query
nonce nor successfully assembled openings. -/
theorem generated (jobs : Masks.Jobs) (f : DensePaths.Leaves) (a : DenseContest.Policy)
    (base : View) (e tail : Words) {d : Seed}
    (top : Masks.TopOK base.tops = true)
    (wide : (DenseCausal.lead
      (DenseBaseCall.input base (DenseDepot.build f concrete).value)).length = 138)
    (hit : DenseQueryCall.launch (jobs 6) (DenseOutside.run (jobs 6)
      (DenseBaseCall.input base (DenseDepot.build f concrete).value) e concrete).value =
        some d) :
    let v := DenseBaseCall.input base (DenseDepot.build f concrete).value
    let xs := (DenseOutside.run (jobs 6) v e concrete).value.words
    let wire := DenseBaseCall.transmitted (DenseBaseCall.run f a (jobs 6) base e concrete).value
    xs.length = 9452 ∧ snapshot jobs v e (wire ++ tail) = snapshot jobs v e xs := by
  intro v xs wire
  obtain ⟨l,b,batch,k,fold,i,out,ready,won,step,ood,_⟩ := DenseBacktrack.launch hit
  have t : Masks.TopOK v.tops = true := top
  have len : xs.length = 9452 :=
    (DenseHandoff.complete (v := v) (e := e) jobs t wide ready won step ood).2.1
  have cut := (DenseBaseCall.chronology f a (jobs 6) base e concrete).1
  rw [DenseQueryCall.issued a hit] at cut
  refine ⟨len,?_⟩
  dsimp only [wire,DenseBaseCall.transmitted]
  rw [cut]
  simp only [List.append_assoc]
  exact suffix jobs v e xs _ len

#print axioms splice
#print axioms chain_get
#print axioms rechain
#print axioms body_words
#print axioms outside_seed
#print axioms rebuild
#print axioms same_cut
#print axioms suffix
#print axioms forecast_values
#print axioms replay
#print axioms fourth
#print axioms later
#print axioms from_replies
#print axioms visible
#print axioms preserve
#print axioms delivered
#print axioms boundary
#print axioms walk
#print axioms timeline
#print axioms online
#print axioms recorded
#print axioms generated

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseQueryForecast
