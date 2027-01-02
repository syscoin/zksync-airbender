import NativeWorkAppDenseSixthBinding
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseFifthDelivery
import NativeWorkAppDenseNextCommit
import NativeWorkAppDenseQuerySender
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseAnswerCut
import NativeWorkAppDenseIssuedRun
import NativeWorkAppDenseMinimum
import NativeWorkAppDenseContest
import NativeWorkAppDenseMixStop

/-!
Retaining the public prefix of the generated NC4 call.

The mixed history is newest first. Freeze it at report four, including the
ordinary cap replies preceding the fourth launch. Recover the three serial
streams in issue order, with the ticket origin used by each separate search.
The original history, records and chronological exposures are left intact.

The depot image is the first result of this very caller. Selection of the
opening words uses the public draw keys and that image. No later reader,
sixth nonce, or separate staging run is an input of the sender.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3600000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRetainedPrior

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Observed (Observation Op)
open DenseDispatch (Oracle Input concrete key)
open DenseMix (Frame Notice)
open DenseJournal (Call nextCall)
open DenseMixedRetry (notices result)
open DenseParallelFifth (tick reports)
open DenseBatchPosting (Setup Selector Receipt Header Returns Arrival
  startFrame start_port sent second third fourth batchTime foldTime
  AtCap Span Fed Cap inputs folded capWords capLog output)
open DenseSerial.Run (prefixOf ending)
open DenseSixthBinding (Earlier keys)
open DenseNextCommit (Message mask)
open DenseAffineBase (leaves)
open DenseFifthDelivery (latest root)
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseDispatch.concrete DenseMix.run DenseJournal.search
attribute [local irreducible] DenseDepot.build DenseLaunch.gkr DenseBranches.make
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseQueryCall.run
attribute [local irreducible] DenseBaseCall.run DenseContest.search DenseFifthDelivery.run
attribute [local irreducible] DenseMixing.mix DenseProposal.packet DenseOutside.value
attribute [local irreducible] DenseSqueeze.packet DenseWhir.ordered DenseSerialFFT.columns
attribute [local irreducible] DenseGkrPosted.report DenseNextCommit.run

variable {m bound n t : Nat} {H : Oracle} {c : Input} {f : Frame}
variable {b : Setup} {r : Receipt} {ks : List Words} {d : Seed}

/-! Only the completion ticket changes coordinate systems. The argument
of the completion word is ignored even on a malformed input. -/

def relative (start : Nat) : Notice → Notice
  | .worker (.worker (.complete k _ pass)) =>
    .worker (.worker (.complete (k - start) 0 pass))
  | x => x

/-- Peel back through all worker notices to the launch, then read the
whole segment in order. Only the report closes a job. -/
def readJob : List Notice → Option (List Notice × List Notice)
  | .worker (.report rep) :: .worker (.digest ds) :: .worker (.join j) :: hs =>
    (DenseBatchPosting.peel hs).map fun pre =>
      (pre, ((hs.reverse.drop pre.length).map (relative (tick pre))) ++
        [.worker (.join j), .worker (.digest ds), .worker (.report rep)])
  | _ => none

def localPairs (H : Oracle) (c : Input) (t i : Nat) :=
  (notices H c t [] i).reverse.map (relative t)

theorem tail_notices (H : Oracle) (c : Input) (t : Nat) (hs : List Notice) (i : Nat) :
    notices H c t hs i = notices H c t [] i ++ hs := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [notices,ih,List.cons_append]

theorem pair_step (H : Oracle) (c : Input) (t i : Nat) :
    localPairs H c t (i+1) = localPairs H c t i ++
      [.worker (.worker (.issue 0 i)),
       .worker (.worker (.complete (DenseSerial.ticket 0 i) 0 (DenseSerial.passes H c i)))] := by
  have time : DenseSerial.ticket t i - t = DenseSerial.ticket 0 i := by
    unfold DenseSerial.ticket
    omega
  simp only [localPairs,notices,List.reverse_cons,List.map_append,List.map_cons,
    List.map_nil,relative,time,List.append_assoc,List.singleton_append]

theorem pair_prefix (H : Oracle) (c : Input) (t : Nat) (z : DenseDriver.Result) (i k : Nat) :
    localPairs H c t i ++ (prefixOf H c 0 0 z i k).signals.map DenseMix.publicSignal =
      localPairs H c t (i+k) ++ z.signals.map DenseMix.publicSignal := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [prefixOf,show i+(k+1) = i+1+k by omega,← ih (i+1),pair_step,List.append_assoc]
    rfl

/-- Literal agreement with the masked, local-clock stream, including
every failed attempt. No equality of hidden completion words is needed. -/
theorem read_job (bits : c.bits ≤ 16)
    (win : DenseHarvest.answer (DenseJournal.search c H).value = some (n,d))
    (clock : tick f.history = t) (sid : Nat) :
    readJob (result H c t sid f n).history =
      some (f.history,(DenseJournal.search c H).value.signals.map DenseMix.publicSignal) := by
  obtain ⟨atEnd,lt,_⟩ := DenseHarvest.returned bits win
  have peel := (DenseBatchPosting.progress H c t f.history (n+1)).2.2
  have extract : ((notices H c t f.history (n+1)).reverse.drop f.history.length).map
      (relative (tick f.history)) = localPairs H c t (n+1) := by
    have len : f.history.reverse.length = f.history.length := by rw [List.length_reverse]
    rw [tail_notices,List.reverse_append,clock,← len,List.drop_left,localPairs]
  have eq := pair_prefix H c t (ending H c 0 0 n) 0 n
  rw [Nat.zero_add] at eq
  rw [DenseHarvest.computed bits atEnd]
  change _ = some (f.history,localPairs H c t 0 ++
    (prefixOf H c 0 0 (ending H c 0 0 n) 0 n).signals.map DenseMix.publicSignal)
  rw [eq,ending,ite_eq_left lt]
  simp only [result,readJob,peel,Option.map_some,extract,pair_step,List.append_assoc]
  rfl

/-- Only the search for the preceding worker skips regular notices.
The word constructor still sees the complete cap transcript. -/
def trim : List Notice → List Notice
  | .regular _ _ :: hs => trim hs
  | hs => hs

def priorAt (b : Setup) (hs : List Notice) : Option DenseQuerySender.Prior := do
  let (y,q) ← DenseBatchPosting.atCap b hs
  match q with
  | .done ws => return DenseBatchPosting.earlierWords y ws
  | .ask .. => none

structure Snapshot where
  prev : DenseStages.Output
  batch : List Notice
  fold : List Notice
  outside : List Notice
  words : Words
  seed : Seed

def readFour (b : Setup) (hs : List Notice) : Option Snapshot := do
  let (beforeOutside,os) ← readJob hs
  let (beforeFold,fs) ← readJob (trim beforeOutside)
  let (beforeBatch,bs) ← readJob beforeFold
  let prev ← DenseGkrPosted.report b.job b.v b.e beforeBatch
  let sentNow ← DenseBatchPosting.atFourth b hs
  return ⟨prev,bs,fs,os,sentNow.1,sentNow.2⟩

/-- Reference expression for the comparison proofs only. -/
def projected (b : Setup) (H : Oracle) (r : Receipt) : Snapshot :=
  ⟨sent b H,
   (DenseJournal.search (second r) H).value.signals.map DenseMix.publicSignal,
   (DenseJournal.search (third b H r) H).value.signals.map DenseMix.publicSignal,
   (DenseJournal.search (fourth b H r) H).value.signals.map DenseMix.publicSignal,
   (output b H r).1,(output b H r).2⟩

/-- A cut determined by public reports alone, independent of a row
count, the fifth schedule, and all subsequent ordinary replies. -/
def freeze : List Notice → List Notice
  | [] => []
  | x :: hs => if 4 ≤ reports hs then freeze hs else x :: hs

theorem stable {hs : List Notice} (four : reports hs = 4) (more : List Notice) :
    freeze (more ++ hs) = freeze hs := by
  induction more with
  | nil => rfl
  | cons x xs ih =>
    have le : 4 ≤ reports (xs ++ hs) := four.ge.trans (DenseBatchPosting.monotone xs hs).2
    rw [List.cons_append,freeze,ite_eq_left le,ih]

theorem frozen_report (rep : DenseDriver.Report) (hs : List Notice)
    (four : reports (.worker (.report rep) :: hs) = 4) :
    freeze (.worker (.report rep) :: hs) = .worker (.report rep) :: hs := by
  rw [reports] at four
  rw [freeze,ite_eq_right (by omega : ¬ 4 ≤ reports hs)]

/-- Keep the report at the bottom of the cap phase. The span still
includes every tree visit in its original position. -/
theorem cap_trace {q q' : Cap} {y : DenseBatchPosting.Folded}
    (A : DenseBatchPosting.Condition) (path : Fed m H q q' ks) (h : AtCap b f t y q) :
    ∃ g, Span (DenseBatchPosting.prior m b) H A f g (ks.map DenseMixTrace.Row.regular)
        (DenseDrawPolicy.ledger H ks) ∧ AtCap b g t y q' ∧ trim g.history = trim f.history := by
  induction path generalizing f with
  | nil q => exact ⟨f,DenseBatchPosting.empty _ _ _ _,h,rfl⟩
  | ask k next ok =>
    have cmd := DenseBatchPosting.cap_choice m h
    rw [DenseBatchPosting.capCmd,dite_eq_left ok] at cmd
    have go : DenseMix.proceed f = true := by rw [DenseMix.proceed,h.live,h.cur]; rfl
    have old : reports f.history ≠ 4 := by rw [h.count]; decide
    refine ⟨DenseDrawPolicy.push H f k,DenseBatchPosting.ordinary go old cmd,
      ⟨⟨h.cur,h.live,h.clock,h.count,h.late⟩,h.past,?_,fun _ => rfl⟩,rfl⟩
    change DenseBatchPosting.atCap b (.regular k (DenseJournal.read k H).value :: f.history) = _
    simp only [DenseBatchPosting.atCap,h.seen,Bind.bind,Option.bind_some,pure]
  | join a d ih ig =>
    obtain ⟨g,one,mid,eq⟩ := ih h
    obtain ⟨z,two,last,eq'⟩ := ig mid
    refine ⟨z,?_,last,eq'.trans eq⟩
    rw [List.map_append]
    simpa only [DenseDrawPolicy.ledger,List.map_append] using DenseBatchPosting.join one two

def afterBatch (b : Setup) (H : Oracle) (r : Receipt) :=
  result H (second r) 6 1 (startFrame b H) r.n

def afterFold (b : Setup) (H : Oracle) (r : Receipt) :=
  result H (third b H r) (batchTime r) 2 (afterBatch b H r) r.k

/-- The cap is available at the suspension before job four. This
suspension includes ordinary replies made after report three. -/
def beforeOutside (b : Setup) (hs : List Notice) : Option DenseQuerySender.Prior :=
  (DenseBatchPosting.lastJob hs).bind fun w => priorAt b w.before

theorem at_report (hdr : Header b H) (w : Returns b H r)
    (cap : AtCap b f (foldTime r) (folded b H r) (.done (capWords b (folded b H r) H)))
    (back : trim f.history = trim (afterFold b H r).history) :
    let z := result H (fourth b H r) (foldTime r) 3 f r.i
    readFour b z.history = some (projected b H r) ∧
      beforeOutside b z.history = some (DenseBatchPosting.messages b H r) ∧
      freeze z.history = z.history := by
  intro z
  obtain ⟨atStart,prev⟩ := start_port hdr
  have ab : tick (afterBatch b H r).history = batchTime r :=
    (DenseBatchPosting.advance atStart H (second r) r.n).clock
  have bs := read_job (show (second r).bits ≤ 16 by change 11 ≤ 16; decide)
    w.batch atStart.clock 1
  have fs := read_job (show (third b H r).bits ≤ 16 by change 7 ≤ 16; decide)
    w.fold ab 2
  have bits : (fourth b H r).bits ≤ 16 := by change 11 ≤ 16; decide
  have os := read_job bits w.outside cap.clock 3
  have prior : trim f.history = (afterFold b H r).history := back
  have issued : DenseBatchPosting.atFourth b z.history = some (output b H r) :=
    DenseBatchPosting.outside_seen cap.seen w.outside (foldTime r)
  change readJob z.history = _ at os
  change readJob (afterFold b H r).history = _ at fs
  change readJob (afterBatch b H r).history = _ at bs
  refine ⟨?_,?_,?_⟩
  · simp only [readFour,os,prior,fs,bs,prev,issued,Bind.bind,Option.bind_some,pure,projected]
  · have last : DenseBatchPosting.lastJob z.history = some ⟨f.history,r.i,r.b⟩ :=
      DenseBatchPosting.recovered bits w.outside (foldTime r) 3 f
    simp only [beforeOutside,last,Option.bind_some,priorAt,cap.seen,Bind.bind,pure]
    rfl
  · have four : reports z.history = 4 :=
      (DenseBatchPosting.advance cap.toAt H (fourth b H r) r.i).count
    exact frozen_report _ _ four

/-- Strengthening of the four-job arrival. No prefix frame or list of
already retained outputs is supplied by the caller. -/
theorem arrival (hdr : Header b H) (w : Returns b H r) (space : 192 ≤ m+10)
    (mode : b.inlineCap = true → H = concrete) :
    ∃ f ks, Arrival m b H r f ks ∧
      readFour b f.history = some (projected b H r) ∧
      beforeOutside b f.history = some (DenseBatchPosting.messages b H r) ∧
      freeze f.history = f.history := by
  let A := inputs b H r
  have boot := DenseBatchPosting.restrict (DenseBatchPosting.boot m hdr)
    (B := inputs b H r) (fun _ ok => ok.1)
  have batch := DenseBatchPosting.begin_batch m hdr w.ready
    (A := inputs b H r) (fun _ ok => ok.2.1)
  obtain ⟨fold,seen⟩ := DenseBatchPosting.begin_fold m hdr w.ready w.batch
    (A := inputs b H r) (fun _ ok => ok.2.2.1)
  have path := DenseBatchPosting.join
    (DenseBatchPosting.join boot (DenseBatchPosting.serial batch w.batch))
    (DenseBatchPosting.serial fold w.fold)
  have mid : AtCap b (afterFold b H r) (foldTime r) (folded b H r)
      (DenseBatchPosting.initialCap b (folded b H r)) :=
    DenseBatchPosting.fold_seen fold.toAt seen fold.bits w.fold
  obtain ⟨ks,steps,log⟩ := DenseBatchPosting.cap_fed (folded b H r) space mode
  obtain ⟨g,cap,last,back⟩ := cap_trace A steps mid
  rw [log] at cap
  have len : ks.length = DenseBatchPosting.visits b := by
    have l := congrArg List.length log
    rw [DenseDrawPolicy.ledger,List.length_map,capLog] at l
    unfold DenseBatchPosting.visits
    split
    · rename_i eq
      rw [ite_eq_left eq,List.length_nil] at l
      exact l
    · rename_i eq
      rw [ite_eq_right eq] at l
      exact l.trans (DenseBranches.total _ _ _).2
  have start := DenseBatchPosting.begin_outside m last
    (A := inputs b H r) (fun _ ok => ok.2.2.2)
  refine ⟨result H (fourth b H r) (foldTime r) 3 g r.i,ks,
    ⟨DenseBatchPosting.join (DenseBatchPosting.join path cap)
      (DenseBatchPosting.serial start w.outside),len,?_,
      DenseBatchPosting.advance last.toAt H _ r.i,rfl,?_⟩,
    at_report hdr w last back⟩
  · rw [DenseBatchPosting.clock_length (r := r) hdr w.ready,len]
  · exact DenseBatchPosting.outside_seen last.seen w.outside (foldTime r)

/-! The fourth report in a longer history is fixed by the policy.
Neither a time chosen after execution nor a matching prefix as a
hypothesis is required. -/

theorem tracks (p : DenseMix.Policy m) (H : Oracle) (n : Nat) (f : Frame)
    (ok : DenseFifthDelivery.Tracks f.cursor f.history) :
    let y := (DenseMix.run p n f H).value
    DenseFifthDelivery.Tracks y.cursor y.history := by
  dsimp only
  induction n generalizing f with
  | zero => rw [DenseMix.run]; exact ok
  | succ n ih =>
    rw [DenseMix.run]
    split
    · exact ih _ (DenseFifthDelivery.tracksAdvance H (p f.history) f ok)
    · exact ok

theorem agree (p : DenseMix.Policy m) (i n : Nat)
    (a : reports (DenseMix.run p i DenseMix.boot concrete).value.history = 4)
    (z : reports (DenseMix.run p n DenseMix.boot concrete).value.history = 4) :
    freeze (DenseMix.run p i DenseMix.boot concrete).value.history =
      freeze (DenseMix.run p n DenseMix.boot concrete).value.history := by
  rcases Nat.le_total i n with le | le
  · obtain ⟨more,eq⟩ := DenseQuerySender.extension p DenseMix.boot i n le
    rw [eq,stable a]
  · obtain ⟨more,eq⟩ := DenseQuerySender.extension p DenseMix.boot n i le
    rw [eq,stable z]

theorem after_push (H : Oracle) (f : Frame) (ks : List Words) :
    ∃ more, (ks.foldl (DenseDrawPolicy.push H) f).history = more ++ f.history := by
  induction ks generalizing f with
  | nil => exact ⟨[],rfl⟩
  | cons k ks ih =>
    obtain ⟨more,eq⟩ := ih (DenseDrawPolicy.push H f k)
    refine ⟨more ++ [.regular k (DenseJournal.read k H).value],?_⟩
    rw [List.foldl_cons,eq,List.append_assoc,List.singleton_append,DenseDrawPolicy.push,
      DenseMix.regular]

theorem after_draw (H : Oracle) (k : Words) (f : Frame) (t : Nat)
    (rep : DenseDriver.Report) (n : Nat) (four : reports f.history = 4) :
    freeze (DenseFifthDelivery.out H k f t rep n).history = freeze f.history := by
  obtain ⟨more,eq⟩ := after_push H
    (DenseFifthDelivery.sent f t rep (List.ofFn (H k))) (DenseLinks.links H k n)
  rw [DenseFifthDelivery.out,eq]
  have step := stable four (more ++ [.worker (.report rep),.worker (.digest (List.ofFn (H k)))])
  rw [List.append_assoc] at step
  exact step

variable {sel : Selector} {rep : DenseDriver.Report}

/-- Recover both the pre-outside messages and the complete fourth
return from the same actual mixed run at the join. -/
theorem at_join (hdr : Header b concrete) (w : Returns b concrete r)
    (space : 192 ≤ m+10)
    (cur : (DenseMix.run (DenseBatchPosting.route m b sel).policy bound DenseMix.boot concrete).value.cursor =
      ⟨t,4,.verify rep⟩) :
    let y := DenseMix.run (DenseBatchPosting.route m b sel).policy bound DenseMix.boot concrete
    let hs := freeze y.value.history
    reports y.value.history = 4 ∧ readFour b hs = some (projected b concrete r) ∧
      beforeOutside b hs = some (DenseBatchPosting.messages b concrete r) := by
  intro y hs
  obtain ⟨f,ks,a,read,old,fixedCut⟩ := arrival hdr w space (fun _ => rfl)
  let p := (DenseBatchPosting.route m b sel).policy
  let i := (DenseBatchPosting.rows b concrete r ks).length
  have atFour : (DenseMix.run p i DenseMix.boot concrete).value = f := by
    have eq := (DenseBatchPosting.at_fifth a sel).2.2.1 0
    rw [Nat.zero_add,DenseMix.run,DenseJournal.fixed,DenseMixedRetry.pay,List.append_nil] at eq
    exact congrArg (fun x : DenseJournal.Entry Frame => x.value) eq
  have inv : DenseFifthDelivery.Tracks y.value.cursor y.value.history :=
    tracks p concrete bound DenseMix.boot ⟨rfl,rfl,fun _ => rfl⟩
  have four : reports y.value.history = 4 := inv.2.1.trans
    (congrArg DenseDriver.Cursor.sid cur)
  have cut : hs = f.history := by
    have eq := agree p i bound (by rw [atFour]; exact a.time.count) four
    rw [atFour,fixedCut] at eq
    exact eq.symm
  rw [cut]
  exact ⟨four,read,old⟩

/-! Compare the issued fields. All uses of the separate search outputs
and of the base call are confined to proof targets and their proofs. -/

variable {jobs : Masks.Jobs} {pol : DenseContest.Policy} {v : View} {e : Words}
variable {w : Nat} {dig : Seed} {inlineCap : Bool}

theorem returns (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v H)
    e H r w dig) (inlineCap : Bool) :
    Returns (DenseBatchPosting.config jobs v e inlineCap H) H r :=
  ⟨win.ready,win.batch,win.fold,win.outside⟩

theorem issued_words (h : Returns b H r) :
    (DenseOutside.run b.job b.v b.e H).value.words = (output b H r).1 := by
  have ready : (DenseLaunch.gkr b.job b.v b.e H).value.status = .ready r.l := h.ready
  obtain ⟨bs,fs⟩ := DenseSavedCall.project (DenseProposal.issued ready h.batch) h.batch h.fold
  have hit := DenseQueryCall.launched bs fs h.outside
  obtain ⟨z,i,d,k,a,l,x,first,_,_,_,sig,words,_⟩ := DenseQuerySender.emitted hit
  rw [ready] at first
  cases first
  have sig' : DenseSignal.read r.l (DenseOutside.run b.job b.v b.e H).value = some r := by
    cases r
    exact DenseSignal.retained bs fs h.outside _
  rw [sig',Option.some.injEq] at sig
  have eq := congrArg (fun p : DenseSignal.Result => (output b H p).1) sig
  exact words.trans eq.symm

theorem issued_masks (h : Returns b H r) :
    let o := (DenseOutside.run b.job b.v b.e H).value
    let x := projected b H r
    mask o.prior.batch = some x.batch ∧ mask o.prior.fold = some x.fold ∧
      mask o.outside = some x.outside := by
  have ready : (DenseLaunch.gkr b.job b.v b.e H).value.status = .ready r.l := h.ready
  have issued := DenseProposal.issued ready h.batch
  obtain ⟨bs,fs⟩ := DenseSavedCall.project issued h.batch h.fold
  dsimp only
  rw [DenseOutside.issued bs fs,issued]
  exact ⟨rfl,rfl,rfl⟩

/-- The exact nonce offsets refer to the already issued 9452 words.
The cap comes from the public suspension preceding the outside launch. -/
theorem chronology (hdr : Header b H) (job : b.job = jobs 6)
    (top : Masks.TopOK b.v.tops = true) (h : Returns b H r) :
    let a := DenseBatchPosting.messages b H r
    let xs := (projected b H r).words
    a.Read xs ∧ DensePrefixRead.chunk xs 9294 2 = DenseQuerySender.nonce r.n ∧
      DensePrefixRead.chunk xs 9314 2 = DenseQuerySender.nonce r.k ∧
      DensePrefixRead.chunk xs 9444 2 = DenseQuerySender.nonce r.i ∧
      DensePrefixRead.chunk xs 9446 6 = DenseBatchPosting.value b r := by
  have size := DenseBatchPosting.sizes jobs hdr job top h
  have parts := DenseQuerySender.pieces _ size r.n r.k r.i (DenseBatchPosting.value b r)
    [] List.length_ofFn
  simp only [List.append_nil] at parts
  exact parts

/-- The opening is selected from the same saved image as the header.
The input is the flattened request list. There is no need for the answer
to the last request to know these words. -/
def opening (jobs : Masks.Jobs) (img : DenseDepot.Image) (raw : Words) : Option Words :=
  let qs := DenseWhir.ordered DenseBoundary.base raw
  DensePruning.emit qs (qs.map (DenseRetrieval.get (leaves jobs) img)) []

def image (jobs : Masks.Jobs) (H : Oracle) := (DenseDepot.build (leaves jobs) H).value

theorem payload (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v H)
    e H r w dig) :
    let q := DenseSqueeze.packet H w dig
    let call := DenseIssuedRun.run jobs pol v e H
    let o := (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs v H) e H).value
    call.value.payload = opening jobs (image jobs H) q.raw ∧
      ∃ xs, opening jobs (image jobs H) q.raw = some xs ∧
        xs.length = DenseTapeCut.count DenseBoundary.base q.order [] ∧
        DenseBaseCall.transmitted call.value = o.words ++ DenseQuerySender.nonce w ++ xs := by
  intro q call o
  have hit := (DenseSavedCall.recovered win).1
  unfold DenseJobCut.prior at hit
  have eq : call.value.payload = opening jobs (image jobs H) q.raw :=
    (DenseAnswerCut.sent hit).2.2.2
  obtain ⟨xs,shipped,len,wire⟩ :=
    DenseAnswerCut.payload (f := leaves jobs) (DenseGather.width (DenseSerialFFT.columns jobs)) hit
  exact ⟨eq,xs,eq.symm.trans shipped,len,wire⟩

theorem wire (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v H)
    e H r w dig) (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (inlineCap : Bool) :
    let b := DenseBatchPosting.config jobs v e inlineCap H
    let xs := (projected b H r).words
    let ret := (DenseIssuedRun.run jobs pol v e H).value
    xs.length = 9452 ∧
      ∃ data, opening jobs (image jobs H) (DenseSqueeze.packet H w dig).raw = some data ∧
        DenseBaseCall.transmitted ret = xs ++ DenseQuerySender.nonce w ++ data ∧
        (xs ++ DenseQuerySender.nonce w).length = 9454 := by
  intro b xs ret
  have hdr : Header b H := ⟨rfl,DenseGkrPosted.lead_size jobs v H eight⟩
  have h : Returns b H r := returns win inlineCap
  have len : xs.length = 9452 :=
    (DenseBatchPosting.prefix_words (DenseBatchPosting.sizes jobs hdr rfl top h)).1
  obtain ⟨data,op,_,sentEq⟩ := (payload win).2
  have words : (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs v H) e H).value.words = xs :=
    issued_words h
  rw [words] at sentEq
  refine ⟨len,data,op,sentEq,?_⟩
  have two : (DenseQuerySender.nonce w).length = 2 := rfl
  rw [List.length_append,len,two]

def Snapshot.pack (x : Snapshot) (job : Masks.Job) (data : Option Words) : Earlier :=
  ⟨job,some x.prev,some x.batch,some x.fold,some x.outside,x.words,data⟩

theorem comparison (m : Nat) (eight : v.tops.length = 8)
    (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete r w dig) (inlineCap : Bool) :
    let b := DenseBatchPosting.config jobs v e inlineCap concrete
    let q := DenseSqueeze.packet concrete w dig
    (projected b concrete r).pack b.job (opening jobs (image jobs concrete) q.raw) =
      DenseSixthBinding.retained m jobs pol v e := by
  intro b q
  let ret := (DenseIssuedRun.run jobs pol v e concrete).value
  have hdr : (DenseGkrPosted.publicRun m jobs v e concrete).value = some (sent b concrete) :=
    congrArg (fun a : DenseJournal.Entry (Option DenseStages.Output) => a.value)
      (DenseGkrPosted.public_run m jobs v e concrete eight)
  have query : ret.prior = (DenseQueryCall.run pol b.job b.v b.e concrete).value :=
    (DenseBaseCall.chronology (leaves jobs) pol (jobs 6)
      (DenseBaseComplete.view (DenseSerialFFT.columns jobs) v) e concrete).1
  obtain ⟨bs,fs⟩ := DenseSavedCall.produced win
  have hit : DenseQueryCall.launch b.job (DenseOutside.run b.job b.v b.e concrete).value =
      some (DenseQueryCall.seed (DenseSavedCall.mix jobs r) r.s r.b) :=
    DenseQueryCall.launched bs fs win.outside
  have outer : ret.prior.prior = (DenseOutside.run b.job b.v b.e concrete).value := by
    rw [query,DenseQueryCall.issued pol hit]
  have data : ret.payload = opening jobs (image jobs concrete) q.raw := (payload win).1
  have h : Returns b concrete r := returns win inlineCap
  obtain ⟨batch,fold,outside⟩ := issued_masks h
  change _ = DenseSixthBinding.earlier (jobs 6)
    (DenseGkrPosted.publicRun m jobs v e concrete).value ret
  dsimp only [DenseSixthBinding.earlier]
  rw [hdr,outer,batch,fold,outside,issued_words h,data]
  rfl

/-! The public sender. The same history supplies the fourth return,
all 31 draw keys and the fresh reply. No oracle is an argument. -/

def raw (hs : List Notice) := (keys 31 hs).map List.flatten

def recover (jobs : Masks.Jobs) (img : DenseDepot.Image) (b : Setup)
    (hs : List Notice) : Option Earlier := do
  let x ← readFour b (freeze hs)
  let draw ← raw hs
  return x.pack b.job (opening jobs img draw)

def messageOf (a : Earlier) (hs : List Notice) : Option Message := do
  let draw ← raw hs
  let pkt : DenseSqueeze.Packet := ⟨0,draw,⟨#[]⟩,⟨(latest hs).toArray⟩⟩
  DenseNextCommit.visible a.job a.prev a.batch a.fold a.outside a.words (some pkt) a.payload

def message (jobs : Masks.Jobs) (img : DenseDepot.Image) (b : Setup)
    (hs : List Notice) : Option Message :=
  (recover jobs img b hs).bind fun a => messageOf a hs

def generate (jobs : Masks.Jobs) (img : DenseDepot.Image) (b : Setup)
    (hs : List Notice) : Option Words :=
  (recover jobs img b hs).bind fun a => DenseSixthBinding.generate a hs

theorem coefficients (jobs : Masks.Jobs) (img : DenseDepot.Image) (b : Setup)
    (hs : List Notice) :
    generate jobs img b hs = (message jobs img b hs).map Message.coeffs := by
  unfold generate message
  cases recover jobs img b hs with
  | none => rfl
  | some a =>
    change DenseSixthBinding.generate a hs = (messageOf a hs).map Message.coeffs
    unfold DenseSixthBinding.generate messageOf raw
    cases (keys 31 hs).map List.flatten <;> rfl

theorem message_eq (job : Masks.Job) (prev : Option DenseStages.Output)
    (ret : DenseBaseCall.Output) (hs : List Notice) (q : DenseSqueeze.Packet)
    (issued : DenseAnswerCut.issued ret = some q) (draw : raw hs = some q.raw)
    (fresh : (⟨(latest hs).toArray⟩ : Seed) = q.fresh) :
    messageOf (DenseSixthBinding.earlier job prev ret) hs = DenseNextCommit.send job prev ret := by
  rw [DenseNextCommit.public_only,issued]
  simp only [messageOf,DenseSixthBinding.earlier,draw,fresh,DenseSixthBinding.packet_fields,
    Bind.bind,Option.bind_some]

/-! The last cut needed by the comparison is the actual join. In
particular these hypotheses mention no observation after that join. -/

def joinedRun (m bound : Nat) (b : Setup) (sel : Selector) :=
  DenseMix.run (DenseBatchPosting.route m b sel).policy bound DenseMix.boot

def delivered (m bound : Nat) (b : Setup) (sel : Selector) :=
  DenseFifthDelivery.run (DenseBatchPosting.route m b sel).policy bound 31

structure Joined (m bound : Nat) (b : Setup) (sel : Selector)
    (t : Nat) (rep : DenseDriver.Report) : Prop where
  cur : (joinedRun m bound b sel concrete).value.cursor = ⟨t,4,.verify rep⟩
  live : (joinedRun m bound b sel concrete).value.live = true
  bits : rep.cfg.bits = 21

theorem draw (join : Joined m bound b sel t rep)
    (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete r w dig)
    (same : root rep = key (DenseSavedCall.spec jobs r) w)
    (four : reports (joinedRun m bound b sel concrete).value.history = 4) :
    let y := joinedRun m bound b sel concrete
    let z := delivered m bound b sel concrete
    let hs := z.value.history
    let q := DenseSqueeze.packet concrete w dig
    freeze hs = freeze y.value.history ∧ raw hs = some q.raw ∧
      (⟨(latest hs).toArray⟩ : Seed) = q.fresh ∧
      z.value.cursor = ⟨t+2,5,.idle⟩ ∧ z.value.live = true ∧
      z.log = y.log ++ DenseLinks.reads concrete (root rep) 32 := by
  intro y z hs q
  let a := (DenseSavedCall.spec jobs r).seed
  let lo := DenseDispatch.low w
  let hi := DenseDispatch.high w
  have width : (DenseSavedCall.spec jobs r).bits ≤ 32 := by change 21 ≤ 32; decide
  have ok := DenseContest.returned width win.query
  have hit : HashRead.passes (concrete (root rep) 0) rep.cfg.bits = true := by
    have returned : dig.get = concrete (key (DenseSavedCall.spec jobs r) w) := by
      rw [ok.1,DenseCascade.lanes]
    rw [same,← returned,join.bits]
    exact ok.2.1
  obtain ⟨ran,request⟩ := DenseFifthDelivery.through (DenseBatchPosting.route m b sel).policy bound 31
    concrete join.cur join.live join.bits hit
  have eq : z = ⟨DenseFifthDelivery.out concrete (root rep) y.value t rep 31,
      y.log ++ DenseLinks.reads concrete (root rep) 32⟩ := ran
  have seed : dig = Statement.workSeed a lo hi := (DenseContest.actual width win.query).1
  change root rep = DenseLinks.rootInput a lo hi at same
  have last : latest hs = List.ofFn q.fresh.get := by
    change latest hs = DenseLinks.path concrete (root rep) 32 at request
    rw [request,same,DenseSixthBinding.fresh_path a lo hi 30,← seed]
    unfold q
    rw [DenseSqueeze.packet,DenseCascade.honest]
  obtain ⟨cur,alive,_⟩ := DenseFifthDelivery.output concrete (root rep) y.value t rep 31
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold hs
    rw [eq]
    exact after_draw concrete (root rep) y.value t rep 31 four
  · have read := DenseSixthBinding.pushed concrete
      (DenseFifthDelivery.sent y.value t rep (List.ofFn (concrete (root rep))))
      (DenseLinks.links concrete (root rep) 31)
    rw [(DenseLinks.widths concrete (root rep) 31).1] at read
    have blocks : keys 31 hs = some (DenseLinks.links concrete (root rep) 31) := by
      unfold hs
      rw [eq]
      exact read
    rw [raw,blocks,Option.map_some,same,DenseSixthBinding.flat,← seed]
    unfold q
    rw [DenseSqueeze.packet,DenseCascade.honest]
  · rw [last]
    exact DenseSixthBinding.normalized concrete w dig
  · rw [eq]; exact cur
  · rw [eq]; exact alive
  · rw [eq]

/-- Both comparisons are literal equalities, including all fields of
Earlier and the complete message (state, coefficients, call, action and
work). The only key alignment is at the fifth submitted request. -/
theorem computed (space : 192 ≤ m+10) (eight : v.tops.length = 8)
    (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete r w dig)
    (join : Joined m bound (DenseBatchPosting.config jobs v e inlineCap concrete) sel t rep)
    (same : root rep = key (DenseSavedCall.spec jobs r) w) :
    let b := DenseBatchPosting.config jobs v e inlineCap concrete
    let img := image jobs concrete
    let z := delivered m bound b sel concrete
    let hs := z.value.history
    let q := DenseSqueeze.packet concrete w dig
    let out := DenseNextCommit.run m jobs pol v e concrete
    beforeOutside b (freeze hs) = some (DenseBatchPosting.messages b concrete r) ∧
      readFour b (freeze hs) = some (projected b concrete r) ∧
      recover jobs img b hs = some (DenseSixthBinding.retained m jobs pol v e) ∧
      message jobs img b hs = out.value ∧
      generate jobs img b hs = out.value.map Message.coeffs ∧
      (⟨(latest hs).toArray⟩ : Seed) = q.fresh ∧
      z.value.cursor = ⟨t+2,5,.idle⟩ ∧ z.value.live = true ∧
      z.log = (joinedRun m bound b sel concrete).log ++ DenseLinks.reads concrete (root rep) 32 := by
  intro b img z hs q out
  have hdr : Header b concrete := ⟨rfl,DenseGkrPosted.lead_size jobs v concrete eight⟩
  obtain ⟨four,seen,old⟩ := at_join (sel := sel) (bound := bound)
    hdr (returns win inlineCap) space join.cur
  obtain ⟨frozen,blocks,fresh,cur,live,log⟩ := draw join win same four
  change freeze hs = freeze (joinedRun m bound b sel concrete).value.history at frozen
  have read : readFour b (freeze hs) = some (projected b concrete r) := by
    rw [frozen]
    exact seen
  have kept : recover jobs img b hs = some (DenseSixthBinding.retained m jobs pol v e) := by
    have cmp : (projected b concrete r).pack b.job (opening jobs img q.raw) =
        DenseSixthBinding.retained m jobs pol v e := comparison m eight win inlineCap
    change raw hs = some q.raw at blocks
    simp only [recover,read,blocks,Bind.bind,Option.bind_some,pure,cmp]
  have full : message jobs img b hs = out.value := by
    have issued : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value =
        some q := (DenseIssuedRun.returned win).1
    rw [message,kept,Option.bind_some,DenseSixthBinding.retained]
    rw [message_eq _ _ _ _ q issued blocks fresh]
    unfold out
    rw [DenseNextCommit.run]
    rfl
  refine ⟨?_,read,kept,full,?_,fresh,cur,live,log⟩
  · rw [frozen]
    exact old
  · rw [coefficients,full]

/-! Total journal. Stop and rejection keep their actual frame. A pure
publication following the draw consumes no extra work or ordinary read. -/

def publish (jobs : Masks.Jobs) (img : DenseDepot.Image) (b : Setup)
    (x y : Frame) : Option Message :=
  if DenseFifthDelivery.joined x then
    match y.cursor.mode with
    | .idle =>
      if y.live && y.cursor.sid == 5 then message jobs img b y.history else none
    | _ => none
  else none

def mixed (m bound : Nat) (jobs : Masks.Jobs) (img : DenseDepot.Image)
    (b : Setup) (sel : Selector) : Call (Frame × Option Message) :=
  nextCall (joinedRun m bound b sel) fun x =>
    nextCall (DenseFifthDelivery.resume m 31 x) fun y =>
      DenseJournal.fixed (y,publish jobs img b x y)

/-- The entry is compared as a whole. The control and worker records
survive even when publication returns none. -/
theorem mixed_entry (m bound : Nat) (jobs : Masks.Jobs) (img : DenseDepot.Image)
    (b : Setup) (sel : Selector) (H : Oracle) :
    let x := joinedRun m bound b sel H
    let z := delivered m bound b sel H
    mixed m bound jobs img b sel H = ⟨(z.value,publish jobs img b x.value z.value),z.log⟩ := by
  simp only [mixed,joinedRun,delivered,DenseFifthDelivery.run,nextCall,DenseJournal.fixed,List.append_nil]

theorem mixed_checked (m bound : Nat) (jobs : Masks.Jobs) (img : DenseDepot.Image)
    (b : Setup) (sel : Selector) :
    DenseJournal.Checked m (mixed m bound jobs img b sel) := by
  unfold mixed joinedRun
  apply DenseJournal.compose (DenseMix.checked ..)
  intro x
  refine DenseJournal.compose ?_ (fun _ => DenseJournal.constant ..)
  rw [DenseFifthDelivery.resume]
  split
  · apply DenseJournal.compose (DenseMix.admitted _ _)
    intro y
    rw [DenseFifthDelivery.finish]
    split
    · exact DenseJournal.compose (DenseMix.admitted _ _) (fun _ => DenseMix.checked _ _ _)
    · exact DenseJournal.constant _ _
  · exact DenseJournal.constant _ _

theorem stopped (jobs : Masks.Jobs) (img : DenseDepot.Image)
    (stop : DenseFifthDelivery.joined (joinedRun m bound b sel H).value = false) :
    let x := joinedRun m bound b sel H
    mixed m bound jobs img b sel H = ⟨(x.value,none),x.log⟩ := by
  have eq : delivered m bound b sel H = joinedRun m bound b sel H :=
    DenseFifthDelivery.stopped (DenseBatchPosting.route m b sel).policy bound 31 H stop
  simp only [mixed_entry,eq,publish,stop,Bool.false_eq_true,↓reduceIte]

theorem rejected (jobs : Masks.Jobs) (img : DenseDepot.Image)
    (cur : (joinedRun m bound b sel H).value.cursor = ⟨t,4,.verify rep⟩)
    (live : (joinedRun m bound b sel H).value.live = true) (bits : rep.cfg.bits = 21)
    (miss : HashRead.passes (H (root rep) 0) rep.cfg.bits = false) :
    let x := joinedRun m bound b sel H
    let y := DenseFifthDelivery.received x.value t rep (H (root rep))
    mixed m bound jobs img b sel H =
      ⟨(y,none),x.log ++ [.full (root rep) (H (root rep))]⟩ ∧
      y.cursor.mode = .rejected := by
  intro x y
  obtain ⟨step,bad⟩ := DenseFifthDelivery.rejected m 31 H cur live bits miss
  have eq : delivered m bound b sel H = ⟨y,x.log ++ [.full (root rep) (H (root rep))]⟩ := by
    simp only [delivered,DenseFifthDelivery.run,nextCall]
    unfold joinedRun at step
    rw [step]
    rfl
  have no : publish jobs img b x.value y = none := by
    change y.cursor.mode = .rejected at bad
    rw [publish,ite_eq_left (DenseFifthDelivery.entered cur live bits),bad]
  refine ⟨?_,bad⟩
  rw [mixed_entry,eq]
  change (⟨(y,publish jobs img b x.value y),_⟩ : DenseJournal.Entry (Frame × Option Message)) = _
  rw [no]

/-- Fixed inputs and a public scheduling function. The image and header
are each produced once. Use the ordinary, fully logged cap path here. -/
def run (m bound : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) (sel : Selector) :=
  nextCall (DenseDepot.build (leaves jobs)) fun img =>
    let src := DenseBaseCall.input v img
    nextCall (DenseJournal.read (DenseLookup.header src e)) fun seed =>
      mixed m bound jobs img ⟨jobs 6,src,e,seed,false⟩ sel

theorem checked (m bound : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) (sel : Selector)
    (room : v.tops.length + e.length + 128 ≤ m+10) :
    DenseJournal.Checked m (run m bound jobs v e sel) := by
  unfold run
  apply DenseJournal.compose (DenseDepot.checked (m := m) (f := leaves jobs)
    (DenseGather.width (DenseSerialFFT.columns jobs)) (by omega))
  intro img
  refine DenseJournal.compose (DenseJournal.ordinary ?_) (fun _ => mixed_checked ..)
  simp only [DenseLookup.header,DenseBaseCall.input,List.length_append,List.length_take]
  omega

theorem population (m bound : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) (sel : Selector)
    (room : v.tops.length + e.length + 128 ≤ m+10) :
    (∑ path ∈ DenseJournal.paths m (run m bound jobs v e sel), DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (checked m bound jobs v e sel room)

theorem ordered (m bound : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (sel : Selector) (H : Oracle) :
    let b := DenseBatchPosting.config jobs v e false H
    let k := DenseLookup.header b.v e
    let x := joinedRun m bound b sel H
    let z := delivered m bound b sel H
    run m bound jobs v e sel H =
      ⟨(z.value,publish jobs (image jobs H) b x.value z.value),
        (DenseDepot.build (leaves jobs) H).log ++ (.full k (H k) :: z.log)⟩ := by
  intro b k x z
  let u := mixed m bound jobs (image jobs H) b sel H
  change (⟨u.value,(DenseDepot.build (leaves jobs) H).log ++
    (.full k (H k) :: u.log)⟩ : DenseJournal.Entry (Frame × Option Message)) = _
  unfold u
  rw [mixed_entry]

/-- The complete ledger before the digest, followed by the actual
resumption. This also covers missing joins and rejected digests. -/
theorem ledger (m bound : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (sel : Selector) (H : Oracle) :
    let x := DenseBatchPosting.publicWith bound m jobs v e sel H
    (run m bound jobs v e sel H).log =
      x.log ++ (DenseFifthDelivery.resume m 31 x.value H).log := by
  dsimp only
  rw [ordered,DenseBatchPosting.ordered]
  simp only [delivered,DenseFifthDelivery.run,nextCall,List.append_assoc,
    List.cons_append]

/-- Negative outcomes of the comparison call retain their own bill.
Schedules can have different logs, even when both return a winner. -/
theorem unissued (m : Nat) (jobs : Masks.Jobs) (pol : DenseContest.Policy)
    (v : View) (e : Words) (H : Oracle)
    (miss : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e H).value = none ∨
      (DenseIssuedRun.run jobs pol v e H).value.payload = none) :
    DenseNextCommit.run m jobs pol v e H = ⟨none,(DenseIssuedRun.run jobs pol v e H).log⟩ := by
  have halt := DenseNextCommit.stops (jobs 6) (DenseGkrPosted.publicRun m jobs v e H).value
    (DenseIssuedRun.run jobs pol v e H).value miss
  simp only [DenseNextCommit.run,DenseNextCommit.publish,DenseNextCommit.paired,
    nextCall,DenseJournal.fixed,halt,List.append_nil]

/-! Matching the generated fifth request. A successful contest must
have followed legal worker steps up to its join. Apply the minimum
invariant to those very steps. Only the minimum transfers between
schedules, never a list of probes, tickets, or exposure counts. -/

theorem joined_nonce {ss : List DenseDriver.Signal}
    (ok : DenseHarvest.finish (.join n :: ss) = some (w,dig)) : n = w := by
  cases ss with
  | nil => contradiction
  | cons x xs =>
    cases x <;> try contradiction
    cases xs with
    | nil => contradiction
    | cons y ys =>
      cases y <;> try contradiction
      cases ys with
      | nil => exact congrArg Prod.fst (Option.some.inj ok)
      | cons => contradiction

theorem live_minimum {sid fuel : Nat} {ctl : DenseDriver.Controller}
    {seen : List DenseDriver.Signal} {pool : DenseWorkers.Pool} {es : DensePrior.Log}
    (multi : 16 < c.bits) (safe : DenseLocks.Safe c t pool)
    (inv : DenseMinimum.Invariant H c es pool)
    (ok : DenseHarvest.answer (DenseDriver.run H ctl fuel ⟨t,sid,.live c pool⟩ seen) =
      some (w,dig))
    (incl : ∀ x ∈ (DenseDriver.run H ctl fuel ⟨t,sid,.live c pool⟩ seen).reads, x ∈ es) :
    DenseMinimum.ResultOK H c es w := by
  induction fuel generalizing t seen pool with
  | zero => contradiction
  | succ fuel ih =>
    cases turn : ctl seen with
    | none => simp [DenseDriver.run,turn,DenseHarvest.answer,DenseHarvest.finish] at ok
    | some cmd =>
      cases cmd <;> simp only [DenseDriver.run,turn,DenseDriver.next] at ok incl
      all_goals try contradiction
      case worker cmd =>
        cases dispatch : DenseDispatch.dispatch c sid t pool cmd with
        | none => rw [dispatch] at ok; contradiction
        | some plan =>
          simp only [dispatch,Option.map_some,DenseHarvest.answer,DenseDriver.prepend,
            DenseDriver.worker_step,DenseDriver.change,DenseHarvest.finish] at ok incl
          have next := DenseMinimum.advance multi safe inv dispatch
            (fun x mem => incl x (List.mem_append_left _ mem))
          exact ih (DenseLocks.advance H safe dispatch) next ok
            (fun x mem => incl x (List.mem_append_right _ mem))
      case join =>
        by_cases done : DenseDriver.close c pool = true
        · simp only [guard,done,↓reduceIte,pure,Bind.bind,Option.bind_some,DenseDriver.prepend,
            DenseDriver.Node.run,DenseHarvest.answer] at ok
          have eq := joined_nonce (n := pool.best) ok
          rw [← eq]
          exact DenseMinimum.ending multi safe inv done
        · simp only [guard,done,Bind.bind] at ok
          contradiction

theorem contest_minimum (multi : 16 < c.bits) (bits : c.bits ≤ 32)
    (win : DenseHarvest.answer (DenseContest.search c pol H).value = some (w,dig)) :
    DenseMinimum.ResultOK H c (DenseContest.search c pol H).log w := by
  simp only [DenseContest.search,DenseContest.start,DenseDriver.run,DenseContest.force,
    DenseDriver.next,guard,bits,↓reduceIte,pure,Bind.bind,Option.bind_some,DenseDriver.prepend,
    DenseDriver.Node.run,DenseDriver.Node.see,List.nil_append,DenseHarvest.answer,
    DenseHarvest.finish] at win ⊢
  exact live_minimum multi (DenseLocks.start c (pol.tick+1))
    (DenseMinimum.initial H c _) win (fun _ mem => mem)

/-- Reach the actual join under the existing fixed budget, including
the sentinel case. The verified minimum aligns the fifth nonce without
requiring the contest controller to use the mixed schedule. -/
theorem alignment (space : 192 ≤ m+10) (eight : v.tops.length = 8)
    (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete r w dig) (inlineCap : Bool) (sel : Selector) :
    let b := DenseBatchPosting.config jobs v e inlineCap concrete
    let c := DenseSavedCall.spec jobs r
    let y := joinedRun m DenseBatchPosting.budget b sel concrete
    ∃ t rep, Joined m DenseBatchPosting.budget b sel t rep ∧
      rep.cfg = c ∧ rep.best = w ∧ root rep = key c w ∧
      ∃ es, y.log = DenseBatchPosting.log b concrete r ++ es ∧
        DenseMinimum.ResultOK concrete c es w ∧
        DenseBill.Account concrete c rep.counts es := by
  intro b c y
  have hdr : Header b concrete := ⟨rfl,DenseGkrPosted.lead_size jobs v concrete eight⟩
  have h : Returns b concrete r := returns win inlineCap
  obtain ⟨f,ks,path⟩ := DenseBatchPosting.arrive hdr h space (fun _ => rfl)
  obtain ⟨ns,os,es,i,pool,_,ran,account,minimum⟩ := DenseBatchPosting.handoff path h sel
  have size : (output b concrete r).2.words.size = 8 :=
    GkrReads.chain_size r.b (DenseBatchPosting.value b r)
  have cfg : DenseParallelFifth.spec (output b concrete r).2 = c := by
    rw [DenseParallelFifth.spec,DenseBatchPosting.normalized _ size]
    rfl
  rw [cfg] at ran account minimum
  have cmp := contest_minimum (c := c) (show 16 < 21 by decide) (show 21 ≤ 32 by decide)
    win.query
  have best : pool.best = w := DenseMinimum.unique minimum cmp
  let rep := DenseDriver.summary c pool
  have eq : y = ⟨DenseParallelFifth.closed c (DenseParallelFifth.opening f c) ns os i pool,
      DenseBatchPosting.log b concrete r ++ es⟩ := ran
  have ready : Joined m DenseBatchPosting.budget b sel (i+1) rep :=
    ⟨congrArg (fun a : DenseJournal.Entry Frame => a.value.cursor) eq,
     congrArg (fun a : DenseJournal.Entry Frame => a.value.live) eq,rfl⟩
  refine ⟨i+1,rep,ready,rfl,best,?_,es,?_,?_,account⟩
  · change key c pool.best = _
    rw [best]
  · rw [eq]
  · rw [← best]
    exact minimum

/-- A different fuel cutoff that has already reached this join sees
the very same frame and log. -/
theorem locked (p : DenseMix.Policy m) (H : Oracle) (f : Frame) (i n : Nat)
    (hit : DenseMix.atJoin (DenseMix.run p i f H).value.cursor = true) :
    DenseMix.run p (n+i) f H = DenseMix.run p i f H := by
  induction i generalizing f with
  | zero =>
    rw [DenseMix.run] at hit
    rw [Nat.add_zero,DenseMixStop.stopped p n f hit H,DenseMix.run,DenseJournal.fixed]
  | succ i ih =>
    rw [Nat.add_succ]
    cases go : DenseMix.proceed f with
    | false => simp only [DenseMix.run,go,Bool.false_eq_true,↓reduceIte]
    | true =>
      rw [DenseMixedRetry.next_frame p f H i go] at hit
      rw [DenseMixedRetry.next_frame p f H (n+i) go,DenseMixedRetry.next_frame p f H i go]
      exact congrArg (DenseMixedRetry.pay (DenseMix.advance f (p f.history) H).log)
        (ih (DenseMix.advance f (p f.history) H).value hit)

theorem same_join {n t' : Nat} {rep' : DenseDriver.Report}
    (x : Joined m bound b sel t rep) (y : Joined m n b sel t' rep') :
    joinedRun m bound b sel concrete = joinedRun m n b sel concrete ∧ rep = rep' := by
  have a : DenseMix.atJoin (joinedRun m bound b sel concrete).value.cursor = true := by
    rw [x.cur]; rfl
  have z : DenseMix.atJoin (joinedRun m n b sel concrete).value.cursor = true := by
    rw [y.cur]; rfl
  have u := locked (DenseBatchPosting.route m b sel).policy concrete DenseMix.boot bound n a
  have v := locked (DenseBatchPosting.route m b sel).policy concrete DenseMix.boot n bound z
  rw [Nat.add_comm n bound] at u
  have eq : joinedRun m bound b sel concrete = joinedRun m n b sel concrete :=
    u.symm.trans v
  have cur := x.cur.symm.trans
    ((congrArg (fun a : DenseJournal.Entry Frame => a.value.cursor) eq).trans y.cur)
  exact ⟨eq,DenseDriver.Mode.verify.inj (congrArg DenseDriver.Cursor.mode cur)⟩

theorem aligned (space : 192 ≤ m+10) (eight : v.tops.length = 8)
    (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete r w dig)
    (join : Joined m bound (DenseBatchPosting.config jobs v e inlineCap concrete) sel t rep) :
    rep.cfg = DenseSavedCall.spec jobs r ∧ rep.best = w ∧
      root rep = key (DenseSavedCall.spec jobs r) w := by
  obtain ⟨_,_,ready,cfg,best,same,_⟩ := alignment space eight win inlineCap sel
  rw [(same_join join ready).2]
  exact ⟨cfg,best,same⟩

open Syscoin.BabyBear6.E39610A6

theorem sixth_spec (hs : List Notice) (data : Words) (fresh : Seed)
    (eq : (⟨(latest hs).toArray⟩ : Seed) = fresh) :
    DenseFifthDelivery.sixthSpec (latest hs) data = ⟨Blake.hashes.chain fresh data,19⟩ := by
  dsimp only [DenseFifthDelivery.sixthSpec]
  rw [eq,DenseBatchPosting.normalized _ (GkrReads.chain_size fresh data)]

/-- The sender's message has already been fixed at the instant of
launch. The work specification is compared as a whole, including its
seed array. No probe of this job belongs to the launch. -/
structure Emitted (m bound : Nat) (jobs : Masks.Jobs) (pol : DenseContest.Policy)
    (v : View) (e : Words) (inlineCap : Bool) (sel : Selector)
    (t w : Nat) (dig : Seed) (msg : Message) : Prop where
  issued : (DenseNextCommit.run m jobs pol v e concrete).value = some msg
  retained :
    let b := DenseBatchPosting.config jobs v e inlineCap concrete
    recover jobs (image jobs concrete) b (delivered m bound b sel concrete).value.history =
      some (DenseSixthBinding.retained m jobs pol v e)
  full :
    let b := DenseBatchPosting.config jobs v e inlineCap concrete
    message jobs (image jobs concrete) b (delivered m bound b sel concrete).value.history =
      some msg
  words :
    let b := DenseBatchPosting.config jobs v e inlineCap concrete
    generate jobs (image jobs concrete) b (delivered m bound b sel concrete).value.history =
      some msg.coeffs
  mixedResult :
    let b := DenseBatchPosting.config jobs v e inlineCap concrete
    let z := delivered m bound b sel concrete
    mixed m bound jobs (image jobs concrete) b sel concrete = ⟨(z.value,some msg),z.log⟩
  work : msg.work = ⟨Blake.hashes.chain (DenseSqueeze.packet concrete w dig).fresh msg.coeffs,19⟩
  entries : msg.current.entries.length = 329
  length : msg.coeffs.length = 18
  valid : msg.coeffs.all canonical = true
  instruction :
    let b := DenseBatchPosting.config jobs v e inlineCap concrete
    let make := generate jobs (image jobs concrete) b
    DenseFifthDelivery.sixth m make (delivered m bound b sel concrete).value.history =
      .worker (.launch msg.work)
  launch :
    let b := DenseBatchPosting.config jobs v e inlineCap concrete
    let make := generate jobs (image jobs concrete) b
    let z := delivered m bound b sel concrete
    DenseFifthDelivery.toSix (DenseBatchPosting.route m b sel).policy bound make concrete =
      ⟨DenseFifthDelivery.launched z.value (t+2) msg.work,z.log⟩

theorem precommit (space : 192 ≤ m+10) (top : Masks.TopOK v.tops = true)
    (eight : v.tops.length = 8)
    (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete r w dig)
    (join : Joined m bound (DenseBatchPosting.config jobs v e inlineCap concrete) sel t rep) :
    ∃ msg, Emitted m bound jobs pol v e inlineCap sel t w dig msg := by
  let b := DenseBatchPosting.config jobs v e inlineCap concrete
  let img := image jobs concrete
  let x := joinedRun m bound b sel concrete
  let z := delivered m bound b sel concrete
  let hs := z.value.history
  let q := DenseSqueeze.packet concrete w dig
  let make := generate jobs img b
  have same := (aligned space eight win join).2.2
  obtain ⟨_,_,retained,full,words,fresh,cur,live,_⟩ := computed space eight win join same
  have issued : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value =
      some q := (DenseIssuedRun.returned win).1
  obtain ⟨_,_,_,_,_,msg,_,_,ran,_,seed,_,dim,ready⟩ :=
    DenseNextCommit.issued m top eight issued
  have work : msg.work = ⟨Blake.hashes.chain q.fresh msg.coeffs,19⟩ := by
    rw [ready.1,← seed]
    rfl
  have entries : msg.current.entries.length = 329 := by
    rw [ready.1]
    exact dim
  have len : msg.coeffs.length = 18 := ready.2.1
  have valid : msg.coeffs.all canonical = true := ready.2.2.1
  have sent : message jobs img b hs = some msg := full.trans ran
  have made : make hs = some msg.coeffs := words.trans (congrArg (Option.map Message.coeffs) ran)
  have published : publish jobs img b x.value z.value = some msg := by
    have yes : DenseFifthDelivery.joined x.value = true :=
      DenseFifthDelivery.entered join.cur join.live join.bits
    change z.value.cursor = ⟨t+2,5,.idle⟩ at cur
    change z.value.live = true at live
    simp only [publish,yes,cur,live,beq_self_eq_true,Bool.and_self,↓reduceIte]
    exact sent
  have issue : DenseFifthDelivery.sixth m make hs = .worker (.launch msg.work) := by
    have spec := sixth_spec hs msg.coeffs q.fresh fresh
    simp only [DenseFifthDelivery.sixth,made,len,beq_self_eq_true,valid,Bool.and_self,
      ↓reduceIte,spec,work]
  have bits : msg.work.bits = 19 := by rw [work]
  have step := DenseFifthDelivery.sixth_step m make concrete z.value (t+2) msg.work
    bits cur live issue
  refine ⟨msg,ran,retained,sent,made,?_,work,entries,len,valid,issue,?_⟩
  · change mixed m bound jobs img b sel concrete = ⟨(z.value,some msg),z.log⟩
    rw [mixed_entry,published]
  · change (⟨(DenseFifthDelivery.openSix m make z.value concrete).value,
      z.log ++ (DenseFifthDelivery.openSix m make z.value concrete).log⟩ : DenseJournal.Entry Frame) = _
    rw [step]
    simp only [List.append_nil]
    rfl

/-- End-to-end generated direction. The original batch budget suffices.
No physical receipt, fifth-key equality, prior value, opening, or later
reader is a premise. The outside bill already includes the header and
all cap visits. The next segment is the mixed worker's own probe list. -/
theorem generatedAt (space : 192 ≤ m+10) (top : Masks.TopOK v.tops = true)
    (eight : v.tops.length = 8)
    (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete r w dig)
    (exactBudget : bound = DenseBatchPosting.budget) (sel : Selector) :
    let b := DenseBatchPosting.config jobs v e false concrete
    let z := delivered m bound b sel concrete
    let p := run m bound jobs v e sel concrete
    let c := DenseSavedCall.spec jobs r
    ∃ t rep msg es, Joined m bound b sel t rep ∧
      rep.cfg = c ∧ rep.best = w ∧
      Emitted m bound jobs pol v e false sel t w dig msg ∧
      p.value = (z.value,some msg) ∧
      p.value.2 = (DenseNextCommit.run m jobs pol v e concrete).value ∧
      generate jobs (image jobs concrete) b p.value.1.history = some msg.coeffs ∧
      DenseMinimum.ResultOK concrete c es w ∧ DenseBill.Account concrete c rep.counts es ∧
      p.log = (DenseDepot.build (leaves jobs) concrete).log ++
        ((DenseOutside.run b.job b.v b.e concrete).log ++
          (es ++ DenseLinks.reads concrete (key c w) 32)) := by
  intro b z p c
  have reached := alignment space eight win false sel
  rw [← exactBudget] at reached
  obtain ⟨t,rep,join,cfg,best,same,es,prefixLog,minimum,account⟩ := reached
  obtain ⟨msg,proof⟩ := precommit space top eight win join
  let x := joinedRun m bound b sel concrete
  let img := image jobs concrete
  have mixedEq : mixed m bound jobs img b sel concrete =
      ⟨(z.value,some msg),z.log⟩ := proof.mixedResult
  rw [mixed_entry] at mixedEq
  have publication : publish jobs img b x.value z.value = some msg :=
    congrArg (fun a : DenseJournal.Entry (Frame × Option Message) => a.value.2) mixedEq
  have eq : p = ⟨(z.value,some msg),(DenseDepot.build (leaves jobs) concrete).log ++
      (.full (DenseLookup.header b.v e) (concrete (DenseLookup.header b.v e)) :: z.log)⟩ := by
    unfold p
    rw [ordered,publication]
  have hdr : Header b concrete := ⟨rfl,DenseGkrPosted.lead_size jobs v concrete eight⟩
  have previous := DenseBatchPosting.generated_bill hdr (returns win false) rfl
  obtain ⟨_,_,_,_,_,_,_,_,paid⟩ := computed space eight win join same
  have log : z.log = x.log ++ DenseLinks.reads concrete (root rep) 32 := paid
  change x.log = DenseBatchPosting.log b concrete r ++ es at prefixLog
  have issued : p.value = (z.value,some msg) :=
    congrArg (fun a : DenseJournal.Entry (Frame × Option Message) => a.value) eq
  refine ⟨t,rep,msg,es,join,cfg,best,proof,issued,?_,?_,minimum,account,?_⟩
  · rw [issued,proof.issued]
  · rw [issued]
    exact proof.words
  · have earlier : (DenseOutside.run b.job b.v b.e concrete).log =
        .full (DenseLookup.header b.v e) (concrete (DenseLookup.header b.v e)) ::
          DenseBatchPosting.log b concrete r := previous
    have rootEq : root rep = key c w := same
    rw [eq,earlier]
    simp only [log,prefixLog,rootEq,List.cons_append,List.append_assoc]

theorem generated (space : 192 ≤ m+10) (top : Masks.TopOK v.tops = true)
    (eight : v.tops.length = 8)
    (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete r w dig) (sel : Selector) :
    let b := DenseBatchPosting.config jobs v e false concrete
    let z := delivered m DenseBatchPosting.budget b sel concrete
    let p := run m DenseBatchPosting.budget jobs v e sel concrete
    let c := DenseSavedCall.spec jobs r
    ∃ t rep msg es, Joined m DenseBatchPosting.budget b sel t rep ∧
      rep.cfg = c ∧ rep.best = w ∧
      Emitted m DenseBatchPosting.budget jobs pol v e false sel t w dig msg ∧
      p.value = (z.value,some msg) ∧
      p.value.2 = (DenseNextCommit.run m jobs pol v e concrete).value ∧
      generate jobs (image jobs concrete) b p.value.1.history = some msg.coeffs ∧
      DenseMinimum.ResultOK concrete c es w ∧ DenseBill.Account concrete c rep.counts es ∧
      p.log = (DenseDepot.build (leaves jobs) concrete).log ++
        ((DenseOutside.run b.job b.v b.e concrete).log ++
          (es ++ DenseLinks.reads concrete (key c w) 32)) := by
  exact generatedAt space top eight win rfl sel

variable {xs : List DenseMixTrace.Row} {js : List DenseWorkers.Job} {j : DenseWorkers.Job}
variable {ops : List Op} {os : List Observation}

/-- Physical adapter for either cap mode. A Delivery is still evidence
to be supplied for this schedule. Here all earlier fields, the root
alignment and the launch follow without a later WHIR replay. -/
theorem physical (space : 192 ≤ m+10) (top : Masks.TopOK v.tops = true)
    (eight : v.tops.length = 8)
    (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete r w dig)
    (delivery : DenseFifthDelivery.Delivery
      (DenseBatchPosting.route m (DenseBatchPosting.config jobs v e inlineCap concrete) sel) xs js j ops bound os) :
    let b := DenseBatchPosting.config jobs v e inlineCap concrete
    let make := generate jobs (image jobs concrete) b
    let z := DenseFifthDelivery.toSix (DenseBatchPosting.route m b sel).policy bound make concrete
    let front := xs ++ DenseParallelFifth.fifthRows ops
    let stream := DenseFifthDelivery.recordRows front j concrete 31
    let clock := DenseFifthDelivery.clock xs ops
    ∃ msg, Emitted m bound jobs pol v e inlineCap sel clock w dig msg ∧
      root (DenseControl.report j) = key (DenseSavedCall.spec jobs r) w ∧
      z.log = stream.flatMap (DenseMixTrace.bill js) ∧
      z.value.records = stream.flatMap DenseMixTrace.events ++ [.start 5] ∧
      (∃ rest, os = z.value.records ++ rest) ∧
      DenseDrawOrder.stamp 0 stream = DenseDrawOrder.stamp 0 front ++
        (DenseLinks.links concrete (root (DenseControl.report j)) 31).map
          (fun k => (clock+2,k)) := by
  intro b make z front stream clock
  have join : Joined m bound b sel clock (DenseControl.report j) :=
    ⟨delivery.cursor,delivery.live,delivery.bits⟩
  obtain ⟨msg,proof⟩ := precommit space top eight win join
  have keyEq := (aligned space eight win join).2.2
  let y := delivered m bound b sel concrete
  have step : z = ⟨DenseFifthDelivery.launched y.value (clock+2) msg.work,y.log⟩ :=
    proof.launch
  obtain ⟨bill,events,stamps⟩ := DenseFifthDelivery.ordered delivery 31
  obtain ⟨_,_,_,⟨rest,boundary⟩,_⟩ := DenseFifthDelivery.completed delivery 31
  refine ⟨msg,proof,keyEq,?_,?_,⟨rest,?_⟩,stamps⟩
  · rw [step]
    exact bill
  · rw [step]
    exact congrArg (fun records => records ++ [Observation.start 5]) events
  · rw [step]
    change os = (y.value.records ++ [.start 5]) ++ rest
    rw [List.append_assoc]
    exact boundary

#print axioms tail_notices
#print axioms pair_step
#print axioms pair_prefix
#print axioms read_job
#print axioms stable
#print axioms frozen_report
#print axioms cap_trace
#print axioms at_report
#print axioms arrival
#print axioms tracks
#print axioms agree
#print axioms after_push
#print axioms after_draw
#print axioms at_join
#print axioms returns
#print axioms issued_words
#print axioms issued_masks
#print axioms chronology
#print axioms payload
#print axioms wire
#print axioms comparison
#print axioms coefficients
#print axioms message_eq
#print axioms draw
#print axioms computed
#print axioms mixed_entry
#print axioms mixed_checked
#print axioms stopped
#print axioms rejected
#print axioms checked
#print axioms population
#print axioms ordered
#print axioms ledger
#print axioms unissued
#print axioms joined_nonce
#print axioms live_minimum
#print axioms contest_minimum
#print axioms alignment
#print axioms locked
#print axioms same_join
#print axioms aligned
#print axioms sixth_spec
#print axioms precommit
#print axioms generatedAt
#print axioms generated
#print axioms physical

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRetainedPrior
end
