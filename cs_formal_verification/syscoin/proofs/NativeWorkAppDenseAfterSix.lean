import NativeWorkAppDensePriorSource
import NativeWorkAppDenseFoldSeries
import NativeWorkAppDenseFoldResidual
import NativeWorkAppDensePriorReadback
import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDenseEvalPairs
import NativeWorkAppDenseNextCommit
import NativeWorkAppDenseCorrespond
import NativeWorkAppDenseCaller
import NativeWorkAppDenseInsertion
import NativeWorkAppDenseFrameIndex
import NativeWorkAppDenseWinners
import NativeWorkAppDenseGates
import NativeWorkAppDenseWhir
import NativeWorkAppDenseContinuation
import NativeWorkAppDenseQuadratic
import NativeWorkAppDenseParabola
import NativeWorkAppDenseMobius
import NativeWorkAppDenseFive
import NativeWorkConcreteActions

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAfterSix

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf)
open Blocks.Concrete CPU.Bridge.Sequence
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open Syscoin.BabyBear6.E39610A6
open DenseDispatch (concrete input key low high)
open DenseWorkers (Job)
open Observed (Observation)
open DensePriorReadback (capture Received)
open DenseRegisteredPrior (Checked Occurrence)
open DenseWhir (Fold)
open DenseReceived (Session Verified)
open DenseContinuation (Correct push arrive)
open DenseProposal (packet)
open DenseNextCommit (clean column candidate)
open DenseBatch (gamma)
open DenseVectors (Col)
open Ext (Elem)

attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
  DenseWhir.ordered DenseWhir.front DenseWhir.update DenseWhir.replay DenseWhir.foldOne
  DenseWhir.commit DenseWhir.gate DenseWhir.field DenseSerialFFT.columns DenseDepot.build
  DenseWorkers.inputs DenseWorkers.advance DenseWorkers.done DenseDispatch.concrete
  DensePrefixOnly.recover DenseEvalPairs.produce DenseEvalPairs.forecast
  DensePriorSource.fromStripes DensePriorSource.rawExport DenseParabola.message
  DenseCaller.execute DenseContest.search DenseMixing.mix Host.Tower.decode

local notation "dec6" => Host.Tower.decode
abbrev Columns := Array (Array Masks.Stripe)

structure Machine where
  state : Fold
  table : Col

def Machine.words (m : Machine) := packet m.table m.state
def Machine.offer (m : Machine) := DenseNextCommit.announce m.table m.state
def Machine.spec (m : Machine) := DenseContinuation.work m.state m.words

inductive Trace where
  | done (m : Machine)
  | blocked (m : Machine)
  | halted (m : Machine) (r : DenseDriver.Result)
  | more (m : Machine) (r : DenseDriver.Result) (n : Nat) (d : Seed) (tail : Trace)

def Trace.tape : Trace → Words
  | .done _ | .blocked _ => []
  | .halted m _ => m.words
  | .more m _ n _ tail => m.words ++ low n :: high n :: tail.tape

def Trace.output : Trace → Option Machine
  | .done m => some m
  | .blocked _ | .halted _ _ => none
  | .more _ _ _ _ tail => tail.output

variable {v : View} {e tape ref calls reads actions : Words}
variable {f g u : Fold} {s : Session} {jobs : Masks.Jobs} {js : List Job}
variable {x : ActionReadback.Data} {bs : ActionReadback.Bytes}
variable {os : List Observation} {stop : DenseWorkers.State}
variable {t : Col} {i : Nat} {j : Job} {d : Seed}

def postSeed (v : View) (e xs : Words) : Seed :=
  let k := DensePrefixRead.work (DensePrefixQuery.querySeed v e xs) xs 9452
  Blake.hashes.hash (List.ofFn (Gkr.draw Blake.hashes k 31).2)

def returned (v : View) (e wire : Words) : DenseNextCommit.Returned :=
  let xs := wire.take 9454
  let layer := DensePrefixOnly.recover v e xs
  let mix := gamma (DensePrefixFold.batch v e xs)
  let a := gamma (DensePrefixFold.foldKey v e xs)
  ⟨DenseNextCommit.initial layer mix a (DensePrefixRead.chunk xs 9296 18),a,
    DensePrefixRead.chunk xs 9316 128,List.ofFn (DensePrefixQuery.outside v e xs),
    DensePrefixRead.chunk xs 9446 6,DensePriorReadback.queryRaw v e xs,
    postSeed v e xs,wire.drop 9454⟩

def rebuild (job : Masks.Job) (v : View) (e wire : Words) : Machine :=
  let xs := wire.take 9454
  let mix := gamma (DensePrefixFold.batch v e xs)
  let a := gamma (DensePrefixFold.foldKey v e xs)
  ⟨(returned v e wire).resume,push (DenseMixing.mix job mix) a⟩

structure Initial where
  wire : Words
  pairs : ActionReadback.Bytes
  sixth : Words
  machine : Machine

def start (cols : Columns) (tops e : Words) (q : Nat) : Option Initial := do
  let (wire,pairs,cs) ← DensePriorSource.rawExport cols tops e q
  let v : View := ⟨tops,(wire.take 136).drop 8,[],[],[]⟩
  return ⟨wire,pairs,cs,rebuild ⟨[],0,cols⟩ v e wire⟩

theorem post_seed (h : Verified v e ref tape calls reads actions u s) :
    postSeed v e (tape.take 9454) = s.opening.y.seed := by
  dsimp only [postSeed]
  rw [DensePrefixCuts.seed v e tape (by decide : 9452 ≤ 9454),
    DensePrefixRead.restrict_work tape _ (i := 9452) (k := 9454) (by decide),
    ← (DensePrefixQuery.checked h).2.2.2,
    h.receipt.draw.reply]
  all_goals rfl

theorem headerless (job : Masks.Job) (v : View) (e wire : Words) :
    rebuild ⟨[],0,job.cols⟩ (DensePriorSource.shortView v) e wire =
      rebuild job v e wire := by
  have eq (lo hi : Word) (frame : Words) :
      DenseGkr.start (DensePriorSource.shortView v) e lo hi frame =
        DenseGkr.start v e lo hi frame := rfl
  have recover (xs : Words) :
      DensePrefixOnly.recover (DensePriorSource.shortView v) e xs =
        DensePrefixOnly.recover v e xs := by
    simp only [DensePrefixOnly.recover,eq]
  have mix (a : Elem) :
      DenseMixing.mix ⟨[],0,job.cols⟩ a = DenseMixing.mix job a := by
    unfold DenseMixing.mix
    rfl
  simp only [rebuild,returned,postSeed,DensePriorReadback.queryRaw,
    DensePrefixQuery.querySeed,DensePrefixQuery.outside,DensePrefixFold.foldKey,
    DensePrefixFold.preFold,DensePrefixFold.batch,recover,mix]

theorem claim_eq (h : Verified v e ref tape calls reads actions u s)
    (ok : Correct (column s jobs) s.post) :
    DenseWhir.endpoints (candidate s jobs).coeffs = s.post.claim := by
  have live : 0 < s.post.z.length := by rw [(DenseReceived.updated h).1]; decide
  have eq := (DenseContinuation.guards ok live).2.2
  rw [DenseNextCommit.candidate_eq h]
  change DenseWhir.endpoints (packet (column s jobs) s.post) = _
  have packed (a b : Elem) : Ext.packed (Ext.add a b).raw = Ext.add a b := by
    rw [Ext.add,Ext.packed_raw]
  have left : Ext.packed s.post.claim.raw = s.post.claim := by
    rw [h.receipt.result]
    exact packed _ _
  have right (cs : Words) :
      Ext.packed (DenseWhir.endpoints cs).raw = DenseWhir.endpoints cs := packed _ _
  simp only [Ext.equal,beq_iff_eq,List.ofFn_inj] at eq
  exact (right _).symm.trans ((congrArg Ext.packed eq.symm).trans left)

def aligned (f : Fold) (t : Col) : Machine := ⟨clean f,t⟩

theorem prior_basis (h : Verified v e ref tape calls reads actions u s) :
    DenseNextCommit.initial s.gkr.layer (gamma s.batchSeed) (gamma s.foldSeed) s.words =
      DenseNextCommit.basis s.next := by
  have one := h.fold
  obtain ⟨mid,dest,com,gate,_⟩ := h.draw.replay
  simp only [DenseWhir.foldOne,h.draw.shape,DenseWhir.quadratic,com,gate,
    Bind.bind,pure,Option.bind_some,Option.bind_eq_some_iff] at one
  obtain ⟨⟨st,q,r⟩,⟨_,_,_,_,last⟩,fin⟩ := one
  simp only [Option.some.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl,rfl⟩ := last
  rw [← (Prod.mk.inj (Option.some.inj fin)).1]
  simp only [DenseNextCommit.initial,DenseNextCommit.basis,← h.batch.point,h.draw.shape,
    List.headD_cons,List.tail_cons,h.batch.init.1,h.batch.init.2.1,List.map_nil,h.batch.weights]
  all_goals rfl

theorem payload (h : Verified v e ref tape calls reads actions u s) {wire : Words}
    (ordered : tape = wire ++ s.post.s.c.tape) (pos : wire.length = s.post.s.c.pos) :
    wire.drop 9454 = DenseWireShift.cut DenseBoundary.base s.opening := by
  have len : 9454 ≤ wire.length := by rw [pos,(DenseNextCommit.clock h).1.2.1]; omega
  have split := (DensePrefixQuery.checked h).2.1.symm.trans
    (DenseWireShift.bytes (DenseWireShift.base h.receipt)).2.1
  rw [ordered,List.drop_append_of_le_length len] at split
  exact List.append_cancel_right split

theorem rebuild_fields (h : Verified v e ref tape calls reads actions u s) {wire : Words}
    (cut : wire.take 9454 = tape.take 9454)
    (ordered : tape = wire ++ s.post.s.c.tape) (pos : wire.length = s.post.s.c.pos) :
    returned v e wire = DenseNextCommit.ofRead s.next (gamma s.foldSeed) s.opening := by
  obtain ⟨cap,outside,value,_⟩ := DensePrefixQuery.before h
  dsimp only [returned]
  rw [cut,payload h ordered pos,post_seed h,DenseEvalPairs.query_cut,
    ← (DensePriorReadback.cursor h).1,
    DensePrefixCuts.layer v e tape (by decide : 9294 ≤ 9454),
    DensePrefixProject.reconstruct h.front,
    DensePrefixCuts.previous v e tape (by decide : 9296 ≤ 9454),
    DensePrefixCuts.alpha v e tape (by decide : 9316 ≤ 9454),
    DensePrefixCuts.point v e tape (by decide : 9446 ≤ 9454),
    ← (DensePrefixFold.batch_at h).1,← (DensePrefixFold.folded h).2.1,
    DensePrefixRead.restrict_chunk tape (i := 9296) (k := 9454) (n := 18) (by decide),
    DensePrefixRead.restrict_chunk tape (i := 9316) (k := 9454) (n := 128) (by decide),
    DensePrefixRead.restrict_chunk tape (i := 9446) (k := 9454) (n := 6) (by decide),
    ← (DensePrefixFold.folded h).1,prior_basis h,← cap,← outside,← value]
  all_goals rfl

theorem rebuilt (h : Verified v e ref tape calls reads actions u s) {wire : Words}
    (jobs : Masks.Jobs) (cut : wire.take 9454 = tape.take 9454)
    (ordered : tape = wire ++ s.post.s.c.tape) (pos : wire.length = s.post.s.c.pos) :
    rebuild (jobs 6) v e wire = aligned s.post (column s jobs) := by
  dsimp only [rebuild]
  rw [rebuild_fields h cut ordered pos,DenseNextCommit.restored h,cut,
    DensePrefixCuts.previous v e tape (by decide : 9296 ≤ 9454),
    DensePrefixCuts.alpha v e tape (by decide : 9316 ≤ 9454),
    ← (DensePrefixFold.batch_at h).1,← (DensePrefixFold.folded h).2.1]
  all_goals rfl

structure Base (jobs : Masks.Jobs) (x : ActionReadback.Data) (s : Session)
    (q : Nat) (a : Initial) : Prop where
  nonce : DensePriorSource.fifth ((bytesOf x.events).take 620) = some q
  built : start (jobs 6).cols (App.parse x.owner).tops x.challenges q = some a
  ordered : x.proof = a.wire ++ s.post.s.c.tape
  position : a.wire.length = s.post.s.c.pos
  pairs : a.pairs = bytesOf (DensePriorReadback.evaluationFile (column s jobs) s.post)
  machine : a.machine = aligned s.post (column s jobs)
  sent : a.sixth = a.machine.words
  correct : Correct (column s jobs) s.post
  genuine : DenseBaseError.agree jobs s.opening
  outside : DenseFirstRound.outside s jobs = 0
  correction : DenseWireBase.actual s jobs = 0
  excluded : ¬ DenseKeptTransfer.clears s jobs

theorem base (checked : Checked (capture x bs) u s js os stop)
    (yes : DensePriorSource.review (jobs 6) x = some true)
    (tick : Nat) (policy : DenseCaller.Policy) :
    ∃ q a, Base jobs x s q a := by
  have read : Received x u s := checked.verified
  obtain ⟨q,wire,fifth,cut,raw⟩ :=
    DensePriorSource.raw_export (jobs := jobs) (x := x) (bs := bs) checked yes
  obtain ⟨four,loc⟩ := DensePriorSource.located checked
  have reports := DensePriorSource.first_reports checked loc
  have eq : q = DenseWinners.winner four.query := Option.some.inj (fifth.symm.trans reports.2)
  subst q
  have bound := (DensePriorSource.files (jobs := jobs) (x := x) (bs := bs)
    checked tick policy).symm.trans yes
  obtain ⟨view,splitTape,large⟩ :=
    DenseRegisteredPrior.source_fields checked.verified (Option.some.inj bound)
  have eight := (DenseGkrPosted.front_room checked.verified.front).1
  obtain ⟨_,hit⟩ := (DenseRegisteredPrior.issued_iff checked.top eight).mpr large
  obtain ⟨r,n,dig,data,z,_,del⟩ := DenseNextCommit.delivery checked.top eight hit
  have assoc := checked.verified
  rw [view] at assoc
  rw [splitTape] at assoc
  obtain ⟨batch,fold,_,same,tail⟩ := DenseNextCommit.transfer checked.top eight del assoc
  obtain ⟨auth,zero,_,corr,_,no⟩ := DenseNextCommit.no_loss checked.top eight del assoc
  have ok : Correct (column s jobs) s.post := by
    have right := DenseNextCommit.clean_correct del.arrived.2.2.2.2
    rw [← same] at right
    rw [column,batch,fold]
    exact right
  have decision := yes
  have rep : DensePriorSource.reports ((bytesOf x.events).take 620) = some four := reports.1
  rw [DensePriorSource.review,rep,Option.map_some] at decision
  obtain ⟨_,built,_⟩ := (DensePriorSource.decided (x := x) (d := four)
    (jobs 6)).mp (Option.some.inj decision)
  have minimal := DensePriorSource.minimal_wire (jobs := jobs) (c := capture x bs)
    (d := four) checked loc built tick policy
  have gen := raw
  simp only [DensePriorSource.rawExport,Bind.bind,Option.bind_eq_some_iff,pure,
    Option.some.injEq,Prod.mk.injEq] at gen
  obtain ⟨saved,fromSrc,first,_⟩ := gen
  subst saved
  have wireEq := Option.some.inj (fromSrc.symm.trans minimal)
  have pos : wire.length = s.post.s.c.pos := by
    have clock := congrArg (fun b : Fold => b.s.c.pos) same
    change s.post.s.c.pos = z.s.c.pos at clock
    rw [clock,del.arrived.1,wireEq]
  have ordered : x.proof = wire ++ s.post.s.c.tape := by
    rw [wireEq,tail]
    exact splitTape
  let a : Initial := ⟨wire,bytesOf (DensePriorReadback.evaluationFile (column s jobs) s.post),
    (candidate s jobs).coeffs,aligned s.post (column s jobs)⟩
  refine ⟨_,a,fifth,?_,ordered,pos,rfl,rfl,?_,ok,auth,zero,corr,no⟩
  · simp only [start,raw,Bind.bind,Option.bind_some,pure,DensePriorSource.wire_cap read cut]
    change some (Initial.mk wire _ _ (rebuild ⟨[],0,(jobs 6).cols⟩
      (DensePriorSource.shortView (App.parse x.owner)) x.challenges wire)) = some a
    rw [headerless (jobs 6) (App.parse x.owner) x.challenges wire,
      rebuilt read jobs cut ordered pos]
  · change (candidate s jobs).coeffs =
      (DenseNextCommit.announce (column s jobs) (clean s.post)).coeffs
    rw [DenseNextCommit.candidate_eq read,DenseNextCommit.clean_message]

theorem source_test (checked : Checked (capture x bs) u s js os stop)
    (jobs : Masks.Jobs) (tick : Nat) (policy : DenseCaller.Policy) :
    let v := App.parse x.owner
    let pol := DensePriorReadback.contest tick policy
    let wire := DenseKeptWire.wire jobs pol v x.challenges
    DensePriorSource.review (jobs 6) x = some false ↔
      v ≠ DenseFifthDelivery.baseView jobs v ∨ x.proof.take wire.length ≠ wire ∨
      wire.take 9454 ≠ x.proof.take 9454 := by
  intro v pol wire
  let a := capture x bs
  rw [DensePriorSource.files (jobs := jobs) (x := x) (bs := bs) checked tick policy,
    Option.some.injEq,Bool.eq_false_iff]
  change (¬ a.sourceOK jobs pol v = true) ↔ _
  dsimp only [DenseRegisteredPrior.Capture.sourceOK]
  rw [decide_eq_true_eq]
  change ¬ (v = DenseFifthDelivery.baseView jobs v ∧ x.proof.take wire.length = wire ∧
    wire.take 9454 = x.proof.take 9454) ↔ _
  tauto

open DenseWinners (winner)
open DenseEvalPairs (limbs powerPair mainPair)
open DenseDriver (Result)

def rows (t : Col) (a : Elem) (f : Fold) : Words :=
  limbs (mainPair (push t a) f.z.tail) ++
    ((f.entries.map DenseWhir.Term.base).map
      (powerPair (DenseMobius.folded t (f.z.tail.length+1) a))).flatMap limbs

theorem other_rows (t : Col) (a : Elem) (n : Nat) (es : List DenseWhir.Term) :
    ((es.map DenseWhir.Term.base).map
      (powerPair (DenseMobius.folded t (n+1) a))).flatMap limbs =
      DensePriorReadback.extraWords (push t a) n es := by
  induction es with
  | nil => rfl
  | cons h hs ih =>
    rw [List.map_cons,List.map_cons,List.flatMap_cons,DenseEvalPairs.before_fold,
      ih,DensePriorReadback.extraWords]
    all_goals rfl

theorem rows_exact (t : Col) (a : Elem) (f : Fold) :
    rows t a f = DensePriorReadback.evaluationFile (push t a) f := by
  rw [rows,DenseEvalPairs.main_words,other_rows]
  all_goals rfl

theorem reduce_rows (t : Col) (a : Elem) (f : Fold) :
    DensePriorReadback.reduceRows f (rows t a f) = packet (push t a) f := by
  rw [rows_exact]
  exact DensePriorReadback.coefficients (DensePriorReadback.serialized _ _)

def Machine.ready (m : Machine) : Bool :=
  decide (0 < m.state.z.length) && decide (m.state.s.c.pos < 2^32) &&
    decide (m.words.length = 18) && m.words.all Unified.canonical &&
    Ext.equal m.state.claim (DenseWhir.endpoints m.words)

def Machine.next (m : Machine) (n : Nat) (d : Seed) : Machine :=
  aligned (arrive m.state m.words n) (push m.table (gamma d))

def Machine.exportRows (m : Machine) (n : Nat) (d : Seed) : Words :=
  rows m.table (gamma d) (m.next n d).state

theorem export_exact (m : Machine) (n : Nat) (d : Seed) :
    DensePriorReadback.reduceRows (m.next n d).state (m.exportRows n d) =
      (m.next n d).words := reduce_rows _ _ _

theorem aligned_words (f : Fold) (t : Col) : (aligned f t).words = packet t f := by
  unfold Machine.words packet DenseParabola.message
  rfl

theorem ready_of (ok : Correct t f) (live : 0 < f.z.length) (bound : f.s.c.pos < 2^32) :
    (aligned f t).ready = true := by
  obtain ⟨len,canon,ep⟩ := DenseContinuation.guards ok live
  simp only [Machine.ready,aligned_words,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨live,bound⟩,len⟩,canon⟩,ep⟩

def launch (policy : DenseCaller.Policy) (tick i : Nat) (m : Machine) :=
  DenseCaller.execute concrete m.spec tick i policy

def Launched (m : Machine) (i : Nat) (r : Result) :=
  ∃ ns os, r.signals = .launch m.spec :: ns ∧ r.records = .start i :: os

theorem launched (policy : DenseCaller.Policy) (tick i : Nat) (m : Machine) :
    Launched m i (launch policy tick i m) := by
  have wide : 16 < m.spec.bits := by change 16 < 19; decide
  have width : m.spec.bits ≤ 32 := by change 19 ≤ 32; decide
  obtain ⟨_,_,_,_,_,_,eq⟩ := DenseCaller.all_tables concrete policy wide width tick i
  rw [launch,eq]
  exact ⟨_,_,rfl,rfl⟩

def drive (policy : DenseCaller.Policy) : Nat → Nat → Nat → Machine → Trace
  | 0,_,_,m => .done m
  | k+1,tick,i,m =>
    if m.ready then
      let r := launch policy tick i m
      match DenseHarvest.answer r with
      | none => .halted m r
      | some (n,d) => .more m r n d (drive policy k r.state.tick (i+1) (m.next n d))
    else .blocked m

theorem first_stop (policy : DenseCaller.Policy) (k tick i : Nat) (m : Machine) :
    let r := launch policy tick i m
    (drive policy (k+1) tick i m = .blocked m ↔ m.ready = false) ∧
    (drive policy (k+1) tick i m = .halted m r ↔
      m.ready = true ∧ DenseHarvest.answer r = none) ∧
    (m.ready = true → Launched m i r) := by
  dsimp only
  refine ⟨?_,?_,fun _ => launched policy tick i m⟩
  · cases b : m.ready with
    | false => simp [drive,b]
    | true =>
      cases eq : DenseHarvest.answer (launch policy tick i m) with
      | none => simp [drive,b,eq]
      | some v =>
        obtain ⟨n,d⟩ := v
        simp [drive,b,eq]
  · cases b : m.ready with
    | false => simp [drive,b]
    | true =>
      cases eq : DenseHarvest.answer (launch policy tick i m) with
      | none => simp [drive,b,eq]
      | some v =>
        obtain ⟨n,d⟩ := v
        simp [drive,b,eq]

theorem replay_job (checked : Checked (capture x bs) u s js os stop)
    (pos : js[i]? = some j) (bits : (input j).bits = 19)
    (tick : Nat) (policy : DenseCaller.Policy) :
    DenseHarvest.answer (DenseCaller.execute concrete (input j) tick i policy) =
      some (winner j,DensePriorReadback.reply j) := by
  obtain ⟨auth,past⟩ := DenseCorrespond.every checked.plan checked.steps checked.done j
    (List.mem_of_getElem? pos)
  have multi : 16 < (input j).bits := by rw [bits]; decide
  obtain ⟨ns,_,reads,last,z,path,eq⟩ :=
    DenseCaller.all_tables concrete policy multi auth.1 tick i
  have least := DenseMinimum.closed multi path (DenseLocks.start _ _)
    (DenseMinimum.initial _ _ _) (es := reads) (fun _ h => h)
  have best := DenseMinimum.unique least (past multi)
  have pass : HashRead.passes (concrete (key (input j) (winner j)) 0) (input j).bits = true :=
    auth.2.2.2
  rw [eq]
  simp only [DenseHarvest.answer,DenseCaller.before,List.cons_append,DenseHarvest.finish,
    DensePriorReadback.strip path,DenseCaller.terminal,best,pass,↓reduceIte,DensePriorReadback.reply,auth.2.2.1]

variable {z : Elem} {zs us : List Elem} {xs : Words} {lo hi : Word} {rest : Words}

theorem consumed (step : DenseWhir.foldOne 19 (f,us) = some (g,us ++ [gamma d]))
    (draw : DenseQuadratic.Draw 19 f g z zs xs d)
    (nonce : f.s.c.tape.drop 18 = lo :: hi :: rest)
    (digest : d = Statement.workSeed (Blake.hashes.chain f.s.seed xs) lo hi) :
    clean g = clean (DenseInsertion.advance (clean f) (clean f).z.tail xs lo hi 19) ∧
    f.s.c.tape = xs ++ lo :: hi :: g.s.c.tape ∧
    g.s.c.calls = f.s.c.calls.drop 14 ∧ g.s.c.actions = f.s.c.actions.drop 29 := by
  obtain ⟨mid,dest,com,gate,seed⟩ := draw.replay
  obtain ⟨slice,_,_,_,tapeEq,cp,ct,_,acts,_⟩ := DenseWhir.commit_words com
  obtain ⟨l,h,tail,src,dst,gp,gt,_⟩ := DenseWhir.work_step gate
  rw [tapeEq,nonce] at src
  have rests : rest = tail := (List.cons.inj (List.cons.inj src).2).2
  have suffix : dest.c.tape = rest := dst.trans rests.symm
  have action : dest.c.actions = mid.c.actions := by
    have gateEq := gate
    simp only [DenseWhir.gate,tapeEq,nonce,Bind.bind,pure,Option.bind_eq_some_iff] at gateEq
    obtain ⟨_,_,_,_,fin⟩ := gateEq
    have stateEq := (Prod.mk.inj (Option.some.inj fin)).2.symm
    rw [stateEq]
    all_goals rfl
  have tape : f.s.c.tape = xs ++ lo :: hi :: dest.c.tape := by
    rw [slice,suffix,← nonce,List.take_append_drop]
  simp only [DenseWhir.foldOne,draw.shape,DenseWhir.quadratic,com,gate,
    Bind.bind,pure,Option.bind_some,Option.bind_eq_some_iff] at step
  obtain ⟨⟨st,q,r⟩,⟨_,_,_,_,last⟩,fin⟩ := step
  simp only [Option.some.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl,rfl⟩ := last
  have ge := (Prod.mk.inj (Option.some.inj fin)).1.symm
  rw [ge]
  refine ⟨?_,tape,rfl,action.trans acts⟩
  simp only [clean,gp,gt,cp,ct,seed,digest,DenseInsertion.advance,DenseInsertion.result,
    DenseInsertion.paid,DenseInsertion.absorbed,DenseQuadratic.transition,draw.shape,
    List.headD_cons,List.tail_cons]
  all_goals rfl

theorem action_eq (draw : DenseQuadratic.Draw 19 f g z zs xs d) (t : Col) :
    f.s.c.actions.take 29 = (aligned f t).offer.action ↔ xs = packet t f := by
  obtain ⟨_,_,com,_⟩ := draw.replay
  have actual := DenseQuerySender.action com
  change f.s.c.actions.take 29 = _ at actual
  rw [actual]
  change GkrDigestSteps.commit f.s.c.prior (f.s.seed.get,xs) =
    GkrDigestSteps.commit f.s.c.prior (f.s.seed.get,(aligned f t).words) ↔ _
  rw [aligned_words]
  simp only [GkrDigestSteps.commit,draw.words.2.1,DenseProposal.width]
  exact ⟨List.append_cancel_left,fun h => by rw [h]⟩

def Slot (u f : Fold) (i : Nat) (xs : Words) (lo hi : Word) :=
  u.s.history.reverse[i]? =
    some ⟨List.ofFn (Blake.hashes.chain f.s.seed xs),lo,hi,19⟩

theorem position {last : Fold} {ks : List Nat} {as vs : List Elem}
    (idx : f.s.history.length = i)
    (added : g.s.history =
      ⟨List.ofFn (Blake.hashes.chain f.s.seed xs),lo,hi,19⟩ :: f.s.history)
    (tail : DenseQuadratic.Run 19 g vs ks last as)
    (later : ∃ suffix, u.s.history.reverse = last.s.history.reverse ++ suffix) :
    Slot u f i xs lo hi := by
  obtain ⟨suffix,eq⟩ := later
  obtain ⟨sites,_,chain⟩ := DenseGates.folds tail
  have count : f.s.history.reverse.length = i := by rw [List.length_reverse,idx]
  unfold Slot
  rw [eq,DenseGates.history chain,added,List.reverse_cons,List.append_assoc,List.append_assoc,
    List.getElem?_append_right count.le,count,Nat.sub_self]
  all_goals rfl

structure Paid (js : List Job) (os : List Observation) (i : Nat)
    (f : Fold) (xs : Words) (d : Seed) (j : Job) : Prop where
  occurrence : Occurrence js os i j
  cfg : input j = DenseContinuation.work f xs
  replyEq : DensePriorReadback.reply j = d
  digestEq : j.digest = List.ofFn d
  passed : HashRead.passes (d 0) 19 = true
  replay : ∀ (tick : Nat) (policy : DenseCaller.Policy), DenseHarvest.answer
    (DenseCaller.execute concrete (input j) tick i policy) = some (winner j,d)

theorem paid (checked : Checked (capture x bs) u s js os stop)
    (draw : DenseQuadratic.Draw 19 f g z zs xs d)
    (slot : Slot u f i xs lo hi)
    (digest : d = Statement.workSeed (Blake.hashes.chain f.s.seed xs) lo hi) :
    ∃ j : DenseWorkers.Job, DenseAfterSix.Paid js os i f xs d j ∧
      low (winner j) = lo ∧ high (winner j) = hi := by
  unfold Slot at slot
  obtain ⟨job,pos,jobKey⟩ := DenseRegisteredPrior.job_slot checked.plan slot
  obtain ⟨_,out,init⟩ := DenseWinners.passing checked.plan pos
  have seed : job.seed = Blake.hashes.chain f.s.seed xs := by
    rw [init,jobKey]
    exact DenseBatchPosting.normalized _ (GkrReads.chain_size _ _)
  have cfg : input job = DenseContinuation.work f xs := by
    rw [input,seed,jobKey]
    all_goals rfl
  have digestEq : job.digest = List.ofFn d := by rw [out,seed,jobKey,digest]
  have answer : DensePriorReadback.reply job = d := by
    rw [DensePriorReadback.reply,digestEq]
    apply DenseBatchPosting.normalized
    rw [digest,Statement.workSeed]
    exact DenseCascade.ordinary_size _
  have wide : (input job).bits = 19 := by
    rw [cfg]
    all_goals rfl
  have replay (tick : Nat) (policy : DenseCaller.Policy) :
      DenseHarvest.answer (DenseCaller.execute concrete (input job) tick i policy) =
        some (winner job,d) := by
    rw [replay_job checked pos wide tick policy,answer]
  have limbsEq : low (winner job) = lo ∧ high (winner job) = hi := by
    rw [winner,jobKey]
    exact DenseDispatch.split_nonce lo hi
  have occ := DenseRegisteredPrior.occurrence checked.plan checked.steps checked.done pos
  exact ⟨job,⟨occ,cfg,answer,digestEq,draw.work,replay⟩,limbsEq⟩

variable {m : Machine} {n tick : Nat} {policy : DenseCaller.Policy}

theorem terminal (m : Machine) (tick i : Nat) (policy : DenseCaller.Policy) :
    let r := launch policy tick i m
    (DenseHarvest.answer r = none ∧ r.reason = .rejected ∧ r.state.sid = i ∧
      ∃ k, r.reads.getLast? = some (.full k (concrete k)) ∧
        HashRead.passes (concrete k 0) 19 = false) ∨
    (∃ n d, DenseHarvest.answer r = some (n,d) ∧ r.reason = .stopped ∧
      r.state.sid = i+1 ∧ d = (arrive m.state m.words n).s.seed ∧
      HashRead.passes (d 0) 19 = true ∧
      r.reads.getLast? = some (.full (key m.spec n) (concrete (key m.spec n)))) := by
  have wide : 16 < m.spec.bits := by change 16 < 19; decide
  have width : m.spec.bits ≤ 32 := by change 19 ≤ 32; decide
  obtain ⟨ns,logs,es,last,p,path,eq⟩ := DenseCaller.all_tables concrete policy wide width tick i
  dsimp only [launch]
  rw [eq]
  cases pass : HashRead.passes (concrete (key m.spec p.best) 0) m.spec.bits with
  | false =>
    left
    refine ⟨?_,?_,?_,key m.spec p.best,?_,pass⟩
    · simp only [DenseHarvest.answer,DenseCaller.before,List.cons_append,DenseHarvest.finish,
        DensePriorReadback.strip path,DenseCaller.terminal,pass,Bool.false_eq_true,↓reduceIte]
    · simp only [DenseCaller.before,DenseCaller.terminal,pass,Bool.false_eq_true,↓reduceIte]
    · simp only [DenseCaller.before,DenseCaller.terminal,pass,Bool.false_eq_true,↓reduceIte]
    · simp only [DenseCaller.before,DenseCaller.terminal,List.getLast?_append]
      all_goals rfl
  | true =>
    right
    let b := (arrive m.state m.words p.best).s.seed
    have norm : Seed.mk (List.ofFn (concrete (key m.spec p.best))).toArray = b := by
      rw [DenseHarvest.seed,DenseCascade.honest]
      change Blake.hashes.hash (key m.spec p.best) =
        Statement.workSeed m.spec.seed (low p.best) (high p.best)
      rw [Statement.workSeed,key]
    refine ⟨p.best,b,?_,?_,?_,rfl,?_,?_⟩
    · simp only [DenseHarvest.answer,DenseCaller.before,List.cons_append,DenseHarvest.finish,
        DensePriorReadback.strip path,DenseCaller.terminal,pass,↓reduceIte,norm]
    · simp only [DenseCaller.before,DenseCaller.terminal,pass,↓reduceIte]
    · simp only [DenseCaller.before,DenseCaller.terminal,pass,↓reduceIte]
    · change HashRead.passes (Statement.workSeed m.spec.seed (low p.best) (high p.best) 0)
        m.spec.bits = true
      rw [Statement.workSeed]
      unfold DenseDispatch.concrete DenseDispatch.key at pass
      exact pass
    · simp only [DenseCaller.before,DenseCaller.terminal,List.getLast?_append]
      all_goals rfl

theorem generated_step (ready : m.ready = true)
    (win : DenseHarvest.answer (launch policy tick i m) = some (n,d)) (us : List Elem) :
    DenseWhir.foldOne 19
      (DenseInsertion.prepare m.state m.words (low n) (high n) 19,us) =
      some (arrive m.state m.words n,us ++ [gamma d]) ∧
    Correct (m.next n d).table (m.next n d).state ∧
    DensePriorReadback.reduceRows (m.next n d).state (m.exportRows n d) =
      (m.next n d).words := by
  rcases terminal m tick i policy with bad | ⟨k,b,hit,_,_,eq,pass,_⟩
  · rw [win] at bad
    cases bad.1
  obtain ⟨kn,bd⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans win))
  have paidSeed : d = (arrive m.state m.words n).s.seed := by
    rw [← bd,← kn]
    exact eq
  rw [bd] at pass
  simp only [Machine.ready,Bool.and_eq_true,decide_eq_true_eq] at ready
  obtain ⟨⟨⟨⟨live,pos⟩,len⟩,canon⟩,ends⟩ := ready
  have shape := DenseContinuation.head (f := m.state) live
  rw [paidSeed] at pass ⊢
  exact ⟨DenseInsertion.round_trip (f := m.state) (lo := low n) (hi := high n)
    (bits := 19) (xs := m.words) shape us pos len canon ends pass,
    DenseNextCommit.clean_correct (DenseInsertion.carry (f := m.state) shape m.table
      (low n) (high n) 19),export_exact _ _ _⟩

inductive Verdict where
  | linked
  | mismatch (i : Nat)
  | nonce (i : Nat)
  | blocked (i : Nat)
  | halted (i : Nat)
  deriving DecidableEq

def inspect : Trace → Nat → Words → Verdict
  | .done _,_,_ => .linked
  | .blocked _,i,_ => .blocked i
  | .halted m _,i,tape =>
    if tape.take 18 = m.words then .halted i else .mismatch i
  | .more m _ n _ tail,i,tape =>
    if tape.take 18 = m.words then
      if (tape.drop 18).take 2 = [low n,high n] then
        inspect tail (i+1) (tape.drop 20)
      else .nonce i
    else .mismatch i

def compareAt (policy : DenseCaller.Policy) (k tick i : Nat) (m : Machine) (tape : Words) :=
  inspect (drive policy k tick i m) i tape

theorem unmatched (ready : m.ready = true) (miss : tape.take 18 ≠ m.words)
    (policy : DenseCaller.Policy) (k tick i : Nat) :
    compareAt policy (k+1) tick i m tape = .mismatch i := by
  cases eq : DenseHarvest.answer (launch policy tick i m) with
  | none => simp only [compareAt,drive,ready,↓reduceIte,eq,inspect,ite_eq_right miss]
  | some p =>
    obtain ⟨n,d⟩ := p
    simp only [compareAt,drive,ready,↓reduceIte,eq,inspect,ite_eq_right miss]

theorem matched (ready : m.ready = true) (same : tape.take 18 = m.words)
    (nonce : tape.drop 18 = low n :: high n :: rest)
    (win : DenseHarvest.answer (launch policy tick i m) = some (n,d)) (k : Nat) :
    compareAt policy (k+1) tick i m tape =
      compareAt policy k (launch policy tick i m).state.tick (i+1) (m.next n d) rest := by
  have drop : tape.drop 20 = rest := by
    change tape.drop (18+2) = _
    rw [← List.drop_drop,nonce]
    all_goals rfl
  have pair : (tape.drop 18).take 2 = [low n,high n] := by
    rw [nonce]
    all_goals rfl
  simp only [compareAt,drive,ready,↓reduceIte,win,inspect,ite_eq_left same,ite_eq_left pair,drop]

open DenseFoldSeries (Difference)
open DenseAffineBase (gap)
open DenseQuadratic (Wrong)

structure Site (js : List Job) (os : List Observation) (policy : DenseCaller.Policy)
    (tick i : Nat) (f g : Fold) (t : Col) (xs : Words) (d : Seed) (j : Job) : Prop where
  step : DenseWhir.foldOne 19 (f,[]) = some (g,[gamma d])
  draw : ∃ (z : Elem) (zs : List Elem), DenseQuadratic.Draw 19 f g z zs xs d
  paid : DenseAfterSix.Paid js os i f xs d j
  index : f.s.history.length = i
  nextIndex : DenseFrameIndex.Index g.s (i+1) (f.s.c.pos+18+2) (f.s.c.prior+1+1)
  prefixEq : f.s.c.tape = xs ++ low (winner j) :: high (winner j) :: g.s.c.tape
  call : f.s.c.calls.take 14 = (aligned f t).offer.call
  frame : f.s.c.actions.take 29 = (aligned f t).offer.action ↔ xs = packet t f
  rest : g.s.c.calls = f.s.c.calls.drop 14 ∧ g.s.c.actions = f.s.c.actions.drop 29
  correct : Correct t f
  guardOK : (aligned f t).ready = true
  started : Launched (aligned f t) i (launch policy tick i (aligned f t))

structure Echo (policy : DenseCaller.Policy) (tick i : Nat) (f g : Fold)
    (t : Col) (xs : Words) (d : Seed) (j : Job) : Prop where
  packetEq : xs = packet t f
  sameInput : (aligned f t).spec = input j
  answer : DenseHarvest.answer (launch policy tick i (aligned f t)) = some (winner j,d)
  sameState : (aligned f t).next (winner j) d = aligned g (push t (gamma d))
  nextRows : (aligned f t).exportRows (winner j) d =
    DensePriorReadback.evaluationFile (push t (gamma d)) g
  nextWords : DensePriorReadback.reduceRows g ((aligned f t).exportRows (winner j) d) =
    packet (push t (gamma d)) g
  exactClaim : Correct (push t (gamma d)) g
  zero : Difference t f xs = 0 ∧ gap (dec6 ∘ t) f = 0 ∧
    gap (dec6 ∘ push t (gamma d)) g = 0

def Discrepancy (t : Col) (f g : Fold) (xs : Words) (d : Seed) : Prop :=
  let D := Difference t f xs
  let col := dec6 ∘ push t (gamma d)
  xs ≠ packet t f ∧ f.s.c.actions.take 29 ≠ (aligned f t).offer.action ∧
  D ≠ 0 ∧ D.natDegree ≤ 2 ∧ D.eval 0 + D.eval 1 = 0 ∧
  D.eval (dec6 (gamma d)) = gap col g ∧
  ((D.eval (dec6 (gamma d)) = 0 ∧ DenseBatch.RootHit D 2 d ∧ ¬ Wrong col g) ∨
    (D.eval (dec6 (gamma d)) ≠ 0 ∧ Wrong col g))

theorem discrepancy (ok : Correct t f) (draw : DenseQuadratic.Draw 19 f g z zs xs d)
    (miss : xs ≠ packet t f) : Discrepancy t f g xs d := by
  obtain ⟨before,after,alt⟩ := DenseFoldSeries.alternative draw t
  have first : gap (dec6 ∘ t) f = 0 := sub_eq_zero.mpr ok.2
  rcases alt with yes | ⟨_,nz,small,_⟩
  · exact False.elim (miss yes.1)
  refine ⟨miss,fun h => miss ((action_eq draw t).mp h),nz,small,before.trans first,after,?_⟩
  by_cases zero : (Difference t f xs).eval (dec6 (gamma d)) = 0
  · exact .inl ⟨zero,DenseBatch.counted nz small zero,
      fun wrong => wrong (sub_eq_zero.mp (after.symm.trans zero))⟩
  · exact .inr ⟨zero,fun eq => zero (after.trans (sub_eq_zero.mpr eq))⟩

theorem echo (site : Site js os policy tick i f g t xs d j)
    (draw : DenseQuadratic.Draw 19 f g z zs xs d)
    (advance : clean g = clean (DenseInsertion.advance (clean f) (clean f).z.tail xs
      (low (winner j)) (high (winner j)) 19))
    (same : xs = packet t f) : Echo policy tick i f g t xs d j := by
  have cfg : (aligned f t).spec = input j := by
    rw [Machine.spec,aligned_words,site.paid.cfg,same]
    all_goals rfl
  have answer : DenseHarvest.answer (launch policy tick i (aligned f t)) =
      some (winner j,d) := by
    rw [launch,cfg]
    exact site.paid.replay tick policy
  have next : (aligned f t).next (winner j) d = aligned g (push t (gamma d)) := by
    rw [Machine.next,aligned_words,← same]
    have alignedEq := congrArg (fun h : Fold => Machine.mk h (push t (gamma d))) advance.symm
    exact alignedEq
  have pairs : (aligned f t).exportRows (winner j) d =
      DensePriorReadback.evaluationFile (push t (gamma d)) g := by
    rw [Machine.exportRows,next,rows_exact]
    all_goals rfl
  obtain ⟨_,ok,_⟩ := generated_step site.guardOK answer []
  rw [next] at ok
  refine ⟨same,cfg,answer,next,pairs,?_,ok,?_⟩
  · rw [pairs]
    exact DensePriorReadback.coefficients (DensePriorReadback.serialized _ _)
  · rcases (DenseFoldSeries.alternative draw t).2.2 with h | bad
    · exact h.2
    · exact False.elim (bad.1 same)

inductive Span (js : List Job) (os : List Observation) (policy : DenseCaller.Policy) :
    Nat → Nat → Fold → Col → List Nat → Fold → Verdict → Prop where
  | done {tick i : Nat} {f : Fold} {t : Col} : Correct t f →
      Span js os policy tick i f t [] f .linked
  | miss {tick i : Nat} {f g : Fold} {t : Col} {xs : Words} {d : Seed} {j : Job}
      {k : Nat} {ks : List Nat} {last : Fold} :
      Site js os policy tick i f g t xs d j →
      Discrepancy t f g xs d →
      Span js os policy tick i f t (k::ks) last (.mismatch i)
  | pass {tick i : Nat} {f g : Fold} {t : Col} {xs : Words} {d : Seed} {j : Job}
      {k : Nat} {ks : List Nat} {last : Fold} {verdict : Verdict} :
      Site js os policy tick i f g t xs d j →
      Echo policy tick i f g t xs d j →
      Span js os policy (launch policy tick i (aligned f t)).state.tick (i+1)
        g (push t (gamma d)) ks last verdict →
      Span js os policy tick i f t (k::ks) last verdict

theorem block {ks : List Nat} {last : Fold} {as : List Elem}
    (checked : Checked (capture x bs) u s js os stop)
    (run : DenseQuadratic.Run 19 f us ks last as)
    (later : ∃ suffix, u.s.history.reverse = last.s.history.reverse ++ suffix)
    (ok : Correct t f) (idx : f.s.history.length = i)
    (space : f.s.c.pos + 20*ks.length ≤ 2^32) (tick : Nat) (policy : DenseCaller.Policy) :
    Span js os policy tick i f t ks last
      (compareAt policy ks.length tick i (aligned f t) f.s.c.tape) := by
  induction ks generalizing f us t i tick with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj
      (Option.some.inj (show some (f,us) = some (last,as) from run))
    exact .done ok
  | cons k ks ih =>
    simp only [DenseQuadratic.Run,List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at run
    obtain ⟨⟨g,vs⟩,one,tail⟩ := run
    obtain ⟨z,zs,xs,d,draw,rfl⟩ := DenseQuadratic.step one
    have step := DenseFoldSeries.reset one
    obtain ⟨call,lo,hi,rest,nonce,digest,added⟩ := DenseNextCommit.fold_trace step draw
    have slot : Slot u f i xs lo hi :=
      position (u := u) (f := f) (g := g) (i := i) (xs := xs) (lo := lo) (hi := hi)
        (ks := ks) (last := last) (as := as) (vs := us ++ [gamma d]) idx added tail later
    obtain ⟨job,paidJob,lowEq,highEq⟩ := paid checked draw slot digest
    obtain ⟨advance,tapeEq,frames⟩ := consumed one draw nonce digest
    rw [← lowEq,← highEq] at advance tapeEq
    have frame := DenseFrameIndex.fold
      (show DenseFrameIndex.Index f.s i f.s.c.pos f.s.c.prior from ⟨idx,rfl,rfl⟩) step
    rw [List.length_cons] at space
    have live : 0 < f.z.length := by rw [draw.shape,List.length_cons]; omega
    have ready := ready_of ok live (by omega)
    have site : Site js os policy tick i f g t xs d job :=
      ⟨step,⟨z,zs,draw⟩,paidJob,idx,frame,tapeEq,call,action_eq draw t,frames,
        ok,ready,launched _ _ _ _⟩
    rw [List.length_cons]
    by_cases same : xs = packet t f
    · have agree := echo site draw advance same
      have msg := draw.words.1.symm.trans (same.trans (aligned_words f t).symm)
      have next : f.s.c.tape.drop 18 =
          low (winner job) :: high (winner job) :: g.s.c.tape := by
        rw [tapeEq,List.drop_left' draw.words.2.1]
      have room : g.s.c.pos + 20*ks.length ≤ 2^32 := by rw [frame.2.1]; omega
      rw [matched ready msg next agree.answer,agree.sameState]
      have continuation := ih (f := g) (t := push t (gamma d)) (i := i+1)
        (us := us ++ [gamma d]) tail agree.exactClaim frame.1 room
        (launch policy tick i (aligned f t)).state.tick
      exact .pass site agree continuation
    · have miss : f.s.c.tape.take 18 ≠ (aligned f t).words := by
        rw [← draw.words.1,aligned_words]
        exact same
      rw [unmatched ready miss]
      exact .miss site (discrepancy ok draw same)

theorem offered (ready : m.ready = true) (policy : DenseCaller.Policy) (k tick i : Nat) :
    ∃ suffix, (drive policy (k+1) tick i m).tape = m.words ++ suffix := by
  cases eq : DenseHarvest.answer (launch policy tick i m) with
  | none =>
    refine ⟨[],?_⟩
    simp [drive,ready,eq,Trace.tape]
  | some pair =>
    obtain ⟨n,d⟩ := pair
    simp only [drive,ready,↓reduceIte,eq,Trace.tape]
    exact ⟨_,rfl⟩

theorem followed (site : Site js os policy tick i f g t xs d j)
    (agree : Echo policy tick i f g t xs d j) (k : Nat) :
    drive policy (k+1) tick i (aligned f t) =
      .more (aligned f t) (launch policy tick i (aligned f t)) (winner j) d
        (drive policy k (launch policy tick i (aligned f t)).state.tick
          (i+1) (aligned g (push t (gamma d)))) := by
  simp only [drive,site.guardOK,↓reduceIte,agree.answer,agree.sameState]

def Complete (r : Trace) (f last : Fold) (count : Nat) :=
  f.s.c.tape = r.tape ++ last.s.c.tape ∧ r.tape.length = 20*count ∧
  last.s.c.pos = f.s.c.pos + 20*count ∧ last.s.c.prior = f.s.c.prior + 2*count ∧
  ∃ col, r.output = some (aligned last col) ∧ Correct col last

def First (js : List Job) (os : List Observation) (policy : DenseCaller.Policy)
    (r : Trace) (f : Fold) (i count : Nat) (v : Verdict) :=
  ∃ (k : Nat) (pre suffix : Words) (tick : Nat) (a b : Fold) (t : Col)
    (xs : Words) (d : Seed) (j : Job), k < count ∧ v = .mismatch (i+k) ∧
    pre.length = 20*k ∧ f.s.c.tape = pre ++ a.s.c.tape ∧
    r.tape = pre ++ ((aligned a t).words ++ suffix) ∧
    a.s.c.pos = f.s.c.pos + 20*k ∧ a.s.c.prior = f.s.c.prior + 2*k ∧
    Site js os policy tick (i+k) a b t xs d j ∧ Discrepancy t a b xs d

theorem outcome {ks : List Nat} {last : Fold} {verdict : Verdict}
    (h : Span js os policy tick i f t ks last verdict) :
    (verdict = .linked ∧ Complete (drive policy ks.length tick i (aligned f t)) f last ks.length) ∨
    First js os policy (drive policy ks.length tick i (aligned f t)) f i ks.length verdict := by
  induction h with
  | done ok =>
    exact .inl ⟨rfl,rfl,rfl,rfl,rfl,_,rfl,ok⟩
  | @miss tick i f g t xs d j k ks last site bad =>
    obtain ⟨suffix,eq⟩ := offered site.guardOK policy ks.length tick i
    exact .inr ⟨0,[],suffix,tick,f,g,t,xs,d,j,Nat.zero_lt_succ _,rfl,rfl,rfl,
      eq,rfl,rfl,site,bad⟩
  | @pass tick i f g t xs d j k ks last verdict site agree _ ih =>
    rw [List.length_cons,followed site agree]
    have sent := (aligned_words f t).trans agree.packetEq.symm
    have len := (DenseProposal.width t f)
    rw [← agree.packetEq] at len
    have pos := site.nextIndex.2.1
    have prior := site.nextIndex.2.2
    rcases ih with ⟨ok,tapeEq,size,p,q,col,final,correct⟩ |
      ⟨n,pre,suffix,tick',a,b,t',ws,d',j',lt,v,plen,actual,generated,p,q,atSite,bad⟩
    · left
      refine ⟨ok,?_,?_,by omega,by omega,col,final,correct⟩
      · rw [site.prefixEq,tapeEq,Trace.tape,sent,List.append_assoc]
        all_goals rfl
      · rw [Trace.tape,sent,List.length_append,len,List.length_cons,List.length_cons,size]
        omega
    · right
      have ord : i + (n+1) = i+1+n := by omega
      refine ⟨n+1,xs ++ low (winner j) :: high (winner j) :: pre,suffix,tick',
        a,b,t',ws,d',j',by omega,by rw [ord,v],?_,?_,?_,by omega,by omega,?_,bad⟩
      · rw [List.length_append,len,List.length_cons,List.length_cons,plen]
        omega
      · rw [site.prefixEq,actual,List.append_assoc]
        all_goals rfl
      · rw [Trace.tape,sent,generated,List.append_assoc]
        all_goals rfl
      · rw [ord]
        exact atSite

def verdictFor (a : Initial) (tape : Words) (tick : Nat) (policy : DenseCaller.Policy) :=
  compareAt policy DenseFive.second.folds tick 5 a.machine (tape.drop a.wire.length)

variable {a : Initial} {q : Nat}

theorem scheduled (checked : Checked (capture x bs) u s js os stop)
    (src : Base jobs x s q a) (tick : Nat) (policy : DenseCaller.Policy) :
    ∃ last as out,
      DenseQuadratic.Run 19 s.post [] (List.range DenseFive.second.folds) last as ∧
      DenseWhir.update DenseFive.second last as = some out ∧
      (DenseWhir.schedule.drop 2).foldlM DenseWhir.round out = some u ∧
      Span js os policy tick 5 s.post (column s jobs) (List.range DenseFive.second.folds)
        last (verdictFor a x.proof tick policy) := by
  have rest := checked.verified.tail
  change (DenseFive.second :: DenseWhir.schedule.drop 2).foldlM DenseWhir.round s.post =
    some u at rest
  rw [List.foldlM_cons] at rest
  obtain ⟨out,round,tail⟩ := Option.bind_eq_some_iff.mp rest
  simp only [DenseWhir.round,Bind.bind,Option.bind_eq_some_iff] at round
  obtain ⟨⟨last,as⟩,folds,finish⟩ := round
  have update : DenseWhir.update DenseFive.second last as = some out := finish
  have steps : DenseQuadratic.Run 19 s.post [] (List.range DenseFive.second.folds) last as :=
    folds
  obtain ⟨sites,_,chain⟩ := DenseGates.combine (DenseGates.update update) (DenseGates.rounds tail)
  have later : ∃ suffix, u.s.history.reverse = last.s.history.reverse ++ suffix :=
    ⟨_,DenseGates.history chain⟩
  obtain ⟨clock,limit⟩ := DenseNextCommit.clock checked.verified
  have space : s.post.s.c.pos + 20*(List.range DenseFive.second.folds).length ≤ 2^32 := by
    rw [List.length_range]
    change s.post.s.c.pos + 20*5 ≤ 2^32
    omega
  have span := block checked steps later src.correct clock.1 space tick policy
  rw [List.length_range] at span
  refine ⟨last,as,out,steps,update,tail,?_⟩
  rw [verdictFor,src.machine,src.ordered,List.drop_left]
  exact span

theorem row_length (site : Site js os policy tick i f g t xs d j)
    (agree : Echo policy tick i f g t xs d j) :
    ((aligned f t).exportRows (winner j) d).length = 12*(1+f.entries.length) := by
  have count : g.entries.length = f.entries.length := by
    obtain ⟨_,_,draw⟩ := site.draw
    rw [draw.next]
    simp only [DenseQuadratic.transition,List.length_map]
  rw [agree.nextRows,(DensePriorReadback.serialized (push t (gamma d)) g).1,count]

theorem first_two (checked : Checked (capture x bs) u s js os stop)
    (src : Base jobs x s q a) (tick : Nat) (policy : DenseCaller.Policy) :
    ∃ (g : Fold) (xs : Words) (d : Seed) (j : DenseWorkers.Job),
      Site js os policy tick 5 s.post g (column s jobs) xs d j ∧
      ((xs ≠ a.sixth ∧ verdictFor a x.proof tick policy = .mismatch 5 ∧
        Discrepancy (column s jobs) s.post g xs d) ∨
      (xs = a.sixth ∧ Echo policy tick 5 s.post g (column s jobs) xs d j ∧
        (a.machine.exportRows (winner j) d).length = 12*330 ∧
        ∃ (h : Fold) (ys : Words) (b : Seed) (k : DenseWorkers.Job),
          let t := push (column s jobs) (gamma d)
          let nextTick := (launch policy tick 5 a.machine).state.tick
          Site js os policy nextTick 6 g h t ys b k ∧
          ((ys ≠ DensePriorReadback.reduceRows g (a.machine.exportRows (winner j) d) ∧
            verdictFor a x.proof tick policy = .mismatch 6 ∧ Discrepancy t g h ys b) ∨
           (ys = DensePriorReadback.reduceRows g (a.machine.exportRows (winner j) d) ∧
            Echo policy nextTick 6 g h t ys b k)))) := by
  obtain ⟨last,_,_,_,_,_,span⟩ := scheduled checked src tick policy
  have sixth : a.sixth = packet (column s jobs) s.post := by
    rw [src.sent,src.machine,aligned_words]
  generalize verdictFor a x.proof tick policy = result at span ⊢
  change Span js os policy tick 5 s.post (column s jobs) [0,1,2,3,4] last result at span
  cases span with
  | miss site bad =>
    exact ⟨_,_,_,_,site,.inl ⟨fun h => bad.1 (h.trans sixth),rfl,bad⟩⟩
  | pass site agree tail =>
    refine ⟨_,_,_,_,site,.inr ⟨agree.packetEq.trans sixth.symm,agree,?_,?_⟩⟩
    · rw [src.machine,row_length site agree,
        (DensePriorReadback.row_count (x := x) checked.verified).1]
    · rw [src.machine,agree.nextWords]
      cases tail with
      | miss second bad =>
        exact ⟨_,_,_,_,second,.inl ⟨bad.1,rfl,bad⟩⟩
      | pass second yes _ =>
        exact ⟨_,_,_,_,second,.inr ⟨yes.packetEq,yes⟩⟩

def fullRun (a : Initial) (P : DenseFoldSeries.Policies) :=
  DenseFoldSeries.run (fun k => P (5+k)) DenseWhir.schedule.tail a.machine.state a.machine.table

theorem generated_tail (read : Received x u s) (src : Base jobs x s q a)
    (P : DenseFoldSeries.Policies) {y : Fold} {col : Col}
    (success : (fullRun a P).done = some (y,col)) :
    (fullRun a P).workers.length = 31 ∧ Correct col y ∧ y.z.length = 1 ∧
    y.entries.length = 576 ∧ DenseFoldSeries.drained y.s.c = true ∧ y.s.c.prior = 173 ∧
    ∃ front, DenseFoldSeries.Series (fun k => P (5+k)) DenseWhir.schedule.tail
      a.machine.table (DenseContinuation.relay a.machine.state front) y col ∧
      DenseWhir.schedule.tail.foldlM DenseWhir.round
        (DenseContinuation.relay a.machine.state front) = some y ∧
      DenseResume.Series a.machine.state.s.history
        (DenseWhir.schedule.tail.flatMap DenseResume.layout) y.s.history := by
  have clock := DenseNextCommit.clock read
  have startOK : DenseFoldSeries.Ready DenseWhir.schedule.tail a.machine.table a.machine.state := by
    rw [src.machine]
    exact DenseFoldSeries.ready (DenseNextCommit.clean_correct src.correct)
      (DenseReceived.updated read).1 (DensePriorReadback.row_count read).1 clock.2
  have prior : a.machine.state.s.c.prior = 89 := by rw [src.machine]; exact clock.1.2.2
  unfold fullRun at success
  exact ⟨DenseFoldSeries.scheduled_count success,DenseFoldSeries.later startOK prior success⟩

theorem coverage (checked : Checked (capture x bs) u s js os stop)
    (jobs : Masks.Jobs) (tick : Nat) (policy : DenseCaller.Policy) :
    (DensePriorSource.review (jobs 6) x = some false ∧
      let v := App.parse x.owner
      let ws := DenseKeptWire.wire jobs (DensePriorReadback.contest tick policy) v x.challenges
      v ≠ DenseFifthDelivery.baseView jobs v ∨ x.proof.take ws.length ≠ ws ∨
        ws.take 9454 ≠ x.proof.take 9454) ∨
    (DensePriorSource.review (jobs 6) x = some true ∧
      ∃ q a last as out, Base jobs x s q a ∧
        DenseQuadratic.Run 19 s.post [] (List.range DenseFive.second.folds) last as ∧
        DenseWhir.update DenseFive.second last as = some out ∧
        (DenseWhir.schedule.drop 2).foldlM DenseWhir.round out = some u ∧
        let r := drive policy 5 tick 5 a.machine
        let v := verdictFor a x.proof tick policy
        Span js os policy tick 5 s.post (column s jobs) (List.range DenseFive.second.folds)
          last v ∧
        ((v = .linked ∧ Complete r s.post last 5) ∨ First js os policy r s.post 5 5 v)) := by
  have reviewed := DensePriorSource.files (jobs := jobs) (x := x) (bs := bs) checked tick policy
  cases h : DensePriorSource.review (jobs 6) x with
  | none => rw [h] at reviewed; contradiction
  | some value =>
    cases value with
    | false =>
      exact .inl ⟨rfl,(source_test checked jobs tick policy).mp h⟩
    | true =>
      obtain ⟨q,a,src⟩ := base (jobs := jobs) checked h tick policy
      obtain ⟨last,as,out,steps,update,tail,span⟩ := scheduled checked src tick policy
      refine .inr ⟨rfl,q,a,last,as,out,src,steps,update,tail,span,?_⟩
      have result := outcome span
      rw [List.length_range] at result
      rw [src.machine]
      exact result

noncomputable section

open Polynomial

structure Samples where
  zero : L
  one : L
  fourHalf : L

def Samples.plus (p q : Samples) : Samples :=
  ⟨p.zero + q.zero,p.one + q.one,p.fourHalf + q.fourHalf⟩

def partialPair (a b l r : L) : Samples :=
  ⟨a*l,b*r,(r+l)*(b+a)⟩

def collect (u v : DenseQuadratic.Table) (l r : L) : List L → Samples
  | [] => partialPair (u []) (v []) l r
  | x :: ps =>
    (collect (fun bs => u (false::bs)) (fun bs => v (false::bs))
      (l*(1-x)) (r*(1-x)) ps).plus
    (collect (fun bs => u (true::bs)) (fun bs => v (true::bs)) (l*x) (r*x) ps)

theorem paired (u v : DenseQuadratic.Table) (l r : L) (ps : List L) :
    collect u v l r ps = partialPair (NativeSampler.Layer.interp u ps)
      (NativeSampler.Layer.interp v ps) l r := by
  induction ps generalizing u v l r with
  | nil => rfl
  | cons x ps ih =>
    have addPair (a b c e : L) :
        (partialPair a b (l*(1-x)) (r*(1-x))).plus (partialPair c e (l*x) (r*x)) =
          partialPair ((1-x)*a + x*c) ((1-x)*b + x*e) l r := by
      simp only [Samples.plus,partialPair,Samples.mk.injEq]
      exact ⟨by ring,by ring,by ring⟩
    rw [collect,ih,ih,NativeSampler.Layer.interp,NativeSampler.Layer.interp]
    exact addPair _ _ _ _

def interpolate3 (p : Samples) : L[X] :=
  let c := (p.zero + p.one) + (p.zero + p.one) - p.fourHalf
  C p.zero + (C (p.one - p.zero - c) + C c * X) * X

theorem three_point (t : DenseQuadratic.Table) (ps : List L) (z w : L) :
    interpolate3 (collect (fun bs => t (false::bs)) (fun bs => t (true::bs))
      (w*(1-z)) (w*z) ps) = DenseQuadratic.line t ps z w := by
  have scalar (a b : L) :
      interpolate3 (partialPair a b (w*(1-z)) (w*z)) =
        (C a + C (b-a) * X) * NativeSampler.eqLine z * C w := by
    simp only [interpolate3,partialPair,NativeSampler.eqLine,map_sub,map_add,map_mul,map_one]
    ring
  rw [paired]
  exact scalar (NativeSampler.Layer.interp (fun bs => t (false::bs)) ps)
    (NativeSampler.Layer.interp (fun bs => t (true::bs)) ps)

def combined (t : Col) (f : Fold) : L[X] :=
  let u := dec6 ∘ t
  let z := dec6 (f.z.headD Ext.zero)
  let w := dec6 f.scale
  let ps := f.z.tail.map dec6
  interpolate3 (collect (fun bs => u (false::bs)) (fun bs => u (true::bs))
    (w*(1-z)) (w*z) ps) + DenseQuadratic.lines u f.z.tail.length f.entries

theorem combined_eq (t : Col) (f : Fold) :
    combined t f = DenseQuadratic.proposed (packet t f) := by
  dsimp only [combined]
  rw [three_point (dec6 ∘ t) (f.z.tail.map dec6) (dec6 (f.z.headD Ext.zero))
    (dec6 f.scale),packet,DenseParabola.generated]
  all_goals rfl

theorem combined_iff (draw : DenseQuadratic.Draw 19 f g z zs xs d) (t : Col) :
    DenseQuadratic.proposed xs = combined t f ↔
      f.s.c.actions.take 29 = (aligned f t).offer.action := by
  rw [combined_eq,action_eq draw t]
  exact ⟨DenseFoldSeries.unique18 draw.words.2.1 (DenseProposal.width t f)
    draw.words.2.2 (DenseParabola.reduced _ _ _ _),fun eq => by rw [eq]⟩

theorem next_combined (agree : Echo policy tick i f g t xs d j) :
    let m := aligned f t
    let msg := DensePriorReadback.reduceRows g (m.exportRows (winner j) d)
    DenseQuadratic.proposed xs = combined t f ∧
    DenseQuadratic.proposed msg = combined (push t (gamma d)) g ∧
    (msg.length = 18 ∧ msg.all Unified.canonical = true) ∧
    (g.z ≠ [] → Ext.equal g.claim (DenseWhir.endpoints msg) = true) := by
  dsimp only
  rw [agree.nextWords,combined_eq,combined_eq,agree.packetEq]
  refine ⟨rfl,rfl,⟨DenseProposal.width _ _,DenseParabola.reduced _ _ _ _⟩,?_⟩
  intro live
  exact (DenseContinuation.guards agree.exactClaim (List.length_pos_of_ne_nil live)).2.2

end

theorem missing (job : Masks.Job) (x : ActionReadback.Data) :
    DensePriorSource.review job x = none ↔
      DensePriorSource.reports ((bytesOf x.events).take 620) = none := by
  unfold DensePriorSource.review
  cases DensePriorSource.reports ((bytesOf x.events).take 620) <;> simp

theorem unavailable (cols : Columns) (tops e : Words) (q : Nat) :
    start cols tops e q = none ↔ DensePriorSource.fromStripes cols tops e q = none := by
  unfold start DensePriorSource.rawExport DensePriorSource.evaluateWire
  cases DensePriorSource.fromStripes cols tops e q <;> simp

theorem refusals (checked : Checked (capture x bs) u s js os stop)
    (bad : DensePriorSource.review (jobs 6) x = some false)
    (tick : Nat) (policy : DenseCaller.Policy) :
    ∃ four, DensePriorSource.reports ((bytesOf x.events).take 620) = some four ∧
      let out := DensePriorSource.produce (jobs 6) (App.parse x.owner).tops x.challenges four
      (∃ sent n why, out = .halted sent n why) ∨
      (∃ sent requests, out = .unaligned sent requests) ∨
      (∃ g, out = .built g ∧ DensePriorReadback.associate x g four = some false ∧
        DensePriorReadback.rebuild g four (App.parse x.owner) x.challenges =
          some (DenseKeptWire.wire jobs (DensePriorReadback.contest tick policy)
            (App.parse x.owner) x.challenges)) := by
  obtain ⟨four,loc⟩ := DensePriorSource.located checked
  have found : DensePriorSource.reports ((bytesOf x.events).take 620) = some four :=
    (DensePriorSource.first_reports checked loc).1
  rw [DensePriorSource.review,found,Option.map_some,Option.some.injEq] at bad
  refine ⟨four,found,?_⟩
  dsimp only
  cases got : DensePriorSource.produce (jobs 6) (App.parse x.owner).tops x.challenges four with
  | halted sent n why => exact .inl ⟨sent,n,why,rfl⟩
  | unaligned sent requests => exact .inr (.inl ⟨sent,requests,rfl⟩)
  | built g =>
    have wire : DensePriorReadback.rebuild g four (App.parse x.owner) x.challenges =
        some (DenseKeptWire.wire jobs (DensePriorReadback.contest tick policy)
          (App.parse x.owner) x.challenges) :=
      DensePriorSource.generated_wire (jobs := jobs) checked loc got tick policy
    refine .inr (.inr ⟨g,rfl,?_,wire⟩)
    cases test : DensePriorReadback.associate x g four with
    | none =>
      simp only [DensePriorReadback.associate,wire,Bind.bind,Option.bind_some,pure] at test
      contradiction
    | some value =>
      cases value with
      | false => rfl
      | true =>
        have yes := (DensePriorSource.decided (x := x) (d := four) (jobs 6)).mpr ⟨g,got,test⟩
        rw [bad] at yes
        contradiction

theorem site_read (site : Site js os policy tick i f g t xs d j) :
    f.s.c.reads.take 31 = (ConcreteActions.Event.work
      (Blake.hashes.chain f.s.seed xs) (low (winner j)) (high (winner j)) 19 1).read
        ConcreteBlocks.transcript ∧
    d = Statement.workSeed (Blake.hashes.chain f.s.seed xs)
      (low (winner j)) (high (winner j)) := by
  obtain ⟨_,_,draw⟩ := site.draw
  obtain ⟨mid,dest,com,gate,_⟩ := draw.replay
  obtain ⟨_,len,_,seed,tail,_,_,read,_⟩ := DenseWhir.commit_words com
  have nonce : mid.c.tape = low (winner j) :: high (winner j) :: g.s.c.tape := by
    rw [tail,site.prefixEq,List.drop_left' len]
  have seen := DenseFoldResidual.gateWords gate nonce
  rw [seed,read] at seen
  obtain ⟨l,h,_,atNonce,digest⟩ := draw.tape
  rw [site.prefixEq,List.drop_left' len] at atNonce
  obtain ⟨loEq,more⟩ := List.cons.inj atNonce
  have hiEq := (List.cons.inj more).1
  exact ⟨seen,by rw [loEq,hiEq,digest]⟩

theorem no_extra_verdict {last : Fold} {ks : List Nat} {v : Verdict}
    (h : Span js os policy tick i f t ks last v) :
    v = .linked ∨ ∃ k, k < ks.length ∧ v = .mismatch (i+k) := by
  rcases outcome h with all | ⟨k,_,_,_,_,_,_,_,_,_,lt,why,_⟩
  · exact .inl all.1
  · exact .inr ⟨k,lt,why⟩

def seventhAction (x : ActionReadback.Data) :=
  ((x.actions.drop 17177).take 29).drop 11

def seventhTape (x : ActionReadback.Data) (a : Initial) :=
  (x.proof.drop (a.wire.length + 20)).take 18

theorem body (site : Site js os policy tick i f g t xs d j) :
    (f.s.c.actions.take 29).drop 11 = xs ∧ f.s.c.tape.take 18 = xs := by
  obtain ⟨_,_,draw⟩ := site.draw
  obtain ⟨_,_,com,_⟩ := draw.replay
  have len : (([0,BitVec.ofNat 32 f.s.c.prior,BitVec.ofNat 32 18] : Words) ++
      List.ofFn f.s.seed).length = 11 := by
    rw [List.length_append,List.length_ofFn]
    all_goals rfl
  refine ⟨?_,draw.words.1.symm⟩
  change (f.s.c.actions.take (11+18)).drop 11 = xs
  rw [DenseQuerySender.action_words com,DenseQuerySender.earlierFrame,List.drop_left' len]

theorem seventh (checked : Checked (capture x bs) u s js os stop)
    (src : Base jobs x s q a) (tick : Nat) (policy : DenseCaller.Policy)
    (seen : DensePriorReadback.actionBody x = a.sixth) :
    ∃ (g : Fold) (d : Seed) (j : DenseWorkers.Job) (h : Fold) (b : Seed) (k : DenseWorkers.Job),
      let t := column s jobs
      let t' := push t (gamma d)
      let nextTick := (launch policy tick 5 a.machine).state.tick
      let file := a.machine.exportRows (winner j) d
      let msg := DensePriorReadback.reduceRows g file
      Site js os policy tick 5 s.post g t a.sixth d j ∧
      Echo policy tick 5 s.post g t a.sixth d j ∧
      file.length = 3960 ∧ DenseQuadratic.proposed msg = combined t' g ∧
      seventhTape x a = seventhAction x ∧
      Site js os policy nextTick 6 g h t' (seventhAction x) b k ∧
      ((seventhAction x ≠ msg ∧ verdictFor a x.proof tick policy = .mismatch 6 ∧
          Discrepancy t' g h (seventhAction x) b) ∨
        (seventhAction x = msg ∧ Echo policy nextTick 6 g h t' (seventhAction x) b k)) := by
  have read : Received x u s := checked.verified
  have cursor := DenseRegisteredPrior.action_cursor read
  obtain ⟨g,xs,d,j,site,alts⟩ := first_two checked src tick policy
  have six : xs = a.sixth := by
    rw [← seen,DensePriorReadback.actionBody,cursor,(body site).1]
  rcases alts with bad | ⟨_,agree,size,h,ys,b,k,second,comparison⟩
  · exact False.elim (bad.1 six)
  have tape : x.proof.drop (a.wire.length+20) = g.s.c.tape := by
    obtain ⟨_,_,draw⟩ := site.draw
    rw [← List.drop_drop,src.ordered,List.drop_left,site.prefixEq]
    change (xs ++ low (winner j) :: high (winner j) :: g.s.c.tape).drop (18+2) = _
    rw [← List.drop_drop,List.drop_left' draw.words.2.1]
    all_goals rfl
  have act : seventhAction x = ys := by
    change ((x.actions.drop (17148+29)).take 29).drop 11 = ys
    rw [← List.drop_drop,cursor,← site.rest.2,(body second).1]
  have proofWords : seventhTape x a = ys := by
    rw [seventhTape,tape,(body second).2]
  refine ⟨g,d,j,h,b,k,?_,?_,size,?_,proofWords.trans act.symm,?_,?_⟩
  · rw [← six]
    exact site
  · rw [← six]
    exact agree
  · rw [src.machine]
    exact (next_combined agree).2.1
  · rw [act]
    exact second
  · rw [act]
    exact comparison

#print axioms post_seed
#print axioms headerless
#print axioms claim_eq
#print axioms prior_basis
#print axioms payload
#print axioms rebuild_fields
#print axioms rebuilt
#print axioms base
#print axioms source_test
#print axioms other_rows
#print axioms rows_exact
#print axioms reduce_rows
#print axioms export_exact
#print axioms aligned_words
#print axioms ready_of
#print axioms launched
#print axioms first_stop
#print axioms replay_job
#print axioms consumed
#print axioms action_eq
#print axioms position
#print axioms paid
#print axioms terminal
#print axioms generated_step
#print axioms unmatched
#print axioms matched
#print axioms discrepancy
#print axioms echo
#print axioms block
#print axioms offered
#print axioms followed
#print axioms outcome
#print axioms scheduled
#print axioms row_length
#print axioms first_two
#print axioms generated_tail
#print axioms coverage
#print axioms paired
#print axioms three_point
#print axioms combined_eq
#print axioms combined_iff
#print axioms next_combined
#print axioms missing
#print axioms unavailable
#print axioms refusals
#print axioms site_read
#print axioms no_extra_verdict
#print axioms body
#print axioms seventh

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAfterSix
