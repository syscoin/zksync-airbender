import NativeWorkEntryBudget
import NativeWorkMemoryOccurrence
import NativeWorkAppDenseShift
import NativeWorkAppReduction
import NativeUnifiedExt
import NativeWorkAppDenseParabola
import NativeWorkAppDenseDepot
import NativeWorkAppDenseSerialFFT
import NativeWorkAppDenseGenConnect
import NativeWorkAppDenseBaseComplete
import NativeWorkAppDenseCaller
import NativeWorkAppDenseIssuedRun
import NativeWorkAppDenseKeptWire
import NativeWorkAppDenseOutside
import NativeWorkAppDenseQueryCall
import NativeWorkAppDenseSerial
import NativeWorkAppDensePhysicalPrefix
import NativeWorkVerifierReads
import NativeWorkQuantumConcreteGate
import NativeWorkAppDenseMixing
import NativeWorkAppDenseSignal
import NativeWorkAppDenseOpening
import NativeWorkAppDenseFifthDelivery
import NativeWorkAppDenseBaseCall
import NativeWorkAppDenseContest
import NativeWorkAppDenseCausal
import NativeWorkGkrEntry
import NativeWorkGkrPoint
import NativeWorkFirstJointResidual
import NativeWorkFirstResidual
import NativeWorkFirstSelection
import NativeWorkFirstAgreement
import NativeWorkFirstJoint
import NativeWorkFirstChronology
import NativeWorkFirstCoverage
import NativeWorkFirstAdaptive
import NativeWorkFirstAdmission
import NativeWorkActionReadback
import NativeWorkConcreteActions
import NativeWorkConcreteBlocks
import NativeWorkAppDensePriorSource
import NativeWorkAppDensePriorReadback
import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDenseFirstPopulation
import NativeWorkAppDenseFoldResidual
import NativeWorkAppDenseBaseError
import NativeWorkAppDenseReceived
import NativeWorkAppDensePaths
import NativeWorkAppDenseQuerySender
import NativeWorkAppDenseMixLaunch
import NativeWorkAppDenseMixTrace
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseMixedRetry
import NativeWorkAppDenseControl
import NativeWorkAppDenseDispatch
import NativeWorkAppDenseWorkers
import NativeWorkAppDenseWinners
import NativeWorkAppDenseWhir
import NativeWorkAppDenseGkr
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseLaunch
import NativeWorkAppDensePassage
import NativeWorkAppDenseGenReturn
import NativeWorkAppDensePrefixRead
import NativeWorkAppDensePrefixOnly
import NativeWorkAppDensePrefixCuts
import NativeWorkAppDensePrefixProject
import NativeWorkAppDensePrefixFold
import NativeWorkAppDenseHarvest
import NativeWorkAppDenseLookup
import NativeWorkAppDenseProposal
import NativeWorkAppDenseQuadratic
import NativeWorkAppDenseKeptTransfer
import NativeWorkAppDenseCausalSchedule
import NativeWorkAppDenseDomain
import NativeWorkAppDenseJournal
import NativeWorkAppDenseBatch
import NativeWorkAppDenseSavedCall
import NativeWorkAppDenseCascade
import NativeWorkAppDenseAffineBase
import NativeWorkAppDenseFirstRound
import NativeWorkAppDenseDriver
import NativeWorkAppDenseMix
import NativeWorkAppDenseEvalPairs

/-!
FF09 v33, b1d0553421bb700f130abf9297cb380f12f71b90. Lean 4.35.0.

Occurrence 1 is the batch gate, occurrence 2 the fold gate. Reconstruct
the caller's proposal before using the fold report. Compare the two
positional compression inputs, keeping the registered transcript and a
separate physical recording distinct. The concrete reconstruction never
stands in for a strategy on another table.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4600000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstReceipt

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf)
open Blocks.Concrete CPU.Bridge.Sequence
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open Observed (Observation)
open DenseWorkers (Job)
open DenseWhir (Fold)
open DenseReceived (Session Verified)
open DenseFirstPopulation (Receipt)
open DenseFoldResidual (Submission)
open DenseFirstSelection (Plan Parsed submission)
open DenseFirstResidual (Records readRow)
open DenseFirstJoint (Population chance sample)
open DenseFirstAdaptive (idleAt)
open DenseFirstChronology (Source clearing)
open DenseFirstCoverage (History)
open DenseCausalSchedule.Budget (Registry anywhere family)
open DenseFirstJointResidual (Early early evalAt)
open DenseGkrEntry (Program setupAt)
open DenseDispatch (Oracle Input input concrete)
open DensePrefixRead (chunk)
open DenseKeptTransfer (clears)
open DenseWinners (winner)
open DenseRegisteredPrior (Capture Checked)
open DenseBatchPosting (Setup Header sent batchInput Slot)
open DenseDomain (oracle)
open scoped Classical
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseBatch.mix Host.Tower.decode DenseQuadratic.line
attribute [local irreducible] DenseWhir.replay DenseWhir.front DenseWhir.registered
attribute [local irreducible] DenseWhir.begin? DenseWhir.foldOne DenseWhir.update DenseWhir.opens
attribute [local irreducible] DenseWhir.gate DenseWhir.commit DenseWhir.fresh DenseWhir.ordered
attribute [local irreducible] DenseDispatch.concrete DenseMix.run DenseJournal.search
attribute [local irreducible] DenseLaunch.gkr DenseDepot.build DenseSerialFFT.columns
attribute [local irreducible] DensePrefixOnly.recover DenseFirstRound.targetTable
attribute [local irreducible] DensePriorSource.foldRecord DensePriorSource.message
attribute [local irreducible] DenseProposal.packet DenseMixing.mix DenseBatch.gamma
attribute [local irreducible] DenseWorkers.advance DenseWorkers.inputs DenseWorkers.done
attribute [local irreducible] DenseGkr.plan DenseWhir.schedule
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseQueryCall.run

variable {U B K A D : Type} {m : Nat}
  {v : View} {e ref tape calls reads actions : Words}
  {s t : Session} {u w : Fold} {js : List Job} {st ev : List Byte}
  {j k : Job} {p : Plan} {d : Submission} {x : Population m}

/-! ## The verifier return is unique, including the retained hit list -/

theorem opening_unique {f z : Fold} {a : Ext.Elem} {l r : DenseBaseError.Receipt}
    (h : DenseBaseError.Recorded f z a l) (g : DenseBaseError.Recorded f z a r) : l = r := by
  have head := Prod.mk.inj (Option.some.inj (h.header.symm.trans g.header))
  have outside := h.outside
  rw [head.2] at outside
  have out := Prod.mk.inj (Option.some.inj (outside.symm.trans g.outside))
  have value := h.value
  rw [out.2] at value
  have msg := Prod.mk.inj (Option.some.inj (value.symm.trans g.value))
  have query := h.query
  rw [msg.2] at query
  have raw := Prod.mk.inj (Option.some.inj (query.symm.trans g.query))
  have fresh := h.fresh
  rw [raw.2] at fresh
  have next := Prod.mk.inj (Option.some.inj (fresh.symm.trans g.fresh))
  have read := h.read
  have hist := h.history
  unfold DenseBaseError.ctx DenseBaseError.first at read hist
  rw [next.1,raw.1,out.1,msg.1,next.2] at read hist
  have last := Option.some.inj (read.symm.trans g.read)
  have hits := (DensePaths.unique hist g.history).2
  cases l
  cases r
  rw [DenseBaseError.Receipt.mk.injEq]
  exact ⟨head.1,head.2,out.1,out.2,msg.1,msg.2,raw.1,raw.2,next.1,next.2,last,hits⟩

theorem unique (h : Verified v e ref tape calls reads actions u s)
    (g : Verified v e ref tape calls reads actions w t) : s = t ∧ u = w := by
  have front := Option.some.inj (h.front.symm.trans g.front)
  have lo := Option.some.inj (h.low.symm.trans g.low)
  have hi := Option.some.inj (h.high.symm.trans g.high)
  have init := h.begin_
  rw [front,lo,hi] at init
  have start := Option.some.inj (init.symm.trans g.begin_)
  have draw := h.draw.shape
  rw [start,g.draw.shape] at draw
  have point := List.cons.inj draw.symm
  have one := (DensePrefixFold.batch_at h).1.trans (DensePrefixFold.batch_at g).1.symm
  have words := (DensePrefixFold.folded h).1.trans (DensePrefixFold.folded g).1.symm
  have two := (DensePrefixFold.folded h).2.1.trans (DensePrefixFold.folded g).2.1.symm
  have step := h.fold
  rw [start] at step
  have nxt := (Prod.mk.inj (Option.some.inj (step.symm.trans g.fold))).1
  have update := h.update
  rw [nxt,two] at update
  have post := Option.some.inj (update.symm.trans g.update)
  have opened := h.receipt
  rw [nxt,post,two] at opened
  have same := opening_unique opened g.receipt
  refine ⟨?_,Option.some.inj ((DenseReceived.replay h).symm.trans (DenseReceived.replay g))⟩
  cases s
  cases t
  rw [Session.mk.injEq]
  exact ⟨front,lo,hi,start,one,point.1,point.2,words,two,nxt,same,post⟩

theorem read_session {cal : DenseFirstSelection.Calendars} {row : DenseFirstResidual.Row A}
    {y : ActionReadback.Data} (file : row.file = some (y.map bytesOf))
    (ok : (submission p.jobs y).ok = true)
    (ver : Verified (App.parse y.owner) y.challenges (ActionReadback.reference y)
      y.proof y.requests y.reads y.actions u s) (x : Population m) :
    ∃ src r, readRow cal p row x = some (src,r) ∧ src.jobs = p.jobs ∧
      r.session = s ∧ r.fold = u ∧ r.words = y.proof ∧ r.actions = y.actions := by
  let a := DenseFirstSelection.parse (submission p.jobs y) ok
  let pair := DenseFirstSelection.observed (cal p.code) (submission p.jobs y) a
  obtain ⟨hs,hu⟩ := unique a.check.verified ver
  refine ⟨pair.1,pair.2,?_,rfl,hs,hu,rfl,rfl⟩
  have rd : ActionReadback.unpack (y.map bytesOf) = some y :=
    ActionReadback.unpack_iff.mpr rfl
  simp only [readRow,DenseFirstSelection.select,file,rd,Option.bind_eq_bind,Option.bind,
    DenseFirstSelection.receive,dite_eq_left ok]
  all_goals rfl

/-! ## Registration forces the positional job projection

This step does not require a recorded worker completion. Later we use
a separate worker replay to identify the first passing serial probes. -/

theorem jobs_of_link {i : Nat} {ws : List DenseWhir.Work} {rs : List Observed.StartRow}
    {es : List Observed.Event} (h : DenseWhir.linked i ws rs es = true) :
    ∃ jobs, DenseWorkers.jobs ws es = some jobs := by
  induction ws generalizing i rs es with
  | nil =>
    have nil : es = [] := List.length_eq_zero_iff.mp (DenseWhir.linked_at h).2.1
    subst es
    exact ⟨[],rfl⟩
  | cons a ws ih =>
    cases rs with
    | nil => simp [DenseWhir.linked] at h
    | cons r rs =>
      cases es with
      | nil => simp [DenseWhir.linked] at h
      | cons event es =>
        cases es with
        | nil => simp [DenseWhir.linked] at h
        | cons report es =>
          cases report with
          | verification => simp [DenseWhir.linked,DenseWhir.recordOK] at h
          | search =>
            simp only [DenseWhir.linked,Bool.and_eq_true] at h
            obtain ⟨ys,tail⟩ := ih h.2
            rw [DenseWorkers.jobs,tail]
            exact ⟨_,rfl⟩

theorem job_plan (a : Parsed d) :
    ∃ jobs, DenseWorkers.inputs a.finalFold.s d.st d.ev = some jobs := by
  have ok := a.check.events
  unfold DenseWhir.matchEvents at ok
  cases pair : EventWire.checkPair d.st d.ev with
  | none => rw [pair] at ok; contradiction
  | some val =>
    obtain ⟨rs,es⟩ := val
    rw [pair] at ok
    change DenseWhir.linked 0 a.finalFold.s.history.reverse rs es = true at ok
    obtain ⟨ys,tail⟩ := jobs_of_link ok
    exact ⟨ys,by simp only [DenseWorkers.inputs,a.check.finished,pair,ok,tail,guard,
      ↓reduceIte,Bind.bind,pure,Option.bind_some]⟩

def foldRequest (seed : Seed) (ws : Words) : Input := ⟨Blake.hashes.chain seed ws,7⟩

def proofKey (j : Job) := Statement.workSeed j.seed j.key.lo j.key.hi

theorem slots (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) :
    Slot js 0 (DenseLookup.initial (DenseGkr.incoming v e)) ∧
    Slot js 1 (batchInput s.gkr.layer) ∧ Slot js 2 (foldRequest s.batchSeed s.words) := by
  have index := DenseMixLaunch.first_five h plan
  rw [DenseMixLaunch.earlier v e tape 9452 (le_refl _),DenseMixLaunch.seeds,
    DensePrefixCuts.layer v e tape (le_refl _),DensePrefixProject.reconstruct h.front,
    DensePrefixCuts.coefficients v e tape (le_refl _),DensePrefixFold.preFold,
    DensePrefixRead.absorb,← (DensePrefixFold.batch_at h).1,
    ← (DensePrefixFold.folded h).1] at index
  have size0 : (DenseGkr.incoming v e).words.size = 8 := by
    rw [DenseGkr.incoming]
    exact DenseCascade.ordinary_size _
  have size1 : s.gkr.layer.seed.words.size = 8 := by
    rw [← DensePrefixProject.reconstruct h.front]
    exact DenseBatchPosting.recovered_width _ _ _
  exact ⟨DenseBatchPosting.bind_slot (c := DenseLookup.initial (DenseGkr.incoming v e))
      plan (by decide : 0 < 5) size0 (by rw [index]; rfl),
    DenseBatchPosting.bind_slot (c := batchInput s.gkr.layer) plan (by decide : 1 < 5)
      size1 (by rw [index]; rfl),
    DenseBatchPosting.bind_slot (c := foldRequest s.batchSeed s.words)
      plan (by decide : 2 < 5) (GkrReads.chain_size s.batchSeed s.words) (by rw [index]; rfl)⟩

structure Positions (js : List Job) (s : Session) (tape : Words) (j k : Job) : Prop where
  batchAt : js[1]? = some j
  foldAt : js[2]? = some k
  first : input j = batchInput s.gkr.layer
  second : input k = foldRequest s.batchSeed s.words
  nonce1 : chunk tape 9294 2 = DenseQuerySender.nonce (winner j)
  nonce2 : chunk tape 9314 2 = DenseQuerySender.nonce (winner k)
  seed1 : s.batchSeed = proofKey j
  seed2 : s.foldSeed = proofKey k
  reply1 : j.digest = List.ofFn s.batchSeed
  reply2 : k.digest = List.ofFn s.foldSeed

theorem positions (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (pos : js[1]? = some j) (next : js[2]? = some k) : Positions js s tape j k := by
  obtain ⟨_,b,f⟩ := slots h plan
  have one := DensePriorReadback.from_slot pos b
  have two := DensePriorReadback.from_slot next f
  obtain ⟨a,c,_,d₁,d₂,_⟩ := DenseQuerySender.slots h plan
  rw [DenseQuerySender.paid,List.getElem?_map,List.getElem?_take_of_lt
    (by decide : 1 < 4),pos,Option.map_some] at a
  rw [DenseQuerySender.paid,List.getElem?_map,List.getElem?_take_of_lt
    (by decide : 2 < 4),next,Option.map_some] at c
  rw [DenseQuerySender.full,List.getElem?_map,List.getElem?_take_of_lt
    (by decide : 1 < 4),pos,Option.map_some] at d₁
  rw [DenseQuerySender.full,List.getElem?_map,List.getElem?_take_of_lt
    (by decide : 2 < 4),next,Option.map_some] at d₂
  have n₁ := (Option.some.inj a).symm
  have n₂ := (Option.some.inj c).symm
  have first : j.seed = s.gkr.layer.seed := congrArg Input.seed one
  have second : k.seed = Blake.hashes.chain s.batchSeed s.words := congrArg Input.seed two
  refine ⟨pos,next,one,two,n₁.trans (DensePriorSource.nonce_words j).symm,
    n₂.trans (DensePriorSource.nonce_words k).symm,?_,?_,
    Option.some.inj d₁,Option.some.inj d₂⟩
  · rewrite [(DensePrefixFold.batch_at h).1,DensePrefixFold.batch,DensePrefixRead.work,
      DensePrefixProject.reconstruct h.front,n₁,proofKey,first]
    rfl
  · rewrite [(DensePrefixFold.folded h).2.1,DensePrefixFold.foldKey,DensePrefixRead.work,
      DensePrefixFold.preFold,DensePrefixRead.absorb,← (DensePrefixFold.batch_at h).1,
      ← (DensePrefixFold.folded h).1,n₂,proofKey,second]
    rfl

theorem pair (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) :
    ∃ j k, Positions js s tape j k := by
  have len := (DenseWorkers.inputs_index plan).2.2.2.1
  have atB := List.getElem?_eq_getElem (show 1 < js.length by omega)
  have atF := List.getElem?_eq_getElem (show 2 < js.length by omega)
  exact ⟨_,_,positions h plan atB atF⟩

/-! ## The earlier cut. Two start/search pairs, before the fold search -/

def firstReport (ev : List Byte) : Option Job :=
  (EventWire.decode (ev.take 240)).bind fun rows => DensePriorSource.report rows 1

theorem report_cut {f : DenseWhir.State}
    (plan : DenseWorkers.inputs f st ev = some js) (pos : js[1]? = some j) :
    (ev.take 240).length = 240 ∧ firstReport ev = some j := by
  obtain ⟨done,link,_,_,rs,rows,log,_⟩ := DenseWorkers.inputs_index plan
  have read := EventWire.decode_iff.mpr (EventWire.checkPair_iff.mp log).1
  obtain ⟨fit,bytes⟩ := EventWire.encode_iff.mp (EventWire.decode_iff.mp read)
  have matched : DenseWhir.linked 0 f.history.reverse rs rows = true := by
    rw [DenseWhir.matchEvents,log] at link
    exact link
  have sizes := DensePriorSource.event_size 2 (i := 0) (ws := f.history.reverse)
    (rs := rs) (rows := rows) matched fit
  simp only [DenseWhir.finished,Bool.and_eq_true,beq_iff_eq] at done
  rw [done.2] at sizes
  have count : (EventWire.stream (rows.take 4)).length = 60 := sizes.trans (by decide)
  have len : (bytesOf (EventWire.stream (rows.take 4))).length = 240 := by
    rw [DenseEvalPairs.byte_size,count]
  have split : ev = bytesOf (EventWire.stream (rows.take 4)) ++
      bytesOf (EventWire.stream (rows.drop 4)) := by
    rw [← bytes]
    unfold EventWire.stream bytesOf
    rw [← List.flatMap_append,← List.flatMap_append,List.take_append_drop]
  have cut : ev.take 240 = bytesOf (EventWire.stream (rows.take 4)) := by
    rw [split,List.take_left' len]
  have small : (rows.take 4).all EventWire.fits = true :=
    List.all_eq_true.mpr fun a mem => List.all_eq_true.mp fit a (List.mem_of_mem_take mem)
  refine ⟨?_,?_⟩
  · rw [cut,len]
  · have rep := DensePriorSource.report_at plan read pos
    rw [firstReport,cut,EventWire.roundtrip small,Option.bind_some]
    unfold DensePriorSource.report at rep ⊢
    rw [List.getElem?_take_of_lt (show 2*1+1 < 4 by decide)]
    exact rep

def propose (job : Masks.Job) (l : Layer) (seed : Seed) :=
  DensePriorSource.message l (DensePriorSource.foldRecord job l seed)

/-- No nonce or action of job 2, no submitted quadratic, and no end
state is passed to this function. Input identity is checked separately. -/
def beforeFold (job : Masks.Job) (v : View) (e tape : Words) (ev : List Byte) : Option Words :=
  (firstReport ev).map fun j =>
    propose job (DensePrefixOnly.recover v e (tape.take 9294)) (proofKey j)

theorem causal {job job' : Masks.Job} {v' : View} {e' tape' : Words} {ev' : List Byte}
    (cols : job.cols = job'.cols) (tops : v.tops = v'.tops) (cap : v.init = v'.init)
    (ext : e = e') (front : tape.take 9294 = tape'.take 9294)
    (cut : ev.take 240 = ev'.take 240) :
    beforeFold job v e tape ev = beforeFold job' v' e' tape' ev' := by
  simp only [beforeFold,firstReport,cut,front,ext,propose,(DensePriorSource.same_fold cols).1,
    DensePrefixOnly.recover,DenseGkr.start,DenseGkr.incoming,tops,cap]

def proposal (jobs : Masks.Jobs) (s : Session) :=
  propose (jobs 6) s.gkr.layer s.batchSeed

theorem predicted (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (jobs : Masks.Jobs) :
    beforeFold (jobs 6) v e tape ev = some (proposal jobs s) ∧
    DenseFirstSelection.firstPayload jobs v e (tape.take 9296) = proposal jobs s ∧
    (actions.drop 16944).take 29 =
      DenseQuerySender.earlierFrame 52 18 (List.ofFn s.batchSeed) s.words := by
  obtain ⟨j,k,pos⟩ := pair h plan
  refine ⟨?_,?_,(DenseFirstAgreement.frames h).1⟩
  · rw [beforeFold,(report_cut plan pos.batchAt).2,Option.map_some,
      DensePrefixCuts.layer _ _ _ (le_refl 9294),DensePrefixProject.reconstruct h.front,
      ← pos.seed1,proposal]
  · unfold DenseFirstSelection.firstPayload
    rewrite [DensePrefixCuts.layer _ _ _ (by decide : 9294 ≤ 9296),
      DensePrefixProject.reconstruct h.front,DensePrefixCuts.previous _ _ _ (le_refl 9296),
      ← (DensePrefixFold.batch_at h).1]
    rfl

theorem as_packet (jobs : Masks.Jobs) (s : Session) (b : Setup)
    (job : b.job = jobs 6) (n : Nat) :
    proposal jobs s = (DenseFirstJointResidual.batch b concrete ⟨s.gkr.layer,n,s.batchSeed⟩).q := by
  let z : DenseSignal.Result :=
    ⟨s.gkr.layer,n,s.batchSeed,0,s.batchSeed,0,s.batchSeed⟩
  change proposal jobs s = DenseProposal.packet (DenseMixing.mix b.job (DenseBatch.gamma s.batchSeed))
    (DenseOpening.resume b.v b.e s.gkr.layer DenseProposal.blank n s.batchSeed)
  rw [job]
  refine (DensePriorSource.fold_message jobs b.v b.e z).trans ?_
  unfold DenseProposal.packet DenseParabola.message
  rfl

theorem value (jobs : Masks.Jobs) (s : Session) :
    evalAt s (proposal jobs s) = DenseFirstJointResidual.expected jobs s := by
  let b : Setup := ⟨jobs 6,⟨[],[],[],[],[]⟩,[],s.batchSeed,false⟩
  rw [as_packet jobs s b rfl 0]
  exact DenseFirstJointResidual.inputs_suffice (b₀ := b) (jobs := jobs) rfl s
    (u := ⟨s.gkr.layer,0,s.batchSeed⟩) ⟨rfl,rfl,rfl⟩ concrete

def test (jobs : Masks.Jobs) (s : Session) :=
  evalAt s s.words ≠ evalAt s (proposal jobs s) ∧
    DenseAffineBase.gap (DenseFirstRound.targetTable s jobs) s.post = 0

theorem test_iff (jobs : Masks.Jobs) (r : Receipt) :
    test jobs r.session ↔ clears r.session jobs := by
  rw [test,value,DenseFirstJointResidual.clearing_iff]

theorem different {jobs : Masks.Jobs} (yes : test jobs s) : s.words ≠ proposal jobs s :=
  fun eq => yes.1 (congrArg (evalAt s) eq)

/-! ## Read the two actual compression input blocks -/

open ConcreteActions (Frame)

def absorb (s : Session) : Frame := ⟨0,52,s.batchSeed.get,s.words⟩

theorem frame_at {es : List ConcreteActions.Event} {fs : List Frame}
    (h : Verified v e ref tape calls reads actions u s)
    (inv : ConcreteActions.Complete v e reads actions u es fs) :
    ∃ pre post, fs = pre ++ absorb s :: post ∧ pre.length = 708 ∧
      (ConcreteActions.rows pre).length = 754 := by
  let pre := fs.take 708
  have marks : pre.map Frame.mark = ConcreteActions.headPlan.flatMap ConcreteActions.Slot.marks := by
    unfold pre
    rw [List.map_take,inv.kinds,ConcreteActions.marks,
      ConcreteActions.plan,List.flatMap_append,List.take_left' ConcreteActions.stages.1]
  have size : pre.length = 708 := by
    rw [← List.length_map (f := Frame.mark),marks,ConcreteActions.stages.1]
  have n : (ConcreteActions.wire pre).length = 16944 := by
    rw [(ConcreteActions.lengths pre).1,marks,ConcreteActions.stages.2.1]
  have count : (ConcreteActions.rows pre).length = 754 := by
    rw [(ConcreteActions.lengths pre).2,marks,ConcreteActions.stages.2.2.1]
  have rest := (List.take_append_drop 708 fs).symm
  change fs = pre ++ fs.drop 708 at rest
  cases part : fs.drop 708 with
  | nil =>
    have short := congrArg List.length rest
    rw [part,List.append_nil,inv.count,size] at short
    contradiction
  | cons f tail =>
    rw [part] at rest
    have fit : ConcreteActions.Fits f.mark := by
      apply ConcreteActions.fits
      rw [← inv.kinds,rest,List.map_append,List.map_cons]
      exact List.mem_append_right _ List.mem_cons_self
    have stream : actions.drop 16944 = f.wire ++ ConcreteActions.wire tail := by
      rewrite [inv.actionWire,rest,ConcreteActions.wire_append,List.drop_left' n]
      rfl
    have cut : (actions.drop 16944).take 29 = (absorb s).wire := by
      rewrite [(DenseFirstAgreement.frames h).1,ConcreteActions.Frame.wire]
      change _ = [0,52,BitVec.ofNat 32 s.words.length] ++ List.ofFn s.batchSeed ++ s.words
      rewrite [h.draw.words.2.1]
      rfl
    have matchFrame : ConcreteActions.Fits (absorb s).mark := by
      change (0 : Word).toNat ≤ 2 ∧ s.words.length < 2^32
      rw [h.draw.words.2.1]
      decide
    have actual := ConcreteActions.take_wire f (ConcreteActions.wire tail) fit
    rw [← stream] at actual
    have check := ConcreteActions.take_wire (absorb s) ((actions.drop 16944).drop 29) matchFrame
    rw [← cut,List.take_append_drop] at check
    have eq := (Prod.mk.inj (Option.some.inj (actual.symm.trans check))).1
    rw [eq] at rest
    exact ⟨pre,tail,rest,size,count⟩

def lanes (a : ConcreteGate.State) (xs : Words) (j : Nat) :=
  (List.ofFn (ConcreteBlocks.row a xs j).address.2.1).map Fin.val

theorem lanes18 (a : ConcreteGate.State) (xs : Words) (len : xs.length = 18) :
    (lanes a xs 0 ++ lanes a xs 1).take 18 = xs.map (fun x => x.toNat) := by
  have sz (j : Nat) : (lanes a xs j).length = 16 := by
    rw [lanes,List.length_map,List.length_ofFn]
  have lane (j k : Nat) {lt : k < (lanes a xs j).length} :
      (lanes a xs j)[k]'lt = (xs[16*j+k]?.getD 0).toNat := by
    simp only [lanes,List.getElem_map,List.getElem_ofFn]
    exact congrArg Fin.val (ConcreteBlocks.row_lane a xs j ⟨k,by rw [sz] at lt; exact lt⟩)
  apply List.ext_getElem
  · rewrite [List.length_take,List.length_append,sz,sz,List.length_map,len]
    rfl
  intro i _ hi
  have inside : i < xs.length := by simpa only [List.length_map] using hi
  rw [List.getElem_take,List.getElem_map]
  by_cases small : i < (lanes a xs 0).length
  · rw [List.getElem_append_left small,lane,Nat.mul_zero,Nat.zero_add,
      List.getElem?_eq_getElem inside,Option.getD_some]
  · have big := Nat.le_of_not_lt small
    have eq : 16*1 + (i - (lanes a xs 0).length) = i := by rw [sz] at big ⊢; omega
    rw [List.getElem_append_right big,lane,eq,List.getElem?_eq_getElem inside,Option.getD_some]

def payload (log : List ActionReadback.Boundary) : Option (List Nat) := do
  let left ← log[754]?
  let right ← log[755]?
  return (left.message ++ right.message).take 18

theorem compressions {es : List ConcreteActions.Event} {fs : List Frame}
    (h : Verified v e ref tape calls reads actions u s)
    (inv : ConcreteActions.Complete v e reads actions u es fs)
    {log : List ActionReadback.Boundary}
    (record : ∀ (pre post : List Frame) (f : Frame) (j : Nat) (z : ConcreteBlocks.Entry),
      fs = pre ++ f::post → f.rows[j]? = some z →
      log[(ConcreteActions.rows pre).length+j]? =
        some (ActionReadback.boundary
          (ActionReadback.pack pre.length z (ConcreteBlocks.execute z.address)))) :
    payload log = some (s.words.map fun x => x.toNat) := by
  obtain ⟨pre,post,cut,_,count⟩ := frame_at h inv
  let a := ConcreteBlocks.seedState (VerifierReads.seedOf s.batchSeed.get)
  have two : ConcreteBlocks.count s.words = 2 := by
    rewrite [ConcreteBlocks.count,h.draw.words.2.1]
    rfl
  have row (i : Nat) (lt : i < 2) :
      (absorb s).rows[i]? = some (ConcreteBlocks.row a s.words i) := by
    change (ConcreteBlocks.timeline a s.words)[i]? = _
    exact ConcreteBlocks.timeline_at a s.words i (by rw [two]; exact lt)
  have left := record pre post (absorb s) 0 _ cut (row 0 (by decide))
  have right := record pre post (absorb s) 1 _ cut (row 1 (by decide))
  rw [count,Nat.add_zero] at left
  rw [count,show 754+1 = 755 from rfl] at right
  simp only [payload,left,right,Bind.bind,Option.bind_some,pure]
  exact congrArg some (lanes18 a s.words h.draw.words.2.1)

theorem word_inj {xs ys : Words}
    (eq : xs.map (fun w => w.toNat) = ys.map (fun w => w.toNat)) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at eq
    | cons b ys =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at eq
      exact congrArg₂ List.cons (BitVec.eq_of_toNat_eq eq.1) (ih eq.2)

/-- Only populated, ordered blocks can pass. The earlier event report
and the two later blocks are read from disjoint input buffers. -/
def compareProposal (job : Masks.Job) (v : View) (e tape : Words) (ev : List Byte)
    (log : List ActionReadback.Boundary) : Bool :=
  match beforeFold job v e tape ev, payload log with
  | some ws, some raw => decide (raw = ws.map (fun x => x.toNat))
  | _,_ => false

theorem measured_iff (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) (jobs : Masks.Jobs)
    {log : List ActionReadback.Boundary} (read : payload log = some (s.words.map fun x => x.toNat)) :
    compareProposal (jobs 6) v e tape ev log = true ↔ s.words = proposal jobs s := by
  simp only [compareProposal,(predicted h plan jobs).1,read,decide_eq_true_eq]
  exact ⟨word_inj,fun eq => congrArg (List.map (fun x : Word => x.toNat)) eq⟩

/-- Distinct supplied coefficients can lead to the same recorded
request. Keep that case without assigning any probability to it. -/
def changed (jobs : Masks.Jobs) (s : Session) (k : Job) :=
  input k ≠ foldRequest s.batchSeed (proposal jobs s)

def sameRequest (jobs : Masks.Jobs) (s : Session) (k : Job) :=
  input k = foldRequest s.batchSeed (proposal jobs s) ∧
  s.words ≠ proposal jobs s ∧
  Blake.hashes.chain s.batchSeed s.words = Blake.hashes.chain s.batchSeed (proposal jobs s)

theorem alternatives {jobs : Masks.Jobs} (pos : Positions js s tape j k)
    (bad : s.words ≠ proposal jobs s) :
    (changed jobs s k ∨ sameRequest jobs s k) ∧ ¬ (changed jobs s k ∧ sameRequest jobs s k) := by
  refine ⟨?_,fun both => both.1 both.2.1⟩
  by_cases eq : input k = foldRequest s.batchSeed (proposal jobs s)
  · exact Or.inr ⟨eq,bad,congrArg Input.seed (pos.second.symm.trans eq)⟩
  · exact Or.inl eq

variable {c : Capture} {os : List Observation} {stop : DenseWorkers.State}

/-- The winning nonce at position 1 is forced by the ordered failed
attempts. No query or outside nonce is used by this serial search. -/
theorem serial (ok : Checked c u s js os stop) (pos : Positions js s c.tape j k) :
    DensePriorSource.first (batchInput s.gkr.layer) = some (winner j) ∧
    DenseHarvest.answer (DenseJournal.search (batchInput s.gkr.layer) concrete).value =
      some (winner j,s.batchSeed) ∧
    DenseRegisteredPrior.Occurrence js os 1 j ∧ DenseRegisteredPrior.Occurrence js os 2 k := by
  have win := DensePriorReadback.serial ok pos.batchAt (cfg := batchInput s.gkr.layer)
    (by decide : 11 ≤ 16) pos.first
  have digest := (DenseHarvest.concrete_return (c := batchInput s.gkr.layer)
    (by decide : 11 ≤ 16) win).1
  have eq : s.batchSeed = DensePriorReadback.reply j := by
    rewrite [(DensePrefixFold.batch_at ok.verified).1,DensePrefixFold.batch,DensePrefixRead.work,
      DensePrefixProject.reconstruct ok.verified.front,pos.nonce1,digest]
    rfl
  refine ⟨DensePriorSource.serial_at ok pos.batchAt (cfg := batchInput s.gkr.layer)
    (by decide : 11 ≤ 16) pos.first,?_,
    DenseRegisteredPrior.occurrence ok.plan ok.steps ok.done pos.batchAt,
    DenseRegisteredPrior.occurrence ok.plan ok.steps ok.done pos.foldAt⟩
  rw [eq]
  exact win

/-- The comparison uses the actual byte parser, action inventory, and
two indexed samples. It implies full receipt agreement for the first
proposal, without a successful fifth dispatch or a generator hypothesis. -/
theorem boundary {raw : ActionReadback.Raw} {parts : List ActionReadback.Bytes}
    {log : List ActionReadback.Boundary} {out : ActionReadback.Result}
    (ok : ActionReadback.checkBoundary raw parts log = some out)
    (jobs : Masks.Jobs) :
    ∃ (y : ActionReadback.Data) (s : Session) (os : List Observation) (j k : Job),
      raw = y.map bytesOf ∧
      Checked (DensePriorReadback.capture y parts.flatten) out.plan.fold s out.plan.jobs os
        out.last.worker ∧
      Positions out.plan.jobs s y.proof j k ∧
      DenseRegisteredPrior.Occurrence out.plan.jobs os 1 j ∧
      DenseRegisteredPrior.Occurrence out.plan.jobs os 2 k ∧
      payload log = some (s.words.map fun a => a.toNat) ∧
      (compareProposal (jobs 6) (App.parse y.owner) y.challenges y.proof (bytesOf y.events) log = true ↔
        s.words = proposal jobs s) ∧
      (clears s jobs →
        compareProposal (jobs 6) (App.parse y.owner) y.challenges y.proof (bytesOf y.events) log = false ∧
        evalAt s s.words ≠ evalAt s (proposal jobs s) ∧
        (changed jobs s k ∨ sameRequest jobs s k)) := by
  obtain ⟨y,es,obs,file,proof,_,_,samples⟩ := ActionReadback.boundary_sound ok
  obtain ⟨s,run⟩ := DenseRegisteredPrior.inspect (DensePriorReadback.inspected proof)
  obtain ⟨j,k,pos⟩ := pair run.verified run.plan
  have view : App.parse y.owner = out.plan.view :=
    (App.canonical_owner proof.bound.entry.owner).2.2.2.2
  have ver : Verified (App.parse y.owner) y.challenges (ActionReadback.reference y)
      y.proof y.requests y.reads y.actions out.plan.fold s := run.verified
  have ver' := ver
  rw [view] at ver'
  have read := compressions ver' proof.bound.inventory samples
  have link := measured_iff ver proof.bound.jobs jobs read
  have done := (serial run pos).2.2
  refine ⟨y,s,obs,j,k,file,run,pos,done.1,done.2,read,link,?_⟩
  intro yes
  have failed := (test_iff jobs (DenseFirstAgreement.receiptOf ver)).mpr yes
  have ne : s.words ≠ proposal jobs s := different failed
  exact ⟨Bool.eq_false_iff.mpr (fun matchLog => ne (link.mp matchLog)),failed.1,
    (alternatives pos ne).1⟩

/-! ## The registered mixed caller up to the launch of job 2 -/

open DensePhysicalPrefix (Forced)
open DenseMixTrace (posted)

theorem forced_prefix {a b : DenseDriver.Cursor} {xs : List Observation}
    {before after : DenseWorkers.State}
    (auth : ∀ y ∈ js, DenseControl.Authorized y) (path : Forced js a xs b)
    (held : DenseWorkers.Holds js before) (cur : DenseControl.view before = a)
    (steps : os.foldlM DenseWorkers.advance before = some after) (late : 4 ≤ after.sid) :
    ∃ tail, os = xs ++ tail := by
  induction path generalizing before os with
  | nil => exact ⟨os,rfl⟩
  | @cons z choice node tail last small narrow go row _ ih =>
    cases os with
    | nil =>
      have eq : before = after := Option.some.inj steps
      have id : before.sid = z.sid := congrArg DenseDriver.Cursor.sid cur
      rw [eq] at id
      omega
    | cons o rest =>
      simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
      obtain ⟨mid,one,more⟩ := steps
      obtain ⟨cmd,y,erase,nxt,state,recordedEq,_⟩ := DenseControl.transition auth held one
      rw [cur] at nxt
      rw [← recordedEq] at erase
      have same := DensePhysicalPrefix.unique_choice narrow go nxt row erase
      subst cmd
      have eq := Option.some.inj (go.symm.trans nxt)
      subst y
      obtain ⟨ys,wire⟩ := ih ((DenseWorkers.advances one).jobs js held) state.symm more
      exact ⟨ys,by rewrite [← recordedEq,wire]; rfl⟩

def through (b : Setup) (l : Layer) (n : Nat) : List DenseMixTrace.Row :=
  (DenseBatchPosting.startRows b concrete ++
    DenseBatchPosting.serialRows concrete (batchInput l) 1 6 n) ++ [.worker (.start 2)]

theorem observed_prefix {b : Setup}
    (ok : Checked c u s js os stop) (pos : Positions js s c.tape j k)
    (zero : Slot js 0 (DenseLookup.initial b.start)) :
    ∃ tail, os = (through b s.gkr.layer (winner j)).flatMap DenseMixTrace.events ++ tail := by
  have start : Forced js DenseDriver.boot
      ((DenseBatchPosting.startRows b concrete).flatMap DenseMixTrace.events) ⟨6,1,.idle⟩ := by
    rw [DenseBatchPosting.startRows,List.flatMap_append,DenseBatchPosting.regular_events,
      List.append_nil]
    exact DensePhysicalPrefix.serial 0 (by decide : 0 < 4) (by decide : 0 ≤ 16) zero
      (DenseLookup.always concrete b.start) (by decide)
  obtain ⟨_,one,two⟩ := slots ok.verified ok.plan
  have win := (serial ok pos).2.1
  obtain ⟨atEnd,lt,_⟩ := DenseHarvest.returned (c := batchInput s.gkr.layer)
    (by decide : 11 ≤ 16) win
  have middle := DensePhysicalPrefix.serial 6 (by decide : 1 < 4)
    (by decide : 11 ≤ 16) one atEnd lt
  have last := DensePhysicalPrefix.misses (n := 0) (6+2*winner j+6) (by decide : 2 < 4)
    (by decide : 7 ≤ 16) two (Nat.zero_le _) (fun _ lt => (Nat.not_lt_zero _ lt).elim)
  have path := DensePhysicalPrefix.chain (DensePhysicalPrefix.chain start middle) last
  have large : 4 ≤ stop.sid := by rw [ok.discarded.2.1]; decide
  rw [through,List.flatMap_append,List.flatMap_append]
  exact forced_prefix (before := {rest := js}) (DenseControl.admitted ok.plan ok.steps ok.done)
    path rfl rfl ok.steps large

/-- The raw leading comparison ends before either batch nonce limb.
In particular no seed or proposal equality is supplied by the caller.
Only the two owner fields consumed at this stage need agree. -/
theorem recovered {b : Setup} {jobs : Masks.Jobs} (job : b.job = jobs 6)
    (hdr : Header b concrete) (top : Masks.TopOK b.v.tops = true)
    (eight : b.v.tops.length = 8) (ext : b.e = e)
    (h : Verified v e ref tape calls reads actions u s)
    (raw : tape.take 9294 = (sent b concrete).sent) :
    (sent b concrete).status = .ready s.gkr.layer ∧ b.v.tops = v.tops ∧
      b.v.init = v.init ∧ b.start = DenseGkr.incoming v e := by
  have room := DenseGkrPosted.front_room h.front
  have length : (sent b concrete).sent.length = 9294 := by
    rw [← raw,List.length_take,Nat.min_eq_left room.2.2]
  have reach := DenseLaunch.through b.v b.e jobs concrete top hdr.2
  unfold DenseBatchPosting.sent at raw length ⊢
  rw [job] at raw length ⊢
  cases status : (DenseLaunch.gkr (jobs 6) b.v b.e concrete).value.status with
  | stopped =>
    rw [DensePassage.Reaches,status] at reach
    change (DenseLaunch.gkr (jobs 6) b.v b.e concrete).value.sent.length < 9294 at reach
    rw [length] at reach
    exact (Nat.lt_irrefl _ reach).elim
  | ready l =>
    obtain ⟨_,_,_,wire,_⟩ := DenseGenConnect.whole (v := b.v) (e := b.e)
      (jobs := jobs) (b := l) hdr.2 status
    have header : (b.v.tops ++ b.v.init).length = 136 := by
      have wide := hdr.2
      rw [DenseCausal.lead,List.length_append] at wide
      change _ + 2 = 138 at wide
      omega
    have stream := congrArg (List.take 136) raw
    rw [List.take_take,show min 136 9294 = 136 by decide,
      DenseFirstAgreement.statement h,wire,DenseCausal.lead,
      List.append_assoc (b.v.tops ++ b.v.init),List.append_assoc (b.v.tops ++ b.v.init),
      List.take_left' header] at stream
    have tops : b.v.tops = v.tops := by
      calc
        b.v.tops = (b.v.tops ++ b.v.init).take 8 := (List.take_left' eight).symm
        _ = (v.tops ++ v.init).take 8 := by rw [stream]
        _ = v.tops := List.take_left' room.1
    rw [tops] at stream
    have cap : b.v.init = v.init := (List.append_cancel_left stream).symm
    have port := (DenseGenReturn.complete (v := b.v) (e := b.e)
      (jobs := jobs) (b := l) top hdr.2 status).2.2
    have layer : s.gkr.layer = l := by
      have eq : tape.take 9294 =
          (DenseLaunch.gkr (jobs 6) b.v b.e concrete).value.sent.take 9294 :=
        raw.trans (List.take_of_length_le length.le).symm
      have agree : DensePrefixOnly.recover v e tape = DensePrefixOnly.recover b.v b.e tape := by
        simp only [DensePrefixOnly.recover,DenseGkr.start,DenseGkr.incoming,tops,cap,ext]
      exact (DensePrefixProject.reconstruct h.front).symm.trans
        (agree.trans ((DensePrefixProject.local_to_prefix b.v b.e eq).trans port))
    refine ⟨by rw [layer],tops,cap,?_⟩
    rw [hdr.1,DenseGkrPosted.initial_eq,DenseGkr.incoming,DenseGkr.incoming,tops,cap,ext]

def reached (s : Session) (j : Job) : Early := ⟨s.gkr.layer,winner j,s.batchSeed⟩

theorem posting (m : Nat) {b : Setup} {jobs : Masks.Jobs}
    (job : b.job = jobs 6) (hdr : Header b concrete)
    (pos : Positions js s tape j k)
    (zero : Slot js 0 (DenseLookup.initial b.start))
    (on : early b concrete = some (reached s j)) :
    let rows := through b s.gkr.layer (winner j)
    let g := DenseMixedRetry.result concrete (batchInput s.gkr.layer) 6 1
      (DenseBatchPosting.startFrame b concrete) (winner j)
    let z := DenseFirstJointResidual.batch b concrete (reached s j)
    DenseBatchPosting.batchAt b g.history = some z ∧
    z.q = proposal jobs s ∧
    DenseBatchPosting.prior m b g.history =
      .worker (.launch (foldRequest s.batchSeed (proposal jobs s))) ∧
    (posted (DenseBatchPosting.prior m b) js rows DenseMix.boot ↔
      input k = foldRequest s.batchSeed (proposal jobs s)) := by
  intro rows g z
  have one : Slot js 1 (batchInput s.gkr.layer) := by
    rw [Slot,List.getElem?_map,pos.batchAt,Option.map_some,pos.first]
  have first : DenseBatchPosting.First b js := by
    rw [DenseBatchPosting.First,List.head?_eq_getElem?]
    rw [Slot,List.getElem?_map] at zero
    exact zero
  obtain ⟨ready,win⟩ := (DenseFirstJointResidual.early_iff ..).mp on
  have start := DenseBatchPosting.begin_fold (A := fun ys => Slot ys 2 z.work)
    m hdr ready win (fun _ same => same)
  have span := DenseFirstJointResidual.second_report m hdr on
  have msg : z.q = proposal jobs s := (as_packet jobs s b job (winner j)).symm
  have launch : DenseBatchPosting.prior m b g.history =
      .worker (.launch (foldRequest s.batchSeed (proposal jobs s))) := by
    rw [← msg]
    exact start.1.launch
  refine ⟨span.2,msg,launch,?_⟩
  change posted (DenseBatchPosting.prior m b) js
    ((DenseBatchPosting.startRows b concrete ++
      DenseBatchPosting.serialRows concrete (batchInput (reached s j).layer) 1 6
        (reached s j).nonce) ++ [.worker (.start 2)]) DenseMix.boot ↔ _
  rw [span.1.post rfl js ⟨first,one⟩ [.worker (.start 2)]]
  change posted (DenseBatchPosting.prior m b) js [.worker (.start 2)] g ↔ _
  rw [DenseMixTrace.posted,launch,DenseMixTrace.requests,DenseControl.erase,
    List.getElem?_map,pos.foldAt,Option.map_some,Option.map_some,DenseMixTrace.posted,
    and_true,Option.some.injEq,DenseDriver.Choice.launch.injEq,eq_comm]

/-! ## Physical source and caller

The worker comparison needs the lookup and batch probes, including
losses. A launch at position 2 can certify the request. A comparison of
the occupied lanes additionally certifies the coefficients themselves.
-/

def launched (m : Nat) (b : Setup) (js : List Job) (s : Session) (j : Job) :=
  posted (DenseBatchPosting.prior m b) js (through b s.gkr.layer (winner j)) DenseMix.boot

def historyAt (b : Setup) (s : Session) (j : Job) :=
  (DenseMixedRetry.result concrete (batchInput s.gkr.layer) 6 1
    (DenseBatchPosting.startFrame b concrete) (winner j)).history

structure Linked (m : Nat) (b : Setup) (jobs : Masks.Jobs) (s : Session)
    (js : List Job) (os : List Observation) (j k : Job) : Prop where
  on : early b concrete = some (reached s j)
  physical : ∃ tail, os = (through b s.gkr.layer (winner j)).flatMap DenseMixTrace.events ++ tail
  read : DenseBatchPosting.batchAt b (historyAt b s j) = some (DenseFirstJointResidual.batch b concrete (reached s j))
  message : (DenseFirstJointResidual.batch b concrete (reached s j)).q = proposal jobs s
  issued : DenseBatchPosting.prior m b (historyAt b s j) =
    .worker (.launch (foldRequest s.batchSeed (proposal jobs s)))
  launch : launched m b js s j ↔ input k = foldRequest s.batchSeed (proposal jobs s)
  split : clears s jobs →
    (¬ launched m b js s j ∧ changed jobs s k) ∨
    (launched m b js s j ∧ sameRequest jobs s k)

theorem linked (m : Nat) {b : Setup} {jobs : Masks.Jobs}
    (ok : Checked c u s js os stop) (pos : Positions js s c.tape j k)
    (job : b.job = jobs 6) (hdr : Header b concrete)
    (top : Masks.TopOK b.v.tops = true) (eight : b.v.tops.length = 8)
    (ext : b.e = c.e) (front : c.tape.take 9294 = (sent b concrete).sent) :
    Linked m b jobs s js os j k := by
  obtain ⟨ready,_,_,init⟩ := recovered job hdr top eight ext ok.verified front
  have zero : Slot js 0 (DenseLookup.initial b.start) := by
    rw [init]
    exact (slots ok.verified ok.plan).1
  have on : early b concrete = some (reached s j) :=
    (DenseFirstJointResidual.early_iff ..).mpr ⟨ready,(serial ok pos).2.1⟩
  obtain ⟨read,msg,issue,launch⟩ := posting m job hdr pos zero on
  refine ⟨on,observed_prefix (b := b) ok pos zero,read,msg,issue,launch,?_⟩
  intro yes
  have ne := different ((test_iff jobs (DenseFirstAgreement.receiptOf ok.verified)).mpr yes)
  rcases (alternatives pos ne).1 with diff | same
  · exact Or.inl ⟨fun postedOk => diff (launch.mp postedOk),diff⟩
  · exact Or.inr ⟨launch.mpr same.1,same⟩

open DenseGkrEntry (produced compareWords)

/-- This comparison stops at the last GKR word. It takes neither the
batch nonce, the submitted quadratic, nor the reply at the fold gate. -/
def frontCheck (src : Source) (y : ActionReadback.Data) : Bool :=
  decide (src.extra = y.challenges ∧
    y.proof.take 9294 = (sent (setupAt src concrete) concrete).sent)

theorem front_iff (src : Source) (y : ActionReadback.Data) :
    frontCheck src y = true ↔ src.extra = y.challenges ∧
    y.proof.take 9294 = (sent (setupAt src concrete) concrete).sent := by
  rw [frontCheck,decide_eq_true_eq]

/-- The first 330 words are already fixed at the six-command cut.
The continuation policy in the wire lemma is arbitrary. -/
theorem head_at (q : Program U B K) (m : Nat) {src : Source}
    {y : ActionReadback.Data} (live : (q.live concrete).value = some src)
    (front : frontCheck src y = true)
    (room : 9294 ≤ y.proof.length) :
    compareWords (DenseGkrEntry.entry q m 6 produced concrete).value y.challenges y.proof = true := by
  obtain ⟨ext,wire⟩ := (front_iff src y).mp front
  have len : (sent (setupAt src concrete) concrete).sent.length = 9294 := by
    rw [← wire,List.length_take,Nat.min_eq_left room]
  have part (a : DenseContest.Policy) :
      (DenseGkrEntry.packet src (setupAt src concrete).v
        (DenseGkrEntry.columns src (setupAt src concrete).v)).words = y.proof.take 330 := by
    obtain ⟨tail,eq⟩ := DenseGkrPosted.actual_words src.jobs a src.base src.extra concrete
    change DenseGkrPosted.wire src.jobs a src.base src.extra concrete =
      (sent (setupAt src concrete) concrete).sent ++ tail at eq
    have first := congrArg (List.take 9294) eq
    rw [List.take_left' len,← wire] at first
    have small := congrArg (List.take 330) first
    simp only [List.take_take,show min 330 9294 = 330 by decide] at small
    exact (DenseGkrEntry.generated_wire src a concrete).trans small
  apply (DenseGkrEntry.compare_iff _ (submission src.jobs y)).mpr
  rw [DenseGkrEntry.generated q m 6 live le_rfl]
  exact ⟨ext,part ⟨0,0,fun _ => none⟩⟩

/-- A checked physical record and a certified memory occurrence can
be compared without granting either record provenance from the other.
The source comparison and the two compression samples are separate.
On a match the selected receipt uses the same full session as the
boundary replay and the same quadratic as the posted caller. -/
theorem registered (q : Program U B K)
    {o : DenseFirstAdmission.Opening} {w₀ : DenseFirstCoverage.Recipe}
    (slot : DenseFirstResidual.Slot q.commands q.bound.app.scope q.table o w₀)
    {z : MemoryOccurrence.Block}
    (cert : DenseFirstSelection.Certified (DenseFirstResidual.input o w₀).input
      (DenseFirstSelection.clock q.bound q.engine) z)
    {row : DenseFirstResidual.Row A} {raw : ActionReadback.Raw}
    {parts : List ActionReadback.Bytes} {log : List ActionReadback.Boundary} {out : ActionReadback.Result}
    (file : row.file = some raw) (ok : ActionReadback.checkBoundary raw parts log = some out)
    (x : Population m) :
    let p := DenseFirstResidual.input o w₀
    ∃ (src : Source) (y : ActionReadback.Data) (v : Source) (r : Receipt)
      (os : List Observation) (j k : Job),
      (q.live concrete).value = some src ∧ src.jobs = p.jobs ∧ src.base = p.input.view ∧
      src.extra = z.job.reduced ∧ raw = y.map bytesOf ∧ readRow q.calendar p row x = some (v,r) ∧ v.jobs = p.jobs ∧
      r.fold = out.plan.fold ∧ r.words = y.proof ∧ r.actions = y.actions ∧
      Checked (DensePriorReadback.capture y parts.flatten) out.plan.fold r.session
        out.plan.jobs os out.last.worker ∧
      Positions out.plan.jobs r.session y.proof j k ∧
      (compareProposal (p.jobs 6) (App.parse y.owner) y.challenges y.proof
        (bytesOf y.events) log = true ↔ r.session.words = proposal p.jobs r.session) ∧
      (frontCheck src y = true →
        let b := setupAt src concrete
        compareWords (DenseGkrEntry.entry q m 6 produced concrete).value y.challenges y.proof = true ∧
        ¬ (submission p.jobs y).bad ∧
        Linked m b p.jobs r.session out.plan.jobs os j k ∧
        (compareProposal (p.jobs 6) (App.parse y.owner) y.challenges y.proof
          (bytesOf y.events) log = true →
          r.session.words = (DenseFirstJointResidual.batch b concrete (reached r.session j)).q ∧
          launched m b out.plan.jobs r.session j ∧ ¬ clears r.session p.jobs)) := by
  intro p
  have reg : q.plan = some p := slot.index
  obtain ⟨src,live,jobs,base,ext,_⟩ := DenseGkrEntry.physical q reg cert m
  obtain ⟨y,s,obs,j,k,rawEq,checked,pos,_,_,_,iffLog,_⟩ := boundary ok p.jobs
  obtain ⟨v,r,hit,family,same,fold,proof,actions⟩ := read_session (cal := q.calendar)
    (p := p) (y := y) (row := row) (u := out.plan.fold) (s := s)
    (file.trans (congrArg some rawEq)) checked.registered checked.verified x
  refine ⟨src,y,v,r,obs,j,k,live,jobs,base,ext,rawEq,hit,family,fold,proof,actions,?_⟩
  rw [same]
  refine ⟨checked,pos,iffLog,?_⟩
  intro front b
  have head := head_at q m live front (DenseGkrPosted.front_room checked.verified.front).2.2
  have good : ¬ (submission p.jobs y).bad := by
    intro bad
    obtain ⟨_,_,_,_,_,_,run,_⟩ := DenseGkrEntry.mismatch_ledger bad
    exact DenseGkrEntry.generated_gap q m 6 (H := concrete) reg
      (d := submission p.jobs y) rfl run bad.2
      ((DenseGkrEntry.compare_iff _ (submission p.jobs y)).mp head)
  obtain ⟨e,pre⟩ := (front_iff src y).mp front
  have top : Masks.TopOK src.base.tops = true := by
    rw [base]
    exact DenseFirstJointResidual.from_slot (b := q.bound) slot
  have link : Linked m b p.jobs s out.plan.jobs obs j k :=
    linked m (b := b) (jobs := p.jobs) checked pos (congrFun jobs 6)
      (DenseGkrEntry.setup_header src concrete) top src.top e pre
  refine ⟨head,good,link,?_⟩
  intro agree
  have words := iffLog.mp agree
  refine ⟨words.trans link.message.symm,link.launch.mpr ?_,?_⟩
  · rw [pos.second,words]
  · intro yes
    exact different ((test_iff p.jobs (DenseFirstAgreement.receiptOf checked.verified)).mpr yes)
      words

/-! ## Comparison even when the two receipts were submitted independently

The post state may depend on opening data beyond word 9316. Its
relevant new information is one field value computed from the final
window of the authenticated reader. This calculation needs neither a
generator nor a distribution assumption.
-/

def contribution (jobs : Masks.Jobs) (s : Session) :=
  DenseShift.offset (DenseFirstRound.targetTable s jobs) 23 s.opening.last

def discrepancyAt (jobs : Masks.Jobs) (s : Session) :=
  evalAt s s.words - DenseFirstJointResidual.expected jobs s

theorem before_update (r : Receipt) (jobs : Masks.Jobs) :
    DenseAffineBase.gap (DenseFirstRound.targetTable r.session jobs) r.session.next =
      discrepancyAt jobs r.session := by
  have pt := r.verified.batch.point.symm.trans r.verified.draw.shape
  obtain ⟨one,empty,_⟩ := r.verified.batch.init
  have bal := DenseFirstRound.balance r.verified jobs
  rw [DenseFirstRound.atFold,DenseFirstRound.quadratic,DenseQuadratic.delta,
    DenseQuadratic.honest,one,empty,DenseQuadratic.lines,add_zero,Polynomial.eval_sub] at bal
  rw [← bal]
  unfold discrepancyAt DenseFirstJointResidual.expected DenseFirstJointResidual.target
  rewrite [pt]
  rfl

theorem after_update (r : Receipt) (jobs : Masks.Jobs) :
    DenseAffineBase.gap (DenseFirstRound.targetTable r.session jobs) r.session.post =
      discrepancyAt jobs r.session + contribution jobs r.session := by
  obtain ⟨dim,_,_,empty⟩ := DenseReceived.fields r.verified
  rw [← before_update r jobs,r.verified.receipt.result]
  simp only [DenseAffineBase.gap,DenseShift.finish,DenseQuadratic.truth,contribution,
    DenseShift.offset,Reduction.model_add,dim,empty,DenseQuadratic.terms]
  ring

/-- Comparison up to and including the second nonce. Top words and
initial cap are recovered from the tape. No equality of views, calls,
actions, subsequent openings or remaining proof suffixes is required. -/
def common (r t : Receipt) :=
  r.external = t.external ∧ r.words.take 9316 = t.words.take 9316

theorem projections {r t : Receipt} (matchHead : common r t) :
    r.view.tops = t.view.tops ∧ r.view.init = t.view.init ∧
    r.session.gkr.layer = t.session.gkr.layer ∧ r.session.batchSeed = t.session.batchSeed ∧
    r.session.words = t.session.words ∧ r.session.foldSeed = t.session.foldSeed := by
  obtain ⟨ext,wire⟩ := matchHead
  have header := congrArg (List.take 136) wire
  simp only [List.take_take,show min 136 9316 = 136 by decide,
    DenseFirstAgreement.statement r.verified,DenseFirstAgreement.statement t.verified] at header
  have top : r.view.tops = t.view.tops := by
    calc
      r.view.tops = (r.view.tops ++ r.view.init).take 8 :=
        (List.take_left' (DenseGkrPosted.front_room r.verified.front).1).symm
      _ = (t.view.tops ++ t.view.init).take 8 := by rw [header]
      _ = t.view.tops := List.take_left' (DenseGkrPosted.front_room t.verified.front).1
  rw [top] at header
  have cap : r.view.init = t.view.init := List.append_cancel_left header
  obtain ⟨l,b,w,f⟩ := DenseFirstJointResidual.first_fields r
  obtain ⟨l',b',w',f'⟩ := DenseFirstJointResidual.first_fields t
  have same : DensePrefixOnly.recover r.view r.external (r.words.take 9316) =
      DensePrefixOnly.recover t.view t.external (t.words.take 9316) := by
    simp only [DensePrefixOnly.recover,DenseGkr.start,DenseGkr.incoming,top,cap,ext,wire]
  refine ⟨top,cap,l.trans (same.trans l'.symm),?_,w.trans ?_,?_⟩
  · rw [b,b',DensePrefixFold.batch,DensePrefixFold.batch,same,wire]
  · rw [wire,w']
  · simp only [f,f',DensePrefixFold.foldKey,DensePrefixFold.preFold,DensePrefixFold.batch,
      wire,ext,DensePrefixOnly.recover,DenseGkr.start,DenseGkr.incoming,top,cap]

theorem comparison {r t : Receipt} (matchHead : common r t) (jobs : Masks.Jobs) :
    discrepancyAt jobs r.session = discrepancyAt jobs t.session ∧
    DenseAffineBase.gap (DenseFirstRound.targetTable r.session jobs) r.session.post -
      DenseAffineBase.gap (DenseFirstRound.targetTable t.session jobs) t.session.post =
        contribution jobs r.session - contribution jobs t.session := by
  obtain ⟨_,_,l,b,w,f⟩ := projections matchHead
  have equal : discrepancyAt jobs r.session = discrepancyAt jobs t.session := by
    unfold discrepancyAt evalAt DenseFirstJointResidual.expected
    rw [l,b,w,f]
  refine ⟨equal,?_⟩
  rewrite [after_update r,after_update t,equal]
  ring

theorem transfer_iff {r t : Receipt} {jobs : Masks.Jobs}
    (matchHead : common r t) (yes : clears r.session jobs) :
    clears t.session jobs ↔ contribution jobs r.session = contribution jobs t.session := by
  obtain ⟨equal,diff⟩ := comparison matchHead jobs
  have nz := yes.1
  rw [before_update r,equal] at nz
  rw [yes.2] at diff
  rw [clears,before_update t,and_iff_right nz]
  constructor
  · intro zero
    apply sub_eq_zero.mp
    rw [← diff,zero,sub_self]
  · intro equalCost
    rw [equalCost,sub_self,zero_sub,neg_eq_zero] at diff
    exact diff

open EntryBudget (owners)
open DenseFirstJointResidual (debt gap)

variable (q : Program U B K) (plan : Plan) (h : Records m A) (history : History m D)

/-- Keep every independent clearing with its ordinal. For a common
family the deficit concerns a missing file, unequal prefix or a
different returned contribution at *every* matching occurrence. -/
def separated (x : Population m) :=
  ∀ (i : Nat) row a r, (history x).rows[i]? = some row → row.work = some a →
    row.receipt = some r → clears r.session (family a) → family a = plan.jobs →
    ∀ y ∈ (h x).rows, ∀ v t, readRow q.calendar plan y x = some (v,t) →
      common r t → contribution plan.jobs r.session ≠ contribution plan.jobs t.session

theorem independent {x : Population m}
    (miss : gap (idleAt plan.input.view) q.live (owners q) q.calendar plan h history x) :
    separated q plan h history x := by
  have absent := ((DenseFirstResidual.independent_iff _ _ _ _ _ _ _).mp miss.2).2.1
  intro _ _ a r _ _ _ yes same y mem v t read front equal
  obtain ⟨_,_,_,_,_,_,jobs,_⟩ := DenseFirstSelection.observedAt
    (cal := q.calendar) (p := plan) (raw := fun _ => y.file) (x := x) read
  rw [same] at yes
  refine absent ⟨y,mem,v,t,read,?_⟩
  rw [jobs]
  exact (transfer_iff front yes).mpr equal

/-! ## Exact accounting of the registered files -/

/-- Direct comparison before the two fold nonce words. Unlike the
compression comparison this requires no worker-side capture. -/
def wireCheck (plan : Plan) (y : ActionReadback.Data) : Bool :=
  decide (beforeFold (plan.jobs 6) (App.parse y.owner) y.challenges y.proof (bytesOf y.events) =
    some (chunk y.proof 9296 18))

def finding (plan : Plan) (y : ActionReadback.Data) (changeKey : Bool) :=
  ∃ (a : Parsed (submission plan.jobs y)) (js : List Job) (j k : Job),
    DenseWorkers.inputs a.finalFold.s (bytesOf y.starts) (bytesOf y.events) = some js ∧
    Positions js a.session y.proof j k ∧ firstReport (bytesOf y.events) = some j ∧
    beforeFold (plan.jobs 6) (App.parse y.owner) y.challenges y.proof (bytesOf y.events) =
      some (proposal plan.jobs a.session) ∧
    test plan.jobs a.session ∧
    (if changeKey then changed plan.jobs a.session k else sameRequest plan.jobs a.session k) ∧
    wireCheck plan y = false ∧
    (∀ parts log out, ActionReadback.checkBoundary (y.map bytesOf) parts log = some out →
      compareProposal (plan.jobs 6) (App.parse y.owner) y.challenges y.proof
        (bytesOf y.events) log = false)

def found (plan : Plan) (h : Records m A) (changeKey : Bool) (x : Population m) :=
  ∃ (i : Nat) (row : DenseFirstResidual.Row A) (y : ActionReadback.Data),
    (h x).rows[i]? = some row ∧ row.file = some (y.map bytesOf) ∧ finding plan y changeKey

theorem incompatible (y : ActionReadback.Data) :
    ¬ (finding plan y true ∧ finding plan y false) := by
  rintro ⟨⟨a,js,j,k,run,pos,_,_,_,diff,_⟩,⟨b,ys,i,l,run',pos',_,_,_,same,_⟩⟩
  obtain ⟨sess,fold⟩ := unique a.check.verified b.check.verified
  rw [fold,run'] at run
  have eq := pos.foldAt
  rw [← Option.some.inj run,pos'.foldAt] at eq
  change changed plan.jobs a.session k at diff
  change sameRequest plan.jobs b.session l at same
  rw [sess,← Option.some.inj eq] at diff
  exact diff same.1

theorem finding_of_clear {y : ActionReadback.Data} (a : Parsed (submission plan.jobs y))
    (yes : clears a.session plan.jobs) : ∃ key, finding plan y key := by
  obtain ⟨js,run⟩ := job_plan a
  obtain ⟨j,k,pos⟩ := pair a.check.verified run
  have proof := (predicted a.check.verified run plan.jobs).1
  have fail := (test_iff plan.jobs (DenseFirstAgreement.receiptOf a.check.verified)).mpr yes
  have ne : a.session.words ≠ proposal plan.jobs a.session := different fail
  have result : wireCheck plan y = false := by
    apply Bool.eq_false_iff.mpr
    intro eq
    unfold wireCheck at eq
    have val := of_decide_eq_true eq
    have payloadEq : proposal plan.jobs a.session = chunk y.proof 9296 18 :=
      Option.some.inj (proof.symm.trans val)
    exact ne ((DensePrefixFold.folded a.check.verified).1.trans payloadEq.symm)
  have physical : ∀ parts log out, ActionReadback.checkBoundary (y.map bytesOf) parts log =
      some out → compareProposal (plan.jobs 6) (App.parse y.owner) y.challenges y.proof
        (bytesOf y.events) log = false := by
    intro parts log out checked
    obtain ⟨z,s',_,_,_,raw,ok,_,_,_,_,_,bad⟩ := boundary checked plan.jobs
    have decode : ActionReadback.unpack (y.map bytesOf) = some y :=
      ActionReadback.unpack_iff.mpr rfl
    have eq : y = z := Option.some.inj (decode.symm.trans (ActionReadback.unpack_iff.mpr raw))
    subst z
    exact (bad ((DenseFirstSelection.sameClear a.check.verified ok.verified plan.jobs).mp yes)).1
  rcases (alternatives pos ne).1 with changedKey | retained
  · exact ⟨true,a,js,j,k,run,pos,(report_cut run pos.batchAt).2,proof,fail,changedKey,
      result,physical⟩
  · exact ⟨false,a,js,j,k,run,pos,(report_cut run pos.batchAt).2,proof,fail,retained,
      result,physical⟩

theorem found_iff (x : Population m) :
    (∃ key, found plan h key x) ↔ DenseFirstResidual.observed q.calendar plan h x := by
  constructor
  · rintro ⟨_,i,row,y,atI,file,a,_,_,_,_,_,_,_,fail,_⟩
    obtain ⟨src,r,hit,jobs,same,_⟩ := read_session (p := plan) (y := y)
      (cal := q.calendar) file a.check.registration a.check.verified x
    refine ⟨row,List.mem_iff_getElem?.mpr ⟨i,atI⟩,src,r,hit,?_⟩
    rw [jobs,same]
    exact (test_iff plan.jobs (DenseFirstAgreement.receiptOf a.check.verified)).mp fail
  · rintro ⟨row,mem,src,r,read,yes⟩
    obtain ⟨_,y,a,file,unpacked,obs,jobs,_⟩ := DenseFirstSelection.observedAt
      (cal := q.calendar) (p := plan) (raw := fun _ => row.file) (x := x) read
    have sess : a.session = r.session :=
      congrArg (fun z : Source × Receipt => z.2.session) obs
    rw [jobs,← sess] at yes
    obtain ⟨key,fault⟩ := finding_of_clear plan a yes
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨key,i,row,y,atI,file.trans (congrArg some (ActionReadback.unpack_iff.mp unpacked)),fault⟩

/-! ## The two source cuts and the GKR branch -/

/-- Matching exactly the accesses through entry fixes both the memory
choice (including absence) and the entire six-command result. -/
theorem source_at_cut (space : 1712 ≤ m+10) (H G : Oracle)
    (fits : DenseDriver.Fits G (DenseGkrEntry.entry q m 6 produced H).log) :
    q.live H = q.live G ∧ DenseGkrEntry.entry q m 6 produced H = DenseGkrEntry.entry q m 6 produced G := by
  have same := (DenseGkrEntry.committed q space 6 produced H G fits).1
  change DenseDriver.Fits G ((q.live H).log ++
    (DenseGkrEntry.follow m 6 produced (q.live H).value H).log) at fits
  exact ⟨(DenseGkrEntry.live_spec q space).ok.replay H G
    ((DenseDriver.appended ..).mp fits).1,same⟩

theorem stopped (x : Population m) (n : Nat)
    (stop : (q.live (oracle (sample x))).value = none) :
    DenseGkrEntry.entry q m n produced (oracle (sample x)) =
        ⟨none,(q.live (oracle (sample x))).log⟩ ∧
    ∀ (i : Nat) row, (h x).rows[i]? = some row →
      let attached := DenseFirstResidual.attach q.calendar plan q.live x row
      (DenseFirstResidual.project q.calendar plan q.live h x).rows[i]? = some attached ∧
      attached.work = none ∧ attached.receipt = (readRow q.calendar plan row x).map Prod.snd := by
  refine ⟨DenseGkrEntry.no_source q m n produced stop,?_⟩
  intro i row pos attached
  refine ⟨?_,?_,rfl⟩
  · rw [(DenseFirstResidual.census q.calendar plan q.live h x).2.2 i,pos,Option.map_some]
  · simp [attached,DenseFirstResidual.attach,stop]

theorem short_run (n : Nat) {H : Oracle} {src : Source}
    (on : (q.live H).value = some src) (earlyStop : n < 6) (e tape : Words) :
    (DenseGkrEntry.entry q m n produced H).log = (q.live H).log ++
      (DenseBatchPosting.publicWith n m src.jobs src.base src.extra src.select H).log ∧
    compareWords (DenseGkrEntry.entry q m n produced H).value e tape = false := by
  rw [DenseGkrEntry.interrupted q m n produced on earlyStop]
  exact ⟨rfl,rfl⟩

/-- No inference about another table is made from a physical record.
For *fixed submitted bytes*, each generated entry independently implies
the correct reference when its 330-word comparison succeeds. -/
def firstBad (x : Population m) :=
  ∃ d, DenseGkrEntry.selected plan h x d ∧ d.bad ∧
    (∀ (width n : Nat) (H : Oracle),
      compareWords (DenseGkrEntry.entry q width n produced H).value d.e d.tape = false) ∧
    ∀ src : Source, (q.live concrete).value = some src →
      d.e ≠ src.extra ∨ d.tape.take 9294 ≠ (sent (setupAt src concrete) concrete).sent

theorem firstBad_iff (reg : q.plan = some plan) (x : Population m) :
    firstBad q plan h x ↔ DenseGkrEntry.discrepancy plan h x := by
  constructor
  · rintro ⟨d,sel,bad,_⟩
    exact ⟨d,sel,bad⟩
  · rintro ⟨d,sel,bad⟩
    obtain ⟨_,_,_,proof,_,_,run,_⟩ := DenseGkrEntry.mismatch_ledger bad
    have failed (width n : Nat) (H : Oracle) :
        compareWords (DenseGkrEntry.entry q width n produced H).value d.e d.tape = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      exact DenseGkrEntry.generated_gap q width n (H := H) reg
        (DenseGkrEntry.selected_jobs sel) run bad.2 ((DenseGkrEntry.compare_iff _ d).mp yes)
    refine ⟨d,sel,bad,failed,?_⟩
    intro src live
    obtain ⟨_,_,_,atFile⟩ := sel
    obtain ⟨_,y,_,_,ext,_,words,_⟩ := DenseGkrEntry.file_fields atFile
    by_cases eq : d.e = src.extra
    · refine Or.inr ?_
      intro wire
      have front : frontCheck src y = true :=
        (front_iff src y).mpr ⟨eq.symm.trans ext,by rw [← words,wire]⟩
      have len := (DenseGkrPosted.front_room proof.verified.front).2.2
      rw [words] at len
      have yes := head_at q m live front len
      rw [← ext,← words,failed] at yes
      contradiction
    · exact Or.inl eq

/-! ## One disjoint residual on the unmodified population

An occurrence may repeat. Distinct files in one history can exhibit
both request cases. Priority only assigns the sample to a summand.
The original lists, their ordinal witnesses and the independent history
remain in all definitions.
-/

inductive Category where
  | changedKey
  | retainedKey
  | independentFile
  | reference

def missing (x : Population m) :=
  gap (idleAt plan.input.view) q.live (owners q) q.calendar plan h history x

def classified (x : Population m) : Category → Prop
  | .changedKey => found plan h true x
  | .retainedKey => ¬ found plan h true x ∧ found plan h false x
  | .independentFile => missing q plan h history x ∧ separated q plan h history x
  | .reference => ¬ found plan h true x ∧ ¬ found plan h false x ∧
      ¬ missing q plan h history x ∧ firstBad q plan h x

theorem gap_excludes (x : Population m) (lost : missing q plan h history x) :
    ¬ found plan h true x ∧ ¬ found plan h false x := by
  have absent := ((DenseFirstResidual.independent_iff _ _ _ _ _ _ _).mp lost.2).2.1
  have deny (key : Bool) : ¬ found plan h key x :=
    fun yes => absent ((found_iff q plan h x).mp ⟨key,yes⟩)
  exact ⟨deny true,deny false⟩

theorem disjoint (x : Population m) (i j : Category)
    (hi : classified q plan h history x i) (hj : classified q plan h history x j) : i = j := by
  have excl := gap_excludes q plan h history x
  cases i <;> cases j <;> first | rfl | (simp only [classified] at hi hj; exfalso; tauto)

def residual (x : Population m) :=
  sample x ∉ EntryBudget.first q plan m ∧ ∃ tag, classified q plan h history x tag

theorem due_iff (n : Nat) (space : 1712 ≤ m+10) (reg : q.plan = some plan)
    (x : Population m) :
    EntryBudget.due q plan n produced h history x ↔ residual q plan h history x := by
  rw [EntryBudget.generated_due q plan n h history space reg x,residual]
  apply and_congr_right
  intro off
  have unpaid : sample x ∉ DenseFirstJointResidual.paid m (idleAt plan.input.view)
      q.live (owners q) :=
    fun hit => off (DenseFirstJointResidual.carrier_iff.mpr (Or.inl hit))
  have eq : debt (idleAt plan.input.view) q.live (owners q) q.calendar plan h x ↔
      ∃ key, found plan h key x := by
    rw [DenseFirstJointResidual.debt_iff,and_iff_left unpaid,found_iff q plan h x]
  rw [eq]
  constructor
  · intro event
    by_cases first : found plan h true x
    · exact ⟨.changedKey,first⟩
    by_cases second : found plan h false x
    · exact ⟨.retainedKey,first,second⟩
    by_cases lost : missing q plan h history x
    · exact ⟨.independentFile,lost,independent q plan h history lost⟩
    rcases event with ⟨key,hit⟩ | miss | ⟨d,sel,bad,_⟩
    · cases key with
      | false => exact (second hit).elim
      | true => exact (first hit).elim
    · exact (lost miss).elim
    · exact ⟨.reference,first,second,lost,(firstBad_iff q plan h reg x).mpr ⟨d,sel,bad⟩⟩
  · rintro ⟨tag,hit⟩
    cases tag with
    | changedKey => exact Or.inl ⟨true,hit⟩
    | retainedKey => exact Or.inl ⟨false,hit.2⟩
    | independentFile => exact Or.inr (Or.inl hit.1)
    | reference =>
      obtain ⟨d,sel,bad,failed,_⟩ := hit.2.2.2
      exact Or.inr (Or.inr ⟨d,sel,bad,failed m n (oracle (sample x))⟩)

/-- The very same event and price, including the independent history,
all alarms and both searches. This is a rewrite of the residual of
EntryBudget.generated. There is no second population transfer. -/
theorem price (n : Nat) (g : Registry) (mix : DenseMix.Policy m) (limit : Nat)
    (space : 1712 ≤ m+10) (reg : q.plan = some plan) :
    chance (EntryBudget.event q plan h history g mix limit) ≤
      chance (residual q plan h history) + (DenseFirstJoint.units 1 : ℚ) / 2^209 := by
  have eq : EntryBudget.due q plan n produced h history = residual q plan h history :=
    funext fun x => propext (due_iff q plan h history n space reg x)
  have bound := EntryBudget.generated q plan n h history g mix limit space reg
  rw [eq] at bound
  exact bound

/-! ## A check on the raw records

A missing or undecodable row has its own result. A false result is
only a necessary warning. The proof above never assigns it a rate.
The generated comparison can use the six-command cut even when the
budget's actual command count is smaller, as a separate deterministic
comparison. It does not add any calls to that budget.
-/

def inspectRow (width : Nat) (H : Oracle) (row : DenseFirstResidual.Row A) : Option Bool :=
  (row.file.bind ActionReadback.unpack).map fun y =>
    wireCheck plan y && compareWords (DenseGkrEntry.entry q width 6 produced H).value y.challenges y.proof

theorem inspect_at (width : Nat) (H : Oracle) {row : DenseFirstResidual.Row A}
    {y : ActionReadback.Data} (file : row.file = some (y.map bytesOf)) :
    inspectRow q plan width H row = some (wireCheck plan y &&
      compareWords (DenseGkrEntry.entry q width 6 produced H).value y.challenges y.proof) := by
  have read : ActionReadback.unpack (y.map bytesOf) = some y :=
    ActionReadback.unpack_iff.mpr rfl
  rw [inspectRow,file,Option.bind_some,read,Option.map_some]

theorem captured_check (width : Nat) {row : DenseFirstResidual.Row A}
    {y : ActionReadback.Data} {src : Source}
    (file : row.file = some (y.map bytesOf))
    {parts : List ActionReadback.Bytes} {log : List ActionReadback.Boundary} {out : ActionReadback.Result}
    (ok : ActionReadback.checkBoundary (y.map bytesOf) parts log = some out)
    (live : (q.live concrete).value = some src) (front : frontCheck src y = true) :
    inspectRow q plan width concrete row = some true ↔
      compareProposal (plan.jobs 6) (App.parse y.owner) y.challenges y.proof
        (bytesOf y.events) log = true := by
  obtain ⟨z,s,_,_,_,raw,ok',_,_,_,_,agree,_⟩ := boundary ok plan.jobs
  have read : ActionReadback.unpack (y.map bytesOf) = some y := ActionReadback.unpack_iff.mpr rfl
  have same : y = z := Option.some.inj (read.symm.trans (ActionReadback.unpack_iff.mpr raw))
  subst z
  have head := head_at q width live front (DenseGkrPosted.front_room ok'.verified.front).2.2
  have predict : beforeFold (plan.jobs 6) (App.parse y.owner) y.challenges y.proof
      (bytesOf y.events) = some (proposal plan.jobs s) :=
    (predicted ok'.verified ok'.plan plan.jobs).1
  have words : s.words = chunk y.proof 9296 18 := (DensePrefixFold.folded ok'.verified).1
  rw [inspect_at q plan width concrete file,head,Bool.and_true,Option.some.injEq,
    wireCheck,decide_eq_true_eq,predict,Option.some.injEq,← words,agree,eq_comm]

def warnings (H : Oracle) (x : Population m) :=
  some false ∈ (h x).rows.map (inspectRow q plan m H)

theorem file_warning {x : Population m} {key : Bool} (hit : found plan h key x)
    (H : Oracle) : warnings q plan h H x := by
  obtain ⟨i,row,y,pos,file,_,_,_,_,_,_,_,_,_,_,no,_⟩ := hit
  apply List.mem_map.mpr
  refine ⟨row,List.mem_iff_getElem?.mpr ⟨i,pos⟩,?_⟩
  rw [inspect_at q plan m H file,no,Bool.false_and]

theorem reference_warning {x : Population m} (hit : firstBad q plan h x)
    (H : Oracle) : warnings q plan h H x := by
  obtain ⟨d,⟨i,row,pos,atFile⟩,_,failed,_⟩ := hit
  obtain ⟨_,y,file,_,ext,_,tape,_⟩ := DenseGkrEntry.file_fields atFile
  apply List.mem_map.mpr
  refine ⟨row,List.mem_iff_getElem?.mpr ⟨i,pos⟩,?_⟩
  rw [inspect_at q plan m H file,← ext,← tape,failed,Bool.and_false]

/-- Even one oracle with no negative checks removes all three
registered alternatives at this sample. Independent submissions still
need their own accounting, including when no file was returned. -/
theorem audited (n : Nat) (space : 1712 ≤ m+10) (reg : q.plan = some plan)
    (x : Population m) (H : Oracle) (ok : ¬ warnings q plan h H x) :
    EntryBudget.due q plan n produced h history x ↔
      sample x ∉ EntryBudget.first q plan m ∧
        missing q plan h history x ∧ separated q plan h history x := by
  rw [due_iff q plan h history n space reg x,residual]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨tag,hit⟩
    cases tag with
    | changedKey => exact (ok (file_warning q plan h hit H)).elim
    | retainedKey => exact (ok (file_warning q plan h hit.2 H)).elim
    | independentFile => exact hit
    | reference => exact (ok (reference_warning q plan h hit.2.2.2 H)).elim
  · exact fun yes => ⟨.independentFile,yes⟩

/-! ## A sufficient source observation, independent of the boundary test

Project the actual transmitted prefix, including the case in which
the fold search returns no nonce. There is no need to hypothesize an
answer to the fold search, a fifth winner or the reader's proposal.
-/

theorem emitted (jobs : Masks.Jobs) (pol : DenseContest.Policy)
    (base : View) (e : Words) (H : Oracle) {a : Early}
    (on : early (DenseBatchPosting.config jobs base e false H) H = some a) :
    let b := DenseBatchPosting.config jobs base e false H
    ∃ tail, DenseGkrPosted.wire jobs pol base e H =
      ((sent b H).sent ++ DenseQuerySender.nonce a.nonce) ++ ((DenseFirstJointResidual.batch b H a).q ++ tail) := by
  intro b
  let v := DenseSavedCall.source jobs base H
  have origin : (DenseIssuedRun.run jobs pol base e H).value.prior =
      (DenseQueryCall.run pol (jobs 6) v e H).value :=
    (DenseBaseCall.chronology (DenseAffineBase.leaves jobs) pol (jobs 6)
      (DenseBaseComplete.view (DenseSerialFFT.columns jobs) base) e H).1
  have keep (xs ys : Words) (n : Nat) (r : DenseDriver.Result) :
      ∃ t, DenseProposal.sent xs ys n r = (xs ++ DenseQuerySender.nonce n) ++ (ys ++ t) := by
    unfold DenseProposal.sent
    split
    · exact ⟨[],by rewrite [List.append_nil]; rfl⟩
    · unfold DenseProposal.appendNonce
      rw [List.append_assoc]
      exact ⟨_,rfl⟩
  obtain ⟨ready,win⟩ := (DenseFirstJointResidual.early_iff ..).mp on
  have issued : ∃ t, (DenseProposal.produce (jobs 6) v e H).value.words =
      ((sent b H).sent ++ DenseQuerySender.nonce a.nonce) ++ ((DenseFirstJointResidual.batch b H a).q ++ t) := by
    have ok : (DenseLaunch.gkr (jobs 6) v e H).value.status = .ready a.layer := ready
    rw [DenseProposal.issued ok win]
    exact keep _ _ _ _
  obtain ⟨_,one⟩ := issued
  obtain ⟨_,two⟩ := DenseGkrPosted.outside_append (jobs 6) v e H
  obtain ⟨_,three⟩ := DenseGkrPosted.query_append pol (jobs 6) v e H
  rw [DenseGkrPosted.wire,DenseBaseCall.transmitted,origin,three,two,one]
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

/-- A real capture is compared with only the emitted words preceding
the fold nonce. The verifier supplies the lower length bound. A stopped
GKR sender cannot meet that bound by appending a later transcript. -/
theorem posted_agreement (width : Nat) (jobs : Masks.Jobs) (pol : DenseContest.Policy)
    (base : View) (top : Masks.TopOK base.tops = true) (eight : base.tops.length = 8)
    (ok : Checked c u s js os stop) (pos : Positions js s c.tape j k)
    (wire : c.tape.take 9314 = (DenseGkrPosted.wire jobs pol base c.e concrete).take 9314) :
    let b := DenseBatchPosting.config jobs base c.e false concrete
    c.tape.take 9294 = (sent b concrete).sent ∧ Linked width b jobs s js os j k ∧
      s.words = (DenseFirstJointResidual.batch b concrete (reached s j)).q ∧ launched width b js s j ∧
      s.words = proposal jobs s ∧ ¬ clears s jobs := by
  intro b
  have hdr : Header b concrete := ⟨rfl,DenseGkrPosted.lead_size jobs base concrete eight⟩
  have room := DenseGkrPosted.front_room ok.verified.front
  have first := congrArg (List.take 9294) wire
  simp only [List.take_take,show min 9294 9314 = 9294 by decide] at first
  let view := DenseSavedCall.source jobs base concrete
  have shape : Masks.TopOK view.tops = true := top
  have reaches := DenseLaunch.through view c.e jobs concrete shape hdr.2
  have len : (sent b concrete).sent.length = 9294 := by
    cases status : (DenseLaunch.gkr (jobs 6) view c.e concrete).value.status with
    | stopped n why =>
      rw [DensePassage.Reaches,status] at reaches
      have small : (sent b concrete).sent.length < 9294 := reaches
      have halted : DenseGkrPosted.wire jobs pol base c.e concrete = (sent b concrete).sent :=
        DenseGkrPosted.stopped_wire jobs pol base c.e concrete status
      have size := congrArg List.length first
      rw [halted,List.length_take,List.length_take,Nat.min_eq_left room.2.2,
        Nat.min_eq_right small.le] at size
      exact size.symm
    | ready l =>
      rw [DensePassage.Reaches,status] at reaches
      exact reaches.1
  obtain ⟨tail,append⟩ := DenseGkrPosted.actual_words jobs pol base c.e concrete
  change DenseGkrPosted.wire jobs pol base c.e concrete = (sent b concrete).sent ++ tail at append
  rw [append,List.take_left' len] at first
  have link := linked width (b := b) (jobs := jobs) ok pos rfl hdr top eight rfl first
  obtain ⟨rest,full⟩ := emitted jobs pol base c.e concrete link.on
  let msg := (DenseFirstJointResidual.batch b concrete (reached s j)).q
  have lenMsg : msg.length = 18 :=
    DenseProposal.width (DenseMixing.mix b.job (DenseBatch.gamma s.batchSeed))
      (DenseOpening.resume b.v b.e s.gkr.layer DenseProposal.blank (winner j) s.batchSeed)
  have skip : ((sent b concrete).sent ++ DenseQuerySender.nonce (winner j)).length = 9296 := by
    rewrite [List.length_append,len]
    rfl
  change DenseGkrPosted.wire jobs pol base c.e concrete =
    ((sent b concrete).sent ++ DenseQuerySender.nonce (winner j)) ++ (msg ++ rest) at full
  have body := congrArg (fun xs => chunk xs 9296 18) wire
  change chunk (c.tape.take 9314) 9296 18 =
    chunk ((DenseGkrPosted.wire jobs pol base c.e concrete).take 9314) 9296 18 at body
  have cut : 9296 + 18 ≤ 9314 := by decide
  rw [DensePrefixRead.restrict_chunk _ cut,DensePrefixRead.restrict_chunk _ cut,
    ← (DensePrefixFold.folded ok.verified).1,full,chunk,List.drop_left' skip,
    List.take_left' lenMsg] at body
  have same : s.words = proposal jobs s := body.trans link.message
  refine ⟨first,link,body,link.launch.mpr ?_,same,?_⟩
  · rw [pos.second,same]
  · intro yes
    exact different ((test_iff jobs (DenseFirstAgreement.receiptOf ok.verified)).mpr yes) same

/-- Specialize the existing independent source review. Its later four
reports and comparisons are evidence about the capture. They are never
arguments of beforeFold. The following projection works for every
continuation clock and policy. -/
theorem reviewed (width : Nat) (jobs : Masks.Jobs) {y : ActionReadback.Data}
    {bs : ActionReadback.Bytes}
    (ok : Checked (DensePriorReadback.capture y bs) u s js os stop)
    (pos : Positions js s y.proof j k)
    (yes : DensePriorSource.review (jobs 6) y = some true)
    (tick : Nat) (policy : DenseCaller.Policy) :
    let base := App.parse y.owner
    let b := DenseBatchPosting.config jobs base y.challenges false concrete
    y.proof.take 9314 = (DenseGkrPosted.wire jobs (DensePriorReadback.contest tick policy)
      base y.challenges concrete).take 9314 ∧
    y.proof.take 9294 = (DensePriorSource.beginRun (jobs 6) base.tops y.challenges).out.sent ∧
    Linked width b jobs s js os j k ∧ launched width b js s j ∧
      s.words = proposal jobs s ∧ ¬ clears s jobs := by
  intro base b
  obtain ⟨d,loc⟩ := DensePriorSource.located ok
  have link := DensePriorSource.reviewed (jobs := jobs) (x := y) (bs := bs) (d := d)
    ok loc tick policy
  have src := Option.some.inj (link.symm.trans yes)
  unfold DenseRegisteredPrior.Capture.sourceOK at src
  obtain ⟨_,_,eq⟩ := of_decide_eq_true src
  have earlier := congrArg (List.take 9314) eq.symm
  simp only [List.take_take,show min 9314 9454 = 9314 by decide] at earlier
  obtain ⟨front,replay,_,post,msg,safe⟩ :=
    posted_agreement width jobs (DensePriorReadback.contest tick policy) base ok.top
      (DenseGkrPosted.front_room ok.verified.front).1 ok pos earlier
  refine ⟨earlier,?_,replay,post,msg,safe⟩
  rw [DensePriorSource.launch jobs base y.challenges]
  exact front

/-- Join an independently verified source review to a memory occurrence
using just the top words and its 42 delivered words. No premise mentions
the proposal, session, sender status, serial winner or clearing test. -/
theorem from_review {o : DenseFirstAdmission.Opening} {w₀ : DenseFirstCoverage.Recipe}
    (slot : DenseFirstResidual.Slot q.commands q.bound.app.scope q.table o w₀)
    {z : MemoryOccurrence.Block}
    (cert : DenseFirstSelection.Certified (DenseFirstResidual.input o w₀).input
      (DenseFirstSelection.clock q.bound q.engine) z)
    {row : DenseFirstResidual.Row A} {y : ActionReadback.Data}
    {parts : List ActionReadback.Bytes} {log : List ActionReadback.Boundary} {out : ActionReadback.Result}
    (file : row.file = some (y.map bytesOf))
    (check : ActionReadback.checkBoundary (y.map bytesOf) parts log = some out)
    (top : (App.parse y.owner).tops = (DenseFirstResidual.input o w₀).input.view.tops)
    (extra : y.challenges = z.job.reduced)
    (review : DensePriorSource.review ((DenseFirstResidual.input o w₀).jobs 6) y = some true)
    (tick : Nat) (policy : DenseCaller.Policy) (x : Population m) :
    let p := DenseFirstResidual.input o w₀
    ∃ (src v : Source) (r : Receipt) (os : List Observation) (j k : Job),
      (q.live concrete).value = some src ∧ src.jobs = p.jobs ∧ src.extra = z.job.reduced ∧
      readRow q.calendar p row x = some (v,r) ∧ v.jobs = p.jobs ∧
      Checked (DensePriorReadback.capture y parts.flatten) out.plan.fold r.session
        out.plan.jobs os out.last.worker ∧ Positions out.plan.jobs r.session y.proof j k ∧
      frontCheck src y = true ∧ Linked m (setupAt src concrete) p.jobs r.session
        out.plan.jobs os j k ∧
      launched m (setupAt src concrete) out.plan.jobs r.session j ∧
      r.session.words = (DenseFirstJointResidual.batch (setupAt src concrete) concrete (reached r.session j)).q ∧
      compareProposal (p.jobs 6) (App.parse y.owner) y.challenges y.proof
        (bytesOf y.events) log = true ∧ inspectRow q p m concrete row = some true ∧
      ¬ clears r.session p.jobs ∧ ¬ (submission p.jobs y).bad := by
  intro p
  obtain ⟨src,y',v,r,obs,j,k,live,jobs,base,delivered,raw,hit,family,_,_,_,
    checked,pos,agrees,more⟩ := registered q slot cert file check x
  have rd : ActionReadback.unpack (y.map bytesOf) = some y := ActionReadback.unpack_iff.mpr rfl
  have same : y = y' := Option.some.inj (rd.symm.trans (ActionReadback.unpack_iff.mpr raw))
  subst y'
  obtain ⟨_,prefixEq,_,_,words,_⟩ := reviewed m p.jobs checked pos review tick policy
  have ext : src.extra = y.challenges := delivered.trans extra.symm
  have front : frontCheck src y = true := by
    refine (front_iff src y).mpr ⟨ext,?_⟩
    change y.proof.take 9294 = (DenseLaunch.gkr (src.jobs 6)
      (DenseFifthDelivery.baseView src.jobs src.base) src.extra concrete).value.sent
    rw [← DensePriorSource.launch,jobs,ext,base]
    rw [top] at prefixEq
    exact prefixEq
  have tested := agrees.mpr words
  obtain ⟨_,good,link,ok⟩ := more front
  obtain ⟨msg,post,safe⟩ := ok tested
  exact ⟨src,v,r,obs,j,k,live,jobs,delivered,hit,family,checked,pos,front,link,post,msg,
    tested,(captured_check q p m file check live front).mpr tested,safe,good⟩

#print axioms opening_unique
#print axioms unique
#print axioms read_session
#print axioms jobs_of_link
#print axioms job_plan
#print axioms slots
#print axioms positions
#print axioms pair
#print axioms report_cut
#print axioms causal
#print axioms predicted
#print axioms as_packet
#print axioms value
#print axioms test_iff
#print axioms different
#print axioms frame_at
#print axioms lanes18
#print axioms compressions
#print axioms word_inj
#print axioms measured_iff
#print axioms alternatives
#print axioms serial
#print axioms boundary
#print axioms forced_prefix
#print axioms observed_prefix
#print axioms recovered
#print axioms posting
#print axioms linked
#print axioms front_iff
#print axioms head_at
#print axioms registered
#print axioms before_update
#print axioms after_update
#print axioms projections
#print axioms comparison
#print axioms transfer_iff
#print axioms independent
#print axioms incompatible
#print axioms finding_of_clear
#print axioms found_iff
#print axioms source_at_cut
#print axioms stopped
#print axioms short_run
#print axioms firstBad_iff
#print axioms gap_excludes
#print axioms disjoint
#print axioms due_iff
#print axioms price
#print axioms inspect_at
#print axioms captured_check
#print axioms file_warning
#print axioms reference_warning
#print axioms audited
#print axioms emitted
#print axioms posted_agreement
#print axioms reviewed
#print axioms from_review

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstReceipt
end
