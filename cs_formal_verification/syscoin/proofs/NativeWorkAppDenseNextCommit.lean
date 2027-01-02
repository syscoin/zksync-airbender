import NativeWorkAppDenseQuerySender
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseColumnRun
import NativeWorkAppDenseSameEnd
import NativeWorkAppDensePriorShift
import NativeWorkAppDenseRace

/-!
The first 19-bit fold of the second WHIR round.

The sender takes the retained GKR report and the completed base return.
The opening projection is a computation on the shipped words. It performs
no Merkle queries. Its correctness for arbitrary submissions is conditional
on the *reader* having succeeded. The producer proof below does not require
a successful later reader, an available sixth nonce, or a suffix.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 640000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseNextCommit

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Blocks.Concrete
open DenseDispatch (concrete)
open DenseBatch (gamma)
open DenseBoundary (base)
open DenseWhir (Fold Term Query Window Context)
open DenseBaseError (Recorded Receipt)
open DenseReceived (Verified Session)
open DenseVectors (Col)
open DenseSerialFFT (columns)
open DenseBaseComplete (view)
open DenseKeptWire (wire)
open DenseSavedCall (Success mix)
open DenseEarlyPoly (old)
open DensePrefixRead (chunk)
open DenseFirstRound (targetTable)
open DenseProposal (blank packet)
open Polynomial

attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseWhir.ordered DenseWhir.gate DenseWhir.commit DenseWhir.update
attribute [local irreducible] DenseWhir.foldOne DenseWhir.quadratic DenseWhir.authenticate
attribute [local irreducible] DenseWhir.front DenseWhir.replay DenseWhir.field
attribute [local irreducible] DenseDepot.build DenseLaunch.gkr DenseJournal.search
attribute [local irreducible] DenseOutside.run DenseProposal.produce DenseQueryCall.run
attribute [local irreducible] DenseBaseCall.run DenseContest.search DenseBranches.make
attribute [local irreducible] DenseSqueeze.packet DenseMixing.mix DenseParabola.message
attribute [local irreducible] DenseWhir.power DenseWhir.baseFold DenseShipment.assemble
attribute [local irreducible] DenseSerialFFT.columns DenseGather.leafAt DenseSupply.branch
attribute [local irreducible] Host.Tower.decode
attribute [local irreducible] DenseQuerySender.encode
attribute [local irreducible] DenseGkrPosted.report DenseMix.run DenseWireShift.cut
local notation "dec6" => Host.Tower.decode

/- Only these algebraic fields of the previous fold enter the update. -/
structure Basis where
  claim : Elem
  z : List Elem
  scale : Elem
  entries : List Term
  weights : List Elem

def basis (f : Fold) : Basis :=
  ⟨f.claim,f.z,f.scale,f.entries,f.gamma⟩

structure Returned where
  before : Basis
  alpha : Elem
  cap : Words
  outside : Words
  value : Words
  raw : Words
  fresh : Seed
  payload : Words

abbrev Acc := Elem × List Term

/-- Position in the sorted list is never used as an exponent. -/
def addHit (r : DenseWhir.Round) (gs as ms : List Elem) (ws : Array Elem)
    (acc : Acc) (item : Query × Words) : Acc :=
  let q := item.1
  let y := if r.folds = 1 then DenseWhir.baseFold gs (as.headD Ext.zero) q.index item.2
    else Ext.dot (Ext.group (2^r.folds) item.2) ms
  let w := ws[q.input]?.getD Ext.zero
  (Ext.add acc.1 (Ext.mul y w),⟨DenseWhir.power r q.index,w⟩ :: acc.2)

def delta (d : Seed) : Elem := Ext.get ((List.ofFn d).map reduceRaw) 0

def Returned.items (x : Returned) : DenseTapeCut.Items :=
  DenseTapeCut.items base (DenseWhir.ordered base x.raw) [] x.payload

def Returned.induce (x : Returned) : Acc :=
  let d := delta x.fresh
  let start : Acc := (Ext.mul (Ext.get x.value 0) d,
    ⟨DenseWhir.field x.outside,d⟩ :: x.before.entries)
  let ws := ((Whir.powers d (base.queries+2)).drop 2).toArray
  x.items.foldl (addHit base x.before.weights [x.alpha] (DenseWhir.tensor [x.alpha]) ws) start

/-- Erase the reader's four streams and work history. Keep only the
public clock, the actual eight-word seed and the fold fields. -/
def clean (f : Fold) : Fold :=
  {f with s := ⟨f.s.seed,{blank with pos := f.s.c.pos,prior := f.s.c.prior},[]⟩}

def Returned.resume (x : Returned) : Fold :=
  let acc := x.induce
  let c := {blank with pos := 9454 + x.payload.length, prior := 89}
  ⟨⟨x.fresh,c,[]⟩,Ext.add x.before.claim acc.1,x.before.z,
    x.before.scale,acc.2,x.cap,x.before.weights⟩

structure Message where
  current : Fold
  coeffs : Words
  call : Words
  action : Words
  work : DenseDriver.Spec

def announce (t : Col) (z : Fold) : Message :=
  let xs := packet t z
  ⟨clean z,xs,DenseWhir.record z.s.c.pos z.claim,
    GkrDigestSteps.commit z.s.c.prior (z.s.seed.get,xs),DenseContinuation.work z xs⟩

/-- Use the first, already sent quadratic and returned fold challenge.
The first equality weight is multiplied even when it vanishes. -/
def initial (l : Layer) (g a : Elem) (xs : Words) : Basis :=
  ⟨Ext.horner (Ext.group 3 xs) a,l.point.tail,
    Ext.mul Ext.one (Gkr.equalityFactor (l.point.headD Ext.zero) a),[],Whir.powers g 32⟩

def collect (r : DenseSignal.Result) (xs : Words) (q : DenseSqueeze.Packet)
    (payload : Words) : Returned :=
  ⟨initial r.l (gamma r.d) (gamma r.s) (chunk xs 9296 18),gamma r.s,
    chunk xs 9316 128,List.ofFn r.b,chunk xs 9446 6,q.raw,q.fresh,payload⟩

/-- DenseSignal.read projects completed worker signals via DenseHarvest.answer.
The packet and the pruning payload are both required. No read of the next
work nonce, auxiliary verifier stream, job schedule or oracle is made. -/
def send (job : Masks.Job) (prev : Option DenseStages.Output)
    (ret : DenseBaseCall.Output) : Option Message := do
  let q ← DenseAnswerCut.issued ret
  let data ← ret.payload
  let some ⟨_,.ready l⟩ := prev | none
  let r ← DenseSignal.read l ret.prior.prior
  let t := DenseParabola.fold (DenseMixing.mix job (gamma r.d)) (gamma r.s)
  return announce t (collect r ret.prior.prior.words q data).resume

/-- The three earlier signal streams, including intermediate result words
hidden. Each stream is in its own original execution order. -/
def mask (w : Option DenseDriver.Result) :=
  w.map fun r => r.signals.map DenseMix.publicSignal

def listen (s : DenseRace.Phase) : DenseMix.Notice → DenseRace.Phase
  | .regular _ _ => s
  | .worker x => DenseRace.notice s x

def heard (xs : List DenseMix.Notice) := DenseRace.result (xs.foldl listen .busy)

theorem listen_public (s : DenseRace.Phase) (x : DenseDriver.Signal) :
    listen s (DenseMix.publicSignal x) = DenseRace.notice s x := by
  cases x with
  | worker info => cases info <;> cases s <;> rfl
  | _ => rfl

theorem scan (xs : List DenseDriver.Signal) (s : DenseRace.Phase) :
    (xs.map DenseMix.publicSignal).foldl listen s = xs.foldl DenseRace.notice s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.foldl_cons,listen_public,ih,List.foldl_cons]

theorem answer (w : Option DenseDriver.Result) :
    (mask w).bind heard = w.bind DenseHarvest.answer := by
  cases w with
  | none => rfl
  | some r =>
    change DenseRace.result ((r.signals.map DenseMix.publicSignal).foldl listen .busy) =
      DenseHarvest.finish r.signals
    rw [scan,DenseRace.reports]

abbrev Notices := Option (List DenseMix.Notice)

def listenEarlier (l : Layer) (batch fold outside : Notices) : Option DenseSignal.Result := do
  let (n,d) ← batch.bind heard
  let (k,s) ← fold.bind heard
  let (i,b) ← outside.bind heard
  return ⟨l,n,d,k,s,i,b⟩

theorem signal (l : Layer) (o : DenseOutside.Output) :
    listenEarlier l (mask o.prior.batch) (mask o.prior.fold) (mask o.outside) =
      DenseSignal.read l o := by
  simp only [listenEarlier,answer,DenseSignal.read]

/-- This is the narrower public port. There is no worker Result here.
The packet is the completed base draw, including the separate fresh reply. -/
def visible (job : Masks.Job) (prev : Option DenseStages.Output)
    (batch fold outside : Notices) (xs : Words) (query : Option DenseSqueeze.Packet)
    (payload : Option Words) : Option Message := do
  let q ← query
  let data ← payload
  let some ⟨_,.ready l⟩ := prev | none
  let r ← listenEarlier l batch fold outside
  let t := DenseParabola.fold (DenseMixing.mix job (gamma r.d)) (gamma r.s)
  return announce t (collect r xs q data).resume

theorem public_only (job : Masks.Job) (prev : Option DenseStages.Output)
    (ret : DenseBaseCall.Output) :
    let o := ret.prior.prior
    send job prev ret = visible job prev (mask o.prior.batch) (mask o.prior.fold)
      (mask o.outside) o.words (DenseAnswerCut.issued ret) ret.payload := by
  simp only [send,visible,signal]

/-- This pure extension retains every recorded observation even on a stop. -/
def publish (job : Masks.Job)
    (p : DenseJournal.Call (Option DenseStages.Output × DenseBaseCall.Output)) :=
  DenseJournal.nextCall p fun a => DenseJournal.fixed (send job a.1 a.2)

theorem journal {m : Nat} (job : Masks.Job)
    {p : DenseJournal.Call (Option DenseStages.Output × DenseBaseCall.Output)}
    (h : DenseJournal.Checked m p) :
    DenseJournal.Checked m (publish job p) ∧
      ∀ H, (publish job p H).log = (p H).log := by
  refine ⟨DenseJournal.compose h (fun _ => DenseJournal.constant ..),?_⟩
  intro H
  simp only [publish,DenseJournal.nextCall,DenseJournal.fixed,List.append_nil]

theorem stops (job : Masks.Job) (prev : Option DenseStages.Output)
    (ret : DenseBaseCall.Output)
    (stop : DenseAnswerCut.issued ret = none ∨ ret.payload = none) :
    send job prev ret = none := by
  rcases stop with q | data
  · simp only [send,q,Bind.bind,Option.bind_none]
  · cases q : DenseAnswerCut.issued ret with
    | none => simp only [send,q,Bind.bind,Option.bind_none]
    | some pkt => simp only [send,q,data,Bind.bind,Option.bind_some,Option.bind_none]

/-- The default branch of the array lookup in addHit is unreachable
on each executed occurrence. The proof follows the authenticated reads. -/
theorem accumulate {c : Context} {qs : List Query} {a b : Window}
    (mode : c.finalCoeffs = none) (ok : DenseWhir.opens c qs a = some b) :
    ∃ hs, DensePaths.History c qs a.stack b.stack hs ∧
      (DenseTapeCut.observed hs).foldl (addHit c.r c.gamma c.alphas c.monomials c.weights)
        (a.correction,a.entries) = (b.correction,b.entries) := by
  induction qs generalizing a with
  | nil =>
    simp only [DenseWhir.opens,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    exact ⟨[],.nil,rfl⟩
  | cons q qs ih =>
    simp only [DenseWhir.opens,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨data,u⟩,auth,step⟩ := ok
    simp only [mode,Option.bind_eq_some_iff] at step
    obtain ⟨w,found,_,eq,rest⟩ := step
    cases eq
    obtain ⟨hs,hist,val⟩ := ih rest
    refine ⟨_,.cons auth hist,?_⟩
    simp only [DenseTapeCut.observed,List.map_cons,List.foldl_cons,addHit,found,Option.getD_some]
    exact val

theorem lane {x y : DenseWhir.State} {d : Elem}
    (read : DenseWhir.fresh x = some (d,y)) : delta y.seed = d := by
  simp only [DenseWhir.fresh,guard,pure,Bind.bind,Option.bind_eq_some_iff] at read
  obtain ⟨_,_,eq⟩ := read
  cases eq
  rfl

noncomputable section

/-- Comparison projection only. The sender above never takes a Receipt. -/
def ofRead (f : Fold) (a : Elem) (p : Receipt) : Returned :=
  ⟨basis f,a,p.cap,p.outside,p.data,p.raw,p.y.seed,DenseWireShift.cut base p⟩

variable {f z : Fold} {a : Elem} {p : Receipt}

theorem induced (h : Recorded f z a p) :
    (ofRead f a p).items = DenseTapeCut.observed p.hits ∧
    (ofRead f a p).induce = (p.last.correction,p.last.entries) := by
  have items : (ofRead f a p).items = DenseTapeCut.observed p.hits :=
    (DenseWireShift.bytes (DenseWireShift.base h)).2.2.2.symm
  obtain ⟨hs,hist,exactAcc⟩ := accumulate (c := DenseBaseError.ctx f a p) rfl h.read
  have eq := (DensePaths.unique hist h.history).2
  subst hs
  refine ⟨items,?_⟩
  rw [Returned.induce,items]
  dsimp only [ofRead]
  rw [lane h.fresh]
  exact exactAcc

theorem reconstruct (h : Recorded f z a p)
    (pos : z.s.c.pos = 9454 + (DenseWireShift.cut base p).length)
    (prior : z.s.c.prior = 89) :
    (ofRead f a p).resume = clean z := by
  simp only [Returned.resume,(induced h).2,clean,pos,prior]
  rw [h.result]
  rfl

theorem same {f' z' : Fold} {p' : Receipt}
    (eq : DenseSameRead.Alike f f') (h : Recorded f z a p) (h' : Recorded f' z' a p') :
    ofRead f a p = ofRead f' a p' := by
  obtain ⟨out,data,raw,reply,_,cut⟩ := DenseSameFields.fields eq.1 h h'
  have cap := (DenseSameRead.commit eq.1 h.header h'.header).1
  have b : basis f = basis f' := (congrArg basis eq.2).trans rfl
  have seed : p.y.seed = p'.y.seed := by
    rw [h.draw.reply,h'.draw.reply,DenseShift.answer,DenseShift.answer,
      DenseShift.key,DenseShift.key,reply.1]
  rw [ofRead,ofRead,b,cap,out,data,raw,seed,cut]

variable {v : View} {e ref tape calls reads actions : Words} {y : Fold} {s : Session}

theorem clock (h : Verified v e ref tape calls reads actions y s) :
    DenseFrameIndex.Index s.post.s 5 (9454 + (DenseWireShift.cut base s.opening).length) 89 ∧
      s.post.s.c.pos ≤ 82926 := by
  have idx := DenseFrameIndex.after h
  have track := (DenseTapeCut.track h.receipt.history).2.1
  have pos := (DenseWireShift.bytes (DenseWireShift.base h.receipt)).2.2.1
  rw [idx.2.1] at pos
  have count : s.post.s.c.prior = 89 := by
    rw [h.receipt.result,DenseShift.finish]
    change s.opening.last.stack.c.prior = 89
    rw [track]
    change s.opening.y.c.prior = 89
    rw [h.receipt.draw.next.2.2.1,idx.2.2]
  have hist : s.post.s.history.length = 5 := by
    rw [h.receipt.result,DenseShift.finish]
    change s.opening.y.history.length = 5
    rw [h.receipt.draw.next.2.2.2,idx.1]
  obtain ⟨width,limit,_⟩ := DenseWireBase.size h
  rw [idx.2.1] at width
  exact ⟨⟨hist,pos,count⟩,by omega⟩

theorem restored (h : Verified v e ref tape calls reads actions y s) :
    (ofRead s.next (gamma s.foldSeed) s.opening).resume = clean s.post :=
  reconstruct h.receipt (clock h).1.2.1 (clock h).1.2.2

/- The public GKR report is already a prefix of this very call. Pair
the two retained outputs, keeping the single original log on all paths. -/
variable {jobs : Masks.Jobs} {pol : DenseContest.Policy} {w : Nat}
    {r : DenseSignal.Result} {u : Seed} {data : Words} {pkt : DenseSqueeze.Packet}

def paired (m : Nat) (jobs : Masks.Jobs) (pol : DenseContest.Policy) (v : View) (e : Words) :
    DenseJournal.Call (Option DenseStages.Output × DenseBaseCall.Output) := fun H =>
  let ret := DenseIssuedRun.run jobs pol v e H
  ⟨((DenseGkrPosted.publicRun m jobs v e H).value,ret.value),ret.log⟩

def run (m : Nat) (jobs : Masks.Jobs) (pol : DenseContest.Policy) (v : View) (e : Words) :=
  publish (jobs 6) (paired m jobs pol v e)

theorem chronological (m : Nat) (jobs : Masks.Jobs) (pol : DenseContest.Policy)
    (v : View) (e : Words) (eight : v.tops.length = 8) (H : DenseDispatch.Oracle) :
    ∃ more, (DenseIssuedRun.run jobs pol v e H).log =
      (DenseGkrPosted.publicRun m jobs v e H).log ++ more := by
  rw [DenseGkrPosted.public_run m jobs v e H eight]
  simp only [DenseIssuedRun.run,DenseBaseCall.run,DenseQueryCall.run,DenseOutside.run,
    DenseProposal.produce,DenseLaunch.launch,DenseJournal.nextCall,List.append_assoc]
  exact ⟨_,rfl⟩

theorem checked (m : Nat) (jobs : Masks.Jobs) (pol : DenseContest.Policy)
    (v : View) (e : Words) (eight : v.tops.length = 8)
    (room : v.tops.length + e.length + 128 ≤ m+10) (space : 192 ≤ m+10) :
    DenseJournal.Checked m (run m jobs pol v e) ∧
    ∀ H, (run m jobs pol v e H).log = (DenseIssuedRun.run jobs pol v e H).log := by
  have b : DenseJournal.Checked m (DenseIssuedRun.run jobs pol v e) :=
    DenseBaseCall.checked (v := view (columns jobs) v) (e := e) (m := m)
      (DenseGather.width (columns jobs)) room space pol (jobs 6)
  have g := DenseGkrPosted.checked m jobs v e room
  have both : DenseJournal.Checked m (paired m jobs pol v e) := by
    refine ⟨b.fits,?_,b.bound⟩
    intro H G fit
    have eq := b.replay H G fit
    change DenseDriver.Fits G (DenseIssuedRun.run jobs pol v e H).log at fit
    obtain ⟨_,head⟩ := chronological m jobs pol v e eight H
    rw [head] at fit
    have earlier := g.replay H G ((DenseDriver.appended ..).mp fit).1
    simp only [paired,eq,earlier]
  exact journal (jobs 6) both

theorem population (m : Nat) (jobs : Masks.Jobs) (pol : DenseContest.Policy)
    (v : View) (e : Words) (eight : v.tops.length = 8)
    (room : v.tops.length + e.length + 128 ≤ m+10) (space : 192 ≤ m+10) :
    (∑ path ∈ DenseJournal.paths m (run m jobs pol v e), DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (checked m jobs pol v e eight room space).1

/-- The previous quadratic is read at its sent offset. Its value at
the returned challenge supplies the old claim. -/
theorem previous (h : Success jobs pol v e concrete r w u) :
    initial r.l (gamma r.d) (gamma r.s)
      (packet (mix jobs r) (DenseSavedCall.start v e r)) = basis (old jobs v e r) := by
  let b := DenseSavedCall.start v e r
  let xs := packet (mix jobs r) b
  let d := DenseInsertion.result b.s xs (DenseDispatch.low r.k) (DenseDispatch.high r.k) 7
  have key : d.seed = r.s := DenseIssuedStep.first h
  change initial r.l (gamma r.d) (gamma r.s) xs =
    basis (DenseQuadratic.transition b b.z.tail d
      (DenseParabola.nextClaim xs (gamma d.seed)) (gamma d.seed))
  rw [key]
  rfl

/-- Locate all three public messages in the actual outside return.
No full submitted tape appears in this extraction. -/
theorem slices (h : Success jobs pol v e concrete r w u)
    (width : (DenseLaunch.gkr (jobs 6) v e concrete).value.sent.length = 9294) :
    let xs := (DenseOutside.run (jobs 6) v e concrete).value.words
    chunk xs 9296 18 = packet (mix jobs r) (DenseSavedCall.start v e r) ∧
    chunk xs 9316 128 = DenseHandoff.cap (mix jobs r) r.s ∧
    chunk xs 9446 6 = Ext.toList (DenseHandoff.out (mix jobs r) r.s r.b) := by
  let a := DenseQuerySender.messages (jobs 6) v e r.l r.n r.d r.s concrete
  let value := DenseQuerySender.data (jobs 6) r.d r.s r.b
  have size : DenseQuerySender.Sized a :=
    ⟨width,DenseProposal.width (mix jobs r) (DenseSavedCall.start v e r),
      DenseHandoff.size (mix jobs r) r.s⟩
  have encoded : (DenseOutside.run (jobs 6) v e concrete).value.words =
      DenseQuerySender.encode a r.n r.k r.i value := by
    obtain ⟨bs,fs⟩ := DenseSavedCall.produced h
    have hit := DenseQueryCall.launched bs fs h.outside
    obtain ⟨z,i,d,k,s,l,b,start,_,_,_,sig,sent,_⟩ := DenseQuerySender.emitted hit
    rw [h.ready] at start
    cases start
    rw [(DenseSavedCall.signals h).1,Option.some.injEq] at sig
    have same := congrArg (fun q : DenseSignal.Result =>
      DenseQuerySender.encode (DenseQuerySender.messages (jobs 6) v e q.l q.n q.d q.s concrete)
        q.n q.k q.i (DenseQuerySender.data (jobs 6) q.d q.s q.b)) sig
    exact (same.trans sent.symm).symm
  obtain ⟨prev,_,_,_,last⟩ :=
    DenseQuerySender.pieces a size r.n r.k r.i value [] List.length_ofFn
  simp only [List.append_nil,← encoded] at prev last
  exact ⟨prev.2.1.symm,prev.2.2.symm,last⟩

def inputs (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result)
    (q : DenseSqueeze.Packet) (data : Words) :=
  collect r (DenseOutside.run (jobs 6) (view (columns jobs) v) e concrete).value.words q data

/-- No worker probe result is used by the continuation. In particular
the outside response comes from the already completed worker signals. -/
theorem public_send (m : Nat) (eight : v.tops.length = 8)
    (h : Success jobs pol (view (columns jobs) v) e concrete r w u)
    (sent : (DenseIssuedRun.run jobs pol v e concrete).value.payload = some data) :
    let q := DenseSqueeze.packet concrete w u
    let t := DenseHolds.column jobs (gamma r.d) (gamma r.s)
    (run m jobs pol v e concrete).value =
      some (announce t (inputs jobs v e r q data).resume) := by
  let src := view (columns jobs) v
  let ret := (DenseIssuedRun.run jobs pol v e concrete).value
  have prev : (DenseGkrPosted.publicRun m jobs v e concrete).value =
      some (DenseLaunch.gkr (jobs 6) src e concrete).value := by
    exact congrArg (fun x : DenseJournal.Entry (Option DenseStages.Output) => x.value)
      (DenseGkrPosted.public_run m jobs v e concrete eight)
  have query : ret.prior = (DenseQueryCall.run pol (jobs 6) src e concrete).value :=
    (DenseBaseCall.chronology (DenseAffineBase.leaves jobs) pol (jobs 6) src e concrete).1
  obtain ⟨bs,fs⟩ := DenseSavedCall.produced h
  have hit := DenseQueryCall.launched bs fs h.outside
  have outer : ret.prior.prior = (DenseOutside.run (jobs 6) src e concrete).value := by
    rw [query,DenseQueryCall.issued pol hit]
  have out : DenseAnswerCut.issued ret = some (DenseSqueeze.packet concrete w u) :=
    (DenseIssuedRun.returned (v := v) h).1
  have ready : (DenseLaunch.gkr (jobs 6) src e concrete).value.status = .ready r.l := h.ready
  have report : ∃ xs, (DenseGkrPosted.publicRun m jobs v e concrete).value =
      some ⟨xs,.ready r.l⟩ := by
    refine ⟨(DenseLaunch.gkr (jobs 6) src e concrete).value.sent,?_⟩
    rw [prev,← ready]
  obtain ⟨_,eq⟩ := report
  have signal : DenseSignal.read r.l (DenseOutside.run (jobs 6) src e concrete).value =
      some r := (DenseSavedCall.signals h).1
  change ret.payload = some data at sent
  change send (jobs 6) (DenseGkrPosted.publicRun m jobs v e concrete).value ret = _
  simp only [eq,send,outer,signal,Bind.bind,pure,Option.bind_some,out,sent,
    DenseHolds.column,inputs,src]

theorem inputs_read (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Success jobs pol (view (columns jobs) v) e concrete r w u)
    (recvd : Recorded (DenseIssuedStep.call jobs v e r w u data) z (gamma r.s) p)
    (empty : z.s.c.tape = []) :
    inputs jobs v e r (DenseSqueeze.packet concrete w u) data =
      ofRead (DenseIssuedStep.call jobs v e r w u data) (gamma r.s) p := by
  let src := view (columns jobs) v
  let g := old jobs src e r
  let q := DenseSqueeze.packet concrete w u
  obtain ⟨win,qu⟩ := DenseIssuedStep.paid h
  have cap := (DenseReadGate.header (f := g) (t := mix jobs r) (i := r.i) (b := r.b)
    (q := q) (u := u) (data := data) win recvd).1
  obtain ⟨out,value,raw,last,_,cut⟩ :=
    DenseReadGate.exact_inputs (f := g) (t := mix jobs r) (i := r.i) (b := r.b)
      (w := w) (u := u) (data := data) win qu recvd (DenseIssuedStep.empty ..) empty
  have key : g.s.seed = r.s := DenseIssuedStep.first h
  rw [key] at cap value
  have fresh : p.y.seed = q.fresh := by
    rw [recvd.draw.reply,DenseShift.answer,DenseShift.key,last]
    simp only [q,DenseSqueeze.packet,DenseCascade.honest]
  obtain ⟨xs,c,d⟩ := slices h (DenseKeptWire.size top eight h)
  have start : basis (DenseIssuedStep.call jobs v e r w u data) = basis g := rfl
  unfold inputs collect ofRead
  rw [xs,c,d,previous h,start,cap,out,value,raw,fresh,cut]

/-- The exact packet is offered before a winner is known. Inserting
only its action and 18 words suffices for commit. The last conjunct
is conditional on an actual subsequent return from this same spec. -/
def Ready (t : Col) (z : Fold) (msg : Message) : Prop :=
  msg = announce t z ∧ msg.coeffs.length = 18 ∧ msg.coeffs.all canonical = true ∧
  msg.call = DenseWhir.record z.s.c.pos z.claim ∧
  msg.action = DenseQuerySender.earlierFrame 89 18 (List.ofFn z.s.seed) msg.coeffs ∧
  msg.work = ⟨Blake.hashes.chain z.s.seed msg.coeffs,19⟩ ∧
  DenseWhir.commit (DenseInsertion.prepend z.s msg.coeffs) 18 true =
    some (msg.coeffs,DenseInsertion.absorbed z.s msg.coeffs) ∧
  Ext.equal z.claim (DenseWhir.endpoints msg.coeffs) = true ∧
  ∀ (policy : DenseContest.Policy) (n : Nat) (d : Seed),
    DenseHarvest.answer (DenseContest.search msg.work policy concrete).value = some (n,d) →
    let g := DenseContinuation.arrive z msg.coeffs n
    g.s.seed = d ∧ HashRead.passes (d 0) 19 = true ∧
    DenseContinuation.Correct (DenseContinuation.push t (gamma d)) g ∧
    ∀ c : DenseGkr.Cursor, DenseWhir.foldOne 19
      (DenseContinuation.attach z msg.coeffs n c,[]) =
      some (DenseContinuation.relay g c,[gamma d])

theorem ready {t : Col} (ok : DenseContinuation.Correct t z)
    (dim : z.z.length = 23) (pos : z.s.c.pos ≤ 82926) (prior : z.s.c.prior = 89) :
    Ready t z (announce t z) := by
  have lt : 0 < z.z.length := by omega
  obtain ⟨size,canon,guardEq⟩ := DenseContinuation.guards ok lt
  refine ⟨rfl,size,canon,rfl,?_,rfl,DenseInsertion.absorb size canon,guardEq,?_⟩
  · change GkrDigestSteps.commit z.s.c.prior (z.s.seed.get,packet t z) = _
    simp only [prior,GkrDigestSteps.commit,size,announce,DenseQuerySender.earlierFrame]
  intro policy n d win
  have ret : DenseContinuation.winner z (packet t z) policy = some (n,d) := win
  obtain ⟨seed,paid⟩ := DenseContinuation.determined ret
  exact ⟨seed,paid,DenseContinuation.preserves lt ret,
    fun c => DenseContinuation.step ok lt (by omega) ret c []⟩

theorem clean_message (t : Col) (z : Fold) : announce t (clean z) = announce t z := by
  unfold announce DenseProposal.packet DenseParabola.message
  rfl

/-- A finite, concrete witness obtained from the issued run. No auxiliary
stream or success assumption for round two is part of this witness. -/
structure Delivery (jobs : Masks.Jobs) (pol : DenseContest.Policy) (v : View)
    (e : Words) (r : DenseSignal.Result) (w : Nat) (u : Seed) (data : Words) (z : Fold) : Prop where
  success : Success jobs pol (view (columns jobs) v) e concrete r w u
  payload : (DenseIssuedRun.run jobs pol v e concrete).value.payload = some data
  parsed : DenseWhir.update base (DenseIssuedStep.call jobs v e r w u data) [gamma r.s] = some z
  length : (wire jobs pol v e).length = 9454 + data.length
  arrived : DenseFive.Arrived (DenseHolds.column jobs (gamma r.d) (gamma r.s)) z
    (wire jobs pol v e)

theorem delivery (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (issued : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value = some pkt) :
    ∃ r w u data z, pkt = DenseSqueeze.packet concrete w u ∧
      Delivery jobs pol v e r w u data z := by
  obtain ⟨r,w,u,ok,rfl⟩ := DenseIssuedRun.iff_issued.mp issued
  have h : Success jobs pol (view (columns jobs) v) e concrete r w u := ok
  have fs := h.fold
  have win := h.outside
  have qu := h.query
  unfold DenseSavedCall.work DenseSavedCall.start DenseSavedCall.mix at fs
  unfold DenseSavedCall.mix at win
  unfold DenseSavedCall.spec DenseSavedCall.mix at qu
  obtain ⟨len,data,z,sent,step,_,arrived,_⟩ :=
    DenseColumnRun.generated (v := v) jobs top eight h.ready h.batch fs win qu
  obtain ⟨data',_,sent',_,_,_,_,_,size⟩ := DenseIssuedStep.verified top eight h
  have eq := Option.some.inj (sent'.symm.trans sent)
  subst data'
  rw [← size] at len
  exact ⟨r,w,u,data,z,rfl,h,sent,step,len,arrived⟩

theorem delivered (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Delivery jobs pol v e r w u data z) (m : Nat) :
    let q := DenseSqueeze.packet concrete w u
    let x := inputs jobs v e r q data
    let t := DenseHolds.column jobs (gamma r.d) (gamma r.s)
    x.resume = clean z ∧ z.s.seed = q.fresh ∧
    (run m jobs pol v e concrete).value = some (announce t z) ∧
    Ready t z (announce t z) := by
  intro q x t
  obtain ⟨cur,dim,_,bound,correct⟩ := h.arrived
  obtain ⟨p,recvd⟩ := DenseBaseError.recorded h.parsed
  have empty : z.s.c.tape = [] := by rw [cur]; rfl
  have eq : x = ofRead (DenseIssuedStep.call jobs v e r w u data) (gamma r.s) p :=
    inputs_read top eight h.success recvd empty
  have cut : data = DenseWireShift.cut base p := congrArg Returned.payload eq
  have pos : z.s.c.pos = 9454 + (DenseWireShift.cut base p).length := by
    rw [cur,h.length,cut]
  have prior : z.s.c.prior = 89 := by rw [cur]
  have aligned : x.resume = clean z := by
    rw [eq]
    exact reconstruct recvd pos prior
  have out : (run m jobs pol v e concrete).value = some (announce t x.resume) :=
    public_send m eight h.success h.payload
  rw [aligned,clean_message] at out
  exact ⟨aligned,congrArg (fun b : Fold => b.s.seed) aligned.symm,out,
    ready correct dim (by rw [cur]; exact bound) prior⟩

/-- End-to-end forward direction, without any completion of the tape. -/
theorem issued (m : Nat) (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value = some pkt) :
    ∃ r w u data z msg, pkt = DenseSqueeze.packet concrete w u ∧
      Delivery jobs pol v e r w u data z ∧
      (run m jobs pol v e concrete).value = some msg ∧
      (inputs jobs v e r pkt data).resume = clean z ∧
      z.s.seed = pkt.fresh ∧ z.z.length = 23 ∧ z.entries.length = 329 ∧
      Ready (DenseHolds.column jobs (gamma r.d) (gamma r.s)) z msg := by
  obtain ⟨r,w,u,data,z,rfl,h⟩ := delivery top eight ok
  obtain ⟨eq,seed,emitted,next⟩ := delivered top eight h m
  exact ⟨r,w,u,data,z,_,rfl,h,emitted,eq,seed,h.arrived.2.1,h.arrived.2.2.1,next⟩

/- Transfer to any successful reader of the actual returned prefix.
Both sides can have different auxiliary streams. -/
variable {suffix : Words}

theorem transfer (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Delivery jobs pol v e r w u data z)
    (read : Verified (view (columns jobs) v) e ref (wire jobs pol v e ++ suffix)
      calls reads actions y s) :
    s.batchSeed = r.d ∧ gamma s.foldSeed = gamma r.s ∧
      ofRead s.next (gamma s.foldSeed) s.opening =
        inputs jobs v e r (DenseSqueeze.packet concrete w u) data ∧
      clean s.post = clean z ∧ s.post.s.c.tape = suffix := by
  let c : DenseGkr.Cursor := {blank with tape := suffix}
  obtain ⟨batch,fold,alike⟩ :=
    DenseSameEntry.next (c := c) top eight h.success h.payload read rfl
  have ext := DenseKeptUpdate.splice top eight h.success h.payload h.parsed c
  obtain ⟨p,recvd⟩ := DenseBaseError.recorded ext
  have right := read.receipt
  rw [fold] at right
  have eq := same alike right recvd
  have tail := DenseSameFields.suffix alike.1 right recvd
  obtain ⟨orig,parsed⟩ := DenseBaseError.recorded h.parsed
  have empty : z.s.c.tape = [] := by rw [h.arrived.1]; rfl
  have saved := inputs_read top eight h.success parsed empty
  have t : (DenseContinuation.relay z c).s.c.tape = c.tape := rfl
  have copied : ofRead (DenseKeptUpdate.input jobs v e r w u data c) (gamma r.s) p =
      ofRead (DenseIssuedStep.call jobs v e r w u data) (gamma r.s) orig := by
    obtain ⟨win,qu⟩ := DenseIssuedStep.paid h.success
    let g := old jobs (view (columns jobs) v) e r
    obtain ⟨o,x,raw,last,_,_,cut⟩ :=
      DenseKeptTail.fields (f := g) (z := z) (c := c) (data := data) win qu recvd
    obtain ⟨o',x',raw',last',_,cut'⟩ :=
      DenseReadGate.exact_inputs (f := g) (t := mix jobs r) (i := r.i) (b := r.b)
        (w := w) (u := u) (data := data) win qu parsed (DenseIssuedStep.empty ..) empty
    have cap : p.cap = orig.cap := by
      have l : (DenseContinuation.relay z c).cap = p.cap := by rw [recvd.result]; rfl
      have b : z.cap = orig.cap := by rw [parsed.result]; rfl
      exact l.symm.trans b
    have seed : p.y.seed = orig.y.seed := by
      rw [recvd.draw.reply,parsed.draw.reply,DenseShift.answer,DenseShift.answer,
        DenseShift.key,DenseShift.key,last,last']
    have earlier : basis (DenseKeptUpdate.input jobs v e r w u data c) =
        basis (DenseIssuedStep.call jobs v e r w u data) := rfl
    rw [ofRead,ofRead,earlier,cap,o,x,raw,seed,cut,o',x',raw',cut']
  have sent : ofRead s.next (gamma s.foldSeed) s.opening =
      inputs jobs v e r (DenseSqueeze.packet concrete w u) data := by
    rw [fold,eq,copied,saved]
  have aligned := (delivered top eight h 0).1
  rw [← sent,restored read] at aligned
  exact ⟨batch,fold,sent,aligned,tail.trans t⟩

/-- Agreement follows from uniqueness of the successful opening trace
for the actual shipment. This does not invert any digest. -/
theorem authentic (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Delivery jobs pol v e r w u data z)
    (read : Verified (view (columns jobs) v) e ref (wire jobs pol v e ++ suffix)
      calls reads actions y s) :
    DenseBaseError.agree jobs s.opening := by
  have eq := (transfer top eight h read).2.2.1
  have raw : s.opening.raw = (DenseSqueeze.packet concrete w u).raw :=
    congrArg Returned.raw eq
  have cut : DenseWireShift.cut base s.opening = data := congrArg Returned.payload eq
  have cap : (old jobs (view (columns jobs) v) e r).cap = s.next.cap :=
    (DenseReceived.fields read).2.2.1.symm
  have ship := DenseKeptShipment.shipped top eight h.success h.payload
  dsimp only [DenseSqueeze.Packet.order] at ship
  rw [cap,← raw] at ship
  let c := {s.opening.y.c with tape := s.post.s.c.tape}
  have bytes := (DenseWireShift.bytes (DenseWireShift.base read.receipt)).2.1
  rw [cut] at bytes
  have wrap : DenseAscent.wrap c data = s.opening.y.c := by
    simp only [DenseAscent.wrap,c,← bytes,← (DenseWireShift.cursor read.receipt.fresh).1]
  refine DenseManifest.reference (ctx := DenseBaseError.ctx s.next (gamma s.foldSeed) s.opening)
    (u := s.opening.last.stack) (hs := s.opening.hits) rfl ship c ?_
  rw [wrap]
  exact read.receipt.history

theorem clean_correct {t : Col} (ok : DenseContinuation.Correct t z) :
    DenseContinuation.Correct t (clean z) := ok

/-- The same comparison job has zero *whole* first correction
polynomial. Merely changing the received continuation cannot change it. -/
theorem no_loss (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Delivery jobs pol v e r w u data z)
    (read : Verified (view (columns jobs) v) e ref (wire jobs pol v e ++ suffix)
      calls reads actions y s) :
    DenseBaseError.agree jobs s.opening ∧ DenseFirstRound.outside s jobs = 0 ∧
    DenseAffineBase.gap (targetTable s jobs) s.next = 0 ∧
    DenseWireBase.actual s jobs = 0 ∧
    DenseAffineBase.gap (targetTable s jobs) s.post = 0 ∧
    ¬ DenseKeptTransfer.clears s jobs := by
  obtain ⟨batch,fold,eq,post,_⟩ := transfer top eight h read
  have agree := authentic top eight h read
  have outside : s.opening.outside = List.ofFn r.b := congrArg Returned.outside eq
  have val : s.opening.data =
      chunk (DenseOutside.run (jobs 6) (view (columns jobs) v) e concrete).value.words 9446 6 :=
    congrArg Returned.value eq
  have msg := (slices h.success (DenseKeptWire.size top eight h.success)).2.2
  have zero : DenseFirstRound.outside s jobs = 0 := by
    rw [DenseFirstRound.outside,DenseAffineBase.discrepancy,DenseShift.err,val,msg,
      outside,DenseBalance.back,DenseHandoff.out,DenseOutside.correct,DenseSavedCall.mix,
      DenseMixing.value,targetTable,batch,fold,DenseBaseEval.table]
    exact sub_self _
  have good := clean_correct h.arrived.2.2.2.2
  rw [← post] at good
  have final : DenseAffineBase.gap (targetTable s jobs) s.post = 0 := by
    rw [DenseAffineBase.gap,targetTable,batch,fold,← DenseHolds.value]
    exact sub_eq_zero.mpr good.2
  obtain ⟨dim,weights,_⟩ := DenseReceived.fields read
  have corr := DenseBaseError.corrected read.receipt jobs agree weights dim
  change DenseAffineBase.gap (targetTable s jobs) s.post =
    DenseAffineBase.gap (targetTable s jobs) s.next +
      DenseFirstRound.outside s jobs * dec6 s.opening.d at corr
  rw [final,zero,zero_mul,add_zero] at corr
  refine ⟨agree,zero,corr.symm,?_,final,fun clear => clear.1 corr.symm⟩
  rw [DenseWireBase.aligned read jobs agree,DenseBaseLoss.line,
    DenseFirstRound.balance read jobs,zero,← corr,map_zero,zero_mul,add_zero]

/-- Every hit stays in the actual order, even when two hits have the
same address. The exception is for a key used by an actual path. -/
theorem prior (read : Verified v e ref tape calls reads actions y s)
    {log : DensePrior.Log} (fits : DenseDriver.Fits concrete log) (jobs : Masks.Jobs) :
    let a := gamma s.foldSeed
    let b := s.opening
    let leaves := DensePriorShift.projected log base s.next.cap
    DensePriorShift.exception log base s.next [a] b ∨
      ((ofRead s.next a b).items =
          (DenseWhir.ordered base b.raw).map (fun q => (q,leaves q.tree)) ∧
        DenseWireBase.actual s jobs = DensePriorShift.predict log (targetTable s jobs)
          base s.next [a] b.outside b.data b.raw) := by
  intro a b leaves
  rcases DensePriorPaths.agreement read.receipt.history rfl fits with agree | bad
  · have hit : ∀ j ∈ s.opening.hits, j.data = leaves j.q.tree := agree
    refine .inr ⟨?_,DensePriorShift.algebra (DenseWireShift.base read.receipt) _ hit⟩
    change (ofRead s.next (gamma s.foldSeed) s.opening).items =
      (DenseWhir.ordered base s.opening.raw).map (fun q => (q,leaves q.tree))
    rw [(induced read.receipt).1,← (DensePaths.queries read.receipt.history).1,
      List.map_map,DenseTapeCut.observed]
    exact List.map_congr_left (fun j mem => by simp only [Function.comp_apply,hit j mem])
  · exact .inl bad

/-- Use precisely the pre-fresh journal of the physical call. The
hypothesis that every such path key was previously covered is not used. -/
theorem prior_return (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (h : Delivery jobs pol v e r w u data z)
    (read : Verified (view (columns jobs) v) e ref (wire jobs pol v e ++ suffix)
      calls reads actions y s) :
    let log := (DenseJobCut.prior jobs pol v e concrete).log
    let b := s.opening
    DensePriorShift.exception log base s.next [gamma s.foldSeed] b ∨
      DensePriorShift.predict log (targetTable s jobs) base s.next [gamma s.foldSeed]
        b.outside b.data b.raw = 0 := by
  have ok : DenseJournal.Checked (v.tops.length + e.length + 192)
      (DenseJobCut.prior jobs pol v e) := by
    apply DenseBeforeFresh.checked
    · unfold DenseAffineBase.leaves
      exact DenseGather.width _
    · unfold view
      change v.tops.length + e.length + 128 ≤ _
      omega
    · omega
  rcases prior read (ok.fits concrete) jobs with bad | ⟨_,eq⟩
  · exact .inl bad
  · exact .inr (eq.symm.trans (no_loss top eight h read).2.2.2.1)

/- The sixth work occurrence, counting lookup as the first. -/
variable {g : Fold} {b : Elem} {bs : List Elem} {xs : Words} {d : Seed}

theorem fold_trace
    (step : DenseWhir.foldOne 19 (f,[]) = some (g,[gamma d]))
    (draw : DenseQuadratic.Draw 19 f g b bs xs d) :
    f.s.c.calls.take 14 = DenseWhir.record f.s.c.pos f.claim ∧
    ∃ lo hi rest, f.s.c.tape.drop 18 = lo :: hi :: rest ∧
      d = Statement.workSeed (Blake.hashes.chain f.s.seed xs) lo hi ∧
      g.s.history =
        ⟨List.ofFn (Blake.hashes.chain f.s.seed xs),lo,hi,19⟩ :: f.s.history := by
  obtain ⟨mid,dest,com,gate,_⟩ := draw.replay
  obtain ⟨lo,hi,rest,nonce,key⟩ := draw.tape
  obtain ⟨_,_,_,seed,tail,_,_,_,_,hist⟩ := DenseWhir.commit_words com
  obtain ⟨l,k,_,used,_,_,_,added,_⟩ := DenseWhir.work_step gate
  rw [tail,nonce] at used
  obtain ⟨rfl,more⟩ := List.cons.inj used
  obtain ⟨rfl,_⟩ := List.cons.inj more
  rw [seed,hist] at added
  unfold DenseWhir.foldOne at step
  simp only [draw.shape,Bind.bind,pure,Option.bind_eq_some_iff] at step
  obtain ⟨⟨_,_,_⟩,quad,out⟩ := step
  obtain ⟨_,_,_,_,co,call,_,paid,_,_,kept,_⟩ := DenseWhir.quadratic_step quad
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (co.symm.trans com))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (paid.symm.trans gate))
  refine ⟨call,_,_,_,nonce,key,?_⟩
  have eg := (Prod.mk.inj (Option.some.inj out)).1
  rw [← eg]
  exact kept.trans added

structure Observed (s : Session) (y g : Fold) (b : Elem) (bs : List Elem)
    (xs : Words) (d : Seed) : Prop where
  step : DenseWhir.foldOne 19 (s.post,[]) = some (g,[gamma d])
  draw : DenseQuadratic.Draw 19 s.post g b bs xs d
  call : s.post.s.c.calls.take 14 = DenseWhir.record s.post.s.c.pos s.post.claim
  action : s.post.s.c.actions.take 29 =
    DenseQuerySender.earlierFrame 89 18 (List.ofFn s.post.s.seed) xs
  slot : ∃ lo hi rest, s.post.s.c.tape.drop 18 = lo :: hi :: rest ∧
    d = Statement.workSeed (Blake.hashes.chain s.post.s.seed xs) lo hi ∧
    y.s.history.reverse[5]? =
      some ⟨List.ofFn (Blake.hashes.chain s.post.s.seed xs),lo,hi,19⟩

theorem scheduled (h : Verified v e ref tape calls reads actions y s) :
    ∃ g b bs xs d, Observed s y g b bs xs d := by
  have rest := h.tail
  change (DenseFive.second :: DenseWhir.schedule.drop 2).foldlM DenseWhir.round s.post =
    some y at rest
  rw [List.foldlM_cons] at rest
  obtain ⟨out,round,tail⟩ := Option.bind_eq_some_iff.mp rest
  simp only [DenseWhir.round,Bind.bind,Option.bind_eq_some_iff] at round
  obtain ⟨⟨last,as⟩,block,finish⟩ := round
  have update : DenseWhir.update DenseFive.second last as = some out := finish
  change ([0,1,2,3,4] : List Nat).foldlM
    (fun acc _ => DenseWhir.foldOne 19 acc) (s.post,[]) = some (last,as) at block
  rw [List.foldlM_cons] at block
  obtain ⟨⟨g,vs⟩,step,four⟩ := Option.bind_eq_some_iff.mp block
  obtain ⟨b,bs,xs,d,draw,rfl⟩ := DenseQuadratic.step step
  obtain ⟨call,lo,hi,t,nonce,key,added⟩ := fold_trace step draw
  obtain ⟨mid,_,com,_⟩ := draw.replay
  have frame := DenseQuerySender.action_words com
  have idx := (clock h).1
  rw [idx.2.2] at frame
  obtain ⟨sites,_,chain⟩ := DenseGates.combine (DenseGates.folds four)
    (DenseGates.combine (DenseGates.update update) (DenseGates.rounds tail))
  refine ⟨g,b,bs,xs,d,step,draw,call,frame,lo,hi,t,nonce,key,?_⟩
  have count : s.post.s.history.reverse.length = 5 := by rw [List.length_reverse,idx.1]
  rw [DenseGates.history chain,added,List.reverse_cons,List.append_assoc,
    List.getElem?_append_right count.le,count]
  rfl

theorem sixth (o : Observed s y g b bs xs d)
    {st ev : List NC4.Sparse.Byte} {js : List DenseWorkers.Job}
    (plan : DenseWorkers.inputs y.s st ev = some js) :
    let key := Blake.hashes.chain s.post.s.seed xs
    ∃ j, js[5]? = some j ∧ j.seed.get = key.get ∧ j.key.bits = 19 ∧
      j.digest = List.ofFn d ∧ some (DenseWinners.winner j) ∈ j.passing := by
  intro key
  obtain ⟨lo,hi,_,_,digest,slot⟩ := o.slot
  rw [← (DenseWorkers.inputs_index plan).2.2.1,List.getElem?_map,
    Option.map_eq_some_iff] at slot
  obtain ⟨j,pos,work⟩ := slot
  obtain ⟨pass,output,seed⟩ := DenseWinners.passing plan pos
  have eq : j.seed.get = key.get := by
    rw [seed,work]
    exact GkrReads.seed_get _
  have paid : Statement.workSeed j.seed j.key.lo j.key.hi = d := by
    rw [digest]
    change Statement.workSeed j.seed j.key.lo j.key.hi = Statement.workSeed key lo hi
    simp only [Statement.workSeed,work,eq]
  exact ⟨j,pos,eq,by rw [work],by rw [output,paid],pass⟩

def column (s : Session) (jobs : Masks.Jobs) : Col :=
  DenseHolds.column jobs (gamma s.batchSeed) (gamma s.foldSeed)

def candidate (s : Session) (jobs : Masks.Jobs) :=
  announce (column s jobs) (ofRead s.next (gamma s.foldSeed) s.opening).resume

theorem candidate_eq (h : Verified v e ref tape calls reads actions y s) (jobs : Masks.Jobs) :
    candidate s jobs = announce (column s jobs) s.post := by
  rw [candidate,restored h,clean_message]

/-- Transport compares the entire framed input. Equality of seed words
alone is insufficient to identify the committed coefficients. -/
theorem action_iff (h : Verified v e ref tape calls reads actions y s)
    (o : Observed s y g b bs xs d) (jobs : Masks.Jobs) :
    s.post.s.c.actions.take 29 = (candidate s jobs).action ↔
      xs = (candidate s jobs).coeffs := by
  rw [candidate_eq h,o.action]
  let ys := packet (column s jobs) s.post
  have len : ys.length = 18 := DenseProposal.width _ _
  change DenseQuerySender.earlierFrame 89 18 (List.ofFn s.post.s.seed) xs =
    GkrDigestSteps.commit s.post.s.c.prior (s.post.s.seed.get,ys) ↔ xs = ys
  rw [GkrDigestSteps.commit,(clock h).1.2.2,len]
  change (([0,89,18] : Words) ++ List.ofFn s.post.s.seed) ++ xs =
    (([0,89,18] : Words) ++ List.ofFn s.post.s.seed) ++ ys ↔ _
  exact ⟨List.append_cancel_left,fun hxy => by rw [hxy]⟩

def diff (s : Session) (jobs : Masks.Jobs) (xs : Words) :=
  DenseQuadratic.proposed xs - DenseQuadratic.proposed (candidate s jobs).coeffs

theorem difference (h : Verified v e ref tape calls reads actions y s)
    (o : Observed s y g b bs xs d) (jobs : Masks.Jobs) :
    diff s jobs xs = DenseQuadratic.delta (targetTable s jobs) s.post b bs xs := by
  rw [diff,candidate_eq h]
  change DenseQuadratic.proposed xs -
    DenseQuadratic.proposed (packet (column s jobs) s.post) = _
  rw [packet,DenseParabola.generated,column,DenseHolds.value]
  have hd : s.post.z.headD Ext.zero = b := by simp only [o.draw.shape,List.headD_cons]
  have tl : s.post.z.tail = bs := by simp only [o.draw.shape,List.tail_cons]
  rw [hd,tl]
  rfl

/-- Signed accounting at both sides of the next draw. The first
identity uses the entire received polynomial, including every hit. -/
theorem signed (h : Verified v e ref tape calls reads actions y s)
    (o : Observed s y g b bs xs d) (jobs : Masks.Jobs) :
    let D := diff s jobs xs
    let T := DenseQuadratic.bindRow (targetTable s jobs) (dec6 (gamma d))
    D.eval 0 + D.eval 1 = (DenseWireBase.actual s jobs).eval (dec6 s.opening.d) ∧
      D.eval (dec6 (gamma d)) = DenseAffineBase.gap T g ∧
      (∀ j ∈ s.opening.hits,
        (DenseWireBase.actual s jobs).coeff (j.q.input+2) =
          DenseWireShift.errorAt (targetTable s jobs) base s.next [gamma s.foldSeed]
            (j.q,j.data)) ∧
      (DenseQuadratic.Wrong (targetTable s jobs) s.post →
        DenseBatch.RootHit D 2 d ∨ DenseQuadratic.Wrong T g) := by
  dsimp only
  rw [difference h o jobs]
  refine ⟨?_,?_,fun j mem => DenseWireShift.coefficient (DenseWireShift.base h.receipt)
    _ j mem,fun bad => DenseQuadratic.branch o.draw bad⟩
  · rw [DenseQuadratic.delta,eval_sub,eval_sub,sub_add_sub_comm,o.draw.endpoints,
      (DenseQuadratic.formula _ _ o.draw.shape).2,DenseWireBase.actual,
      DenseWireShift.evaluate (DenseWireShift.base h.receipt)]
    rfl
  · rw [DenseQuadratic.delta,eval_sub,o.draw.at_point,
      DenseQuadratic.updated _ _ o.draw.shape g.s g.claim (gamma d),← o.draw.next]
    rfl

/-- Arbitrary submission. Capability to replay is used only to extract
the check. A different message, a different cap, a path conflict and
a missing/conflicting prior entry are kept as separate alternatives. -/
theorem independent (ok : DenseWhir.replay v e ref tape calls reads actions = some y)
    (jobs : Masks.Jobs) {log : DensePrior.Log} (fits : DenseDriver.Fits concrete log) :
    ∃ s g b bs xs d, Verified v e ref tape calls reads actions y s ∧
      Observed s y g b bs xs d ∧
      DenseFirstRound.compared s v jobs ∧
      (DensePriorShift.exception log base s.next [gamma s.foldSeed] s.opening ∨
        DenseWireBase.actual s jobs = DensePriorShift.predict log (targetTable s jobs)
          base s.next [gamma s.foldSeed] s.opening.outside s.opening.data s.opening.raw) ∧
      ((s.post.s.c.actions.take 29 ≠ (candidate s jobs).action ∧
          xs ≠ (candidate s jobs).coeffs) ∨
        (xs = (candidate s jobs).coeffs ∧
          DenseAffineBase.gap (targetTable s jobs) s.post = 0 ∧
          DenseAffineBase.gap
            (DenseQuadratic.bindRow (targetTable s jobs) (dec6 (gamma d))) g = 0)) := by
  obtain ⟨s,h⟩ := DenseReceived.extract ok
  obtain ⟨g,b,bs,xs,d,o⟩ := scheduled h
  refine ⟨s,g,b,bs,xs,d,h,o,DenseFirstRound.compare h jobs,?_,?_⟩
  · rcases prior h fits jobs with miss | ⟨_,eq⟩
    · exact .inl miss
    · exact .inr eq
  by_cases eq : xs = (candidate s jobs).coeffs
  · obtain ⟨start,finish,_⟩ := signed h o jobs
    have zero : diff s jobs xs = 0 := by rw [diff,eq,sub_self]
    simp only [zero,eval_zero,add_zero] at start
    rw [DenseWireBase.actual,DenseWireShift.evaluate (DenseWireShift.base h.receipt)] at start
    rw [zero,eval_zero] at finish
    exact .inr ⟨eq,start.symm,finish.symm⟩
  · exact .inl ⟨fun sameFrame => eq ((action_iff h o jobs).mp sameFrame),eq⟩

/-- The message is fixed first. Every subsequent replay of that wire
with this emission has the same call and action and consumes the same
19-bit challenge input. No nonce is required for producing the message. -/
theorem continuation (m : Nat) (top : Masks.TopOK v.tops = true)
    (eight : v.tops.length = 8)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value = some pkt) :
    ∃ msg, (run m jobs pol v e concrete).value = some msg ∧
      msg.work = ⟨Blake.hashes.chain pkt.fresh msg.coeffs,19⟩ ∧
      msg.current.entries.length = 329 ∧ msg.coeffs.length = 18 ∧
      ∀ ref rest calls reads actions y,
        let tape := wire jobs pol v e ++ (msg.coeffs ++ rest)
        DenseWhir.replay (view (columns jobs) v) e ref tape calls reads actions = some y →
        ∃ s g b bs d, Verified (view (columns jobs) v) e ref tape calls reads actions y s ∧
          Observed s y g b bs msg.coeffs d ∧
          s.post.s.c.tape = msg.coeffs ++ rest ∧ s.post.s.seed = pkt.fresh ∧
          s.post.s.c.calls.take 14 = msg.call ∧ s.post.s.c.actions.take 29 = msg.action ∧
          DenseBaseError.agree jobs s.opening ∧ DenseWireBase.actual s jobs = 0 ∧
          ¬ DenseKeptTransfer.clears s jobs ∧ diff s jobs msg.coeffs = 0 ∧
          DenseAffineBase.gap
            (DenseQuadratic.bindRow (targetTable s jobs) (dec6 (gamma d))) g = 0 ∧
          (∀ (st ev : List NC4.Sparse.Byte) (js : List DenseWorkers.Job),
            DenseWorkers.inputs y.s st ev = some js →
            ∃ j, js[5]? = some j ∧ j.seed.get = msg.work.seed.get ∧
              j.key.bits = 19 ∧ j.digest = List.ofFn d ∧
              some (DenseWinners.winner j) ∈ j.passing) := by
  obtain ⟨r,w,u,data,z,rfl,h⟩ := delivery top eight ok
  let q := DenseSqueeze.packet concrete w u
  let t := DenseHolds.column jobs (gamma r.d) (gamma r.s)
  let msg := announce t z
  obtain ⟨_,seed,represent,good⟩ := delivered top eight h m
  have key : msg.work = ⟨Blake.hashes.chain q.fresh msg.coeffs,19⟩ := by
    change msg.work = ⟨Blake.hashes.chain (DenseSqueeze.packet concrete w u).fresh msg.coeffs,19⟩
    rw [← seed]
    rfl
  have width : msg.coeffs.length = 18 := good.2.1
  refine ⟨msg,represent,key,h.arrived.2.2.1,width,?_⟩
  intro ref rest calls reads actions y tape replay
  obtain ⟨s,read⟩ := DenseReceived.extract replay
  obtain ⟨batch,fold,_,eq,tail⟩ :=
    transfer (suffix := msg.coeffs ++ rest) top eight h read
  obtain ⟨agree,_,_,zero,_,keep⟩ :=
    no_loss (suffix := msg.coeffs ++ rest) top eight h read
  have sameMsg : candidate s jobs = msg := by
    rw [candidate_eq read,← clean_message (column s jobs) s.post,eq,column,batch,fold]
    exact clean_message t z
  have sameSeed : s.post.s.seed = q.fresh :=
    (congrArg (fun k : Fold => k.s.seed) eq).trans seed
  obtain ⟨g,b,bs,xs,d,o⟩ := scheduled read
  have used := o.draw.words.1
  rw [tail,List.take_left' width] at used
  subst xs
  have call : s.post.s.c.calls.take 14 = msg.call := by
    rw [← sameMsg,candidate_eq read]
    exact o.call
  have action := (action_iff read o jobs).mpr (congrArg Message.coeffs sameMsg.symm)
  rw [sameMsg] at action
  have vanish : diff s jobs msg.coeffs = 0 := by rw [diff,sameMsg,sub_self]
  have finish := (signed read o jobs).2.1
  rw [vanish,eval_zero] at finish
  refine ⟨s,g,b,bs,d,read,o,tail,sameSeed,call,action,agree,zero,keep,vanish,finish.symm,?_⟩
  intro st ev js plan
  obtain ⟨j,pos,req,bits,digest,passed⟩ := sixth o plan
  refine ⟨j,pos,?_,bits,digest,passed⟩
  rw [key,← sameSeed]
  exact req

#print axioms listen_public
#print axioms scan
#print axioms answer
#print axioms signal
#print axioms public_only
#print axioms journal
#print axioms stops
#print axioms accumulate
#print axioms lane
#print axioms induced
#print axioms reconstruct
#print axioms same
#print axioms clock
#print axioms restored
#print axioms chronological
#print axioms checked
#print axioms population
#print axioms previous
#print axioms slices
#print axioms public_send
#print axioms inputs_read
#print axioms ready
#print axioms clean_message
#print axioms delivery
#print axioms delivered
#print axioms issued
#print axioms transfer
#print axioms authentic
#print axioms clean_correct
#print axioms no_loss
#print axioms prior
#print axioms prior_return
#print axioms fold_trace
#print axioms scheduled
#print axioms sixth
#print axioms candidate_eq
#print axioms action_iff
#print axioms difference
#print axioms signed
#print axioms independent
#print axioms continuation

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseNextCommit
