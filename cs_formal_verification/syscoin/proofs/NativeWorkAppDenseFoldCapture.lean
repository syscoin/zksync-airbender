import NativeWorkAppDenseFoldResidual
import NativeWorkAppDenseRegisteredPrior
import NativeWorkAppDenseGates
import NativeWorkAppDenseArrival
import NativeWorkAppDensePrefixRead
import NativeWorkAppDenseVisitReceipt
import NativeWorkFirstCoverage
import NativeWorkReducedLog
import NativeWorkActionReadback
import NativeWorkDispatchRecord
import NativeWorkSourceReadback

/-!
Application WHIR readback from a fixed release observation. The chronological
start ordinal counts memory and lookup entries too. An unreturned reservation,
an absent packet and an unsuccessful comparison are different observations.
The release log is always retained. A recorded scope cannot stand in for an
unobserved history. This is a deterministic inclusion, with no new price.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4800000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldCapture
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf wordsOf)
open Blocks.Concrete
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseReceived (Session)
open DenseWhir (Fold)
open DenseBatch (gamma)
open DenseFoldResidual (Submission Site Checked Violated Clean Failure BoundSite Discards)
open DenseFirstCoverage (Invocation Programs)
open Blocks.Concrete.ReducedReader
open V33.Guest (Buf)
open NativeChain (Layer)
open Syscoin.BabyBear6.E39610A6

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed
attribute [local irreducible] DenseWhir.front DenseWhir.replay DenseWhir.update DenseWhir.foldOne
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.advance FixedExecution.driver
attribute [local irreducible] GuestPublication.replay DenseDispatch.concrete

/-! Replay the actual base fold before computing the comparison table.
A parse failure, a clean table and a nonempty first discrepancy have
different return values. No session or table is a reader argument. -/

def readSites (d : Submission) : Option (List Site) := do
  let g ← DenseWhir.front d.view d.e d.ref d.tape d.calls d.reads d.actions
  let lo ← d.tape[136]?
  let hi ← d.tape[137]?
  let f ← DenseWhir.begin? d.view d.e lo hi g
  let z ← DenseWhir.foldOne 7 (f,[])
  let p ← DenseWhir.update DenseBoundary.base z.1 z.2
  let a ← z.2.head?
  DenseFoldResidual.audit DenseWhir.schedule.tail
    (DenseHolds.column d.jobs (gamma f.s.seed) a) p

def discrepancy (d : Submission) : Option (Option (Nat × Site)) :=
  if d.ok then (readSites d).map DenseFoldResidual.first else none

variable {d : Submission} {s : Session} {u : Fold} {xs : List Site} {i k : Nat} {x : Site}

theorem reconstructed (h : Checked d s u xs) : readSites d = some xs := by
  have v := h.verified
  simp only [readSites,Bind.bind,v.front,Option.bind_some,v.low,v.high,v.begin_,v.fold,
    v.update,List.head?_cons,v.batch.result]
  exact h.report.1

theorem read_first (h : Checked d s u xs) :
    discrepancy d = some (DenseFoldResidual.first xs) := by
  rw [discrepancy,h.registration,ite_eq_left rfl,reconstructed h,Option.map_some]

theorem first_iff :
    discrepancy d = some (some (i,x)) ↔
      ∃ s u xs, Checked d s u xs ∧ Violated xs i x := by
  constructor
  · intro e
    cases ok : d.ok with
    | false => simp [discrepancy,ok] at e
    | true =>
      obtain ⟨a,b,ys,h⟩ := DenseFoldResidual.registered ok
      rw [read_first h] at e
      exact ⟨a,b,ys,h,DenseFoldResidual.first_at.mp (Option.some.inj e)⟩
  · rintro ⟨a,b,ys,h,miss⟩
    rw [read_first h,DenseFoldResidual.first_at.mpr miss]

theorem clean_iff (h : Checked d s u xs) :
    discrepancy d = some none ↔ Clean xs := by
  rw [read_first h,Option.some.injEq,DenseFoldResidual.first_none]

theorem sixth (h : Checked d s u xs) (loss : DenseFoldResidual.SixthLoss s u d.jobs xs) :
    discrepancy d = some (some (0,DenseFoldResidual.sixth s d.jobs)) ∧
    (DenseFoldResidual.sixth s d.jobs).paid.job = 5 :=
  ⟨first_iff.mpr ⟨s,u,xs,h,loss.2.2.2.1⟩,loss.2.2.2.2.1⟩

/-! A single source for all comparison fields. In particular the caller
provides the job array and the reference is sliced from its products file. -/

def submitted (a : ActionReadback.Data) (jobs : Masks.Jobs) : Submission :=
  ⟨a.owner,a.challenges,ActionReadback.reference a,a.proof,a.requests,a.reads,a.actions,
   bytesOf a.memStarts,bytesOf a.memEvents,bytesOf a.starts,bytesOf a.events,jobs⟩

def receipt (h : Checked d s u xs) : DenseFirstPopulation.Receipt :=
  ⟨d.view,d.e,d.ref,d.tape,d.calls,d.reads,d.actions,u,s,h.verified⟩

theorem product_fields (h : Checked d s u xs) :
    d.tape.take 136 = d.view.tops ++ d.view.init ∧
    (d.tape.drop 138).take 192 = d.ref ∧ Reduction.frame d.ref 6 = true := by
  have pre := DenseWhir.from_prefix h.verified.front
  simp only [DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at pre
  obtain ⟨_,entry,_⟩ := pre
  obtain ⟨_,_,head,_,_,ref,frame,_⟩ := DenseGkr.checked_front entry
  exact ⟨head,ref,frame⟩

variable {a : ActionReadback.Data} {jobs : Masks.Jobs}
variable {es : List ConcreteActions.Event} {os : List Observation}
variable {y : ActionReadback.Result} {bs : Buf}

theorem replay_eq (h : Checked (submitted a jobs) s u xs)
    (p : ActionReadback.Evidence a bs y es os) : u = y.plan.fold := by
  have eq : (submitted a jobs).view = y.plan.view :=
    Option.some.inj (h.decoded.symm.trans p.bound.entry.owner)
  have run := DenseReceived.replay h.verified
  rw [eq] at run
  exact Option.some.inj (run.symm.trans p.bound.entry.replay)

theorem lookup_bound (h : Checked (submitted a jobs) s u xs)
    (p : ActionReadback.Evidence a bs y es os) :
    let v := (submitted a jobs).view
    DenseOccurrence.Bound y.plan.jobs os 0 (DenseGkr.incoming v a.challenges) s.lo s.hi 0 ∧
    s.lo = 0 ∧ s.hi = 0 := by
  intro v
  have eq := replay_eq h p
  subst u
  obtain ⟨l,t,_,_,_,entry,tail⟩ := DenseGates.start (DenseReceived.replay h.verified)
  have lo := Option.some.inj (entry.lo.symm.trans h.verified.low)
  have hi := Option.some.inj (entry.hi.symm.trans h.verified.high)
  subst l
  subst t
  obtain ⟨_,_,_,_,_,hist⟩ := entry.words
  obtain ⟨_,_,chain⟩ := DenseGates.rounds tail
  have first : y.plan.fold.s.history.reverse[0]? =
      some (DenseGates.header v a.challenges s.lo s.hi) := by
    rw [DenseGates.history chain,hist]
    all_goals rfl
  have bound : DenseOccurrence.Bound y.plan.jobs os 0
      (DenseGkr.incoming v a.challenges) s.lo s.hi 0 :=
    DenseOccurrence.bind_at p.bound.jobs p.measured.replay p.measured.done first
  exact ⟨bound,DenseArrival.first_zero
    (DenseArrival.every p.bound.jobs p.measured.replay p.measured.done) bound⟩

theorem physical (h : Checked (submitted a jobs) s u xs)
    (p : ActionReadback.Evidence a bs y es os) :
    u = y.plan.fold ∧
    (∃ j t, DenseRegisteredPrior.Opened (submitted a jobs).view a.challenges a.reads
      a.actions u s y.plan.jobs os j t) ∧
    ∀ i x, Violated xs i x →
      i < 297 ∧ Failure [] x ∧ (∃ k : Fin 31, x.paid.job = 5+k.val) ∧
      Discards y.plan.jobs os y.last.worker ∧
      BoundSite (ConcreteActions.entry (submitted a jobs).view a.challenges a.proof
        a.requests a.reads a.actions) u.s y.plan.jobs os x := by
  have eq := replay_eq h p
  subst u
  refine ⟨rfl,DenseRegisteredPrior.actual h.verified p.bound.jobs
    p.measured.replay p.measured.done,?_⟩
  intro n z bad
  obtain ⟨lt,fault,job,ops,dec,discards,site⟩ :=
    DenseFoldResidual.attached h bad p.bound.clock p.measured.segments
      p.measured.eof p.measured.done
  have same := Option.some.inj (dec.symm.trans p.measured.decode)
  subst ops
  exact ⟨lt,fault,job,discards,site⟩

/-! The archive is fixed before applying the covering theorem. Its cells
are indexed by the unfiltered start stream. The word offset is in the
input of the first unrolled verifier. These application observations are
separate from the reduced verifier's marks on host two. No receipt,
selected index, decoded reference, proof of generation or survey is input. -/

structure Packet where
  work : Invocation
  files : ActionReadback.Raw
  witness : Buf
  offset : Nat
  chunks : List Buf

structure Archive where
  programs : Programs
  dispatch : LogReadback.Capture
  cells : List (Option Packet)
  widths : Option (List CPU.Widths.Entry)

def Packet.caller (p : Packet) (g : Programs) := DenseFirstCoverage.actual g p.work

def Packet.sub (p : Packet) (g : Programs) (a : ActionReadback.Data) :=
  submitted a (p.caller g).jobs

abbrev StageRun := CPU.Matches.Capture Words
abbrev StartEvent := CPU.Matches.Event
def key : CPU.Matches.Key := (.inits_and_teardowns,0)
def start : StartEvent := .whir key

def machinesAt (ws : Words) := List.ofFn fun j : Fin 6 =>
  let t : Fin 11 := ⟨j.val,by omega⟩
  ((App.layout t).kind,[LogReadback.cosets (Witness.flat ws t)])

def delegatesAt (ws : Words) (v : View) :=
  ((App.layout 7).kind,[v.blake]) :: List.ofFn fun j : Fin 3 =>
    let t : Fin 11 := ⟨8+j.val,by omega⟩
    ((App.layout t).kind,[LogReadback.cosets (Witness.flat ws t)])

def inventory (r : StageRun) (ws : Words) (v : View) : Bool :=
  decide (r.dispatch.caps.count = 11 ∧
    r.dispatch.caps.standalone = [LogReadback.cosets v.init]) &&
  (machinesAt ws).all (fun t => decide (t ∈ r.dispatch.caps.machine)) &&
  (delegatesAt ws v).all (fun t => decide (t ∈ r.dispatch.caps.delegation))

/-- The original base can have a provisional initial cap. Use the
recorded commitment for that field, and compare every other base field. -/
def fields (g : Programs) (p : Packet) (a : ActionReadback.Data) (ws : Words)
    (r : StageRun) : Bool :=
  let v := App.parse a.owner
  let c := p.caller g
  decide (a.products.length = 2112 ∧ c.extra = a.challenges ∧
      {c.base with init := v.init} = v ∧
      (readRun (bytesOf a.memStarts) (bytesOf a.memEvents)).map Run.winner = some r.memory) &&
    Witness.check a.owner ws && Masks.capture ws v.tops c.jobs &&
    inventory r ws v

variable {p : Packet} {g : Programs} {ws : Words} {r : StageRun}

structure Fields (g : Programs) (p : Packet) (a : ActionReadback.Data) (ws : Words)
    (r : StageRun) : Prop where
  size : a.products.length = 2112
  challenges : (p.caller g).extra = a.challenges
  owner : {(p.caller g).base with init := (App.parse a.owner).init} = App.parse a.owner
  winner : (readRun (bytesOf a.memStarts) (bytesOf a.memEvents)).map Run.winner = some r.memory
  witness : Witness.check a.owner ws = true
  masks : Masks.capture ws (App.parse a.owner).tops (p.caller g).jobs = true
  count : r.dispatch.caps.count = 11
  init : r.dispatch.caps.standalone = [LogReadback.cosets (App.parse a.owner).init]
  machine : ∀ t ∈ machinesAt ws, t ∈ r.dispatch.caps.machine
  delegation : ∀ t ∈ delegatesAt ws (App.parse a.owner), t ∈ r.dispatch.caps.delegation

theorem fields_iff : fields g p a ws r = true ↔ Fields g p a ws r := by
  simp only [fields,inventory,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨n,e,v,m⟩,w⟩,c⟩,⟨⟨⟨k,b⟩,f⟩,t⟩⟩
    exact ⟨n,e,v,m,w,c,k,b,f,t⟩
  · intro h
    exact ⟨⟨⟨⟨h.size,h.challenges,h.owner,h.winner⟩,h.witness⟩,h.masks⟩,
      ⟨⟨⟨h.count,h.init⟩,h.machine⟩,h.delegation⟩⟩

theorem all_jobs (f : Fields g p a ws r) (h : Checked (p.sub g a) s u xs) :
    let v := App.parse a.owner
    let c := p.caller g
    a.owner = App.image {c.base with init := Witness.flat ws 6} ∧
    ws = Witness.packed (Witness.flat ws) ++ a.owner ∧
    r.dispatch.caps.standalone = [LogReadback.cosets (Witness.flat ws 6)] ∧
    Witness.fresh (Witness.flat ws) v.tops = App.message v ∧
    (∀ j : Cells.Slot, (c.jobs j).check ws v.tops j = true ∧
      (c.jobs j).used = Masks.lengths j ∧
      (c.jobs j).header = Masks.header ws v.tops j (Masks.lengths j)) ∧
    (c.jobs 6).used = 0 ∧ (c.jobs 6).cols.size = Witness.width 6 ∧
    (a.proof.drop 138).take 192 = (a.products.drop (192*6)).take 192 ∧
    Reduction.frame (ActionReadback.reference a) 6 = true := by
  intro v c
  have dec : App.decode a.owner = some v := h.decoded
  have init : v.init = Witness.flat ws 6 := congrArg View.init (Witness.slots f.witness dec)
  have base : {c.base with init := v.init} = v := f.owner
  have slots := f.masks
  simp only [Masks.capture,Masks.checkSlot,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at slots
  have six := Masks.metadata (slots.2 6 (List.mem_finRange _)).1
  have ref := (product_fields h).2
  refine ⟨?_,(Witness.exact_file f.witness).2.1,?_,Witness.preimage f.witness dec,?_,
    six.2.1 rfl,six.2.2.2,ref.1,ref.2⟩
  · rw [← init,base]
    exact (canonical_owner dec).2.2.2.1
  · rw [← init]
    exact f.init
  · intro j
    obtain ⟨ok,len⟩ := slots.2 j (List.mem_finRange _)
    exact ⟨ok,len,(Masks.metadata ok).2.2.1.trans (congrArg (Masks.header ws v.tops j) len)⟩

theorem memory_nonce (f : Fields g p a ws r) (h : Checked (p.sub g a) s u xs) :
    ∃ m, readRun (bytesOf a.memStarts) (bytesOf a.memEvents) = some m ∧
      m.winner = r.memory ∧ SuffixWire.nonce m.lo m.hi = r.memory ∧
      (p.caller g).extra = Statement.challenges
        (Statement.workSeed (App.seed (App.parse a.owner)) m.lo m.hi) := by
  obtain ⟨m,read,draw⟩ := h.memory
  have mem : readRun (bytesOf a.memStarts) (bytesOf a.memEvents) = some m := read
  have same := f.winner
  rw [mem,Option.map_some,Option.some.injEq] at same
  have nonce := (App.launch_words draw).2.2.1
  simp only [App.checkedDraw,decide_eq_true_eq] at draw
  exact ⟨m,mem,same,nonce.trans same,f.challenges.trans draw.2.2.2.2.2⟩

/-! Lift to the actual offer only by comparing its public fields. Direct
senders may change them. No successful offer test is used for extraction. -/

def OfferInput (o : DenseVisitLabels.Offer) (jobs : Masks.Jobs)
    (a : ActionReadback.Data) : Prop :=
  o.jobs = jobs ∧ App.decode a.owner = some o.view ∧
    o.external = a.challenges ∧ o.words.take 9454 = a.proof.take 9454

def offered (p : Packet) (g : Programs) (m : Nat) : DenseVisitLabels.Offer :=
  ((p.caller g).caller m DenseDispatch.concrete).value

def offerOK (p : Packet) (g : Programs) (m : Nat) (a : ActionReadback.Data) : Prop :=
  OfferInput (offered p g m) (p.caller g).jobs a

private theorem offer_match (o : DenseVisitLabels.Offer) (jobs : Masks.Jobs)
    (data : ActionReadback.Data) (v : App.View)
    (decoded : App.decode data.owner = some v)
    (product : (data.proof.drop 138).take 192 = ActionReadback.reference data)
    (ok : o.jobs = jobs ∧ App.decode data.owner = some o.view ∧
      o.external = data.challenges ∧ o.words.take 9454 = data.proof.take 9454) :
    DenseVisitReceipt.Matches o jobs v data.challenges data.proof ∧
    data.owner = App.image o.view ∧ (o.words.drop 138).take 192 = ActionReadback.reference data := by
  obtain ⟨j,view,e,cut⟩ := ok
  have eq : o.view = v := Option.some.inj (view.symm.trans decoded)
  have chunk : DensePrefixRead.chunk (o.words.take 9454) 138 192 =
      DensePrefixRead.chunk (data.proof.take 9454) 138 192 :=
    congrArg (fun z => DensePrefixRead.chunk z 138 192) cut
  rw [DensePrefixRead.restrict_chunk _ (by decide),
    DensePrefixRead.restrict_chunk _ (by decide)] at chunk
  exact ⟨⟨j,eq,e,cut⟩,(canonical_owner view).2.2.2.1,chunk.trans product⟩

private theorem registered_offer (o : DenseVisitLabels.Offer) (a : ActionReadback.Data)
    (jobs : Masks.Jobs) (h : Checked (submitted a jobs) s u xs) (ok : OfferInput o jobs a) :
    DenseVisitReceipt.Matches o jobs (receipt h).view (receipt h).external (receipt h).words ∧
    a.owner = App.image o.view ∧ (o.words.drop 138).take 192 = ActionReadback.reference a :=
  offer_match o jobs a (submitted a jobs).view h.decoded (product_fields h).2.1 ok

theorem offer_fields (h : Checked (p.sub g a) s u xs) {m : Nat} (ok : offerOK p g m a) :
    let o := offered p g m
    DenseVisitReceipt.Matches o (p.caller g).jobs (receipt h).view
        (receipt h).external (receipt h).words ∧
    a.owner = App.image o.view ∧ (o.words.drop 138).take 192 = ActionReadback.reference a :=
  registered_offer (offered p g m) a (p.caller g).jobs h ok

/-! The application run occupies the initial segment of the *whole*
chronological event list. Layer checking traverses runs in reverse. -/

variable {U B K A : Type}
abbrev Context := LogReadback.Context
abbrev ReleaseRow := SubmissionBinding.Row

variable {w : Context U B K A} {v : ReleaseRow U Words} {z : Archive}

def events (w : Context U B K A) := Chronology.events w.evidence.journal
def history (w : Context U B K A) := Chronology.seen w.evidence.journal
def drv (w : Context U B K A) := FixedExecution.driver w.bound.app w.engine
def game (w : Context U B K A) := FixedExecution.stopped w.bound (drv w)
def callerRows (w : Context U B K A) :=
  (FixedExecution.atView (drv w) (history w)).state.frames.reverse

private theorem oldest {ls : List Layer} {tail : List StageRun}
    (h : CPU.chainOK ((tail ++ [r]).map CPU.Matches.Capture.dispatch)
      ((tail ++ [r]).map CPU.Matches.results) ls = true) :
    ∃ l, ls.getLast? = some l ∧ CPU.dispatchOK r.dispatch (CPU.Matches.results r) l = true := by
  induction tail generalizing ls with
  | nil =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      have pass := Bool.and_eq_true_iff.mp h
      cases ls with
      | nil => exact ⟨l,rfl,pass.1⟩
      | cons t ts => have no := pass.2; contradiction
  | cons a tail ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      obtain ⟨t,last,ok⟩ := ih (ls := ls) (Bool.and_eq_true_iff.mp h).2
      cases ls with
      | nil => contradiction
      | cons b bs => exact ⟨t,by rw [List.getLast?_cons_cons]; exact last,ok⟩

private theorem winnerCount (es : List StartEvent) (n : UInt64) :
    es.count (.lookup key n) = (es.filterMap CPU.Matches.winner).count (key,n) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> rw [List.filterMap_cons] <;> simp [List.count_cons,CPU.Matches.winner,ih]

private theorem keyCount (ls : List CPU.Matches.Winner) (n : UInt64)
    (yes : (key,n) ∈ ls) (unique : (ls.map Prod.fst).Nodup) :
    ls.count (key,n) = 1 := by
  have dist : ls.Nodup := by
    clear yes
    induction ls with
    | nil => exact List.nodup_nil
    | cons t ts ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
      exact List.nodup_cons.mpr ⟨fun mem => fresh (List.mem_map.mpr ⟨_,mem,rfl⟩),ih rest⟩
  exact List.nodup_iff_count_eq_one.mp dist _ yes

structure Paid (w : Context U B K A) (v : ReleaseRow U Words) (r : StageRun) : Prop where
  attempts : Chronology.events w.evidence.journal = CPU.Reservation.observed v.observed.attempts
  exactRun : events w = v.ticket.runs.flatMap CPU.Matches.Capture.events
  initial : ∃ rest, v.ticket.runs = r :: rest ∧
    events w = r.events ++ rest.flatMap CPU.Matches.Capture.events
  stage : CPU.Matches.stageOK r = true
  dispatch : ∃ l, v.ticket.layers.getLast? = some l ∧
    CPU.dispatchOK r.dispatch (CPU.Matches.results r) l = true
  refused : ∃ pre t post, v.observed.attempts = pre ++ t :: post ∧
    t.entered = true ∧ t.output = some v.ticket ∧
    ∀ b ∈ pre ++ post, b.claimed = false ∧ b.entered = false ∧ b.jobs = 0 ∧
      b.events = [] ∧ b.output = none

section Readback
variable [DecidableEq U]

theorem paid (rel : LogReadback.source w = some v) (app : v.ticket.runs[0]? = some r) :
    Paid w v r := by
  have cert := SourceReadback.certify_iff.mp rel
  obtain ⟨replay,hit,_⟩ := SourceReadback.recorded_cpu cert.source
  obtain ⟨_,_,_,_,ev,matched,_⟩ := CPU.Reservation.sole_output replay hit
  have joined : Chronology.events w.evidence.journal =
      CPU.Reservation.observed v.observed.attempts := by
    have cpu := cert.source.cpu
    unfold OuterSource.cpuSide at cpu
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp cpu
    obtain ⟨_,_,test⟩ := Option.bind_eq_some_iff.mp more
    split at test
    · rename_i yes
      exact yes.2.1
    · contradiction
  obtain ⟨allStages,run⟩ := Bool.and_eq_true_iff.mp matched
  have stage := List.all_eq_true.mp allStages r (List.mem_of_getElem? app)
  have chain := ((CPU.run_spec _ _ _ _ _).mp run).1
  rw [← List.map_reverse,← List.map_reverse] at chain
  have whole : events w = v.ticket.runs.flatMap CPU.Matches.Capture.events := joined.trans ev
  refine ⟨joined,whole,?_,stage,?_,CPU.Reservation.no_other_entry replay hit⟩
  · cases eq : v.ticket.runs with
    | nil => rw [eq] at app; contradiction
    | cons b rest =>
      rw [eq,List.getElem?_cons_zero,Option.some.injEq] at app
      subst b
      exact ⟨rest,rfl,by rw [whole,eq,List.flatMap_cons]⟩
  · cases eq : v.ticket.runs with
    | nil => rw [eq] at app; contradiction
    | cons b rest =>
      rw [eq,List.getElem?_cons_zero,Option.some.injEq] at app
      subst b
      rw [eq,List.reverse_cons] at chain
      exact oldest chain

end Readback

theorem paid_lookup (q : Paid w v r) {n : UInt64} (yes : (key,n) ∈ r.lookups) :
    (r.dispatch.cached ++ r.dispatch.replay).count key = 1 ∧
    (CPU.Matches.results r).count key = 1 ∧ (CPU.indices r.dispatch.caps.bins).count key = 1 ∧
    r.events.count (.lookup key n) = 1 ∧
    (∃ es, r.events = .memory r.dispatch.caps.count r.memory :: es) ∧
    (r.events.filterMap CPU.Matches.charge).Perm r.dispatch.starts := by
  obtain ⟨l,_,ok⟩ := q.dispatch
  obtain ⟨_,nodup,_,perm⟩ := (CPU.dispatch_spec _ _ _).mp ok
  have need : key ∈ CPU.Matches.results r := List.mem_map.mpr ⟨_,yes,rfl⟩
  obtain ⟨one,two,three⟩ := CPU.exactly_once ok (perm.mem_iff.mp need)
  obtain ⟨mem,winners,charges⟩ := CPU.Matches.stage_matches q.stage ok
  exact ⟨one,two,three,(winnerCount _ _).trans
    ((winners.count_eq _).trans (keyCount _ _ yes nodup)),mem,charges⟩

/-! Each paid job after the lookup has a unique chronological occurrence.
The rank is computed on the actual prefix, before deleting other slots. -/

def rank (es : List StartEvent) (i : Nat) := (es.take i).count start

private theorem rank_at {es : List StartEvent} {n : Nat} (lt : n < es.count start) :
    ∃! j, es[j]? = some start ∧ rank es j = n := by
  induction es generalizing n with
  | nil => simp at lt
  | cons e es ih =>
    have step (j : Nat) :
        rank (e :: es) (j+1) = rank es j + if e = start then 1 else 0 := by
      simp [rank,List.count_cons]
    by_cases eq : e = start
    · subst e
      simp at lt
      cases n with
      | zero =>
        refine ⟨0,⟨rfl,rfl⟩,?_⟩
        rintro (_|j) ⟨_,h⟩
        · rfl
        · simp [step] at h
      | succ n =>
        obtain ⟨j,⟨loc,atJ⟩,only⟩ := ih (n := n) (by omega)
        refine ⟨j+1,⟨loc,by simp [step,atJ]⟩,?_⟩
        rintro (_|k) ⟨pos,h⟩
        · simp [rank] at h
        · rw [step,ite_eq_left rfl] at h
          exact congrArg Nat.succ (only k ⟨pos,Nat.succ.inj h⟩)
    · simp [eq] at lt
      obtain ⟨j,⟨loc,atJ⟩,only⟩ := ih lt
      refine ⟨j+1,⟨loc,by simp [step,eq,atJ]⟩,?_⟩
      rintro (_|k) ⟨pos,h⟩
      · exact (eq (Option.some.inj pos)).elim
      · rw [step,ite_eq_right eq,Nat.add_zero] at h
        exact congrArg Nat.succ (only k ⟨pos,h⟩)

private theorem whirCount (es : List StartEvent) :
    es.count start = (es.filterMap CPU.Widths.whir).count key := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold start at ih ⊢
    cases e <;> rw [List.filterMap_cons] <;> simp [List.count_cons,CPU.Widths.whir,ih]

private theorem widthCount (es : List CPU.Widths.Entry) :
    (es.map Prod.fst).count key = (CPU.Widths.forSlot key es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold CPU.Widths.forSlot at ih ⊢
    by_cases same : e.1 = key <;> simp [same,ih]

def Place (w : Context U B K A) (r : StageRun) (n j : Nat) :=
  r.events[j]? = some start ∧ (events w)[j]? = some start ∧ rank r.events j = n

theorem place_of_count (q : Paid w v r) {n : Nat} (lt : n < r.events.count start) :
    ∃! t, Place w r n t := by
  obtain ⟨t,⟨pos,num⟩,unique⟩ := rank_at lt
  obtain ⟨_,_,eq⟩ := q.initial
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp pos
  refine ⟨t,⟨pos,?_,num⟩,fun j h => unique j ⟨h.1,h.2.2⟩⟩
  rw [eq,List.getElem?_append_left bound,pos]

theorem clocked (q : Paid w v r) {widths : List CPU.Widths.Entry}
    (width : CPU.Widths.captureOK CPU.Widths.ff09 r widths = true)
    (need : key ∈ CPU.Matches.results r) (p : ActionReadback.Evidence a bs y es os) :
    r.events.count start = 35 ∧
    ∀ n j, y.plan.jobs[n+1]? = some j →
      (CPU.Widths.forSlot key widths)[n]? = some (key,j.key.bits) ∧
      ∃! t, Place w r n t := by
  obtain ⟨both,test⟩ := Bool.and_eq_true_iff.mp width
  have live : widths.map Prod.fst = r.events.filterMap CPU.Widths.whir :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp both).2
  have ordered := ((CPU.Widths.widths_spec _ _ _).mp test).2 key need
  have size : r.events.count start = 35 := by
    have total := DenseWhir.sizes.2.1
    rw [DenseWhir.sizes.1,List.length_cons] at total
    rw [whirCount,← live,widthCount,ordered,CPU.Widths.plan,List.length_map]
    exact Nat.succ.inj total
  have keys := (DenseWorkers.inputs_index p.bound.jobs).2.2.1
  have seq : y.plan.jobs.map (fun j => j.key.bits) = 0 :: CPU.Widths.ff09 key.1 := by
    change _ = 0 :: CPU.Widths.ff09 .inits_and_teardowns
    rw [← DenseWhir.sizes.1,← p.bound.exhausted.2.2.2.2.2,← keys,List.map_map]
    all_goals rfl
  refine ⟨size,?_⟩
  intro n j hit
  have bits := congrArg (fun t : List Nat => t[n+1]?) seq
  change (y.plan.jobs.map (fun t => t.key.bits))[n+1]? =
    (0 :: CPU.Widths.ff09 key.1)[n+1]? at bits
  rw [List.getElem?_map,hit,Option.map_some,List.getElem?_cons_succ] at bits
  refine ⟨by rw [ordered,CPU.Widths.plan,List.getElem?_map,← bits,Option.map_some],?_⟩
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  rw [p.measured.jobs] at lt
  exact place_of_count q (by omega)

/-! The application proof body feeds the next dispatch without a
caller-selected product. Both positions are chronological dispatch
indices. The command index is an independent archive coordinate. -/

private theorem successor {rs : List (FixedExecution.Row B)} {b c : FixedExecution.Row B}
    (safe : FixedExecution.Chain rs) (first : rs.reverse[0]? = some b)
    (second : rs.reverse[1]? = some c) :
    b.task = .app ∧ c.task = .unrolled b.product.body := by
  induction safe with
  | nil => contradiction
  | @cons rs t chain edge ih =>
    cases rs with
    | nil => contradiction
    | cons u us =>
      cases us with
      | nil =>
        have eb : u = b := Option.some.inj first
        have ec : t = c := Option.some.inj second
        subst u
        subst t
        cases chain with
        | cons _ h =>
          have task : b.task = .app := (FixedExecution.Phase.proving.inj h).symm
          rw [FixedExecution.frontier,FixedExecution.after,task] at edge
          exact ⟨task,(FixedExecution.Phase.proving.inj edge).symm⟩
      | cons l ls =>
        rw [List.reverse_cons,List.getElem?_append_left (by simp)] at first
        rw [List.reverse_cons,List.getElem?_append_left (by simp)] at second
        exact ih first second

def snaps (z : Archive) := z.dispatch.hosts.map fun t => t.entry.input

def dispatchOK (w : Context U B K A) (z : Archive) (v : ReleaseRow U Words)
    (b c : LogReadback.Host) : Bool :=
  decide (SubmissionBinding.index w.commands w.bound.app.scope = some z.dispatch.command ∧
    z.dispatch.hosts.map LogReadback.Host.launch = v.observed.frames ∧
    b.number = 0 ∧ b.status = .returned ∧ b.header = bytesOf b.entry.input.header ∧
    b.caps = bytesOf b.entry.result.caps ∧ b.registers = bytesOf b.entry.result.registers ∧
    b.entry.result.registers = RegisterTrace.observed ∧
    c.number = 1 ∧ c.header = bytesOf c.entry.input.header) &&
  DispatchRecord.checkRows w.bound.app w.engine.fsv (callerRows w) v.observed.frames (snaps z) &&
  DispatchExit.joined b.entry c.entry

structure Dispatch (w : Context U B K A) (z : Archive) (v : ReleaseRow U Words)
    (b c : LogReadback.Host) : Prop where
  command : SubmissionBinding.index w.commands w.bound.app.scope = some z.dispatch.command
  launches : z.dispatch.hosts.map LogReadback.Host.launch = v.observed.frames
  producer : b.number = 0 ∧ b.status = .returned ∧ b.header = bytesOf b.entry.input.header ∧
    b.caps = bytesOf b.entry.result.caps ∧ b.registers = bytesOf b.entry.result.registers ∧
    b.entry.result.registers = RegisterTrace.observed
  consumer : c.number = 1 ∧ c.header = bytesOf c.entry.input.header
  rows : DispatchRecord.checkRows w.bound.app w.engine.fsv (callerRows w)
    v.observed.frames (snaps z) = true
  next : DispatchExit.joined b.entry c.entry = true

variable {b c : LogReadback.Host}

theorem dispatch_iff : dispatchOK w z v b c = true ↔ Dispatch w z v b c := by
  simp only [dispatchOK,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨j,fs,l,m,n,o,t,u,q⟩,ok⟩,pass⟩
    exact ⟨j,fs,⟨l,m,n,o,t,u⟩,q,ok,pass⟩
  · rintro ⟨j,fs,⟨l,m,n,o,t,u⟩,q,ok,pass⟩
    exact ⟨⟨⟨j,fs,l,m,n,o,t,u,q⟩,ok⟩,pass⟩

structure Caller (w : Context U B K A) (z : Archive) (v : ReleaseRow U Words)
    (b c : LogReadback.Host) : Prop where
  registered : w.commands[z.dispatch.command]? = some v.command.cmd
  unique : ∀ i q, w.commands[i]? = some q → q.scope = w.bound.app.scope → i = z.dispatch.command
  scope : v.command.cmd.scope = w.bound.app.scope
  request : v.observed.call.requestId = w.bound.app.id
  proofId : v.observed.call.proofId = v.command.cmd.id
  stamp : DenseFirstCoverage.observed z.dispatch.command w.bound.app.scope 0
    b.launch b.entry.input = some (DenseFirstCoverage.expected z.dispatch.command v.command.cmd .app)
  transfer : ∃ body, DispatchExit.next b.entry c.entry (w.engine.fsv.input .unrolled body) ∧
    ∃ row, (callerRows w)[0]? = some row ∧ row.task = .app ∧ row.product.body = body ∧
      b.launch = FixedExecution.Row.frame w.bound.app.id row ∧
      ∃ pre, FixedExecution.Reached (drv w) pre ∧
        (FixedExecution.atView (drv w) (history w)).state =
          FixedExecution.pipeline w.bound.app w.engine pre ∧
        GuestPublication.Issued w.bound.app w.engine pre row

section Readback
variable [DecidableEq U]

theorem caller (rel : LogReadback.source w = some v) (dsp : Dispatch w z v b c)
    (left : z.dispatch.hosts[0]? = some b) (right : z.dispatch.hosts[1]? = some c) :
    Caller w z v b c := by
  have cert := SourceReadback.certify_iff.mp rel
  obtain ⟨disp,label,_⟩ := SourceReadback.credentials cert
  obtain ⟨j,idx,cmd,stamp⟩ :=
    DenseFirstCoverage.application w.engine.fsv cert.cmd disp cert.source.batch label
  have ej := Option.some.inj (idx.symm.trans dsp.command)
  subst j
  obtain ⟨⟨i,pos,_,unique⟩,_⟩ := SourceReadback.original rel
  have ei := Option.some.inj (pos.symm.trans dsp.command)
  subst i
  have lens := (DispatchRecord.lengths dsp.rows).2
  rw [snaps,List.length_map] at lens
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp right
  rw [lens] at lt
  obtain ⟨first,one⟩ : ∃ t, (callerRows w)[0]? = some t :=
    ⟨_,List.getElem?_eq_getElem (by omega : 0 < (callerRows w).length)⟩
  obtain ⟨second,two⟩ : ∃ t, (callerRows w)[1]? = some t :=
    ⟨_,List.getElem?_eq_getElem lt⟩
  have safe := (FixedExecution.handoff w.bound (drv w) (history w)).1.1
  obtain ⟨app,follow⟩ := successor safe one two
  obtain ⟨frame,snap,atF,atS,seen⟩ := DenseFirstCoverage.snapshot z.dispatch.command dsp.rows one
  rw [← dsp.launches,List.getElem?_map,left,Option.map_some,Option.some.injEq] at atF
  rw [snaps,List.getElem?_map,left,Option.map_some,Option.some.injEq] at atS
  subst frame
  subst snap
  rw [app,stamp] at seen
  have launch := (DispatchRecord.occurrence dsp.rows one).1
  rw [← dsp.launches,List.getElem?_map,left,Option.map_some,Option.some.injEq] at launch
  have tape := (DispatchRecord.occurrence dsp.rows two).2.2.1
  rw [snaps,List.getElem?_map,right,Option.map_some,Option.bind_some,follow] at tape
  obtain ⟨buf,next⟩ := (DispatchExit.joined_iff _ _).mp dsp.next
  have same : buf = w.engine.fsv.input .unrolled first.product.body :=
    Option.some.inj (next.1.symm.trans tape)
  subst buf
  obtain ⟨pre,path,e⟩ := FixedExecution.reached (drv w) (drv w).count [] (history w) .start
  have reached : (FixedExecution.atView (drv w) (history w)).state =
      FixedExecution.pipeline w.bound.app w.engine pre := e.trans (FixedExecution.pipeline_eq ..)
  have mem : first ∈ (FixedExecution.pipeline w.bound.app w.engine pre).frames := by
    rw [← reached,← List.mem_reverse]
    exact List.mem_of_getElem? one
  exact ⟨cmd,unique,(congrArg DenseFirstCoverage.Stamp.scope stamp).symm,
    (SourceReadback.request cert).2.2.2,label,seen,first.product.body,next,
    first,one,app,rfl,launch,pre,path,reached,GuestPublication.issued path mem⟩

def nonce (a : ActionReadback.Data) :=
  SuffixWire.nonce (a.proof[136]?.getD 0) (a.proof[137]?.getD 0)

def atStart (w : Context U B K A) (z : Archive) (k : Nat) :
    Option (Packet × ActionReadback.Data) := do
  let v ← LogReadback.source w
  let r ← v.ticket.runs[0]?
  let b ← z.dispatch.hosts[0]?
  let c ← z.dispatch.hosts[1]?
  let parent ← wordsOf c.tape
  let cell ← z.cells[k]?
  let p ← cell
  let ws ← wordsOf p.witness
  let a ← ActionReadback.unpack p.files
  if r.events[k]? = some (.lookup key (nonce a)) ∧
      dispatchOK w z v b c = true ∧ fields z.programs p a ws r = true ∧
      b.entry.result.caps.length + 99 ≤ p.offset ∧
      (parent.drop p.offset).take a.proof.length = a.proof then
    some (p,a)
  else none

structure Join (w : Context U B K A) (z : Archive) (k : Nat) (p : Packet)
    (a : ActionReadback.Data) (v : ReleaseRow U Words) (r : StageRun)
    (b c : LogReadback.Host) (ws parent : Words) : Prop where
  release : LogReadback.source w = some v
  app : v.ticket.runs[0]? = some r
  left : z.dispatch.hosts[0]? = some b
  right : z.dispatch.hosts[1]? = some c
  tape : wordsOf c.tape = some parent
  cell : z.cells[k]? = some (some p)
  witness : wordsOf p.witness = some ws
  raw : p.files = a.map bytesOf
  lookup : r.events[k]? = some (.lookup key (nonce a))
  dispatch : Dispatch w z v b c
  args : Fields z.programs p a ws r
  afterBank : b.entry.result.caps.length + 99 ≤ p.offset
  slice : (parent.drop p.offset).take a.proof.length = a.proof

variable {parent : Words}

theorem atStart_iff :
    atStart w z k = some (p,a) ↔ ∃ v r b c ws parent, Join w z k p a v r b c ws parent := by
  constructor
  · intro h
    unfold atStart at h
    obtain ⟨v,rel,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,app,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,left,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,right,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨parent,tape,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cell,cc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,loc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ws,wit,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,raw,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i yes
      obtain ⟨lk,disp,data,off,part⟩ := yes
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      subst cell
      exact ⟨v,r,b,c,ws,parent,rel,app,left,right,tape,cc,wit,
        ActionReadback.unpack_iff.mp raw,lk,dispatch_iff.mp disp,fields_iff.mp data,off,part⟩
    · contradiction
  · rintro ⟨v,r,b,c,ws,parent,h⟩
    simp only [atStart,Bind.bind,h.release,Option.bind_some,h.app,h.left,h.right,h.tape,
      h.cell,h.witness,ActionReadback.unpack_iff.mpr h.raw]
    exact ite_eq_left ⟨h.lookup,dispatch_iff.mpr h.dispatch,fields_iff.mpr h.args,h.afterBank,h.slice⟩

theorem join_source (j : Join w z k p a v r b c ws parent) :
    Caller w z v b c ∧ Paid w v r ∧
    (events w)[k]? = some (.lookup key (nonce a)) ∧
    ∃ row, (callerRows w)[0]? = some row ∧ row.task = .app ∧
      parent = w.engine.fsv.input .unrolled row.product.body ∧
      p.files.proof = bytesOf (((w.engine.fsv.input .unrolled row.product.body).drop
        p.offset).take a.proof.length) ∧
      ∃ pre more cut, FixedExecution.Reached (drv w) pre ∧ pre = more ++ cut ∧
        FixedExecution.Reached (drv w) cut ∧ .prove ∈ w.engine.code cut ∧
        w.engine.prove cut (FixedExecution.request w.bound.app w.engine.fsv .app) =
          some (row.product,some row.endpoint) := by
  have call := caller j.release j.dispatch j.left j.right
  have q := paid j.release j.app
  obtain ⟨_,_,eq⟩ := q.initial
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp j.lookup
  obtain ⟨body,next,row,pos,app,idBody,_,pre,path,_,cut,more,split,reached,issued,prove⟩ :=
    call.transfer
  subst body
  have same : parent = w.engine.fsv.input .unrolled row.product.body :=
    Option.some.inj (j.tape.symm.trans next.1)
  rw [app] at prove
  refine ⟨call,q,?_,row,pos,app,same,?_,pre,more,cut,path,split,reached,issued,prove⟩
  · rw [eq,List.getElem?_append_left lt,j.lookup]
  · rw [← same,j.slice]
    exact congrArg ActionReadback.Files.proof j.raw

theorem lookup (j : Join w z k p a v r b c ws parent)
    (h : Checked (p.sub z.programs a) s u xs) :
    let n := SuffixWire.nonce s.lo s.hi
    (events w)[k]? = some (.lookup key n) ∧ (key,n) ∈ r.lookups ∧
    LogReadback.nonceOK r 0 a.proof = true ∧
    (r.dispatch.cached ++ r.dispatch.replay).count key = 1 ∧
    (CPU.Matches.results r).count key = 1 ∧
    (CPU.indices r.dispatch.caps.bins).count key = 1 ∧
    r.events.count (.lookup key n) = 1 := by
  intro n
  have lo : a.proof[136]? = some s.lo := h.verified.low
  have hi : a.proof[137]? = some s.hi := h.verified.high
  have eq : nonce a = n := by
    rw [nonce,lo,hi,Option.getD_some,Option.getD_some]
  obtain ⟨_,q,hit,_⟩ := join_source j
  rw [eq] at hit
  obtain ⟨_,_,ok⟩ := q.dispatch
  have perm := (CPU.Matches.stage_matches q.stage ok).2.1
  have mem : (key,n) ∈ r.lookups := by
    apply perm.mem_iff.mp
    have loc := j.lookup
    rw [eq] at loc
    exact List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? loc,rfl⟩
  obtain ⟨one,two,three,four,_⟩ := paid_lookup q mem
  refine ⟨hit,mem,?_,one,two,three,four⟩
  unfold LogReadback.nonceOK
  rw [lo,hi]
  exact decide_eq_true mem

theorem worker (j : Join w z k p a v r b c ws parent)
    (pass : ActionReadback.check p.files p.chunks = some y) :
    (p.sub z.programs a).ok = true ∧
    ∃ es os, ActionReadback.Evidence a p.chunks.flatten y es os := by
  obtain ⟨a',es,os,raw,h⟩ := ActionReadback.sound pass
  have eq := Option.some.inj ((ActionReadback.unpack_iff.mpr raw).symm.trans
    (ActionReadback.unpack_iff.mpr j.raw))
  subst a'
  exact ⟨h.bound.registration,es,os,h⟩

/-- Nothing from a component with a valid independent registration is
discarded because its physical stream or the width stream failed.
The two streams give stronger conclusions when present. -/
theorem occurrence (j : Join w z k p a v r b c ws parent)
    (pass : ActionReadback.check p.files p.chunks = some y)
    (bad : discrepancy (p.sub z.programs a) = some (some (i,x))) :
    ∃ s u xs es os job, Checked (p.sub z.programs a) s u xs ∧ Violated xs i x ∧
      ActionReadback.Evidence a p.chunks.flatten y es os ∧ u = y.plan.fold ∧
      (∃ j t, DenseRegisteredPrior.Opened (App.parse a.owner) a.challenges a.reads
        a.actions u s y.plan.jobs os j t) ∧
      i < 297 ∧ Failure [] x ∧ Discards y.plan.jobs os y.last.worker ∧
      BoundSite (ConcreteActions.entry (App.parse a.owner) a.challenges a.proof
        a.requests a.reads a.actions) u.s y.plan.jobs os x ∧
      y.plan.jobs[x.paid.job]? = some job ∧
      ∃ n : Fin 31, x.paid.job = 5+n.val ∧
        ∀ widths, z.widths = some widths → CPU.Widths.captureOK CPU.Widths.ff09 r widths = true →
          (CPU.Widths.forSlot key widths)[4+n.val]? = some (key,job.key.bits) ∧
          ∃! t, Place w r (4+n.val) t := by
  obtain ⟨s,u,xs,h,viol⟩ := first_iff.mp bad
  obtain ⟨_,es,os,ev⟩ := worker j pass
  obtain ⟨eq,prior,all⟩ := physical h ev
  obtain ⟨lt,fault,⟨n,idx⟩,skipped,site⟩ := all i x viol
  have saved := site
  obtain ⟨_,_,_,_,job,loc,_⟩ := saved
  refine ⟨s,u,xs,es,os,job,h,viol,ev,eq,prior,lt,fault,skipped,site,loc,n,idx,?_⟩
  intro widths _ width
  have mem := (lookup j h).2.1
  have need : key ∈ CPU.Matches.results r := List.mem_map.mpr ⟨_,mem,rfl⟩
  apply (clocked (paid j.release j.app) width need ev).2 (4+n.val) job
  rw [show 4+n.val+1 = x.paid.job by omega]
  exact loc

/-- Project the earlier receipt from the independent registration. This
does not choose a sender, a table, a survey, or a sampled outcome. -/
def attempt (w : Context U B K A) (z : Archive) (k : Nat)
    (p : Packet) (a : ActionReadback.Data) (h : Checked (p.sub z.programs a) s u xs) :
    DenseFirstCoverage.Attempt (Nat × Packet) :=
  ⟨(k,p),z.dispatch.hosts[0]?.bind (fun t => DenseFirstCoverage.observed
    z.dispatch.command w.bound.app.scope 0 t.launch t.entry.input),some p.work,some (receipt h)⟩

theorem earlier (j : Join w z k p a v r b c ws parent)
    (h : Checked (p.sub z.programs a) s u xs) :
    let out := attempt w z k p a h
    out.stamp = some (DenseFirstCoverage.expected z.dispatch.command v.command.cmd .app) ∧
    DenseFirstCoverage.submission z.programs out = some (p.caller z.programs,receipt h) ∧
    (receipt h).reference = ActionReadback.reference a ∧
    (receipt h).session.opening = s.opening ∧
    ∀ m : Nat, 192 ≤ m+10 → offerOK p z.programs m a →
      DenseFirstPopulation.aligned (p.caller z.programs).jobs
        ((p.caller z.programs).caller m) (DenseDomain.restrict m DenseDispatch.concrete)
        (receipt h) := by
  intro out
  refine ⟨?_,rfl,rfl,rfl,?_⟩
  · dsimp only [out,attempt]
    rw [j.left,Option.bind_some]
    exact (caller j.release j.dispatch j.left j.right).stamp
  · intro m room ok
    let src := p.caller z.programs
    have fits : src.base.tops.length + src.extra.length + 128 ≤ m+10 := by
      rw [src.top,src.width]
      omega
    have good : DenseJournal.Checked m (src.caller m) :=
      (DenseFirstChronology.publicSpec src.jobs src.base src.extra src.select
        src.choose src.width fits).1
    refine ⟨?_,DenseVisitReceipt.concrete_chain h.verified m⟩
    change DenseVisitReceipt.Matches
      (src.caller m (DenseDomain.oracle (DenseDomain.restrict m DenseDispatch.concrete))).value
      src.jobs (receipt h).view (receipt h).external (receipt h).words
    rw [DenseVisitReceipt.retained good]
    exact (offer_fields h ok).1

/-! The entire visible prefix must agree. This comparison is local to
one stopped log. The archive and replay engine stay fixed. On a different
history every cell is unavailable and the entire gap survives. -/
open scoped Classical

abbrev Stop := Blocks.Log Blocks.Request

def cell (w : Context U B K A) (z : Archive) (h : Stop) (k : Nat) : Option Submission :=
  if visible (game w) h = history w then
    (atStart w z k).map fun t => t.1.sub z.programs t.2
  else none

def capture (w : Context U B K A) (z : Archive) (h : Stop) :=
  (List.range (events w).length).map (cell w z h)

variable {h : Stop}

theorem length (w : Context U B K A) (z : Archive) (h : Stop) :
    (capture w z h).length = (events w).length := by
  rw [capture,List.length_map,List.length_range]

theorem ordinal (w : Context U B K A) (z : Archive) (h : Stop) (k : Nat)
    (lt : k < (events w).length) :
    (capture w z h)[k]? = some (cell w z h k) := by
  rw [capture,List.getElem?_map,List.getElem?_range lt,Option.map_some]

theorem captured :
    (capture w z h)[k]? = some (some d) ↔ visible (game w) h = history w ∧
      ∃ p a v r b c ws parent, Join w z k p a v r b c ws parent ∧ d = p.sub z.programs a := by
  constructor
  · intro atK
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp atK
    rw [length] at lt
    rw [ordinal w z h k lt,Option.some.injEq,cell] at atK
    split at atK
    · rename_i eq
      obtain ⟨⟨p,a⟩,ok,same⟩ := Option.map_eq_some_iff.mp atK
      obtain ⟨v,r,b,c,ws,parent,j⟩ := atStart_iff.mp ok
      exact ⟨eq,p,a,v,r,b,c,ws,parent,j,same.symm⟩
    · contradiction
  · rintro ⟨eq,p,a,v,r,b,c,ws,parent,j,rfl⟩
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp (join_source j).2.2.1
    rw [ordinal w z h k lt,cell,ite_eq_left eq,
      atStart_iff.mpr ⟨v,r,b,c,ws,parent,j⟩,Option.map_some]

theorem replayed (atK : (capture w z h)[k]? = some (some d)) :
    h.map Prod.fst = (history w).map Prod.fst ∧ h.length = (history w).length ∧
    (game w).finish (visible (game w) h) = SubmissionBinding.atHistory w.bound w.engine w.evidence ∧
    ((game w).finish (visible (game w) h)).wire = w.src.wire ∧
    (FixedExecution.atView (drv w) (visible (game w) h)).state.frames.reverse = callerRows w ∧
    ∃ p a v r b c ws parent, Join w z k p a v r b c ws parent ∧ d = p.sub z.programs a ∧
      Caller w z v b c ∧ Paid w v r := by
  obtain ⟨same,p,a,v,r,b,c,ws,parent,j,eq⟩ := captured.mp atK
  have shape : (visible (game w) h).map Prod.fst = h.map Prod.fst ∧
      (visible (game w) h).length = h.length :=
    Blocks.WorkView.shape (mode (game w)) (game w).next h
  rw [same] at shape ⊢
  exact ⟨shape.1.symm,shape.2.symm,rfl,
    (SourceReadback.request (SourceReadback.certify_iff.mp j.release)).2.1,rfl,
    p,a,v,r,b,c,ws,parent,j,eq,caller j.release j.dispatch j.left j.right,paid j.release j.app⟩

theorem fixed_stop {env : V33.NativeRoute.History.Policy}
    (width : 32 ≤ w.bits) (reader : w.bad = env.bad)
    (auth : SubmissionBinding.Authentic w.bits env w.src)
    (j : Join w z k p a v r b c ws parent)
    (e : Nat) (pad : Blocks.Request → Blocks.Raw) :
    let t := game w
    let log := Blocks.blakeLog t.req t.test (ask t) t.fuel e pad
    (capture w z log)[k]? = some (some (p.sub z.programs a)) ∧
    ReleaseDebits.journalCost w.evidence.journal =
      (v.observed.attempts.map ReleaseDebits.attemptCost).sum ∧
    ReleaseDebits.journalCost w.evidence.journal ≤ ReleaseDebits.cpuLimit := by
  intro t log
  have rel := j.release
  unfold LogReadback.source at rel
  rw [reader] at rel
  obtain ⟨_,stop,_,cost,limit⟩ := SourceReadback.stopped width auth rel
  have fixedEq : visible t log = history w :=
    (Blocks.WorkView.blake t.next t.req t.fuel t.test (e := e) pad).trans stop.symm
  exact ⟨captured.mpr ⟨fixedEq,p,a,v,r,b,c,ws,parent,j,rfl⟩,cost,limit⟩

/-- This disjunction keeps the failed archive, the rejected proof and the
valid equality case separate. A missing observation has no zero-cost rule. -/
def Unresolved (w : Context U B K A) (z : Archive) (h : Stop) :=
  visible (game w) h ≠ history w ∨
    ∀ k < (events w).length, atStart w z k = none ∨
      ∃ p a, atStart w z k = some (p,a) ∧
        ((p.sub z.programs a).ok = false ∨
          Weighted.Matches (p.caller z.programs).jobs (App.parse a.owner).tops
            a.challenges 6 (ActionReadback.reference a))

theorem unresolved_iff :
    DenseFoldResidual.Unpriced (capture w z h) id ↔ Unresolved w z h := by
  constructor
  · intro no
    by_cases same : visible (game w) h = history w
    · refine .inr ?_
      intro n _
      cases run : atStart w z n with
      | none => exact .inl rfl
      | some pair =>
        obtain ⟨q,x⟩ := pair
        refine .inr ⟨q,x,rfl,?_⟩
        cases ok : (q.sub z.programs x).ok with
        | false => exact .inl rfl
        | true =>
          refine .inr (Classical.byContradiction fun bad => no ?_)
          obtain ⟨v,r,b,c,ws,buf,j⟩ := atStart_iff.mp run
          have loc : (capture w z h)[n]? = some (some (q.sub z.programs x)) :=
            captured.mpr ⟨same,q,x,v,r,b,c,ws,buf,j,rfl⟩
          exact ⟨n,_,_,loc,rfl,ok,bad⟩
    · exact .inl same
  · rintro miss ⟨n,row,d,atN,eq,ok,bad⟩
    change row = some d at eq
    subst row
    obtain ⟨same,q,x,v,r,b,c,ws,buf,j,rfl⟩ := captured.mp atN
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp atN
    rw [length] at lt
    have run := atStart_iff.mpr ⟨v,r,b,c,ws,buf,j⟩
    unfold Unresolved at miss
    rcases (miss.resolve_left (fun ne => ne same)) n lt with none | ⟨q',x',loc,fail⟩
    · rw [none] at run
      contradiction
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans loc))
      rcases fail with reject | good
      · exact Bool.false_ne_true (reject.symm.trans ok)
      · exact bad good

theorem no_release (absent : LogReadback.source w = none) (z : Archive) (h : Stop) :
    Unresolved w z h := by
  refine .inr fun n _ => .inl ?_
  simp only [atStart,Bind.bind,absent,Option.bind_none]

/-! A single completed lookup names the slot. Later WHIR work on that
slot can occur many times. Uniqueness here applies only to the lookup. -/

end Readback

variable {h : Stop} {parent : Words}

private def lookupKeys (es : List StartEvent) :=
  (es.filterMap CPU.Matches.winner).map Prod.fst

private theorem lookupMem {es : List StartEvent} {n : UInt64}
    (hit : es[k]? = some (.lookup key n)) : key ∈ lookupKeys es :=
  List.mem_map.mpr ⟨(key,n),List.mem_filterMap.mpr
    ⟨_,List.mem_of_getElem? hit,rfl⟩,rfl⟩

private theorem oneLookup {es : List StartEvent} {n m : UInt64}
    (distinct : (lookupKeys es).Nodup)
    (l : es[i]? = some (.lookup key n)) (h : es[k]? = some (.lookup key m)) :
    i = k := by
  induction es generalizing i k with
  | nil => simp at l
  | cons e es ih =>
    cases i with
    | zero =>
      cases k with
      | zero => rfl
      | succ k =>
        have eq : e = .lookup key n := Option.some.inj l
        subst e
        have d : (key :: lookupKeys es).Nodup := distinct
        exact ((List.nodup_cons.mp d).1 (lookupMem (es := es) (k := k) (n := m) h)).elim
    | succ i =>
      cases k with
      | zero =>
        have eq : e = .lookup key m := Option.some.inj h
        subst e
        have d : (key :: lookupKeys es).Nodup := distinct
        exact ((List.nodup_cons.mp d).1 (lookupMem (es := es) (k := i) (n := n) l)).elim
      | succ k =>
        have tail : (lookupKeys es).Nodup := by
          cases e with
          | lookup t a =>
            have d : (t :: lookupKeys es).Nodup := distinct
            exact (List.nodup_cons.mp d).2
          | memory => exact distinct
          | whir => exact distinct
        exact congrArg Nat.succ (ih tail l h)

theorem distinct_keys (q : Paid w v r) : (lookupKeys r.events).Nodup := by
  obtain ⟨_,_,ok⟩ := q.dispatch
  have perm := (CPU.Matches.stage_matches q.stage ok).2.1.map Prod.fst
  exact perm.nodup_iff.mpr ((CPU.dispatch_spec _ _ _).mp ok).2.1

theorem before_work (q : Paid w v r) {n : UInt64}
    (l : r.events[k]? = some (.lookup key n)) (pos : r.events[i]? = some start) :
    k < i := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp pos
  let pre := r.events.take i
  let post := r.events.drop (i+1)
  have split : r.events = pre ++ start :: post := by
    have cut := List.take_append_drop i r.events
    rw [List.drop_eq_getElem_cons lt,eq] at cut
    exact cut.symm
  have stage := q.stage
  rw [CPU.Matches.stageOK,split] at stage
  have earlier : ∃ n, CPU.Matches.Event.lookup key n ∈ pre := by
    generalize pre = pref at stage ⊢
    cases pref with
    | nil => contradiction
    | cons e pre =>
      cases e with
      | memory a b =>
        have seen := CPU.Widths.consumed_before (s := key) (pre := pre) (post := post)
          (seen := []) (left := r.lookups) (Bool.and_eq_true_iff.mp stage).2
        obtain ⟨m,mem⟩ := seen.resolve_left (by simp)
        exact ⟨m,List.mem_cons_of_mem _ mem⟩
      | _ => contradiction
  obtain ⟨m,mem⟩ := earlier
  obtain ⟨j,loc⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp loc
  have before : j < i := by
    unfold pre at bound
    rw [List.length_take] at bound
    omega
  have atJ : r.events[j]? = some (.lookup key m) := by
    rw [split,List.getElem?_append_left bound,loc]
  rw [oneLookup (distinct_keys q) l atJ]
  exact before

/-! Locate a start in its original record and recover the reply at
that record's position. Empty records advance the reply coordinate
without advancing the start coordinate. -/

def InRecord (w : Context U B K A) (h : Stop) (k : Nat) (e : StartEvent) :=
  ∃ (pre : BudgetProjection.Journal) (row : Chronology.Record Blocks.Request) (post : BudgetProjection.Journal) (j : Nat),
    w.evidence.journal = pre ++ row :: post ∧
    k = (Chronology.events pre).length + j ∧ row.starts[j]? = some e ∧
    (visible (game w) h).reverse[pre.length]? = some row.read.pair

private theorem split_event {rs : BudgetProjection.Journal} {e : StartEvent}
    (loc : (Chronology.events rs)[k]? = some e) :
    ∃ (pre : BudgetProjection.Journal) (row : Chronology.Record Blocks.Request) (post : BudgetProjection.Journal) (j : Nat),
      rs = pre ++ row :: post ∧ k = (Chronology.events pre).length + j ∧
      row.starts[j]? = some e := by
  induction rs generalizing k with
  | nil => simp [Chronology.events] at loc
  | cons row rs ih =>
    change (row.starts ++ Chronology.events rs)[k]? = some e at loc
    by_cases small : k < row.starts.length
    · rw [List.getElem?_append_left small] at loc
      exact ⟨[],row,rs,k,rfl,(Nat.zero_add _).symm,loc⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt small)] at loc
      obtain ⟨pre,t,post,j,eq,idx,hit⟩ := ih loc
      refine ⟨row::pre,t,post,j,congrArg (List.cons row) eq,?_,hit⟩
      change k = (row.starts ++ Chronology.events pre).length + j
      rw [List.length_append]
      omega

theorem in_record {e : StartEvent} (same : visible (game w) h = history w)
    (loc : (events w)[k]? = some e) : InRecord w h k e := by
  obtain ⟨pre,row,post,j,split,idx,hit⟩ := split_event loc
  refine ⟨pre,row,post,j,split,idx,hit,?_⟩
  rw [same,history,Chronology.seen,HashRead.history,List.reverse_reverse,
    List.getElem?_map,List.getElem?_map,split,List.getElem?_append_right (le_refl _),
    Nat.sub_self]
  all_goals rfl

section Readback
variable [DecidableEq U]

theorem journal_site (atK : (capture w z h)[k]? = some (some d))
    (bad : discrepancy d = some (some (i,x))) :
    ∃ p a v r b c ws parent, Join w z k p a v r b c ws parent ∧
      d = p.sub z.programs a ∧ InRecord w h k (.lookup key (nonce a)) ∧
      ∃ n : Fin 31, x.paid.job = 5+n.val ∧
        (r.events.count start ≤ 4+n.val ∨
          ∃! t, Place w r (4+n.val) t ∧ k < t ∧ InRecord w h t start) := by
  obtain ⟨same,p,a,v,r,b,c,ws,buf,j,rfl⟩ := captured.mp atK
  obtain ⟨_,q,hit,_⟩ := join_source j
  obtain ⟨_,_,_,check,fail⟩ := first_iff.mp bad
  obtain ⟨n,idx,_⟩ := DenseFoldResidual.jobIndex check
    (List.mem_of_getElem? (DenseFoldResidual.located fail).1)
  refine ⟨p,a,v,r,b,c,ws,buf,j,rfl,in_record same hit,n,idx,?_⟩
  rcases le_or_gt (r.events.count start) (4+n.val) with short | enough
  · exact .inl short
  · obtain ⟨t,atT,only⟩ := place_of_count q enough
    exact .inr ⟨t,⟨atT,before_work q j.lookup atT.1,in_record same atT.2.1⟩,
      fun m hm => only m hm.1⟩

theorem unique_slot {i : Nat} {d' : Submission}
    (left : (capture w z h)[k]? = some (some d))
    (right : (capture w z h)[i]? = some (some d')) :
    k = i ∧ d = d' := by
  obtain ⟨_,p,a,v,r,b,c,ws,parent,j,_⟩ := captured.mp left
  obtain ⟨_,p',a',v',r',b',c',ws',parent',j',_⟩ := captured.mp right
  have same := Option.some.inj (j.release.symm.trans j'.release)
  subst v'
  have sameRun := Option.some.inj (j.app.symm.trans j'.app)
  subst r'
  have eq := oneLookup (distinct_keys (paid j.release j.app)) j.lookup j'.lookup
  subst i
  exact ⟨rfl,Option.some.inj (Option.some.inj (left.symm.trans right))⟩

theorem unique_discrepancy {j m : Nat} {e : Submission} {y : Site}
    (l : (capture w z h)[k]? = some (some d))
    (r : (capture w z h)[j]? = some (some e))
    (left : discrepancy d = some (some (i,x)))
    (right : discrepancy e = some (some (m,y))) :
    k = j ∧ i = m ∧ x = y := by
  obtain ⟨eq,same⟩ := unique_slot l r
  subst e
  exact ⟨eq,Prod.mk.inj (Option.some.inj (Option.some.inj (left.symm.trans right)))⟩

theorem stopped_count (w : Context U B K A) (z : Archive) (h : Stop) :
    (DenseFoldResidual.Slots (capture w z h) id).card ≤ 297 ∧
    (DenseFoldResidual.Violations (capture w z h) id).card ≤ 1 := by
  classical
  let cap := capture w z h
  have loc (i : Fin cap.length) (d : Submission) (hit : id (cap.get i) = some d) :
      (capture w z h)[i.val]? = some (some d) :=
    (List.getElem?_eq_getElem i.isLt).trans (congrArg some hit)
  constructor
  · have inj : Set.InjOn Prod.snd (↑(DenseFoldResidual.Slots cap id) :
        Set (Fin cap.length × Fin 297)) := by
      rintro ⟨i,j⟩ a ⟨k,l⟩ b eq
      change j = l at eq
      change (i,j) ∈ DenseFoldResidual.Slots cap id at a
      change (k,l) ∈ DenseFoldResidual.Slots cap id at b
      unfold DenseFoldResidual.Slots at a b
      obtain ⟨d,_,_,_,left,_⟩ := (Finset.mem_filter.mp a).2
      obtain ⟨e,_,_,_,right,_⟩ := (Finset.mem_filter.mp b).2
      exact Prod.ext (Fin.ext (unique_slot (loc i d left) (loc k e right)).1) eq
    change (DenseFoldResidual.Slots cap id).card ≤ 297
    rw [← Finset.card_image_of_injOn inj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  · apply Finset.card_le_one.mpr
    rintro ⟨i,j⟩ a ⟨k,l⟩ b
    change (i,j) ∈ DenseFoldResidual.Violations cap id at a
    change (k,l) ∈ DenseFoldResidual.Violations cap id at b
    unfold DenseFoldResidual.Violations at a b
    obtain ⟨d,_,left,one⟩ := (Finset.mem_filter.mp a).2
    obtain ⟨e,_,right,two⟩ := (Finset.mem_filter.mp b).2
    obtain ⟨eq,same⟩ := unique_slot (loc i d left) (loc k e right)
    subst e
    exact Prod.ext (Fin.ext eq) (DenseFoldResidual.disjoint one two).1

/-- The ledger trial is computed on this log. The free trial in the
reduced-reader context plays no part in the wire or receipt identity. -/
theorem release_record (valid : NativeChain.Digest → Prop)
    (same : visible (game w) h = history w) (rel : LogReadback.source w = some v) :
    let u := LocalPrices.record (game w) (ReleaseReadback.model valid) h
    u.wire = w.src.wire ∧ u.record = v.report.tr ∧
    u.record.answer.wire.unified = v.report.rounds := by
  intro u
  have cert := SourceReadback.certify_iff.mp rel
  have wire : u.wire = w.src.wire := by
    change ((game w).finish (visible (game w) h)).wire = _
    rw [same]
    exact (SourceReadback.request cert).2.1
  have seen := (OuterSource.inspect_iff.mp (OuterSource.entry_parts cert.source.entry).1).1
  have pass : ReleaseStream.check w.src.wire v.observed.files = some v.report :=
    (Option.filter_eq_some_iff.mp seen).1
  have checked := ReleaseStream.verified pass
  have actual : NC4.Wire.verify (ReleaseReadback.model valid).setup
      (ReleaseReadback.model valid).reader u.wire = some v.report.tr := by
    rw [wire]
    exact (RetainedEpilogue.FinalImage.to_checked checked.source).1
  have eq : u.record = v.report.tr := by
    unfold u LocalPrices.record NativeReceiptBudget.Machine.trial
    change (NC4.Wire.verify (ReleaseReadback.model valid).setup
      (ReleaseReadback.model valid).reader
      ((game w).finish (visible (game w) h)).wire).getD _ = _
    change NC4.Wire.verify _ _ ((game w).finish (visible (game w) h)).wire = _ at actual
    rw [actual,Option.getD_some]
  refine ⟨wire,eq,?_⟩
  rw [eq]
  exact congrArg NC1.Regs.unified ((NC1.decode_spec ..).mp checked.profile.2).1

/-- Optional reduced-reader evidence is evaluated on the trial of the
same stopping history. Its producer run is the *next* CPU run. -/
theorem reduced {w : Context U B Nat A} {valid : NativeChain.Digest → Prop}
    {v' : ReleaseRow U Words} {q : ReducedReader.Readout} {t : StageRun}
    (j : Join w z k p a v r b c ws parent)
    (acc : NativeReceiptBudget.accepted (ReleaseReadback.model valid)
      (LocalPrices.record (game w) (ReleaseReadback.model valid) h))
    (ok : LogReadback.inspect
      {w with trial := LocalPrices.record (game w) (ReleaseReadback.model valid) h}
      z.dispatch = some (v',q,t)) :
    v' = v ∧ v.ticket.runs[0]? = some r ∧ v.ticket.runs[1]? = some t ∧
      (LocalPrices.record (game w) (ReleaseReadback.model valid) h).record = v.report.tr := by
  let w' := {w with trial := LocalPrices.record (game w) (ReleaseReadback.model valid) h}
  have pass : LogReadback.Passed w' z.dispatch v' q t := LogReadback.inspect_iff.mp ok
  have source : LogReadback.source w = some v' := pass.release
  have eq := Option.some.inj (source.symm.trans j.release)
  subst v'
  have link := LogReadback.binding (valid := valid) pass acc
  have atT := pass.produced
  rw [link.childAt] at atT
  exact ⟨rfl,j.app,atT,link.receipt⟩

end Readback

def Finding (d : Submission) (xs : List Site) :=
  (discrepancy d = some none ∧ Clean xs) ∨
    ∃ (i : Fin 297) (x : Site), discrepancy d = some (some (i.val,x)) ∧ xs[i.val]? = some x ∧
      x.actual ≠ x.target ∧ Violated xs i.val x ∧ Failure [] x ∧
      (∀ log : DensePrior.Log, DenseDriver.Fits DenseDispatch.concrete log → Failure log x) ∧
      ∀ j y, Violated xs j y → j = i.val ∧ y = x

theorem finding (ok : Checked d s u xs) : Finding d xs := by
  rcases ok.classification with ⟨clean,_⟩ | ⟨i,x,hit,_,fault,prior,unique⟩
  · exact .inl ⟨(clean_iff ok).mpr clean,clean⟩
  · obtain ⟨loc,_,ne⟩ := DenseFoldResidual.located hit
    exact .inr ⟨i,x,first_iff.mpr ⟨s,u,xs,ok,hit⟩,loc,ne,hit,fault,prior,unique⟩

section Readback
variable [DecidableEq U]

/-- On the traced side of the split the prior receipt, the registered
owner, the proof, and the selected event all come from the same read.
This predicate still requires a price. -/
def Traced (w : Context U B K A) (z : Archive) (valid : NativeChain.Digest → Prop) (h : Stop) :=
  let tr := LocalPrices.record (game w) (ReleaseReadback.model valid) h
  visible (game w) h = history w ∧
  ∃ k p a v r b c ws parent, ∃ (s : Session) (u : Fold) (xs : List Site),
    Join w z k p a v r b c ws parent ∧ Caller w z v b c ∧ Paid w v r ∧
    tr.wire = w.src.wire ∧ tr.record = v.report.tr ∧
    (events w)[k]? = some (.lookup key (SuffixWire.nonce s.lo s.hi)) ∧
    let d := Packet.sub p z.programs a
    d.bad ∧ (capture w z h)[k]? = some (some d) ∧
    (∀ i e, (capture w z h)[i]? = some (some e) → i = k ∧ e = d) ∧
    ∃ checked : Checked d s u xs,
      DenseFirstCoverage.submission z.programs (attempt w z k p a checked) =
        some (p.caller z.programs,receipt checked) ∧
      readSites d = some xs ∧ xs.length = 297 ∧ Finding d xs ∧
      DenseFoldResidual.LedgerEvent d.view d.e d.ref d.tape d.calls d.reads d.actions
        s u d.jobs xs

theorem traced_iff (valid : NativeChain.Digest → Prop) :
    DenseFoldResidual.Accounted (capture w z h) id ↔ Traced w z valid h := by
  constructor
  · rintro ⟨k,row,d,s,u,xs,atK,get,bad,_,ok,ev⟩
    change row = some d at get
    subst row
    obtain ⟨same,p,a,v,r,b,c,ws,buf,j,rfl⟩ := captured.mp atK
    obtain ⟨wire,tr,_⟩ := release_record valid same j.release
    exact ⟨same,k,p,a,v,r,b,c,ws,buf,s,u,xs,j,caller j.release j.dispatch j.left j.right,
      paid j.release j.app,wire,tr,(lookup j ok).1,bad,atK,
      fun _ _ hit => unique_slot hit atK,ok,(earlier j ok).2.1,reconstructed ok,
      ok.report.2.1,finding ok,ev⟩
  · rintro ⟨_,k,p,a,v,r,b,c,ws,buf,s,u,xs,_,_,_,_,_,_,bad,atK,only,ok,_,_,_,_,ev⟩
    refine ⟨k,_,_,s,u,xs,atK,rfl,bad,?_,ok,ev⟩
    rintro i lt ⟨row,d,atI,get,_⟩
    change row = some d at get
    subst row
    exact (Nat.ne_of_lt lt) (only i d atI).1

theorem classify (w : Context U B K A) (z : Archive) (valid : NativeChain.Digest → Prop)
    (h : Stop) : Unresolved w z h ↔ ¬ Traced w z valid h := by
  rw [← unresolved_iff,← traced_iff valid]
  constructor
  · exact DenseFoldResidual.exclusive _ _
  · intro no
    exact (DenseFoldResidual.stopped _ _).resolve_right no

end Readback

#print axioms reconstructed
#print axioms read_first
#print axioms first_iff
#print axioms clean_iff
#print axioms sixth
#print axioms product_fields
#print axioms replay_eq
#print axioms lookup_bound
#print axioms physical
#print axioms fields_iff
#print axioms all_jobs
#print axioms memory_nonce
#print axioms offer_fields
#print axioms oldest
#print axioms winnerCount
#print axioms keyCount
#print axioms paid
#print axioms paid_lookup
#print axioms rank_at
#print axioms whirCount
#print axioms widthCount
#print axioms place_of_count
#print axioms clocked
#print axioms successor
#print axioms dispatch_iff
#print axioms caller
#print axioms atStart_iff
#print axioms join_source
#print axioms lookup
#print axioms worker
#print axioms occurrence
#print axioms earlier
#print axioms length
#print axioms ordinal
#print axioms captured
#print axioms replayed
#print axioms fixed_stop
#print axioms unresolved_iff
#print axioms no_release
#print axioms lookupMem
#print axioms oneLookup
#print axioms distinct_keys
#print axioms before_work
#print axioms split_event
#print axioms in_record
#print axioms journal_site
#print axioms unique_slot
#print axioms unique_discrepancy
#print axioms stopped_count
#print axioms release_record
#print axioms reduced
#print axioms finding
#print axioms traced_iff
#print axioms classify

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldCapture

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.OpeningMass.FoldCapture
open Finset NativeChain NativeReceiptBudget
open WorkView WorkStops.CPU Bridge Bridge.Adaptive
open NativeMemoryTrials (space)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFoldCapture
  (Context Archive game capture Unresolved Traced traced_iff unresolved_iff)
open scoped Classical
attribute [local irreducible] space NativeSampler.limit Fintype.card ReleaseReadback.model

variable {U B K A H : Type} [DecidableEq U]
variable {plan : Plan Request} {f : VectorTable Request} {n : Nat}

def ledger (w : Context U B K A) (z : Archive) (p : MeasuredBudget.Positions Request n)
    (t : TreeReceipt.Full (game w) plan f) (valid : Digest → Prop)
    (a : LocalPrices.Sheet Request n) (g : Guide Request K H) (h : Log Request) :=
  let v := ReleaseReadback.model valid
  (baseGap p t v a g h ∧ Unresolved w z h) ∨
    (LocalPrices.source v (LocalPrices.record (game w) v h) none ∧ Traced w z valid h)

theorem ledger_iff (w : Context U B K A) (z : Archive) (p : MeasuredBudget.Positions Request n)
    (t : TreeReceipt.Full (game w) plan f) (valid : Digest → Prop)
    (a : LocalPrices.Sheet Request n) (g : Guide Request K H) (h : Log Request) :
    FoldResidual.ledger p t (ReleaseReadback.model valid) a g (capture w z) id h ↔
      ledger w z p t valid a g h := by
  unfold FoldResidual.ledger ledger
  rw [unresolved_iff,traced_iff valid]

theorem cover (w : Context U B K A) (z : Archive) (p : MeasuredBudget.Positions Request n)
    (t : TreeReceipt.Full (game w) plan f) (valid : Digest → Prop)
    (a : LocalPrices.Sheet Request n) (g : Guide Request K H) (h : Log Request)
    (bad : baseGap p t (ReleaseReadback.model valid) a g h) :
    ledger w z p t valid a g h :=
  (ledger_iff w z p t valid a g h).mp
    (FoldResidual.cover p t _ a g (capture w z) id h bad)

theorem gap (w : Context U B K A) (z : Archive) (p : MeasuredBudget.Positions Request n)
    (t : TreeReceipt.Full (game w) plan f) (valid : Digest → Prop)
    (a : LocalPrices.Sheet Request n) (g : Guide Request K H) (h : Log Request)
    (bad : LocalPrices.gap p t (ReleaseReadback.model valid) a h) :
    (∃ i, First (ReleaseReadback.model valid)
      (LocalPrices.record (game w) (ReleaseReadback.model valid) h)
      (g.extract (visible (game w) h)) i) ∨ ledger w z p t valid a g h :=
  (gap_cases g bad).imp_right (cover w z p t valid a g h)

theorem tags (w : Context U B K A) (z : Archive) (p : MeasuredBudget.Positions Request n)
    (t : TreeReceipt.Full (game w) plan f) (valid : Digest → Prop)
    (a : LocalPrices.Sheet Request n) (g : Guide Request K H) (tag : Log Request → Request) :
    baseTags p t (ReleaseReadback.model valid) a g tag ⊆
      LocalPrices.tags (game w) tag (ledger w z p t valid a g) := by
  have same : FoldResidual.ledger p t (ReleaseReadback.model valid) a g (capture w z) id =
      ledger w z p t valid a g := funext fun h => propext (ledger_iff w z p t valid a g h)
  rw [← same]
  exact FoldResidual.tags p t _ a g _ _ tag

def Allowance (w : Context U B K A) (z : Archive) (p : MeasuredBudget.Positions Request n)
    (t : TreeReceipt.Full (game w) plan f) (valid : Digest → Prop)
    (a : LocalPrices.Sheet Request n) (g : Guide Request K H) (tag : Log Request → Request) :=
  let v := ReleaseReadback.model valid
  let N := (tables Request space).card
  (book (game w) v g).bill v (tables Request space) * 2^209 +
    LocalPrices.rounded (LocalPrices.tags (game w) tag (ledger w z p t valid a g)) * N ≤
      (MeasuredBudget.remaining n - LocalPrices.debit a) * N

theorem fits (w : Context U B K A) (z : Archive) (p : MeasuredBudget.Positions Request n)
    (t : TreeReceipt.Full (game w) plan f) (valid : Digest → Prop)
    (a : LocalPrices.Sheet Request n) (g : Guide Request K H) (tag : Log Request → Request)
    (paid : Allowance w z p t valid a g tag) :
    Fits p t (ReleaseReadback.model valid) a g tag := by
  have mono : LocalPrices.rounded (baseTags p t (ReleaseReadback.model valid) a g tag) ≤
      LocalPrices.rounded (LocalPrices.tags (game w) tag (ledger w z p t valid a g)) :=
    (LocalPrices.rounded_iff _).mpr
      ((card_le_card (tags w z p t valid a g tag)).trans
        ((LocalPrices.rounded_iff _).mp le_rfl))
  let v := ReleaseReadback.model valid
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right (tables Request space).card mono)
    ((book (game w) v g).bill v (tables Request space) * 2^209)).trans paid

omit [DecidableEq U] in
theorem issuing (w : Context U B K A) :
    Sequence.Joined (FixedInputs.policy (OuterSource.program w.bound w.engine))
      (OuterSource.program w.bound w.engine).count [] :=
  FixedInputs.Issuing.joined (OuterSource.program w.bound w.engine)
    (FixedExecution.choose (FixedExecution.driver w.bound.app w.engine)) rfl

theorem room (w : Context U B K A) (z : Archive) (valid : Digest → Prop)
    (a : LocalPrices.Assignment) (g : Guide Request K H)
    (paid : Allowance w z a.position
      ((FixedInputs.invariant (FixedExecution.selection w.bound)
        (OuterSource.program w.bound w.engine) (issuing w)).tree a.initial)
      valid a.sheet g (a.localPick none)) :
    Room (FixedExecution.selection w.bound) (OuterSource.program w.bound w.engine)
      valid (issuing w) a g :=
  fits w z a.position ((FixedInputs.invariant (FixedExecution.selection w.bound)
    (OuterSource.program w.bound w.engine) (issuing w)).tree a.initial)
    valid a.sheet g (a.localPick none) paid

#print axioms ledger_iff
#print axioms cover
#print axioms gap
#print axioms tags
#print axioms fits
#print axioms issuing
#print axioms room

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.OpeningMass.FoldCapture
end
