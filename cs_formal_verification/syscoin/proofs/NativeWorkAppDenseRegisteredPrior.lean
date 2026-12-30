import NativeWorkAppDensePhysicalPrefix
import NativeWorkConcreteActions
import NativeWorkAppDenseRetainedPrior
import NativeWorkAppDenseNextCommit
import NativeWorkAppDenseFifthDelivery
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseIssuedRun
import NativeWorkAppDensePrefixQuery
import NativeWorkAppDenseWorkerOffer
import NativeWorkAppDenseCharges
import NativeWorkAppDenseWinners
import NativeWorkAppDenseWorkers
import NativeWorkAppDenseWhir

/-!
FF09. One retained public caller through the sixth launch.

Use registered for the raw capture, review for a verified session,
and standalone_capture for a capture without a producer association.

The comparison side has an independently supplied owner, proof, action,
read, event and worker stream. A positive registration does not say whose
proof it is. Check the owner view and the generated prefix separately.
In particular a suffix cannot supply either limb of the fifth nonce.

Keep three questions separate. Was this interleaving authorized? Did the
opened quadratic match the already generated words? Did a separate contest
controller charge the same ordered addresses? None is a test on a digest
alone. Only the first caller below participates in the table accounting.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4800000

noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRegisteredPrior

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open Observed (Observation Op)
open DenseWorkers (Job State)
open DenseDispatch (Oracle concrete input key low high)
open DenseJournal (Call nextCall)
open DenseReceived (Verified Session)
open DenseWhir (Fold)
open DenseAffineBase (leaves)
open DenseKeptWire (wire)
open DenseNextCommit (Message)
open DenseFifthDelivery (baseView root clock)
open DensePhysicalPrefix (Arbiter authorize)
open DenseWinners (winner)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseDispatch.concrete DenseMix.run DenseJournal.search
attribute [local irreducible] DenseDepot.build DenseSerialFFT.columns DenseLaunch.gkr
attribute [local irreducible] DenseBranches.make DenseMixing.mix DenseProposal.packet
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseQueryCall.run
attribute [local irreducible] DenseContest.search DenseBaseCall.run DenseSqueeze.packet
attribute [local irreducible] DenseFifthDelivery.run DenseNextCommit.run DenseWhir.replay
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.done DenseWorkers.advance

variable {m count : Nat} {jobs : Masks.Jobs} {pol : DenseContest.Policy} {v : View}
variable {e ref tape calls reads actions ys : Words} {u : Fold} {s : Session}
variable {st ev : List NC4.Sparse.Byte} {js : List Job} {os : List Observation}
variable {stop : State} {j : Job} {arb : Arbiter} {msg : Message}

/-! The public side consumes the result once. It receives no worker
records, registered action words, contest controller or sixth nonce. -/

def prior (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) :=
  DenseRetainedPrior.run m DenseBatchPosting.budget jobs v e (DensePhysicalPrefix.pick arb)

def launch (m : Nat) (p : DenseMix.Frame × Option Message) : Call DenseMix.Frame :=
  DenseFifthDelivery.openSix m (fun _ => p.2.map Message.coeffs) p.1

def run (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) :=
  nextCall (prior arb m jobs v e) (launch m)

theorem projection (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View)
    (e : Words) (H : Oracle) :
    let p := prior arb m jobs v e H
    let x := DensePhysicalPrefix.run arb m 31 jobs v e H
    p.value.1 = x.value ∧ p.log = x.log := by
  dsimp only [prior]
  rw [DenseRetainedPrior.ordered,DensePhysicalPrefix.public_trace]
  exact ⟨rfl,rfl⟩

theorem checked (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (room : v.tops.length + e.length + 128 ≤ m+10) :
    DenseJournal.Checked m (run arb m jobs v e) := by
  unfold run prior
  apply DenseJournal.compose (DenseRetainedPrior.checked _ _ _ _ _ _ room)
  intro p
  rw [launch,DenseFifthDelivery.openSix]
  cases p.1.cursor.mode <;> try exact DenseJournal.constant _ _
  simp only
  split
  · exact DenseMix.admitted _ _
  · exact DenseJournal.constant _ _

theorem population (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (room : v.tops.length + e.length + 128 ≤ m+10) :
    let p := run arb m jobs v e
    (∑ path ∈ DenseJournal.paths m p, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (checked arb m jobs v e room)

theorem start_free (m : Nat) (f : DenseMix.Frame) (H : Oracle) (c : DenseDispatch.Input)
    (mode : f.cursor.mode = .idle) (bits : c.bits = 19) :
    (DenseMix.advance f (.worker (.launch c) : DenseMix.Instruction m) H).log = [] := by
  have go : DenseDriver.next f.cursor (.launch c) =
      some (.skip ⟨⟨f.cursor.tick+1,f.cursor.sid,.live c c.initial⟩,.launch c,.start f.cursor.sid⟩) := by
    have le : c.bits ≤ 32 := by omega
    simp only [DenseDriver.next,mode,le,guard,↓reduceIte,Bind.bind,pure,Option.bind_some]
  rw [DenseFifthDelivery.one (f := f) m H go]
  all_goals rfl

theorem launch_log (m : Nat) (p : DenseMix.Frame × Option Message) (H : Oracle) :
    (launch m p H).log = [] := by
  rw [launch,DenseFifthDelivery.openSix]
  cases idle : p.1.cursor.mode <;> try rfl
  simp only
  split
  · unfold DenseFifthDelivery.sixth
    split
    · split
      · exact start_free m p.1 H _ idle rfl
      · rfl
    · rfl
  · rfl

theorem ledger (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (H : Oracle) :
    (run arb m jobs v e H).log = (DensePhysicalPrefix.run arb m 31 jobs v e H).log := by
  rw [run,nextCall]
  change (prior arb m jobs v e H).log ++ (launch m (prior arb m jobs v e H).value H).log = _
  rw [launch_log,List.append_nil]
  exact (projection arb m jobs v e H).2

theorem same_paths (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (room : v.tops.length + e.length + 128 ≤ m+10) (H G : Oracle) :
    run arb m jobs v e G = run arb m jobs v e H ↔
      DensePhysicalPrefix.run arb m 31 jobs v e G =
        DensePhysicalPrefix.run arb m 31 jobs v e H := by
  rw [DenseJournal.agrees (checked arb m jobs v e room),
    DenseJournal.agrees (DensePhysicalPrefix.checked arb m 31 jobs v e room),
    ledger]

/-- No publication means no new record. Even the branch that emits a
stop command retains the existing worker records and exposure list. -/
theorem no_start (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (H : Oracle) (noneSent : (prior arb m jobs v e H).value.2 = none) :
    let x := DensePhysicalPrefix.run arb m 31 jobs v e H
    let z := run arb m jobs v e H
    z.value.records = x.value.records ∧ z.log = x.log := by
  intro x z
  let p := prior arb m jobs v e H
  have same : p.value.1 = x.value := (projection arb m jobs v e H).1
  refine ⟨?_,ledger arb m jobs v e H⟩
  change (launch m p.value H).value.records = x.value.records
  change p.value.2 = none at noneSent
  rw [← same,launch,DenseFifthDelivery.openSix]
  cases p.value.1.cursor.mode <;> try rfl
  simp only
  split
  · rw [DenseFifthDelivery.sixth,noneSent]
    all_goals rfl
  · rfl

theorem rejected {t : Nat} {rep : DenseDriver.Report}
    (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) (H : Oracle)
    (cur : (DenseBatchPosting.publicRun m jobs v e (DensePhysicalPrefix.pick arb) H).value.cursor =
      ⟨t,4,.verify rep⟩)
    (live : (DenseBatchPosting.publicRun m jobs v e (DensePhysicalPrefix.pick arb) H).value.live = true)
    (bits : rep.cfg.bits = 21)
    (bad : HashRead.passes (H (root rep) 0) rep.cfg.bits = false) :
    let pre := DenseBatchPosting.publicRun m jobs v e (DensePhysicalPrefix.pick arb) H
    let z := run arb m jobs v e H
    z.value = DenseFifthDelivery.received pre.value t rep (H (root rep)) ∧
    z.value.cursor.mode = .rejected ∧
    z.log = pre.log ++ [.full (root rep) (H (root rep))] := by
  intro pre z
  let p := prior arb m jobs v e H
  let y := DenseFifthDelivery.received pre.value t rep (H (root rep))
  obtain ⟨step,mode⟩ := DenseFifthDelivery.rejected m 31 H cur live bits bad
  have paid : DensePhysicalPrefix.run arb m 31 jobs v e H =
      ⟨y,pre.log ++ [.full (root rep) (H (root rep))]⟩ := by
    change (⟨(DenseFifthDelivery.resume m 31 pre.value H).value,
      pre.log ++ (DenseFifthDelivery.resume m 31 pre.value H).log⟩ : DenseJournal.Entry DenseMix.Frame) = _
    rw [step]
  have frame : p.value.1 = y :=
    (projection arb m jobs v e H).1.trans (congrArg (fun a : DenseJournal.Entry DenseMix.Frame => a.value) paid)
  have fail : y.cursor.mode = .rejected := mode
  have unchanged : z.value = y := by
    change (launch m p.value H).value = y
    rw [launch,frame,DenseFifthDelivery.openSix,fail]
    all_goals rfl
  exact ⟨unchanged,by rw [unchanged,fail],(ledger arb m jobs v e H).trans
    (congrArg (fun a : DenseJournal.Entry DenseMix.Frame => a.log) paid)⟩

/-! A bound on the actual words of every unsuccessful comparison call.
The stopped GKR, missing batch, failed fold, failed outside search,
unlaunched query and failed contest are included. -/

theorem proposal_bound (jobs : Masks.Jobs) (v : View) (e : Words) (H : Oracle)
    (top : Masks.TopOK v.tops = true) (wide : (DenseCausal.lead v).length = 138) :
    (DenseProposal.produce (jobs 6) v e H).value.words.length ≤ 9316 := by
  have h := DenseLaunch.through v e jobs H top wide
  unfold DensePassage.Reaches at h
  cases state : (DenseLaunch.gkr (jobs 6) v e H).value.status with
  | stopped k why =>
    rw [state] at h
    rw [DenseProposal.stopped k why state]
    exact Nat.le_trans (Nat.le_of_lt h) (by decide)
  | ready a =>
    rw [state] at h
    cases win : DenseHarvest.answer (DenseJournal.search ⟨a.seed,11⟩ H).value with
    | none =>
      rw [DenseProposal.exhausted state win]
      exact Nat.le_trans h.1.le (by decide)
    | some pair =>
      obtain ⟨n,d⟩ := pair
      rw [DenseProposal.issued state win]
      dsimp only
      rw [DenseProposal.size _ _ h.1 (DenseProposal.width _ _)]
      split <;> decide

theorem suffix_bound (t : DenseVectors.Col) (r : Elem) (cap : Words)
    (w : DenseDriver.Result) (len : cap.length = 128) :
    (DenseOutside.suffix t r cap w).length ≤ 136 := by
  cases hit : DenseHarvest.answer w with
  | none => rw [DenseOutside.stopped len hit]; decide
  | some pair =>
    obtain ⟨i,b⟩ := pair
    exact (DenseOutside.width len hit).le

theorem outside_bound (jobs : Masks.Jobs) (v : View) (e : Words) (H : Oracle)
    (top : Masks.TopOK v.tops = true) (wide : (DenseCausal.lead v).length = 138) :
    (DenseOutside.run (jobs 6) v e H).value.words.length ≤ 9452 := by
  have aux (p : DenseProposal.Output) :
      (DenseOutside.after (jobs 6) p H).value.words.length ≤ p.words.length + 136 := by
    generalize hx : DenseOutside.after (jobs 6) p = a
    unfold DenseOutside.after at hx
    split at hx <;> subst a
    · simp only [DenseOutside.send,nextCall,DenseJournal.fixed,List.length_append]
      exact Nat.add_le_add_left (suffix_bound _ _ _ _ (DenseBranches.total _ _ H).1) _
    · exact Nat.le_add_right _ _
  unfold DenseOutside.run
  exact Nat.le_trans (aux (DenseProposal.produce (jobs 6) v e H).value)
    (Nat.add_le_add_right (proposal_bound jobs v e H top wide) 136)

theorem no_query (jobs : Masks.Jobs) (pol : DenseContest.Policy) (v : View) (e : Words)
    (miss : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value = none) :
    wire jobs pol v e =
      (DenseOutside.run (jobs 6) (DenseSavedCall.source jobs v concrete) e concrete).value.words := by
  let a := DenseSavedCall.source jobs v concrete
  have origin : (DenseIssuedRun.run jobs pol v e concrete).value.prior =
      (DenseQueryCall.run pol (jobs 6) a e concrete).value :=
    (DenseBaseCall.chronology (leaves jobs) pol (jobs 6) (baseView jobs v) e concrete).1
  unfold DenseAnswerCut.issued at miss
  rw [origin] at miss
  unfold wire DenseIssuedRun.run DenseBaseCall.run
  change DenseBaseCall.transmitted (DenseBaseCall.append (leaves jobs)
    (DenseDepot.build (leaves jobs) concrete).value
    (DenseQueryCall.run pol (jobs 6) a e concrete).value) = _
  rw [DenseBaseCall.missing _ _ _ miss]
  cases hit : DenseQueryCall.launch (jobs 6) (DenseOutside.run (jobs 6) a e concrete).value with
  | none => rw [DenseQueryCall.halted pol hit]
  | some seed =>
    rw [DenseQueryCall.issued pol hit] at miss ⊢
    simp only [Option.bind_some] at miss
    simp only [DenseQueryCall.suffix,miss,Option.map_none,Option.getD_none,List.append_nil]
    all_goals rfl

theorem issued_iff (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8) :
    (∃ pkt, DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value = some pkt) ↔
      9452 < (wire jobs pol v e).length := by
  constructor
  · rintro ⟨pkt,hit⟩
    obtain ⟨_,_,_,_,_,_,sent⟩ := DenseNextCommit.delivery top eight hit
    rw [sent.length]
    omega
  · intro large
    cases h : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value with
    | none =>
      rw [no_query jobs pol v e h] at large
      exact False.elim (Nat.not_lt_of_ge (outside_bound jobs
        (DenseSavedCall.source jobs v concrete) e concrete top
        (DenseGkrPosted.lead_size jobs v concrete eight)) large)
    | some p => exact ⟨p,rfl⟩

theorem short (m : Nat) (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (small : (wire jobs pol v e).length ≤ 9452) :
    DenseNextCommit.run m jobs pol v e concrete =
      ⟨none,(DenseIssuedRun.run jobs pol v e concrete).log⟩ := by
  apply DenseRetainedPrior.unissued
  left
  cases h : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value with
  | none => rfl
  | some p => exact False.elim ((Nat.not_lt_of_ge small) ((issued_iff top eight).mp ⟨p,h⟩))

/-! Recover the actual coefficient action in two ways. Count the words
consumed up to the post-opening state, and independently index the full
decoded frame list by the schedule. Offsets are zero based. -/

theorem action_cursor (h : Verified v e ref tape calls reads actions u s) :
    actions.drop 17148 = s.post.s.c.actions := by
  obtain ⟨_,_,_,_,_,start,_⟩ := DenseGates.start (DenseReceived.replay h)
  have head := ConcreteActions.front start
  rw [Option.some.inj (start.lo.symm.trans h.low),Option.some.inj (start.hi.symm.trans h.high),
    Option.some.inj (start.front.symm.trans h.front)] at head
  have first : DenseWhir.round s.f DenseBoundary.base = some s.post := by
    rw [DenseReceived.cut]
    simp only [h.fold,h.update,Bind.bind,Option.bind_some]
  obtain ⟨es,shape,path⟩ := ConcreteActions.join head
    (ConcreteActions.join (ConcreteActions.work h.batch.read) (ConcreteActions.round first))
  have n : (ConcreteActions.wire (ConcreteActions.stamp Blake.hashes 0 es)).length = 17148 := by
    rw [(ConcreteActions.lengths _).1,ConcreteActions.stamp_marks,shape,List.flatMap_append,
      List.map_append,List.sum_append,ConcreteActions.stages.2.1]
    all_goals rfl
  have cut : actions = ConcreteActions.wire (ConcreteActions.stamp Blake.hashes 0 es) ++
      s.post.s.c.actions := path.actions
  rw [cut,List.drop_left' n]

variable {es : List ConcreteActions.Event} {fs : List ConcreteActions.Frame}

theorem offset :
    (((ConcreteActions.marks.take 712).map (fun x => 11 + x.2)).sum = 17148) := by
  decide +kernel

theorem window (inv : ConcreteActions.Inventory v e reads actions u es fs)
    {a b : ConcreteActions.Frame} (atPair : (fs.drop 711).take 2 = [a,b])
    (len : b.data.length = 18) :
    (actions.drop 17148).take 29 = b.wire := by
  have n : (ConcreteActions.wire (fs.take 712)).length = 17148 := by
    rw [(ConcreteActions.lengths _).1,List.map_take,inv.kinds]
    exact offset
  have k : b.wire.length = 29 := by
    rw [ConcreteActions.Frame.wire,List.length_append,List.length_append,List.length_ofFn,len]
    all_goals rfl
  have pair := List.take_append_drop 2 (fs.drop 711)
  rw [atPair] at pair
  have next := congrArg (List.drop 1) pair.symm
  rw [List.drop_drop] at next
  let rest := (fs.drop 711).drop 2
  have tail : fs.drop 712 = b :: rest := next
  have splitAt := (List.take_append_drop 712 fs).symm
  rw [tail] at splitAt
  have act := inv.actionSplit
  rw [splitAt,ConcreteActions.wire_append,List.append_assoc] at act
  rw [act,List.drop_left' n]
  change ((b.wire ++ ConcreteActions.wire rest) ++ u.s.c.actions).take 29 = _
  rw [List.append_assoc,List.take_left' k]

theorem unpack {z : Seed} {xs data : Words}
    (size : s.post.s.seed.words.size = 8) (width : z.words.size = 8)
    (len : data.length = 18)
    (eq : DenseQuerySender.earlierFrame 89 18 (List.ofFn s.post.s.seed) xs =
      (⟨0,89,z.get,data⟩ : ConcreteActions.Frame).wire) :
    s.post.s.seed = z ∧ xs = data := by
  have head (d : Seed) : (([0,89,18] : Words) ++ List.ofFn d.get).length = 11 := by
    rw [List.length_append,List.length_ofFn]
    all_goals rfl
  dsimp only [ConcreteActions.Frame.wire] at eq
  rw [len] at eq
  change (([0,89,18] : Words) ++ List.ofFn s.post.s.seed.get) ++ xs =
    (([0,89,18] : Words) ++ List.ofFn z.get) ++ data at eq
  have left := congrArg (List.take 11) eq
  rw [List.take_left' (head s.post.s.seed),List.take_left' (head z)] at left
  have keys : List.ofFn s.post.s.seed.get = List.ofFn z.get := List.append_cancel_left left
  have seeds := congrArg (fun ws : Words => Seed.mk ws.toArray) keys
  rw [DenseBatchPosting.normalized _ size,DenseBatchPosting.normalized _ width] at seeds
  rw [seeds] at eq
  exact ⟨seeds,List.append_cancel_left eq⟩

theorem two_slots {α : Type} {ws : List α} {x y : α}
    (h : (ws.drop 4).take 2 = [x,y]) : ws[4]? = some x ∧ ws[5]? = some y := by
  have a := congrArg (fun t : List α => t[0]?) h
  have b := congrArg (fun t : List α => t[1]?) h
  simp only [List.getElem?_take,show 0 < 2 by decide,show 1 < 2 by decide,
    ↓reduceIte,List.getElem?_drop] at a b
  exact ⟨a,b⟩

theorem job_slot {i : Nat} {x : DenseWhir.Work}
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (slot : u.s.history.reverse[i]? = some x) :
    ∃ job, js[i]? = some job ∧ job.key = x := by
  rw [← (DenseWorkers.inputs_index plan).2.2.1,List.getElem?_map,
    Option.map_eq_some_iff] at slot
  exact slot

/-- Both work checks have a unique winning probe within this occurrence.
The complete list order is used even when jobs at other indices repeat. -/
def Occurrence (js : List Job) (os : List Observation) (i : Nat) (j : Job) : Prop :=
  js[i]? = some j ∧
  ((os.flatMap (DenseControl.bill js)).filterMap DenseCharges.longKey)[i]? =
    some (key (input j) (winner j)) ∧
  ∃ k p, os[k]? = some (.work (.probe i p)) ∧
    p.lo = j.key.lo ∧ p.hi = j.key.hi ∧ p.passed = true ∧
    (os.flatMap DenseWinners.digestOf)[i]? = some (List.ofFn (Statement.workSeed j.seed p.lo p.hi)) ∧
    j.digest[0]? = some p.raw ∧ (∀ n, DenseWinners.Occurs os i j n → n = k)

theorem occurrence {i : Nat} (plan : DenseWorkers.inputs u.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop)
    (done : DenseWorkers.done stop count = true) (pos : js[i]? = some j) :
    Occurrence js os i j := by
  have paid : (os.flatMap (DenseControl.bill js)).filterMap DenseCharges.longKey =
      js.map DenseCharges.chosen :=
    (DenseCharges.order (js := js) (s := {rest := js}) rfl steps done).2
  refine ⟨pos,?_,DenseWinners.same_answer plan steps done pos⟩
  rw [paid,List.getElem?_map,pos,Option.map_some]
  all_goals rfl

theorem charged (plan : DenseWorkers.inputs u.s st ev = some js)
    {i bits : Nat} {a : Seed} {l r : Word} (pos : js[i]? = some j)
    (eq : j.key = ⟨List.ofFn a,l,r,bits⟩) :
    key (input j) (winner j) = DenseLinks.rootInput a l r := by
  have seed : j.seed.get = a.get := by
    rw [(DenseWinners.passing plan pos).2.2,eq]
    exact GkrReads.seed_get _
  rw [winner,DenseDispatch.key_eq,input,eq,DenseLinks.rootInput]
  change List.ofFn j.seed.get ++ _ = _
  rw [seed]

def actionAt (actions : Words) := (actions.drop 17148).take 29
def opened (s : Session) := s.post.s.c.tape.take 18
def nextSeed (s : Session) := Blake.hashes.chain s.post.s.seed (opened s)

/-- The decoder and the received session describe these exact adjacent
occurrences. The two limbs following the opening identify work slot 5. -/
structure Opened (v : View) (e reads actions : Words) (u : Fold) (s : Session)
    (js : List Job) (os : List Observation) (j k : Job) : Prop where
  fifth : Occurrence js os 4 j
  sixth : Occurrence js os 5 k
  length : (opened s).length = 18
  valid : (opened s).all canonical = true
  frame : actionAt actions =
    DenseQuerySender.earlierFrame 89 18 (List.ofFn s.post.s.seed) (opened s)
  body : (actionAt actions).drop 11 = opened s
  nonce : ∃ rest, s.post.s.c.tape.drop 18 = k.key.lo :: k.key.hi :: rest
  spec : input k = ⟨nextSeed s,19⟩
  work : key (input k) (winner k) = DenseLinks.rootInput (nextSeed s) k.key.lo k.key.hi
  digest : k.digest = List.ofFn (Statement.workSeed (nextSeed s) k.key.lo k.key.hi)
  bridge : ∃ events frames a,
    ConcreteActions.Complete v e reads actions u events frames ∧
    let r := DenseLinks.rootInput a j.key.lo j.key.hi
    let d := Statement.workSeed a j.key.lo j.key.hi
    let last := (Gkr.draw Blake.hashes d 31).2
    let fresh := ConcreteBlocks.ordinary (List.ofFn last)
    key (input j) (winner j) = r ∧
    (DenseLinks.links concrete r 31).flatten = (Gkr.draw Blake.hashes d 31).1 ∧
    (Gkr.draw Blake.hashes d 31).1.length = 248 ∧
    s.post.s.seed = fresh ∧
    k.seed = ConcreteBlocks.seeded fresh (opened s) ∧
    (frames.drop 711).take 2 =
      [⟨2,88,last.get,List.ofFn fresh⟩,⟨0,89,fresh.get,opened s⟩] ∧
    (u.s.history.reverse.drop 4).take 2 = [j.key,k.key]

theorem actual (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop)
    (done : DenseWorkers.done stop count = true) :
    ∃ j k, Opened v e reads actions u s js os j k := by
  obtain ⟨events,frames,complete⟩ :=
    ConcreteActions.complete (DenseReceived.replay h) (DenseWorkers.inputs_index plan).1
  obtain ⟨a,l,r,data,lo,hi,len,atPair,slots,links,n⟩ := complete.toInventory.bridge
  let d := Statement.workSeed a l r
  let z := ConcreteBlocks.ordinary (List.ofFn (Gkr.draw Blake.hashes d 31).2)
  have frame : actionAt actions = (⟨0,89,z.get,data⟩ : ConcreteActions.Frame).wire :=
    window complete.toInventory atPair len
  obtain ⟨g,b,bs,xs,dig,obs⟩ := DenseNextCommit.scheduled h
  have received : actionAt actions =
      DenseQuerySender.earlierFrame 89 18 (List.ofFn s.post.s.seed) xs := by
    rw [actionAt,action_cursor h,obs.action]
  have size : s.post.s.seed.words.size = 8 := by
    rw [(DenseReceived.updated h).2.2,h.receipt.draw.reply,DenseShift.answer]
    exact DenseCascade.ordinary_size _
  obtain ⟨seed,words⟩ := unpack (s := s) (z := z) size (ConcreteBlocks.ordinary_size _)
    len (received.symm.trans frame)
  have used : xs = opened s := obs.draw.words.1
  have eq : data = opened s := words.symm.trans used
  obtain ⟨four,five⟩ := two_slots slots
  obtain ⟨j,pj,kj⟩ := job_slot plan four
  obtain ⟨k,pk,kk⟩ := job_slot plan five
  obtain ⟨x,y,rest,nonce,_,slot⟩ := obs.slot
  have same := Option.some.inj (slot.symm.trans five)
  have xl : x = lo := congrArg DenseWhir.Work.lo same
  have yh : y = hi := congrArg DenseWhir.Work.hi same
  have seedK : k.seed = ConcreteBlocks.seeded z data := by
    rw [(DenseWinners.passing plan pk).2.2,kk]
    exact DenseBatchPosting.normalized _ (ConcreteBlocks.seeded_size _ _)
  have kSeed : k.seed = nextSeed s := by
    rw [seedK,ConcreteBlocks.seeded_eq,eq,nextSeed,seed]
  have kBits : k.key.bits = 19 := by rw [kk]
  have body : (actionAt actions).drop 11 = opened s := by
    have sz : (([0,89,18] : Words) ++ List.ofFn s.post.s.seed.get).length = 11 := by
      rw [List.length_append,List.length_ofFn]
      all_goals rfl
    rw [received]
    change ((([0,89,18] : Words) ++ List.ofFn s.post.s.seed.get) ++ xs).drop 11 = _
    rw [List.drop_left' sz,used]
  refine ⟨j,k,occurrence plan steps done pj,occurrence plan steps done pk,
    used ▸ obs.draw.words.2.1,used ▸ obs.draw.words.2.2,?_,body,⟨rest,?_⟩,?_,?_,?_,
    events,frames,a,complete,?_⟩
  · rw [received,used]
  · rw [nonce,xl,yh,kk]
  · rw [input,kSeed,kBits]
  · rw [winner,DenseDispatch.key_eq,input,kSeed,DenseLinks.rootInput]
  · rw [(DenseWinners.passing plan pk).2.1,kSeed]
  · have addr := charged plan pj kj
    have pair : (u.s.history.reverse.drop 4).take 2 = [j.key,k.key] := by
      rw [kj,kk]
      exact slots
    refine ⟨?_,?_,?_,?_,?_,?_,pair⟩
    · rw [kj]
      exact addr
    · rw [kj]
      exact links
    · rw [kj]
      exact n
    · rw [kj]
      exact seed
    · rw [kj,← eq]
      exact seedK
    · rw [kj,← eq]
      exact atPair

/-! Bind an arbitrary extension. The check compares the tape words
against a previously returned message. It does not prescribe the
extension or supply an action or seed equality as a hypothesis. -/

def compare18 (ys : Words) (msg : Message) : Bool :=
  decide (ys.take 18 = msg.coeffs)

structure Compared (jobs : Masks.Jobs) (pol : DenseContest.Policy) (v : View)
    (e actions ys : Words) (s : Session) (msg : Message) : Prop where
  tail : s.post.s.c.tape = ys
  opening : (DenseIssuedRun.run jobs pol v e concrete).value.payload =
    some (DenseWireShift.cut DenseBoundary.base s.opening)
  authentic : DenseBaseError.agree jobs s.opening
  candidate : DenseNextCommit.candidate s jobs = msg
  call : s.post.s.c.calls.take 14 = msg.call
  launchSeed : msg.work = ⟨Blake.hashes.chain s.post.s.seed msg.coeffs,19⟩
  action : actionAt actions = msg.action ↔ opened s = msg.coeffs
  test : compare18 ys msg = true ↔ actionAt actions = msg.action
  mismatch : compare18 ys msg = false →
    actionAt actions ≠ msg.action ∧ opened s ≠ msg.coeffs

theorem compare_opening {pkt : DenseSqueeze.Packet}
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (issued : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value = some pkt)
    (h : Verified (baseView jobs v) e ref (wire jobs pol v e ++ ys) calls reads actions u s)
    (out : (DenseNextCommit.run m jobs pol v e concrete).value = some msg) :
    Compared jobs pol v e actions ys s msg := by
  obtain ⟨r,w,dig,data,z,_,del⟩ := DenseNextCommit.delivery top eight issued
  obtain ⟨_,_,ran,_⟩ := DenseNextCommit.delivered top eight del m
  obtain ⟨batch,fold,sent,eq,tail⟩ := DenseNextCommit.transfer top eight del h
  have cut : DenseWireShift.cut DenseBoundary.base s.opening = data :=
    congrArg DenseNextCommit.Returned.payload sent
  have same : DenseNextCommit.candidate s jobs = msg := by
    rw [DenseNextCommit.candidate_eq h,← DenseNextCommit.clean_message
      (DenseNextCommit.column s jobs) s.post,eq,DenseNextCommit.column,batch,fold,
      DenseNextCommit.clean_message]
    exact Option.some.inj (ran.symm.trans out)
  obtain ⟨_,_,_,xs,_,obs⟩ := DenseNextCommit.scheduled h
  have used : xs = opened s := obs.draw.words.1
  have iffFrame := DenseNextCommit.action_iff h obs jobs
  rw [same,used,← action_cursor h] at iffFrame
  have iffTest : compare18 ys msg = true ↔ opened s = msg.coeffs := by
    rw [compare18,decide_eq_true_eq,opened,tail]
  refine ⟨tail,?_,DenseNextCommit.authentic top eight del h,same,?_,?_,iffFrame,
    iffTest.trans iffFrame.symm,?_⟩
  · rw [cut,del.payload]
  · rw [← same,DenseNextCommit.candidate_eq h]
    exact obs.call
  · rw [← same,DenseNextCommit.candidate_eq h]
    all_goals rfl
  · intro miss
    have neq : opened s ≠ msg.coeffs := by
      intro eqWords
      have bad := iffTest.mpr eqWords
      rw [miss] at bad
      contradiction
    exact ⟨fun yes => neq (iffFrame.mp yes),neq⟩

/-! Ordered signature of a fifth search. Tags separate a probe-only read
from a full verification. No response, sorting or deduplication. -/

def signature : DenseDriver.Exposure → Bool × Words
  | .partialWord k _ => (false,k)
  | .full k _ => (true,k)

def reply (H : Oracle) (x : Bool × Words) : DenseDriver.Exposure :=
  if x.1 then .full x.2 (H x.2) else .partialWord x.2 (H x.2 0)

theorem recover_log {H : Oracle} {log : DensePrior.Log} (fit : DenseDriver.Fits H log) :
    (log.map signature).map (reply H) = log := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id log]
  apply List.map_congr_left
  intro x hx
  have h := fit x hx
  cases x with
  | partialWord k w =>
    change H k 0 = w at h
    exact congrArg (DenseDriver.Exposure.partialWord k) h
  | full k d =>
    change H k = d at h
    exact congrArg (DenseDriver.Exposure.full k) h

theorem signature_iff {H : Oracle} {xs zs : DensePrior.Log}
    (left : DenseDriver.Fits H xs) (right : DenseDriver.Fits H zs) :
    xs.map signature = zs.map signature ↔ xs = zs := by
  constructor
  · intro eq
    exact (recover_log left).symm.trans
      ((congrArg (List.map (reply H)) eq).trans (recover_log right))
  · intro eq
    rw [eq]

theorem path_step (H : Oracle) (k : Words) (i : Nat) :
    DenseLinks.path H k (i+1) = DenseLinks.path H (List.ofFn (H k)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change List.ofFn (H (DenseLinks.path H k (i+1))) =
      List.ofFn (H (DenseLinks.path H (List.ofFn (H k)) i))
    rw [ih]

theorem reads_step (H : Oracle) (k : Words) (n : Nat) :
    DenseLinks.reads H k (n+1) =
      .full k (H k) :: DenseLinks.reads H (List.ofFn (H k)) n := by
  rw [DenseLinks.itinerary,DenseLinks.links,DenseLinks.reads,List.map_map]
  apply congrArg (List.cons _)
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,path_step,DenseLinks.block]

/-- The 31 reads after the full verification include the fresh correction. -/
theorem draw_log (H : Oracle) (a : Seed) (n : Nat) :
    let z := DenseCascade.draw a (n+1) H
    z.log ++ (DenseJournal.read (List.ofFn z.value.2) H).log =
      DenseLinks.reads H (List.ofFn a) (n+1) := by
  induction n generalizing a with
  | zero =>
    dsimp only
    rw [reads_step]
    all_goals rfl
  | succ n ih =>
    dsimp only
    rw [DenseCascade.draw,reads_step]
    let k := List.ofFn a.get
    let d := (DenseJournal.read k H).value
    let z := DenseCascade.draw d (n+1) H
    change ((DenseJournal.read k H).log ++ (z.log ++ [])) ++
      (DenseJournal.read (List.ofFn z.value.2) H).log =
        .full k (H k) :: DenseLinks.reads H (List.ofFn (H k)) (n+1)
    rw [List.append_nil,List.append_assoc,← DenseDrawChain.reply H k]
    exact congrArg (List.cons (DenseDriver.Exposure.full k (H k))) (ih d)

theorem expand_log (w : Nat) (dig : Seed) (k : Words) (eq : dig.get = concrete k) :
    [.full k (concrete k)] ++ (DenseSqueeze.expand w dig concrete).log =
      DenseLinks.reads concrete k 32 := by
  rw [reads_step]
  have h := draw_log concrete dig 30
  dsimp only at h
  rw [eq] at h
  simp only [DenseSqueeze.expand,nextCall,DenseJournal.fixed,List.append_nil,List.singleton_append]
  exact congrArg (List.cons (DenseDriver.Exposure.full k (concrete k))) h

variable {r : DenseSignal.Result} {w : Nat} {dig : Seed}
variable {ops : List Op} {ks : List Words} {f : DenseMix.Frame}

def before (jobs : Masks.Jobs) (v : View) (e : Words) : DensePrior.Log :=
  (DenseDepot.build (leaves jobs) concrete).log ++
    (DenseOutside.run (jobs 6) (baseView jobs v) e concrete).log

def fifthLog (js : List Job) (ops : List Op) (k : Words) : DensePrior.Log :=
  DenseParallelFifth.bill js ops ++ [.full k (concrete k)]

def sameSchedule (pol : DenseContest.Policy) (js : List Job) (j : Job)
    (ops : List Op) : Bool :=
  decide ((DenseContest.search (input j) pol concrete).log.map signature =
    (fifthLog js ops (key (input j) (winner j))).map signature)

theorem split_contest (room : v.tops.length + e.length + 128 ≤ m+10)
    (space : 192 ≤ m+10) (eight : v.tops.length = 8)
    (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete r w dig) :
    let c := DenseSavedCall.spec jobs r
    (DenseNextCommit.run m jobs pol v e concrete).log =
      before jobs v e ++ ((DenseContest.search c pol concrete).log ++
        (DenseSqueeze.expand w dig concrete).log) := by
  intro c
  obtain ⟨bs,fs⟩ := DenseSavedCall.produced win
  have hit := DenseQueryCall.launched bs fs win.outside
  have paid := (DenseQueryCall.sent hit win.query).2.2.1
  have first : (DenseIssuedRun.run jobs pol v e concrete).log =
      (DenseDepot.build (leaves jobs) concrete).log ++
        (DenseQueryCall.run pol (jobs 6) (DenseSavedCall.source jobs v concrete) e concrete).log :=
    (DenseBaseCall.chronology (leaves jobs) pol (jobs 6) (baseView jobs v) e concrete).2.1
  rw [(DenseNextCommit.checked m jobs pol v e eight room space).2 concrete,first,paid,
    before,List.append_assoc]
  all_goals rfl

theorem cancel_middle {α : Type} (a b x y : List α) :
    a ++ (x ++ b) = a ++ (y ++ b) ↔ x = y := by
  exact ⟨fun h => List.append_cancel_right (List.append_cancel_left h),fun h => by rw [h]⟩

theorem schedule_iff (room : v.tops.length + e.length + 128 ≤ m+10)
    (space : 192 ≤ m+10) (eight : v.tops.length = 8)
    (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete r w dig)
    (cfg : input j = DenseSavedCall.spec jobs r) (best : winner j = w)
    (paid : (run arb m jobs v e concrete).log = before jobs v e ++
      (DenseParallelFifth.bill js ops ++ DenseLinks.reads concrete (key (input j) (winner j)) 32)) :
    sameSchedule pol js j ops = true ↔
      (DenseNextCommit.run m jobs pol v e concrete).log = (run arb m jobs v e concrete).log := by
  let k := key (input j) (winner j)
  have width : (DenseSavedCall.spec jobs r).bits ≤ 32 := by change 21 ≤ 32; decide
  have same : dig.get = concrete k := by
    unfold k
    rw [cfg,best,(DenseContest.returned width win.query).1,DenseCascade.lanes]
  have split : (run arb m jobs v e concrete).log =
      before jobs v e ++ (fifthLog js ops k ++ (DenseSqueeze.expand w dig concrete).log) := by
    rw [fifthLog,List.append_assoc (DenseParallelFifth.bill js ops),expand_log w dig k same]
    exact paid
  have fit := (checked arb m jobs v e room).fits concrete
  rw [split] at fit
  have worker := ((DenseDriver.appended ..).mp ((DenseDriver.appended ..).mp fit).2).1
  have other := (DenseContest.checked m (input j) pol).fits concrete
  rw [sameSchedule,decide_eq_true_eq,signature_iff other worker,
    split_contest room space eight win,split,← cfg,cancel_middle]

/-! Identify the actual CPU cut, including the receipt, with the public
run. All row bills below use the ordinary cap path. -/

theorem signal {b : DenseBatchPosting.Setup} (a : DenseBatchPosting.Returns b concrete r) :
    DenseSignal.read r.l (DenseOutside.run b.job b.v b.e concrete).value = some r := by
  have ready : (DenseLaunch.gkr b.job b.v b.e concrete).value.status = .ready r.l := a.ready
  obtain ⟨bs,fs⟩ := DenseSavedCall.project (DenseProposal.issued ready a.batch) a.batch a.fold
  cases r
  exact DenseSignal.retained bs fs a.outside _

theorem unique_receipt {b : DenseBatchPosting.Setup} {q : DenseSignal.Result}
    (a : DenseBatchPosting.Returns b concrete q) (z : DenseBatchPosting.Returns b concrete r) :
    q = r := by
  have same := DenseStages.Status.ready.inj (a.ready.symm.trans z.ready)
  have h := signal a
  rw [same] at h
  exact Option.some.inj (h.symm.trans (signal z))

def setup (jobs : Masks.Jobs) (v : View) (e : Words) := DenseBatchPosting.config jobs v e false concrete
def route (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) :=
  DenseBatchPosting.route m (setup jobs v e) (DensePhysicalPrefix.pick arb)

def rows (jobs : Masks.Jobs) (v : View) (e : Words) (r : DenseSignal.Result)
    (ks : List Words) := DenseBatchPosting.rows (setup jobs v e) concrete r ks

def generator (jobs : Masks.Jobs) (v : View) (e : Words) :=
  DenseRetainedPrior.generate jobs (DenseRetainedPrior.image jobs concrete) (setup jobs v e)

def mixed (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View) (e : Words) :=
  DenseFifthDelivery.toSix (route arb m jobs v e).policy DenseBatchPosting.budget (generator jobs v e) concrete

private theorem publicationAt {t fuel : Nat}
    (out : DenseRetainedPrior.Emitted m fuel jobs pol v e false (DensePhysicalPrefix.pick arb) t w dig msg)
    (img : DenseDepot.Image) (identity : img = DenseRetainedPrior.image jobs concrete) :
    let y := DenseRetainedPrior.delivered m fuel (setup jobs v e) (DensePhysicalPrefix.pick arb) concrete
    let z := DenseRetainedPrior.joinedRun m fuel (setup jobs v e) (DensePhysicalPrefix.pick arb) concrete
    DenseRetainedPrior.publish jobs img (setup jobs v e) z.value y.value = some msg := by
  subst img
  intro y z
  let b := setup jobs v e
  let img := DenseRetainedPrior.image jobs concrete
  have entry : DenseRetainedPrior.mixed m fuel jobs img b (DensePhysicalPrefix.pick arb) concrete =
      ⟨(y.value,some msg),y.log⟩ := out.mixedResult
  rw [DenseRetainedPrior.mixed_entry] at entry
  have posted : DenseRetainedPrior.publish jobs img b z.value y.value = some msg :=
    congrArg (fun q : DenseJournal.Entry (DenseMix.Frame × Option Message) => q.value.2) entry
  exact posted

theorem publish_once {t : Nat}
    (out : DenseRetainedPrior.Emitted m DenseBatchPosting.budget jobs pol v e false (DensePhysicalPrefix.pick arb) t w dig msg)
    (cur : (DenseRetainedPrior.delivered m DenseBatchPosting.budget (setup jobs v e) (DensePhysicalPrefix.pick arb) concrete).value.cursor =
      ⟨t+2,5,.idle⟩)
    (live : (DenseRetainedPrior.delivered m DenseBatchPosting.budget (setup jobs v e) (DensePhysicalPrefix.pick arb) concrete).value.live =
      true) :
    let p := prior arb m jobs v e concrete
    let x := DensePhysicalPrefix.run arb m 31 jobs v e concrete
    let y := DenseRetainedPrior.delivered m DenseBatchPosting.budget (setup jobs v e) (DensePhysicalPrefix.pick arb) concrete
    p.value = (y.value,some msg) ∧ x.value = y.value ∧
    run arb m jobs v e concrete = ⟨DenseFifthDelivery.launched x.value (t+2) msg.work,x.log⟩ := by
  intro p x y
  let b := setup jobs v e
  let img := DenseRetainedPrior.image jobs concrete
  have posted := publicationAt out img rfl
  have same : p.value = (y.value,some msg) := by
    unfold p prior
    rw [DenseRetainedPrior.ordered]
    exact congrArg (fun a => (y.value,a)) posted
  have frame : x.value = y.value :=
    (projection arb m jobs v e concrete).1.symm.trans (congrArg Prod.fst same)
  have act : DenseFifthDelivery.sixth m (fun _ => (some msg).map Message.coeffs)
      y.value.history = .worker (.launch msg.work) := by
    have start : DenseFifthDelivery.sixth m (generator jobs v e) y.value.history =
        .worker (.launch msg.work) := out.instruction
    have words : generator jobs v e y.value.history = some msg.coeffs := out.words
    unfold DenseFifthDelivery.sixth at start ⊢
    rw [words] at start
    exact start
  have bits : msg.work.bits = 19 := by rw [out.work]
  have step : launch m (y.value,some msg) concrete =
      ⟨DenseFifthDelivery.launched y.value (t+2) msg.work,[]⟩ :=
    DenseFifthDelivery.sixth_step m _ concrete y.value (t+2) msg.work bits cur live act
  refine ⟨same,frame,?_⟩
  change (⟨(launch m p.value concrete).value,p.log ++ (launch m p.value concrete).log⟩ :
    DenseJournal.Entry DenseMix.Frame) = _
  have bill : p.log = x.log := (projection arb m jobs v e concrete).2
  rw [same,step,bill,frame]
  simp only [List.append_nil]

def stream (xs : List DenseMixTrace.Row) (j : Job) (ops : List Op) :=
  DenseFifthDelivery.recordRows (xs ++ DenseParallelFifth.fifthRows ops) j concrete 31

/-- All identities here refer to the very same route, physical slice
and retained generator. The separately chosen contest has its own bill.
The final field tests exactly when that bill transfers as well. -/
structure Connected (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (pol : DenseContest.Policy)
    (v : View) (e : Words) (js : List Job) (os : List Observation) (j : Job)
    (xs : List DenseMixTrace.Row) (ops : List Op) (w : Nat) (dig : Seed) (msg : Message) : Prop where
  delivery : DenseFifthDelivery.Delivery (route arb m jobs v e) xs js j ops DenseBatchPosting.budget os
  emitted : DenseRetainedPrior.Emitted m DenseBatchPosting.budget jobs pol v e false (DensePhysicalPrefix.pick arb)
    (clock xs ops) w dig msg
  published : (prior arb m jobs v e concrete).value =
    ((DensePhysicalPrefix.run arb m 31 jobs v e concrete).value,some msg)
  sent : generator jobs v e (DensePhysicalPrefix.run arb m 31 jobs v e concrete).value.history =
    some msg.coeffs
  launch :
    let x := DensePhysicalPrefix.run arb m 31 jobs v e concrete
    run arb m jobs v e concrete = ⟨DenseFifthDelivery.launched x.value (clock xs ops+2) msg.work,x.log⟩
  rowLaunch : (run arb m jobs v e concrete).value = (mixed arb m jobs v e).value
  rowLog : (mixed arb m jobs v e).log = (stream xs j ops).flatMap (DenseMixTrace.bill js)
  records : (run arb m jobs v e concrete).value.records =
    (stream xs j ops).flatMap DenseMixTrace.events ++ [.start 5]
  boundary : ∃ rest, os = (run arb m jobs v e concrete).value.records ++ rest
  timed : DenseDrawOrder.stamp 0 (stream xs j ops) =
    DenseDrawOrder.stamp 0 (xs ++ DenseParallelFifth.fifthRows ops) ++
      (DenseLinks.links concrete (key (input j) (winner j)) 31).map
        (fun k => (clock xs ops+2,k))
  fullLog :
    let k := DenseLookup.header (setup jobs v e).v e
    (run arb m jobs v e concrete).log =
      (DenseDepot.build (leaves jobs) concrete).log ++
        (.full k (concrete k) :: (mixed arb m jobs v e).log)
  billed : (run arb m jobs v e concrete).log = before jobs v e ++
    (DenseParallelFifth.bill js ops ++ DenseLinks.reads concrete (key (input j) (winner j)) 32)
  schedule : sameSchedule pol js j ops = true ↔
    (DenseNextCommit.run m jobs pol v e concrete).log = (run arb m jobs v e concrete).log

theorem connect_cut (space : 192 ≤ m+10) (room : v.tops.length + e.length + 128 ≤ m+10)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (win : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete r w dig)
    (path : DenseBatchPosting.Arrival m (setup jobs v e) concrete r f ks)
    (d : DenseFifthDelivery.Delivery (route arb m jobs v e)
      (rows jobs v e r ks) js j ops DenseBatchPosting.budget os)
    (out : (DenseNextCommit.run m jobs pol v e concrete).value = some msg) :
    let xs := rows jobs v e r ks
    input j = DenseSavedCall.spec jobs r ∧ winner j = w ∧
    Connected arb m jobs pol v e js os j xs ops w dig msg := by
  intro xs
  let b := setup jobs v e
  let ctl := route arb m jobs v e
  let x := DensePhysicalPrefix.run arb m 31 jobs v e concrete
  let y := DenseRetainedPrior.delivered m DenseBatchPosting.budget b (DensePhysicalPrefix.pick arb) concrete
  let z := run arb m jobs v e concrete
  let p := prior arb m jobs v e concrete
  let q := mixed arb m jobs v e
  let t := clock xs ops
  let k := DenseLookup.header b.v e
  let addr := key (input j) (winner j)
  have join : DenseRetainedPrior.Joined m DenseBatchPosting.budget b (DensePhysicalPrefix.pick arb) t (DenseControl.report j) :=
    ⟨d.cursor,d.live,d.bits⟩
  obtain ⟨cfg,best,_⟩ := DenseRetainedPrior.aligned space eight win join
  obtain ⟨fresh,proof,_,bill,recEq,rest,stamps⟩ :=
    DenseRetainedPrior.physical (inlineCap := false) (sel := DensePhysicalPrefix.pick arb)
      space top eight win d
  have eq : fresh = msg := Option.some.inj (proof.issued.symm.trans out)
  subst fresh
  obtain ⟨cur,live,_,_,_,paid⟩ := DenseFifthDelivery.completed d 31
  obtain ⟨pub,frame,step⟩ := publish_once proof cur live
  have issue : q = ⟨DenseFifthDelivery.launched y.value (t+2) msg.work,y.log⟩ := proof.launch
  have link : z.value = q.value := by
    change z = ⟨DenseFifthDelivery.launched x.value (t+2) msg.work,x.log⟩ at step
    change x.value = y.value at frame
    rw [step,frame,issue]
  have full : z.log = (DenseDepot.build (leaves jobs) concrete).log ++
      (.full k (concrete k) :: q.log) := by
    unfold z
    rw [ledger,DensePhysicalPrefix.public_trace,issue]
    all_goals rfl
  have first : DenseFifthDelivery.prior ctl xs = ⟨f,DenseBatchPosting.log b concrete r⟩ :=
    DenseBatchPosting.exact_run path.path
  have price : y.log = ((DenseFifthDelivery.prior ctl xs).log ++
      DenseParallelFifth.bill js ops) ++ DenseLinks.reads concrete addr 32 := paid
  rw [first] at price
  have header : DenseBatchPosting.Header b concrete := ⟨rfl,DenseGkrPosted.lead_size jobs v concrete eight⟩
  have previous : (DenseOutside.run (jobs 6) (baseView jobs v) e concrete).log =
      .full k (concrete k) :: DenseBatchPosting.log b concrete r :=
    DenseBatchPosting.generated_bill header (DenseRetainedPrior.returns win false) rfl
  have split : z.log = before jobs v e ++
      (DenseParallelFifth.bill js ops ++ DenseLinks.reads concrete addr 32) := by
    rw [full,issue,before,previous]
    simp only [price,List.cons_append,List.append_assoc]
  have published : p.value = (x.value,some msg) := pub.trans
    (congrArg (fun a => (a,some msg)) frame.symm)
  have sent : generator jobs v e x.value.history = some msg.coeffs := by
    change x.value = y.value at frame
    rw [frame]
    exact proof.words
  refine ⟨cfg,best,d,proof,published,sent,step,link,bill,?_,?_,stamps,full,split,
    schedule_iff room space eight win cfg best split⟩
  · rw [link]
    exact recEq
  · rw [link]
    exact rest

private theorem move_instruction {fuel : Nat} {f : DenseMix.Frame} {k : Job}
    (frame : f =
      (DenseFifthDelivery.run (route arb m jobs v e).policy fuel 31 concrete).value)
    (instruction : DenseFifthDelivery.sixth m (generator jobs v e)
      (DenseFifthDelivery.run (route arb m jobs v e).policy fuel 31 concrete).value.history =
      .worker (.launch (input k))) :
    DenseFifthDelivery.sixth m (generator jobs v e) f.history = .worker (.launch (input k)) := by
  rw [frame, instruction]

private theorem frame_of_entry (x y : DenseJournal.Entry DenseMix.Frame)
    (bill : List DenseDriver.Exposure) (h : x = ⟨y.value,bill⟩) :
    x.value = y.value := congrArg (fun e => e.value) h

private theorem public_frame (arb : Arbiter) (m n : Nat) (jobs : Masks.Jobs) (v : View) (e : Words)
    (H : Oracle) :
    let b := DenseBatchPosting.config jobs v e false H
    let ctl := DenseBatchPosting.route m b (DensePhysicalPrefix.pick arb)
    let y := DenseFifthDelivery.run ctl.policy DenseBatchPosting.budget n H
    (DensePhysicalPrefix.run arb m n jobs v e H).value = y.value := by
  intro b ctl y
  exact frame_of_entry _ y _
    (DensePhysicalPrefix.public_trace arb m n jobs v e H)

private theorem launch_spec {fuel : Nat} {k : Job} {xs : List DenseMixTrace.Row}
    (h : Verified (baseView jobs v) e ref (wire jobs pol v e ++ ys) calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (seen : Opened (baseView jobs v) e reads actions u s js os j k)
    (d : DenseFifthDelivery.Delivery (route arb m jobs v e) xs js j ops fuel os)
    (emitted : DenseRetainedPrior.Emitted m fuel jobs pol v e false (DensePhysicalPrefix.pick arb)
      (clock xs ops) w dig msg)
    (words : s.post.s.c.tape.take 18 = msg.coeffs) :
    msg.work = input k ∧
    DenseFifthDelivery.sixth m (generator jobs v e)
      (DenseFifthDelivery.run (route arb m jobs v e).policy fuel 31 concrete).value.history =
      .worker (.launch (input k)) := by
  have make := emitted.words
  dsimp only at make
  rw [← words] at make
  obtain ⟨job,pos,_,instruction,_,_⟩ :=
    DenseFifthDelivery.launch_six d h plan (generator jobs v e) make
  have eq : job = k := Option.some.inj (pos.symm.trans seen.sixth.1)
  subst job
  exact ⟨DenseDriver.Choice.launch.inj (DenseMix.Instruction.worker.inj
    (emitted.instruction.symm.trans instruction)), instruction⟩

/-- This implication uses the actual registered tape suffix. A successful
worker plan alone does not authenticate a different vector of coefficients. -/
theorem launch_at {k : Job} {xs : List DenseMixTrace.Row}
    (h : Verified (baseView jobs v) e ref (wire jobs pol v e ++ ys) calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (seen : Opened (baseView jobs v) e reads actions u s js os j k)
    (cmp : Compared jobs pol v e actions ys s msg)
    (c : Connected arb m jobs pol v e js os j xs ops w dig msg)
    (ok : compare18 ys msg = true) :
    let x := DensePhysicalPrefix.run arb m 31 jobs v e concrete
    let z := run arb m jobs v e concrete
    (actionAt actions).drop 11 = msg.coeffs ∧ actionAt actions = msg.action ∧
    ys.take 18 = msg.coeffs ∧
    (∃ rest, ys = msg.coeffs ++ k.key.lo :: k.key.hi :: rest) ∧
    msg.work = input k ∧
    DenseFifthDelivery.sixth m (generator jobs v e) x.value.history =
      .worker (.launch (input k)) ∧
    z = ⟨DenseFifthDelivery.launched x.value (clock xs ops+2) (input k),x.log⟩ ∧
    key msg.work (winner k) = DenseLinks.rootInput (nextSeed s) k.key.lo k.key.hi ∧
    k.digest = List.ofFn (Statement.workSeed msg.work.seed k.key.lo k.key.hi) := by
  intro x z
  have act := cmp.test.mp ok
  have words := cmp.action.mp act
  obtain ⟨matchSpec,instruction⟩ := launch_spec h plan seen c.delivery c.emitted words
  have split := List.take_append_drop 18 s.post.s.c.tape
  obtain ⟨rest,nonce⟩ := seen.nonce
  refine ⟨seen.body.trans words,act,?_,⟨rest,?_⟩,matchSpec,?_,?_,?_,?_⟩
  · rw [← cmp.tail]
    exact words
  · rw [← cmp.tail,← words,← nonce]
    exact split.symm
  · exact move_instruction (k := k) (fuel := DenseBatchPosting.budget) (arb := arb) (public_frame arb m 31 jobs v e concrete) instruction
  · rw [← matchSpec]
    exact c.launch
  · rw [matchSpec]
    exact seen.work
  · rw [matchSpec,seen.spec]
    exact seen.digest

/-! A comparison with the older route can be strengthened from logs and
records to the entire frame, including the masked history. No stage of
the public caller uses this comparison to select a command. -/

theorem same_request {a b : DenseMix.Instruction m} {x : DenseMixTrace.Row}
    (l : DenseMixTrace.requests js a x) (r : DenseMixTrace.requests js b x) : a = b := by
  cases x <;> cases a <;> cases b <;> simp only [DenseMixTrace.requests] at l r
  · cases l
    cases r
    rfl
  · exact congrArg DenseMix.Instruction.worker (Option.some.inj (l.trans r.symm))

theorem same_prefix {p q : DenseMix.Policy m} {xs : List DenseMixTrace.Row}
    (a : DenseMixTrace.posted p js xs f) (b : DenseMixTrace.posted q js xs f) :
    DenseMix.run p xs.length f concrete = DenseMix.run q xs.length f concrete := by
  induction xs generalizing f with
  | nil => rw [List.length_nil,DenseMix.run,DenseMix.run]
  | cons x xs ih =>
    obtain ⟨left,tail⟩ := a
    obtain ⟨right,rest⟩ := b
    have cmd := same_request left right
    rw [List.length_cons]
    cases go : DenseMix.proceed f with
    | false => simp only [DenseMix.run,go,Bool.false_eq_true,↓reduceIte]
    | true =>
      rw [DenseMixedRetry.next_frame _ _ _ _ go,DenseMixedRetry.next_frame q _ _ _ go,cmd]
      rw [cmd] at tail
      exact congrArg (DenseMixedRetry.pay _) (ih tail rest)

theorem fill {p : DenseMix.Policy m} {xs : List DenseMixTrace.Row}
    (cut : DenseMixCut.Fifth js xs j) (posts : DenseMixTrace.posted p js xs DenseMix.boot)
    (room : xs.length ≤ DenseBatchPosting.budget) :
    DenseMix.run p DenseBatchPosting.budget DenseMix.boot concrete = DenseMix.run p xs.length DenseMix.boot concrete := by
  have cur := (DenseMixCut.align cut posts (le_refl _)).1
  have hit : DenseMix.atJoin (DenseMix.run p xs.length DenseMix.boot concrete).value.cursor =
      true := by rw [cur]; rfl
  have h := DenseRetainedPrior.locked p concrete DenseMix.boot xs.length (DenseBatchPosting.budget-xs.length) hit
  rw [Nat.sub_add_cancel room] at h
  exact h

theorem same_delivery {a b : DenseParallelFifth.Route m} {xs : List DenseMixTrace.Row}
    (left : DenseFifthDelivery.Delivery a xs js j ops DenseBatchPosting.budget os)
    (right : DenseFifthDelivery.Delivery b xs js j ops DenseBatchPosting.budget os) :
    (∀ n, DenseFifthDelivery.run a.policy DenseBatchPosting.budget n concrete =
      DenseFifthDelivery.run b.policy DenseBatchPosting.budget n concrete) ∧
    ∀ make, DenseFifthDelivery.toSix a.policy DenseBatchPosting.budget make concrete =
      DenseFifthDelivery.toSix b.policy DenseBatchPosting.budget make concrete := by
  have pre : DenseMix.run a.policy DenseBatchPosting.budget DenseMix.boot concrete =
      DenseMix.run b.policy DenseBatchPosting.budget DenseMix.boot concrete :=
    (fill left.cut left.posts left.room).trans ((same_prefix left.posts right.posts).trans
      (fill right.cut right.posts right.room).symm)
  have eq (n : Nat) : DenseFifthDelivery.run a.policy DenseBatchPosting.budget n concrete =
      DenseFifthDelivery.run b.policy DenseBatchPosting.budget n concrete := by
    simp only [DenseFifthDelivery.run,nextCall,pre]
  exact ⟨eq,fun make => by simp only [DenseFifthDelivery.toSix,nextCall,eq]⟩

def legacy (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (v : View) (e ref : Words) :=
  DenseFifthDelivery.route (route arb m jobs v e).prior (DensePhysicalPrefix.pick arb) jobs (baseView jobs v) e ref
    (DenseFifthDelivery.source jobs (baseView jobs v) e)

/-- All the data available before testing the schedule, plus the exact
consequences of both comparisons. Neither comparison is an input here. -/
structure Review (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs) (pol : DenseContest.Policy)
    (v : View) (e ref tape calls reads actions ys : Words) (u : Fold) (s : Session)
    (js : List Job) (os : List Observation) (j k : Job) (r : DenseSignal.Result)
    (ks : List Words) (f : DenseMix.Frame) (ops : List Op) (w : Nat) (dig : Seed)
    (msg : Message) : Prop where
  read : Verified (baseView jobs v) e ref tape calls reads actions u s
  origin : tape = wire jobs pol v e ++ ys
  success : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
    e concrete r w dig
  arrival : DenseBatchPosting.Arrival m (setup jobs v e) concrete r f ks
  fifth : (route arb m jobs v e).policy f.history = .worker (.launch (input j))
  physical : DenseParallelFifth.Physical js os j
    ((rows jobs v e r ks).flatMap DenseMixTrace.events) ops
    (DenseFramePath.pre (baseView jobs v) e tape)
  boundary :
    let front := rows jobs v e r ks ++ DenseParallelFifth.fifthRows ops
    ∃ rest, os = front.flatMap DenseMixTrace.events ++
      .digest 8 j.digest :: .event 9 :: .start 5 :: rest
  counts : ∀ (i : Nat) (job : Job), js[i]? = some job → ∀ lane,
    os.countP (DenseWorkers.issuedBy i lane) = (job.lengths[lane]?).getD 0
  losses : ∀ target, ((DenseParallelFifth.rows ops).map (DenseParallelFifth.hits target)).sum =
    ((DenseParallelFifth.rows ops).map (DenseParallelFifth.publications target)).sum
  openedAt : Opened (baseView jobs v) e reads actions u s js os j k
  compared : Compared jobs pol v e actions ys s msg
  retained : (prior arb m jobs v e concrete).value.2 = some msg
  generated : generator jobs v e (prior arb m jobs v e concrete).value.1.history = some msg.coeffs
  issued : (DenseNextCommit.run m jobs pol v e concrete).value = some msg
  item : j.key = DenseFrameSlot.item (baseView jobs v) e tape
  request : root (DenseControl.report j) = DenseFramePath.request (baseView jobs v) e tape
  nonce : j.key.lo = low w ∧ j.key.hi = high w
  rootEq : root (DenseControl.report j) = key (DenseSavedCall.spec jobs r) w
  digest : j.digest = List.ofFn dig
  auth : authorize arb js os = true ↔ DenseMixTrace.posted (route arb m jobs v e).policy js
    (rows jobs v e r ks ++ DenseParallelFifth.fifthRows ops) DenseMix.boot
  authorized : authorize arb js os = true →
    let xs := rows jobs v e r ks
    let old := legacy arb m jobs v e ref
    input j = DenseSavedCall.spec jobs r ∧ winner j = w ∧
    Connected arb m jobs pol v e js os j xs ops w dig msg ∧
    (∀ n, DenseFifthDelivery.run (route arb m jobs v e).policy DenseBatchPosting.budget n concrete =
      DenseFifthDelivery.run old.policy DenseBatchPosting.budget n concrete) ∧
    mixed arb m jobs v e =
      DenseFifthDelivery.toSix old.policy DenseBatchPosting.budget (generator jobs v e) concrete ∧
    (DenseSixthBinding.keys 31 (DenseSixthBinding.history (route arb m jobs v e) DenseBatchPosting.budget)).map
      List.flatten = some s.opening.raw ∧
    (compare18 ys msg = true →
      let x := DensePhysicalPrefix.run arb m 31 jobs v e concrete
      let z := run arb m jobs v e concrete
      (actionAt actions).drop 11 = msg.coeffs ∧ actionAt actions = msg.action ∧
      ys.take 18 = msg.coeffs ∧
      (∃ rest, ys = msg.coeffs ++ k.key.lo :: k.key.hi :: rest) ∧
      msg.work = input k ∧
      DenseFifthDelivery.sixth m (generator jobs v e) x.value.history =
        .worker (.launch (input k)) ∧
      z = ⟨DenseFifthDelivery.launched x.value (clock xs ops+2) (input k),x.log⟩ ∧
      key msg.work (winner k) = DenseLinks.rootInput (nextSeed s) k.key.lo k.key.hi ∧
      k.digest = List.ofFn (Statement.workSeed msg.work.seed k.key.lo k.key.hi))

/-- A fixed comparison caller, an arbitrary appended suffix, and a
checked physical stream. No success, delivery or matching action is
supplied. Even a denied interleaving has its own cut and occurrence data. -/
theorem review (arb : Arbiter) (m : Nat)
    (space : 192 ≤ m+10) (top : Masks.TopOK v.tops = true)
    (large : 9452 < (wire jobs pol v e).length)
    (h : Verified (baseView jobs v) e ref (wire jobs pol v e ++ ys) calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js)
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop)
    (done : DenseWorkers.done stop count = true) :
    ∃ j k r ks f ops w dig msg,
      Review arb m jobs pol v e ref (wire jobs pol v e ++ ys) calls reads actions ys
        u s js os j k r ks f ops w dig msg := by
  let base := baseView jobs v
  let tape := wire jobs pol v e ++ ys
  have eight : v.tops.length = 8 := (DenseGkrPosted.front_room h.front).1
  have width : e.length = 42 := (DenseGkrPosted.front_room h.front).2.1
  have room : v.tops.length + e.length + 128 ≤ m+10 := by omega
  obtain ⟨pkt,hit⟩ := (issued_iff top eight).mpr large
  obtain ⟨r,w,dig,win,rfl⟩ := DenseIssuedRun.iff_issued.mp hit
  obtain ⟨q,f,ks,j,ops,ret,path,_,_,atFour,_,_,start,capture,_,_,cut,boundary,
    counts,losses,_,auth,give⟩ :=
    DensePhysicalPrefix.release arb m false top eight space hit ys h plan steps done
  have same := unique_receipt ret (DenseRetainedPrior.returns win false)
  subst q
  obtain ⟨j',k,seen⟩ := actual h plan steps done
  have eq : j' = j := Option.some.inj (seen.fifth.1.symm.trans capture.pos)
  subst j'
  obtain ⟨_,_,msg,_,_,_,_,out,_,held,made,_⟩ :=
    DenseRetainedPrior.generated space top eight win (DensePhysicalPrefix.pick arb)
  have kept : (prior arb m jobs v e concrete).value.2 = some msg := held.trans out.issued
  have cmp := compare_opening top eight hit h out.issued
  obtain ⟨item,request⟩ := DenseWorkerOffer.lookup h plan cut.front
  have seed : DenseFramePath.pre base e tape = (DenseSavedCall.spec jobs r).seed := by
    have src := congrArg Prod.snd (Option.some.inj (atFour.symm.trans path.actual))
    rw [DenseFramePath.pre,DensePrefixCuts.seed base e tape (le_refl _)]
    exact (DensePrefixQuery.before h).2.2.2.1.symm.trans src
  obtain ⟨_,_,_,_,_,_,lo,hi⟩ := DenseFifthDelivery.readback top eight hit ys h
  have left : tape[9452]?.getD 0 = low w := by
    rw [DenseSqueeze.packet] at lo
    exact lo
  have right : tape[9453]?.getD 0 = high w := by
    rw [DenseSqueeze.packet] at hi
    exact hi
  have nonce : j.key.lo = low w ∧ j.key.hi = high w := by
    rw [item]
    exact ⟨left,right⟩
  have rootEq : root (DenseControl.report j) = key (DenseSavedCall.spec jobs r) w := by
    have a : root (DenseControl.report j) = DenseFramePath.request base e tape := request
    rw [a,DenseFramePath.request,seed,left,right]
    all_goals rfl
  have digest : j.digest = List.ofFn dig := by
    have bill : j.digest = List.ofFn (concrete (root (DenseControl.report j))) :=
      capture.auth.2.2.1
    have bits : (DenseSavedCall.spec jobs r).bits ≤ 32 := by change 21 ≤ 32; decide
    have paid : dig.get = concrete (key (DenseSavedCall.spec jobs r) w) := by
      rw [(DenseContest.returned bits win.query).1,DenseCascade.lanes]
    rw [bill,rootEq,← paid]
  refine ⟨j,k,r,ks,f,ops,w,dig,msg,h,rfl,win,path,start,capture,boundary,counts,
    losses,seen,cmp,kept,made,out.issued,item,request,nonce,rootEq,digest,auth,?_⟩
  intro yes xs old
  obtain ⟨d,identified,_,_⟩ := give yes
  obtain ⟨cfg,best,c⟩ := connect_cut (arb := arb) space room top eight win path d out.issued
  obtain ⟨allRuns,allStarts⟩ := same_delivery d identified.delivery
  exact ⟨cfg,best,c,allRuns,allStarts (generator jobs v e),
    (DenseSixthBinding.collected d h plan).1,launch_at h plan seen cmp c⟩

/-! External interface. Inputs to the reader are the registered owner
and challenge logs, proof streams, standalone event bytes and worker
observation bytes. Registration and worker checks can be used without
making any claim about the generating caller. -/

structure Capture where
  owner : Words
  e : Words
  ref : Words
  tape : Words
  calls : Words
  reads : Words
  actions : Words
  sm : List NC4.Sparse.Byte
  em : List NC4.Sparse.Byte
  st : List NC4.Sparse.Byte
  ev : List NC4.Sparse.Byte
  worker : List NC4.Sparse.Byte

def Capture.accept (a : Capture) :=
  DenseWhir.registered a.owner a.e a.ref a.tape a.calls a.reads a.actions a.sm a.em a.st a.ev

def Capture.inspect (a : Capture) : Option (Fold × List Job × List Observation × State) := do
  guard a.accept
  let u ← DenseWhir.replay (App.parse a.owner) a.e a.ref a.tape a.calls a.reads a.actions
  let js ← DenseWorkers.inputs u.s a.st a.ev
  let os ← ObservationWire.decode a.worker
  let stop ← os.foldlM DenseWorkers.advance ({rest := js} : State)
  guard (DenseWorkers.done stop os.length)
  return (u,js,os,stop)

variable {a : Capture}

structure Checked (a : Capture) (u : Fold) (s : Session) (js : List Job)
    (os : List Observation) (stop : State) : Prop where
  registered : a.accept = true
  owner : a.owner = App.image (App.parse a.owner)
  top : Masks.TopOK (App.parse a.owner).tops = true
  memory : ∃ r, readRun a.sm a.em = some r ∧
    checkedDraw (App.seed (App.parse a.owner)) r a.sm a.em a.e = true
  verified : Verified (App.parse a.owner) a.e a.ref a.tape a.calls a.reads a.actions u s
  plan : DenseWorkers.inputs u.s a.st a.ev = some js
  decoded : ObservationWire.decode a.worker = some os
  steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop
  done : DenseWorkers.done stop os.length = true
  discarded :
    let issues := ((DenseWorkers.tickets 0 os).map Prod.fst).toFinset
    36 ≤ stop.issued ∧ stop.sid = 36 ∧ issues.card = stop.issued ∧
    ∃ skipped : Finset Nat, skipped.card = stop.issued-stop.sid ∧
      ∀ i, i ∈ skipped ↔ i ∈ issues ∧ ¬ DenseWinners.IsWinner js os i

theorem registered_owner (ok : a.accept = true) :
    a.owner = App.image (App.parse a.owner) ∧ Masks.TopOK (App.parse a.owner).tops = true ∧
    ∃ r, readRun a.sm a.em = some r ∧
      checkedDraw (App.seed (App.parse a.owner)) r a.sm a.em a.e = true := by
  unfold Capture.accept DenseWhir.registered at ok
  split at ok
  · rename_i v r view mem
    obtain ⟨_,_,_,owner,parsed⟩ := App.canonical_owner view
    rw [parsed]
    exact ⟨owner,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1,r,mem,
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2⟩
  · contradiction

theorem inspect (ok : a.inspect = some (u,js,os,stop)) :
    ∃ s, Checked a u s js os stop := by
  simp only [Capture.inspect,Bind.bind,guard,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,accepted,y,replay,inputs,plan,obs,decoded,last,steps,_,fin,eq⟩ := ok
  simp only [Option.some.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  split at accepted <;> try contradiction
  rename_i reg
  split at fin <;> try contradiction
  rename_i done
  obtain ⟨owner,top,mem⟩ := registered_owner (a := a) reg
  obtain ⟨s,verified⟩ := DenseReceived.extract replay
  exact ⟨s,reg,owner,top,mem,verified,plan,decoded,steps,done,
    DenseWinners.discarded plan steps done⟩

/-- Test provenance of the *content* only. The first comparison fixes the
view, including the generated cap. Equality up to the generated length
alone would accept an early stop. Compare through the nonce as well. -/
def Capture.sourceOK (a : Capture) (jobs : Masks.Jobs) (pol : DenseContest.Policy)
    (v : View) : Bool :=
  let ws := wire jobs pol v a.e
  decide (App.parse a.owner = baseView jobs v ∧ a.tape.take ws.length = ws ∧
    ws.take 9454 = a.tape.take 9454)

def Capture.tail (a : Capture) (jobs : Masks.Jobs) (pol : DenseContest.Policy)
    (v : View) := a.tape.drop (wire jobs pol v a.e).length

theorem source_fields (verified : Verified (App.parse a.owner) a.e a.ref a.tape
    a.calls a.reads a.actions u s) (bound : a.sourceOK jobs pol v = true) :
    App.parse a.owner = baseView jobs v ∧
    a.tape = wire jobs pol v a.e ++ a.tail jobs pol v ∧
    9452 < (wire jobs pol v a.e).length := by
  unfold Capture.sourceOK at bound
  obtain ⟨view,front,nonce⟩ := of_decide_eq_true bound
  have len := (DensePrefixQuery.checked verified).1
  have size := congrArg List.length nonce
  rw [List.length_take,List.length_take,Nat.min_eq_left len] at size
  refine ⟨view,?_,by omega⟩
  have split := List.take_append_drop (wire jobs pol v a.e).length a.tape
  rw [front] at split
  exact split.symm

/-- The comparison controller's signature can be checked directly on
the submitted stream. No externally supplied operation slice is needed. -/
def bodyOps : List Observation → List Op
  | .work o :: tail => o :: bodyOps tail
  | _ => []

def fifthOps : List Observation → List Op
  | [] => []
  | o :: tail => if DensePhysicalPrefix.start4 o then bodyOps tail else fifthOps tail

theorem body_exact (ops : List Op) (rest : List Observation) :
    bodyOps (DenseParallelFifth.rows ops ++ .event 8 :: rest) = ops := by
  induction ops with
  | nil => rfl
  | cons o ops ih =>
    change o :: bodyOps (DenseParallelFifth.rows ops ++ .event 8 :: rest) = _
    rw [ih]

theorem seek_ops {pre : List Observation} {p q : State}
    (steps : pre.foldlM DenseWorkers.advance p = some q)
    (id : q.sid = 4) (idle : q.status = .beginJob) (tail : List Observation) :
    fifthOps (pre ++ .start 4 :: tail) = bodyOps tail := by
  induction pre generalizing p with
  | nil => rfl
  | cons o rest ih =>
    have lt := DenseFifthDelivery.strictly_before steps (by simp) idle
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at steps
    obtain ⟨w,one,more⟩ := steps
    have early : ¬ DensePhysicalPrefix.start4 o = true := by
      intro eq
      cases o with
      | start k =>
        have sk := (DenseFifthDelivery.start_state one).2
        have k4 : k = 4 := beq_iff_eq.mp eq
        omega
      | _ => contradiction
    rw [List.cons_append,fifthOps,ite_eq_right early]
    exact ih more

theorem fifth_exact {pre : List Observation} {z : Seed}
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : State) = some stop)
    (capture : DenseParallelFifth.Physical js os j pre ops z) : fifthOps os = ops := by
  obtain ⟨tail,eq⟩ := capture.stream
  rw [eq,List.foldlM_append] at steps
  obtain ⟨q,first,later⟩ := Option.bind_eq_some_iff.mp steps
  rw [List.foldlM_cons] at later
  obtain ⟨_,one,_⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨idle,id⟩ := DenseFifthDelivery.start_state one
  rw [eq,seek_ops first id idle,body_exact]

def compareSchedule (pol : DenseContest.Policy) (js : List Job) (os : List Observation) : Bool :=
  match js[4]? with
  | none => false
  | some j => sameSchedule pol js j (fifthOps os)

/-- Evaluate the action comparison on the public result and the supplied
tape, independent of the verifier's action cursor and decoded frames. -/
def Capture.wordsOK (a : Capture) (arb : Arbiter) (m : Nat) (jobs : Masks.Jobs)
    (pol : DenseContest.Policy) (v : View) : Bool :=
  match (prior arb m jobs v a.e concrete).value.2 with
  | none => false
  | some msg => compare18 (a.tail jobs pol v) msg

/-- Only the untrusted inputs and the public choices are arguments.
Keep the registered stream on either decision. A false schedule test
denies the extra identification with the separate contest journal. -/
theorem registered (arb : Arbiter) (m : Nat) (space : 192 ≤ m+10)
    (ok : a.inspect = some (u,js,os,stop))
    (source : a.sourceOK jobs pol v = true) :
    let ys := a.tail jobs pol v
    ∃ s j k r ks f ops w dig msg,
      Checked a u s js os stop ∧
      Review arb m jobs pol v a.e a.ref a.tape a.calls a.reads a.actions ys
        u s js os j k r ks f ops w dig msg ∧
      fifthOps os = ops ∧
      (a.wordsOK arb m jobs pol v = true ↔ actionAt a.actions = msg.action) ∧
      (a.wordsOK arb m jobs pol v = false →
        (actionAt a.actions).drop 11 ≠ msg.coeffs ∧ ys.take 18 ≠ msg.coeffs) ∧
      (authorize arb js os = true →
        (compareSchedule pol js os = true ↔
          (DenseNextCommit.run m jobs pol v a.e concrete).log =
            (run arb m jobs v a.e concrete).log) ∧
        (a.wordsOK arb m jobs pol v = true →
          let x := DensePhysicalPrefix.run arb m 31 jobs v a.e concrete
          let t := clock (rows jobs v a.e r ks) ops
          (actionAt a.actions).drop 11 = msg.coeffs ∧
          (∃ rest, ys = msg.coeffs ++ k.key.lo :: k.key.hi :: rest) ∧
          msg.work = input k ∧
          run arb m jobs v a.e concrete =
            ⟨DenseFifthDelivery.launched x.value (t+2) (input k),x.log⟩ ∧
          key msg.work (winner k) = DenseLinks.rootInput (nextSeed s) k.key.lo k.key.hi ∧
          k.digest = List.ofFn (Statement.workSeed msg.work.seed k.key.lo k.key.hi))) := by
  intro ys
  obtain ⟨s,c⟩ := inspect ok
  obtain ⟨view,tape,large⟩ := source_fields c.verified source
  have top := c.top
  have h := c.verified
  rw [view] at top h
  rw [tape] at h
  obtain ⟨j,k,r,ks,f,ops,w,dig,msg,result⟩ :=
    review arb m space (v := v) top large h c.plan c.steps c.done
  have exactReview : Review arb m jobs pol v a.e a.ref a.tape a.calls a.reads a.actions ys
      u s js os j k r ks f ops w dig msg := by
    rw [tape]
    exact result
  have sub := fifth_exact c.steps exactReview.physical
  have tested : a.wordsOK arb m jobs pol v = compare18 ys msg := by
    rw [Capture.wordsOK,exactReview.retained]
  have cmp := exactReview.compared
  refine ⟨s,j,k,r,ks,f,ops,w,dig,msg,c,exactReview,sub,?_,?_,?_⟩
  · rw [tested]
    exact cmp.test
  · intro miss
    rw [tested] at miss
    have fail := (cmp.mismatch miss).2
    rw [exactReview.openedAt.body,← cmp.tail]
    exact ⟨fail,fail⟩
  · intro yes
    obtain ⟨_,_,cut,_,_,_,give⟩ := exactReview.authorized yes
    constructor
    · rw [compareSchedule,exactReview.openedAt.fifth.1,sub]
      exact cut.schedule
    · intro pass x t
      rw [tested] at pass
      obtain ⟨body,_,_,nonce,spec,_,start,addr,digest⟩ := give pass
      exact ⟨body,nonce,spec,start,addr,digest⟩

/-- The unassociated registration still has both worker occurrences and
the independently decoded opening. No comparison caller is needed. -/
theorem standalone_capture (ok : a.inspect = some (u,js,os,stop)) :
    ∃ s j k, Checked a u s js os stop ∧
      Opened (App.parse a.owner) a.e a.reads a.actions u s js os j k ∧
      (DenseControl.expose js os concrete).records = os ∧
      (DenseControl.expose js os concrete).reads = os.flatMap (DenseControl.bill js) := by
  obtain ⟨s,c⟩ := inspect ok
  obtain ⟨j,k,seen⟩ := actual c.verified c.plan c.steps c.done
  obtain ⟨records,bill,_⟩ := DenseControl.recovery c.plan c.steps c.done
  exact ⟨s,j,k,c,seen,records,bill⟩

/-- Failure of the association test distinguishes the three comparisons
without denying that the submitted proof may replay by itself. -/
theorem source_failure (a : Capture) (jobs : Masks.Jobs) (pol : DenseContest.Policy) (v : View) :
    let ws := wire jobs pol v a.e
    a.sourceOK jobs pol v = false ↔
      App.parse a.owner ≠ baseView jobs v ∨ a.tape.take ws.length ≠ ws ∨
      ws.take 9454 ≠ a.tape.take 9454 := by
  intro ws
  have yes : a.sourceOK jobs pol v = true ↔
      App.parse a.owner = baseView jobs v ∧ a.tape.take ws.length = ws ∧
        ws.take 9454 = a.tape.take 9454 := by
    simp only [Capture.sourceOK,ws,decide_eq_true_eq]
  constructor
  · intro no
    by_cases owner : App.parse a.owner = baseView jobs v
    · by_cases sent : a.tape.take ws.length = ws
      · refine .inr (.inr ?_)
        intro nonce
        have h := yes.mpr ⟨owner,sent,nonce⟩
        rw [no] at h
        contradiction
      · exact .inr (.inl sent)
    · exact .inl owner
  · intro bad
    cases h : a.sourceOK jobs pol v with
    | false => rfl
    | true =>
      obtain ⟨vEq,tEq,nEq⟩ := yes.mp h
      rcases bad with x | x | x
      · exact (x vEq).elim
      · exact (x tEq).elim
      · exact (x nEq).elim

#print axioms projection
#print axioms checked
#print axioms population
#print axioms start_free
#print axioms launch_log
#print axioms ledger
#print axioms same_paths
#print axioms no_start
#print axioms rejected
#print axioms proposal_bound
#print axioms suffix_bound
#print axioms outside_bound
#print axioms no_query
#print axioms issued_iff
#print axioms short
#print axioms action_cursor
#print axioms offset
#print axioms window
#print axioms unpack
#print axioms two_slots
#print axioms job_slot
#print axioms occurrence
#print axioms charged
#print axioms actual
#print axioms compare_opening
#print axioms recover_log
#print axioms signature_iff
#print axioms path_step
#print axioms reads_step
#print axioms draw_log
#print axioms expand_log
#print axioms split_contest
#print axioms cancel_middle
#print axioms schedule_iff
#print axioms signal
#print axioms unique_receipt
#print axioms publish_once
#print axioms connect_cut
#print axioms launch_at
#print axioms same_request
#print axioms same_prefix
#print axioms fill
#print axioms same_delivery
#print axioms review
#print axioms registered_owner
#print axioms inspect
#print axioms source_fields
#print axioms body_exact
#print axioms seek_ops
#print axioms fifth_exact
#print axioms registered
#print axioms standalone_capture
#print axioms source_failure

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseRegisteredPrior
end
