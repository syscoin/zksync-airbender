import NativeWorkFirstCoverage
import NativeWorkFirstChronology
import NativeWorkFirstJoint
import NativeWorkAppDenseFirstPopulation
import NativeWorkAppDensePhysicalPrefix
import NativeWorkAppDenseRetainedPrior
import NativeWorkAppDenseFoldSeries
import NativeWorkConcreteActions
import NativeWorkAppDenseQuerySender
import NativeWorkAppDensePrefixCuts
import NativeWorkAppDenseFrameFits
import NativeWorkAppDenseVisitReceipt
import NativeWorkAppDenseNextCommit
import NativeWorkAppDenseBaseError
import NativeWorkAppDensePaths
import NativeWorkAppDenseAscent
import NativeWorkAppDenseSupply
import NativeWorkAppDenseManifest
import NativeWorkAppDenseShipment
import NativeWorkAppDenseKeptShipment
import NativeWorkAppDenseBatchPosting
import NativeWorkAppDenseFifthDelivery
import NativeWorkAppDenseGkrPosted
import NativeWorkAppDenseIssuedRun
import NativeWorkAppDensePrefixFold
import NativeWorkAppDensePrefixQuery
import NativeWorkAppDensePrefixRead
import NativeWorkAppDenseFirstRound
import NativeWorkAppDenseReceived
import NativeWorkAppDenseGates
import NativeWorkAppDenseKeptTransfer
import NativeWorkAppDenseMinimum

/-!
FF09 v33 at b4d4b6cd4dc9f5b41c6ef4806d3d587624f96f6e with the
coordinator's checked FirstCoverage imported as NativeWorkFirstCoverage.

A receipt is always read in its own verified run.  A separately supplied
job family can be compared to specific frames of that run.  A retained
caller evaluated at another oracle is a separate computation.  Its output
and the individual link checks are accounted for separately below.
-/

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4200000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstAgreement
noncomputable section

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (Oracle concrete low high)
open DenseReceived (Session Verified)
open DenseFirstPopulation (Receipt Label label chaining differentCap authentication aligned)
open DenseFirstChronology (Source Selection clearing)
open DenseFirstJoint (Population chance sample)
open DenseFirstCoverage (retained seen classified remaining unresolved)
open DenseDomain (oracle)
open DenseBatch (gamma)
open DenseBatchPosting (Setup Selector Header Returns)
open DenseKeptTransfer (clears)
open DenseVisitReceipt (Matches)
open Syscoin.BabyBear6.E39610A6
attribute [local instance] pPrime quadFact cubicFact
open scoped Classical

attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseDispatch.concrete DenseMix.run DenseJournal.search
attribute [local irreducible] DenseWhir.replay DenseWhir.front DenseWhir.schedule DenseWhir.round
attribute [local irreducible] DenseWhir.foldOne DenseWhir.update DenseWhir.commit DenseWhir.gate
attribute [local irreducible] DenseWhir.ordered DenseWhir.registered DenseWhir.finished
attribute [local irreducible] DenseWorkers.inputs DenseWorkers.advance DenseWorkers.done
attribute [local irreducible] DenseLaunch.gkr DenseIssuedRun.run DenseContest.search
attribute [local irreducible] DenseOutside.run DenseOutside.value DenseMixing.mix DenseProposal.produce
attribute [local irreducible] DenseDepot.build DenseSerialFFT.columns DensePaths.node
attribute [local irreducible] DenseGkr.plan DenseAbsorbs.plan DensePrefixOnly.recover
attribute [local irreducible] DenseLinks.reads DenseLinks.block DenseFramePath.request
attribute [local irreducible] DenseAffineBase.gap Host.Tower.decode Fintype.card
attribute [local irreducible] DensePrefixFold.batch DensePrefixFold.foldKey DensePrefixQuery.outside

variable {m : Nat} {v : View} {e ref tape calls reads actions : Words}
  {y : DenseWhir.Fold} {s : Session} {jobs : Masks.Jobs}
  {st ev : List NC4.Sparse.Byte} {js : List DenseWorkers.Job}

section Actions

open Blocks.WorkQuantum.ConcreteActions (Track Slot stamp wire lengths stamp_marks headPlan stages)

def actionWords (ks : List Slot) :=
  ((ks.flatMap Slot.marks).map fun a => 11 + a.2).sum

theorem advanceCut {a b : DenseWhir.State} {ks : List Slot} (track : Track a ks b) :
    b.c.actions = a.c.actions.drop (actionWords ks) := by
  obtain ⟨es,shape,path⟩ := track
  have len : (wire (stamp Blake.hashes a.c.prior es)).length = actionWords ks := by
    unfold actionWords
    rw [(lengths (stamp Blake.hashes a.c.prior es)).1,stamp_marks,shape]
  rw [path.actions,List.drop_left' len]

theorem gkr_cut (h : Verified v e ref tape calls reads actions y s) :
    s.gkr.rest.actions = actions.drop 16944 := by
  obtain ⟨l,k,g,f,d,start,_⟩ := DenseGates.start (DenseReceived.replay h)
  have same : g = s.gkr := Option.some.inj (start.front.symm.trans h.front)
  subst g
  have cut := advanceCut (Blocks.WorkQuantum.ConcreteActions.front start)
  change s.gkr.rest.actions = actions.drop (actionWords headPlan) at cut
  have count : actionWords headPlan = 16944 := stages.2.1
  rw [count] at cut
  exact cut

theorem work_cut {a b : DenseWhir.State} {bits blocks : Nat} {raw : Words}
    (step : DenseWhir.gate a bits blocks = some (raw,b)) :
    b.c.actions = a.c.actions := by
  have cut := advanceCut (Blocks.WorkQuantum.ConcreteActions.work step)
  change b.c.actions = a.c.actions.drop 0 at cut
  rw [List.drop_zero] at cut
  exact cut

theorem fold_cut (h : Verified v e ref tape calls reads actions y s) :
    s.next.s.c.actions = s.f.s.c.actions.drop 29 := by
  have step : ([0] : List Nat).foldlM
      (fun u _ => DenseWhir.foldOne 7 u) (s.f,[]) =
      some (s.next,[gamma s.foldSeed]) := by
    rw [List.foldlM_cons]
    exact congrArg (fun z : Option (DenseWhir.Fold × List Ext.Elem) =>
      z.bind (fun w => some w)) h.fold
  exact advanceCut (Blocks.WorkQuantum.ConcreteActions.folds
    (steps := [0]) (bits := 7) step)

theorem action_cuts (h : Verified v e ref tape calls reads actions y s) :
    s.f.s.c.actions = actions.drop 16944 ∧
    s.next.s.c.actions = actions.drop 16973 ∧
    s.opening.v.c.actions = actions.drop 17112 := by
  have one : s.f.s.c.actions = actions.drop 16944 :=
    (work_cut h.batch.read).trans (gkr_cut h)
  have two : s.next.s.c.actions = actions.drop 16973 := by
    rw [fold_cut h,one,List.drop_drop]
  have cap : s.opening.u.c.actions = s.next.s.c.actions.drop 139 :=
    advanceCut (Blocks.WorkQuantum.ConcreteActions.commitment h.receipt.header)
  refine ⟨one,two,?_⟩
  rw [work_cut h.receipt.outside,cap,two,List.drop_drop]

theorem frames (h : Verified v e ref tape calls reads actions y s) :
    (actions.drop 16944).take 29 =
      DenseQuerySender.earlierFrame 52 18 (List.ofFn s.batchSeed) s.words ∧
    (actions.drop 16973).take 139 =
      DenseQuerySender.earlierFrame 54 128 (List.ofFn s.foldSeed) s.opening.cap ∧
    (actions.drop 17112).take 17 = DenseQuerySender.frame s.opening.outside s.opening.data := by
  obtain ⟨a,b,c⟩ := action_cuts h
  rw [← a,← b,← c]
  exact ⟨(DenseQuerySender.prior_actions h).1,(DenseQuerySender.prior_actions h).2,
    (DenseQuerySender.observed h).2.2.1⟩

end Actions


section Comparisons

open DenseFirstPopulation (message)
open DenseQuerySender (earlierFrame frame physical send full)

attribute [local irreducible] DenseProposal.packet DenseWhir.field DenseFirstRound.quadratic

/-- Reconstruct the first proposal using only the pre-commitment tape. -/
def proposal (jobs : Masks.Jobs) (v : View) (e xs : Words) : Words :=
  let d := DensePrefixFold.batch v e xs
  let i := (xs[9294]?.getD 0).toNat + 2^32 * (xs[9295]?.getD 0).toNat
  DenseProposal.packet (DenseMixing.mix (jobs 6) (gamma d))
    (DenseOpening.resume v e (DensePrefixOnly.recover v e xs) DenseProposal.blank i d)

def proposalOK (jobs : Masks.Jobs) (r : Receipt) : Bool :=
  decide ((r.actions.drop 16944).take 29 =
    earlierFrame 52 18 (List.ofFn (DensePrefixFold.batch r.view r.external (r.words.take 9296)))
      (proposal jobs r.view r.external (r.words.take 9296)))

theorem proposal_iff (jobs : Masks.Jobs) (r : Receipt) :
    proposalOK jobs r = true ↔
      r.session.words = proposal jobs r.view r.external (r.words.take 9296) := by
  rw [proposalOK,decide_eq_true_eq,(frames r.verified).1,
    DensePrefixCuts.previous _ _ _ (le_refl 9296),← (DensePrefixFold.batch_at r.verified).1]
  unfold earlierFrame
  exact ⟨fun h => List.append_cancel_left h,fun h => by rw [h]⟩

theorem no_clear (h : Verified v e ref tape calls reads actions y s)
    (q : DenseFirstRound.quadratic s jobs = 0) : ¬ clears s jobs := by
  have eq := DenseFirstRound.balance h jobs
  rw [DenseFirstRound.atFold,q,Polynomial.eval_zero] at eq
  exact fun c => c.1 eq.symm

/-- No provenance, cap, path, fifth winner or table agreement is required. -/
theorem proposal_excludes {r : Receipt} (ok : proposalOK jobs r = true) :
    ¬ clears r.session jobs := by
  have msg := (DensePrefixFold.folded r.verified).1.symm.trans ((proposal_iff jobs r).mp ok)
  let xs := r.words.take 9296
  let i := (xs[9294]?.getD 0).toNat + 2^32 * (xs[9295]?.getD 0).toNat
  exact no_clear r.verified (DenseQuerySender.exact_quadratic r.verified jobs
    (DensePrefixOnly.recover r.view r.external xs) i (DensePrefixFold.batch r.view r.external xs)
    (DensePrefixCuts.layer r.view r.external r.words (show 9294 ≤ 9296 by decide)).symm
    ((DensePrefixFold.batch_at r.verified).1.trans
      (DensePrefixCuts.previous r.view r.external r.words (le_refl 9296)).symm) msg)

def predict (jobs : Masks.Jobs) (v : View) (e xs : Words) : Words :=
  DenseQuerySender.data (jobs 6) (DensePrefixFold.batch v e xs)
    (DensePrefixFold.foldKey v e xs) (DensePrefixQuery.outside v e xs)

theorem predicted (jobs : Masks.Jobs) (r : Receipt) :
    DenseFirstPopulation.message jobs r = predict jobs r.view r.external (r.words.take 9446) := by
  simp only [DenseFirstPopulation.message,DenseQuerySender.received,(DensePrefixFold.batch_at r.verified).1,
    (DensePrefixFold.folded r.verified).2.1,(DensePrefixQuery.before r.verified).2.1,
    DenseQuerySender.physical_eq,predict,
    DensePrefixCuts.previous _ _ _ (show 9296 ≤ 9446 by decide),
    DensePrefixCuts.alpha _ _ _ (show 9316 ≤ 9446 by decide),
    DensePrefixCuts.point _ _ _ (le_refl 9446),DenseQuerySender.data]

def sixthOK (jobs : Masks.Jobs) (r : Receipt) : Bool :=
  decide ((r.actions.drop 17112).take 17 =
    DenseQuerySender.frame (List.ofFn (DensePrefixQuery.outside r.view r.external (r.words.take 9446)))
      (predict jobs r.view r.external (r.words.take 9446)))

theorem sixth_iff (jobs : Masks.Jobs) (r : Receipt) :
    sixthOK jobs r = true ↔ DenseFirstPopulation.message jobs r = r.session.opening.data := by
  rw [sixthOK,decide_eq_true_eq,(frames r.verified).2.2,
    DensePrefixCuts.point _ _ _ (le_refl 9446),← (DensePrefixQuery.before r.verified).2.1,
    ← predicted]
  exact ⟨fun h => (DenseQuerySender.frame_payload h).symm,fun h => by rw [h]⟩

theorem worker_iff (jobs : Masks.Jobs) (r : Receipt)
    (plan : DenseWorkers.inputs r.fold.s st ev = some js) :
    sixthOK jobs r = true ↔
      (r.actions.drop 17112).take 17 =
        DenseQuerySender.frame ((full js)[3]?.getD []) (send (physical (jobs 6)) [] (full js)) := by
  rw [sixth_iff,(frames r.verified).2.2,(DenseQuerySender.slots r.verified plan).2.2.2.2.2,
    Option.getD_some,DenseQuerySender.answered r.verified plan, DenseFirstPopulation.message]
  exact ⟨fun h => by rw [h],fun h => (DenseQuerySender.frame_payload h).symm⟩

theorem no_chain {r : Receipt} (ok : sixthOK jobs r = true) : ¬ chaining jobs r :=
  fun bad => bad.2.2.1 ((sixth_iff jobs r).mp ok)


/-- A passing sixth comparison on a clearing receipt needs an actual
wrong leaf, even if the verifier used a different initial cap. -/
def leafMismatch (jobs : Masks.Jobs) (r : Receipt) :=
  ∃ x ∈ r.session.opening.hits, x.data ≠ DenseAffineBase.leaves jobs x.q.tree

theorem needs_leaf {r : Receipt} (c : clears r.session jobs)
    (ok : sixthOK jobs r = true) : leafMismatch jobs r := by
  have z := DenseQuerySender.zero r.verified jobs (old := []) ((sixth_iff jobs r).mp ok)
  by_contra noMismatch
  have same : DenseBaseError.agree jobs r.session.opening :=
    fun x mem => Classical.byContradiction fun ne => noMismatch ⟨x,mem,ne⟩
  obtain ⟨dim,weights,_,_⟩ := DenseReceived.fields r.verified
  have eq := DenseBaseError.corrected r.verified.receipt jobs same weights dim
  change DenseAffineBase.gap (DenseFirstRound.targetTable r.session jobs) r.session.post =
    DenseAffineBase.gap (DenseFirstRound.targetTable r.session jobs) r.session.next +
      DenseFirstRound.outside r.session jobs * Host.Tower.decode r.session.opening.d at eq
  rw [z,zero_mul,add_zero] at eq
  exact c.1 (eq.symm.trans c.2)

theorem must_conflict {r : Receipt} (c : clears r.session jobs)
    (ok : sixthOK jobs r = true) : differentCap jobs r ∨ authentication jobs r := by
  have z := DenseQuerySender.zero r.verified jobs (old := []) ((sixth_iff jobs r).mp ok)
  rcases DenseQuerySender.carry r.verified jobs z with cap | bad | clean
  · exact Or.inl cap
  · exact Or.inr bad
  · exact False.elim (clean.2.2 c)

theorem statement (h : Verified v e ref tape calls reads actions y s) :
    tape.take 136 = v.tops ++ v.init := by
  have a := DenseWhir.from_prefix h.front
  simp only [DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at a
  obtain ⟨_,beg,_⟩ := a
  obtain ⟨_,_,pre,_⟩ := DenseGkr.checked_front beg
  exact pre

/-- Compare only the statement segment. Its first eight words are
taken from the received view, so the test does not constrain the tops. -/
def capOK (jobs : Masks.Jobs) (r : Receipt) : Bool :=
  decide (r.words.take 136 = r.view.tops ++
    (DenseBaseComplete.view (DenseSerialFFT.columns jobs) r.view).init)

theorem cap_iff (jobs : Masks.Jobs) (r : Receipt) :
    capOK jobs r = true ↔ r.view.init = DenseBaseError.capOf jobs := by
  rw [capOK,decide_eq_true_eq,statement r.verified,DenseBaseComplete.initial]
  exact ⟨fun h => List.append_cancel_left h,fun h => congrArg (r.view.tops ++ ·) h⟩

end Comparisons


section Authentication

open DensePaths (Leaves node sibling Uses Conflict Hit)
open DenseWhir (Stack Context digest)
attribute [local irreducible] DenseWhir.digest DenseAffineBase.leaves

/-- Read the actual saved stack or tape as the verifier would. A deferred
node contributes no parent compression in this occurrence. -/
def siblingOK (f : Leaves) (multi : Bool) (next : Option Nat) :
    Nat → Nat → Nat → Stack → Bool
  | 0,_,_,_ => true
  | n+1,l,i,t =>
    if DensePaths.defer multi next l i then true
    else match DensePaths.read multi l i t with
    | none => false
    | some (w,u) =>
      decide (w = node f l (sibling i)) && siblingOK f multi next n (l+1) (i/2) u

theorem no_conflict {f : Leaves} {multi : Bool} {next : Option Nat}
    {n l i : Nat} {t : Stack} {k : DensePaths.Compression}
    (ok : siblingOK f multi next n l i t = true)
    (used : Uses multi next n l i (node f l i) t k) : ¬ Conflict f k := by
  induction n generalizing l i t with
  | zero => simp only [Uses] at used
  | succ n ih =>
    rw [Uses] at used
    obtain ⟨go,w,u,rd,here⟩ := used
    simp only [siblingOK,go,Bool.false_eq_true,↓reduceIte,rd,Bool.and_eq_true,
      decide_eq_true_eq] at ok
    obtain ⟨rfl,rest⟩ := ok
    rcases here with rfl | later
    · exact fun bad => bad.1 rfl
    · rw [DensePaths.ordered] at later
      exact ih rest later

def hitOK (f : Leaves) (c : Context) (x : Hit) : Bool :=
  let multi := decide (c.r.queries ≥ 32)
  let entry : Stack := ⟨x.before.c.skip (DensePaths.length c.r),x.before.saved,none⟩
  decide (x.data = f x.q.tree) &&
    (decide (multi = true ∧ x.next = some x.q.tree) ||
      siblingOK f multi x.next (c.r.width-4) 0 x.q.tree entry)

theorem hit_sound {f : Leaves} {c : Context} {x : Hit}
    (ok : hitOK f c x = true) : ¬ Hit.bad c f x := by
  simp only [hitOK,Bool.and_eq_true,Bool.or_eq_true] at ok
  have data := of_decide_eq_true ok.1
  rintro (wrong | ⟨active,k,used,bad⟩)
  · exact wrong.1 data
  · have init : digest x.data = node f 0 x.q.tree := by rw [DensePaths.node,data]
    rw [init] at used
    have check := ok.2.resolve_left (fun h => active (of_decide_eq_true h))
    exact no_conflict check used bad

def pathsOK (jobs : Masks.Jobs) (r : Receipt) : Bool :=
  r.session.opening.hits.all (hitOK (DenseAffineBase.leaves jobs)
    (DenseBaseError.ctx r.session.next (gamma r.session.foldSeed) r.session.opening))

theorem no_auth {r : Receipt} (ok : pathsOK jobs r = true) :
    ¬ authentication jobs r := by
  rintro ⟨x,mem,bad⟩
  unfold pathsOK at ok
  exact hit_sound (List.all_eq_true.mp ok x mem) bad

/-- Occurrence in the actual 328-query permutation, including repeated
tree indices. Failed comparison alone does not imply a conflict. -/
def failedPath (jobs : Masks.Jobs) (r : Receipt) :=
  ∃ x ∈ r.session.opening.hits, x.q.input < 328 ∧
    hitOK (DenseAffineBase.leaves jobs)
      (DenseBaseError.ctx r.session.next (gamma r.session.foldSeed) r.session.opening) x ≠ true ∧
    Hit.bad (DenseBaseError.ctx r.session.next (gamma r.session.foldSeed) r.session.opening)
      (DenseAffineBase.leaves jobs) x

theorem failed_iff (jobs : Masks.Jobs) (r : Receipt) :
    authentication jobs r ↔ failedPath jobs r := by
  constructor
  · rintro ⟨x,mem,bad⟩
    have perm := (DenseBaseError.order r.verified.receipt).1
    have lt : x.q.input < 328 :=
      List.mem_range.mp (perm.mem_iff.mp (List.mem_map_of_mem (f := fun h : Hit => h.q.input) mem))
    exact ⟨x,mem,lt,fun pass => hit_sound pass bad,bad⟩
  · rintro ⟨x,mem,_,_,bad⟩
    exact ⟨x,mem,bad⟩

end Authentication


section Retained

open DenseFirstChronology (publicOffer)
open DenseFirstCoverage (caller_pair pairOffer retainedPair)
open DenseBatchPosting (config output)
open DenseRetainedPrior (projected)
open DenseSavedCall (source)
open DenseFirstPopulation (message)

variable {H : Oracle} {b : Setup} {z : DenseBatchPosting.Receipt}
  {pol : DenseContest.Policy} {pkt : DenseSqueeze.Packet}

/-- No commitment to a fifth answer is needed to extract the retained
prefix. The minimum certificate also includes exhaustion. -/
theorem actual_pair (hdr : Header b H) (w : Returns b H z) (space : 192 ≤ m+10)
    (localCap : b.inlineCap = false) (sel : Selector) :
    ∃ es n, retainedPair m b H sel = (some (projected b H z).words,n) ∧
      DenseMinimum.ResultOK H (DenseParallelFifth.spec (output b H z).2) es n := by
  obtain ⟨f,ks,path,read,_,fixed⟩ :=
    DenseRetainedPrior.arrival hdr w space (by simp [localCap])
  let c := DenseParallelFifth.spec (output b H z).2
  obtain ⟨ns,os,es,i,pool,_,ran,_,best⟩ := DenseBatchPosting.handoff path w sel
  refine ⟨es,pool.best,?_,best⟩
  let g := DenseParallelFifth.closed c (DenseParallelFifth.opening f c) ns os i pool
  have cut : DenseRetainedPrior.freeze g.history = f.history := by
    have h := DenseRetainedPrior.stable path.time.count
      (.worker (.join pool.best) ::
        ((ns.map DenseMix.publicSignal).reverse ++ [.worker (.launch c)]))
    rw [List.cons_append,List.append_assoc,List.singleton_append,fixed] at h
    exact h
  dsimp only [retainedPair,DenseRetainedPrior.joinedRun]
  rw [ran]
  change ((DenseRetainedPrior.readFour b (DenseRetainedPrior.freeze g.history)).map (·.words),
    pool.best) = _
  rw [cut,read,Option.map_some]

theorem offered_prefix (space : 192 ≤ m+10) (sel : Selector)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (w : Returns (DenseBatchPosting.config jobs v e false H) H z) :
    let b := DenseBatchPosting.config jobs v e false H
    let o := (publicOffer m jobs v e sel (retained jobs v e) H).value
    o.jobs = jobs ∧ o.view = b.v ∧ o.external = e ∧
      o.words.take 9452 = (projected b H z).words := by
  intro b o
  have hdr : Header b H := ⟨rfl,DenseGkrPosted.lead_size jobs v H eight⟩
  obtain ⟨_,n,eq,_⟩ := actual_pair hdr w space rfl sel
  have len : (projected b H z).words.length = 9452 :=
    (DenseBatchPosting.prefix_words (DenseBatchPosting.sizes jobs hdr rfl top w)).1
  have form : o = pairOffer jobs b.v e (some (projected b H z).words,n) :=
    (caller_pair m jobs v e sel H).trans (congrArg (pairOffer jobs b.v e) eq)
  rw [form]
  refine ⟨rfl,rfl,rfl,?_⟩
  change (((projected b H z).words.take 9452) ++ [low n,high n]).take 9452 = _
  rw [List.take_of_length_le len.le,List.take_left' len]

/-- Determinism on the concrete side needs only the four returns and
custody up to word 9452. Neither a successful fifth nor a particular
nonce, opening, suffix, reference, or auxiliary stream is assumed. -/
theorem four_returns (job : b.job = jobs 6) (top : Masks.TopOK b.v.tops = true)
    (wide : (DenseCausal.lead b.v).length = 138) (w : Returns b concrete z)
    (copied : tape.take 9452 = (projected b concrete z).words)
    (read : Verified b.v b.e ref tape calls reads actions y s) :
    (∀ hs, DenseQuerySender.received s (DenseQuerySender.physical (jobs 6)) hs =
      s.opening.data) ∧ DenseFirstRound.quadratic s jobs = 0 ∧ ¬ clears s jobs := by
  have ready : (DenseLaunch.gkr b.job b.v b.e concrete).value.status = .ready z.l := w.ready
  obtain ⟨bs,fs⟩ := DenseSavedCall.project (DenseProposal.issued ready w.batch) w.batch w.fold
  have hit := DenseQueryCall.launched bs fs w.outside
  have words : (DenseOutside.run b.job b.v b.e concrete).value.words =
      (projected b concrete z).words := DenseRetainedPrior.issued_words w
  rw [job] at hit words
  have same : tape = (DenseOutside.run (jobs 6) b.v b.e concrete).value.words ++
      tape.drop 9452 := by rw [words,← copied,List.take_append_drop]
  have ver := read
  rw [same] at ver
  obtain ⟨_,sent,_,q⟩ := DenseQuerySender.producer jobs top wide hit _ ver
  exact ⟨sent,q,no_clear read q⟩

/-- The retained public offer for the same concrete computation.
Only the first 9452 words of the independent submission are compared. -/
theorem retained_excludes (space : 192 ≤ m+10) (sel : Selector)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (w : Returns (DenseBatchPosting.config jobs v e false concrete) concrete z) (r : Receipt)
    (view : r.view = DenseSavedCall.source jobs v concrete) (ext : r.external = e)
    (copied : r.words.take 9452 =
      (publicOffer m jobs v e sel (retained jobs v e) concrete).value.words.take 9452) :
    sixthOK jobs r = true ∧ capOK jobs r = true ∧ ¬ chaining jobs r ∧
      ¬ differentCap jobs r ∧ ¬ clears r.session jobs := by
  have ver := r.verified
  rw [view,ext] at ver
  have same := copied.trans (offered_prefix space sel top eight w).2.2.2
  obtain ⟨sent,_,exclude⟩ := four_returns (jobs := jobs) (b := DenseBatchPosting.config jobs v e false concrete)
    rfl top (DenseGkrPosted.lead_size jobs v concrete eight) w same ver
  have six := (sixth_iff jobs r).mpr (sent [])
  have cap : r.view.init = DenseBaseError.capOf jobs :=
    (congrArg View.init view).trans (DenseBaseComplete.initial (DenseSerialFFT.columns jobs) v)
  exact ⟨six,(cap_iff jobs r).mpr cap,no_chain six,fun ne => ne cap,exclude⟩


/-- On an arbitrary table, the submitted verifier uses its own three
digest occurrences. Compare those inputs before transporting the data. -/
theorem sampled_sixth (space : 192 ≤ m+10) (sel : Selector)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (w : Returns (DenseBatchPosting.config jobs v e false H) H z) (r : Receipt)
    (copied : DensePrefixRead.chunk r.words 9446 6 =
      DensePrefixRead.chunk
        (publicOffer m jobs v e sel (retained jobs v e) H).value.words 9446 6)
    (batch : r.session.batchSeed = z.d) (fold : r.session.foldSeed = z.s)
    (outside : r.session.opening.outside = List.ofFn z.b) :
    sixthOK jobs r = true := by
  let b := DenseBatchPosting.config jobs v e false H
  have hdr : Header b H := ⟨rfl,DenseGkrPosted.lead_size jobs v H eight⟩
  have sent := (DenseRetainedPrior.chronology (jobs := jobs) hdr rfl top w).2.2.2.2
  have eq := (offered_prefix space sel top eight w).2.2.2
  have data : r.session.opening.data = DenseBatchPosting.value b z := by
    rw [(DensePrefixQuery.before r.verified).2.2.1,copied,
      ← DensePrefixRead.restrict_chunk
        (publicOffer m jobs v e sel (retained jobs v e) H).value.words
        (i := 9446) (n := 6) (le_refl 9452),eq]
    exact sent
  apply (sixth_iff jobs r).mpr
  change r.session.opening.data = DenseQuerySender.data (jobs 6) z.d z.s z.b at data
  rw [DenseFirstPopulation.message,DenseQuerySender.received,batch,fold,outside,DenseQuerySender.physical_eq,
    data,DenseQuerySender.data]

/-- On a fourth return a disagreement needs at least one concrete
input or payload difference. This implication has no converse. -/
theorem sampled_chain (space : 192 ≤ m+10) (sel : Selector)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (w : Returns (DenseBatchPosting.config jobs v e false H) H z) (r : Receipt) (bad : chaining jobs r) :
    r.session.batchSeed ≠ z.d ∨ r.session.foldSeed ≠ z.s ∨
    r.session.opening.outside ≠ List.ofFn z.b ∨
    DensePrefixRead.chunk r.words 9446 6 ≠ DensePrefixRead.chunk
      (publicOffer m jobs v e sel (retained jobs v e) H).value.words 9446 6 := by
  by_cases batch : r.session.batchSeed = z.d
  · right
    by_cases fold : r.session.foldSeed = z.s
    · right
      by_cases outside : r.session.opening.outside = List.ofFn z.b
      · right
        intro copied
        exact no_chain (sampled_sixth space sel top eight w r copied batch fold outside) bad
      · exact Or.inl outside
    · exact Or.inl fold
  · exact Or.inl batch

/-- For any ordinary table, compare the actual public fifth minimum
with the independently routed contest on that same table. -/
theorem issued_offer (space : 192 ≤ m+10) (sel : Selector)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e H).value = some pkt)
    (ys : Words) :
    Matches (publicOffer m jobs v e sel (retained jobs v e) H).value jobs
      (DenseSavedCall.source jobs v H) e
      (DenseBaseCall.transmitted (DenseIssuedRun.run jobs pol v e H).value ++ ys) := by
  obtain ⟨r,w,dig,win⟩ := DenseIssuedRun.necessary ok
  let b := DenseBatchPosting.config jobs v e false H
  let c := DenseSavedCall.spec jobs r
  have hdr : Header b H := ⟨rfl,DenseGkrPosted.lead_size jobs v H eight⟩
  have ret : Returns b H r := DenseRetainedPrior.returns win false
  obtain ⟨_,n,pair,minimum⟩ := actual_pair hdr ret space rfl sel
  have size : (output b H r).2.words.size = 8 :=
    GkrReads.chain_size r.b (DenseBatchPosting.value b r)
  have cfg : DenseParallelFifth.spec (output b H r).2 = c := by
    rw [DenseParallelFifth.spec,DenseBatchPosting.normalized _ size]
    rfl
  rw [cfg] at minimum
  have cmp := DenseRetainedPrior.contest_minimum (c := c)
    (show 16 < 21 by decide) (show 21 ≤ 32 by decide) win.query
  have best : n = w := DenseMinimum.unique minimum cmp
  rw [best] at pair
  obtain ⟨len,data,_,wire,long⟩ := DenseRetainedPrior.wire win top eight false
  have form : (publicOffer m jobs v e sel (retained jobs v e) H).value =
      pairOffer jobs b.v e (some (projected b H r).words,w) :=
    (caller_pair m jobs v e sel H).trans (congrArg (pairOffer jobs b.v e) pair)
  rw [form,wire]
  refine ⟨rfl,rfl,rfl,?_⟩
  change (((projected b H r).words.take 9452) ++ DenseQuerySender.nonce w).take 9454 =
    ((((projected b H r).words ++ DenseQuerySender.nonce w) ++ data) ++ ys).take 9454
  rw [List.take_of_length_le len.le,List.take_of_length_le long.le,
    List.append_assoc _ data ys,List.take_left' long]

end Retained

section Alignment

open DenseJournal (Call)
open DenseVisitLabels (Offer)
open DenseFirstChronology (publicOffer)
open DenseFramePath (request)
open DenseLinks (block)

def blocksAgree (H : Oracle) (v : View) (e xs : Words) :=
  ∀ i < 32, block H (DenseFramePath.request v e xs) i = block concrete (DenseFramePath.request v e xs) i

def blockMiss (H : Oracle) (r : Receipt) :=
  ∃ i < 32, block H (DenseFramePath.request r.view r.external r.words) i ≠
    block concrete (DenseFramePath.request r.view r.external r.words) i

def offerFits (jobs : Masks.Jobs) (p : Call Offer) (t : Blocks.Table m) (r : Receipt) :=
  Matches (p (oracle t)).value jobs r.view r.external r.words

/-- Prioritize a different offer, then record a differing block of
this request. The terminal block is included. -/
def unlinked (jobs : Masks.Jobs) (p : Call Offer) (t : Blocks.Table m) (r : Receipt) :=
  ¬ offerFits jobs p t r ∨ (offerFits jobs p t r ∧ blockMiss (oracle t) r)

theorem alignment_iff (jobs : Masks.Jobs) (p : Call Offer) (t : Blocks.Table m) (r : Receipt) :
    aligned jobs p t r ↔ offerFits jobs p t r ∧
      blocksAgree (oracle t) r.view r.external r.words := by
  unfold aligned offerFits blocksAgree
  rw [DenseFrameFits.matches_iff r.verified,DenseFrameFits.iff_blocks]

theorem unlinked_iff (jobs : Masks.Jobs) (p : Call Offer) (t : Blocks.Table m) (r : Receipt) :
    unlinked jobs p t r ↔ ¬ aligned jobs p t r := by
  rw [alignment_iff]
  have miss : blockMiss (oracle t) r ↔ ¬ blocksAgree (oracle t) r.view r.external r.words := by
    constructor
    · rintro ⟨i,lt,ne⟩ agree
      exact ne (agree i lt)
    · intro different
      by_contra noMiss
      apply different
      intro i lt
      exact Classical.byContradiction fun ne => noMiss ⟨i,lt,ne⟩
  unfold unlinked
  rw [miss]
  by_cases fit : offerFits jobs p t r <;> simp [fit]

/-- If the registered generator really was run at the sampled oracle
on this view and tape, only the block comparison remains for alignment. -/
theorem issued_alignment (space : 192 ≤ m+10) (sel : Selector)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (t : Blocks.Table m) {pol : DenseContest.Policy} {pkt : DenseSqueeze.Packet}
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e (oracle t)).value = some pkt)
    (ys : Words) (r : Receipt) (view : r.view = DenseSavedCall.source jobs v (oracle t))
    (ext : r.external = e)
    (wire : r.words =
      DenseBaseCall.transmitted (DenseIssuedRun.run jobs pol v e (oracle t)).value ++ ys) :
    unlinked jobs (publicOffer m jobs v e sel (retained jobs v e)) t r ↔
      blockMiss (oracle t) r := by
  have fit : offerFits jobs (publicOffer m jobs v e sel (retained jobs v e)) t r := by
    rw [offerFits,view,ext,wire]
    exact issued_offer space sel top eight ok ys
  simp [unlinked,fit]

end Alignment


section Shipment

open DensePaths (Leaves node sibling Hit Saved History)
open DenseAscent (wrap advance pop)
open DenseSupply (levels branch)
open DenseGkr (Cursor)
open DenseWhir (Stack Query Context)
open DenseLeaf (put Cache)
open DenseBoundary (base)
open DenseShipment (assemble)

attribute [local irreducible] DenseWhir.digest DenseWhir.authenticate DenseAffineBase.leaves

/-- A generated branch passes the comparison, even when the next
sibling is cached. The current digest need not be supplied by a caller
as the digest of a correct child. -/
theorem sent_siblings {cap d : Words} {near : Option Nat} {f : Leaves} {n l i : Nat}
    {st : Saved} {q : DenseAscent.Result}
    (ok : DenseAscent.produce cap near (levels f n l i) l i d st = some q) (c : Cursor) :
    siblingOK f true near n l i (DenseAscent.source c q.words st) = true := by
  induction n generalizing c l i d st q with
  | zero => rfl
  | succ n ih =>
    rw [levels,DenseAscent.produce] at ok
    rw [siblingOK]
    cases save : DensePaths.defer true near l i with
    | true => rfl
    | false =>
      simp only [save,Bool.false_eq_true,↓reduceIte,guard,Bind.bind,
        Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,rest⟩ := ok
      simp only [Bool.false_eq_true,↓reduceIte]
      cases used : pop l i st with
      | true =>
        cases st with
        | nil => simp [pop] at used
        | cons top st =>
          obtain ⟨j,val⟩ := top
          simp only [used,↓reduceIte,Option.bind_eq_some_iff] at rest
          obtain ⟨_,same,next⟩ := rest
          split at same <;> try contradiction
          rename_i equal
          have eq := beq_iff_eq.mp equal
          subst val
          simp only [DenseAscent.stacked c q.words used,Bool.and_eq_true,decide_eq_true_eq]
          exact ⟨True.intro,ih next c⟩
      | false =>
        simp only [used,Bool.false_eq_true,↓reduceIte,Option.bind_eq_some_iff,pure] at rest
        obtain ⟨r,h,eq⟩ := rest
        cases eq
        simp only [DenseAscent.shipped c r.words (DensePaths.size f l (sibling i)) used,
          Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨True.intro,ih h (DenseAscent.advance c 8)⟩

theorem sent_leaf {ctx : Context} {q : Query} {f : Leaves} {near : Option Nat}
    {k : Cache} {r : DenseLeaf.Result} (round : ctx.r = base)
    (ok : DenseLeaf.produce ctx.cap q.tree near (branch f q) k = some r)
    (c : Cursor) (u : Stack) :
    hitOK f ctx ⟨q,put (wrap c r.words) k,near,(branch f q).data,u⟩ = true := by
  simp only [hitOK,round,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨rfl,?_⟩
  simp only [DenseLeaf.produce,Bind.bind,pure,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,size,_,_,_,_,more⟩ := ok
  split at size <;> try contradiction
  rename_i valid
  simp only [DenseGkr.fields,Bool.and_eq_true,beq_iff_eq] at valid
  have len : (branch f q).data.length = 64 := valid.1.1
  split at more
  · rename_i dup
    exact Or.inl ⟨by decide,beq_iff_eq.mp dup⟩
  · right
    simp only [Option.bind_eq_some_iff] at more
    obtain ⟨a,eq,done⟩ := more
    cases done
    have skip := DenseAscent.skip c (branch f q).data a.words
    rw [len] at skip
    change siblingOK f true near 20 0 q.tree
      ⟨(wrap c ((branch f q).data ++ a.words)).skip 64,k.saved,none⟩ = true
    rw [skip]
    exact sent_siblings (f := f) eq (DenseAscent.advance c 64)

theorem sent_history {ctx : Context} {qs : List Query} {k : Cache} {xs : Words}
    {f : Leaves} (round : ctx.r = base)
    (ok : assemble ctx.cap qs (qs.map (branch f)) k = some xs) (c : Cursor) :
    ∃ trace, History ctx qs (put (wrap c xs) k) (DenseShipment.target c xs) trace ∧
      trace.all (hitOK f ctx) = true := by
  induction qs generalizing k xs c with
  | nil =>
    obtain ⟨trace,run,rows⟩ := DenseManifest.source round ok c
    refine ⟨trace,run,?_⟩
    cases trace with
    | nil => rfl
    | cons x xs => simp [DenseManifest.rows] at rows
  | cons q qs ih =>
    simp only [List.map_cons,assemble,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨r,one,ys,rest,h⟩ := ok
    cases h
    obtain ⟨trace,history,good⟩ := ih rest (DenseAscent.advance c r.words.length)
    have first := DenseShipment.cons (q := q) (qs := qs) one c ys
    rw [← round] at first
    have cut : DenseShipment.target c (r.words ++ ys) =
        DenseShipment.target (DenseAscent.advance c r.words.length) ys := by
      simp only [DenseShipment.target,DenseAscent.advance,List.length_append,Nat.add_assoc]
    rw [cut]
    refine ⟨_,.cons first history,?_⟩
    rw [List.all_cons,Bool.and_eq_true]
    refine ⟨?_,good⟩
    have join : wrap c (r.words ++ ys) = wrap (wrap c ys) r.words := by
      simp only [wrap,List.append_assoc]
    rw [join]
    exact sent_leaf round one (wrap c ys) _

/-- The actual history is unique even when tree indices or bytes
repeat. Nothing is inferred from collision resistance. -/
theorem clean_history {ctx : Context} {qs : List Query} {k : Cache} {xs : Words}
    {f : Leaves} {u : Stack} {hs : List Hit} (round : ctx.r = base)
    (ok : assemble ctx.cap qs (qs.map (branch f)) k = some xs)
    (c : Cursor) (run : History ctx qs (put (wrap c xs) k) u hs) :
    hs.all (hitOK f ctx) = true := by
  obtain ⟨trace,history,good⟩ := sent_history round ok c
  rw [(DensePaths.unique run history).2]
  exact good

def pathTest (jobs : Masks.Jobs) (s : Session) :=
  s.opening.hits.all (hitOK (DenseAffineBase.leaves jobs)
    (DenseBaseError.ctx s.next (gamma s.foldSeed) s.opening))

theorem shipped_paths {pol : DenseContest.Policy} {pkt : DenseSqueeze.Packet}
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (issued : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value = some pkt)
    (ys : Words)
    (read : Verified (DenseFifthDelivery.baseView jobs v) e ref
      (DenseKeptWire.wire jobs pol v e ++ ys) calls reads actions y s) :
    pathTest jobs s = true := by
  obtain ⟨r,w,u,data,z,_,h⟩ := DenseNextCommit.delivery top eight issued
  have eq := (DenseNextCommit.transfer top eight h read).2.2.1
  have raw : s.opening.raw = (DenseSqueeze.packet concrete w u).raw :=
    congrArg DenseNextCommit.Returned.raw eq
  have cut : DenseWireShift.cut base s.opening = data :=
    congrArg DenseNextCommit.Returned.payload eq
  have cap : (DenseEarlyPoly.old jobs
      (DenseBaseComplete.view (DenseSerialFFT.columns jobs) v) e r).cap =
      s.next.cap := (DenseReceived.fields read).2.2.1.symm
  have ship := DenseKeptShipment.shipped top eight h.success h.payload
  dsimp only [DenseSqueeze.Packet.order] at ship
  rw [cap,← raw] at ship
  let c := {s.opening.y.c with tape := s.post.s.c.tape}
  have bytes := (DenseWireShift.bytes (DenseWireShift.base read.receipt)).2.1
  rw [cut] at bytes
  have wrapEq : wrap c data = s.opening.y.c := by
    simp only [wrap,c,← bytes,← (DenseWireShift.cursor read.receipt.fresh).1]
  refine clean_history (ctx := DenseBaseError.ctx s.next (gamma s.foldSeed) s.opening)
    (u := s.opening.last.stack) (hs := s.opening.hits) rfl ship c ?_
  rw [wrapEq]
  exact read.receipt.history

end Shipment


section Execution

open DenseSavedCall (source)
open DenseFirstChronology (publicOffer)
open DensePhysicalPrefix (Arbiter authorize)
open DenseFifthDelivery (baseView)
open DenseKeptWire (wire)
open DenseQuerySender (full send physical frame)

variable {pol : DenseContest.Policy} {pkt : DenseSqueeze.Packet}

/-- The header is sent even on a stopped execution. -/
theorem sent_statement (jobs : Masks.Jobs) (pol : DenseContest.Policy) (v : View) (e : Words)
    (H : Oracle) (eight : v.tops.length = 8) :
    let t := DenseSavedCall.source jobs v H
    (DenseGkrPosted.wire jobs pol v e H).take 136 = t.tops ++ t.init := by
  intro t
  have len : (t.tops ++ t.init).length = 136 := by
    have h := DenseGkrPosted.lead_size jobs v H eight
    change ((t.tops ++ t.init) ++ [0,0]).length = 138 at h
    rw [List.length_append] at h
    change (t.tops ++ t.init).length + 2 = 138 at h
    omega
  have cut (ys : Words) : (DenseCausal.lead t ++ ys).take 136 = t.tops ++ t.init := by
    rw [DenseCausal.lead,List.append_assoc,List.take_left' len]
  obtain ⟨_,eq⟩ := DenseGkrPosted.through_wire jobs pol v e H
  rw [eq]
  simp only [DenseGkrPosted.generated,DenseGkrPosted.build,DenseGkrPosted.script,
    DenseGkrPosted.start,DenseGkrPosted.result,DenseStages.Output.prepend,
    List.nil_append,List.append_assoc]
  exact cut _

theorem received_cap (r : Receipt) : (r.words.take 136).drop 8 = r.view.init := by
  have eight := (DenseGkrPosted.front_room r.verified.front).1
  rw [statement r.verified,← eight,List.drop_left]

theorem cap_from_wire (jobs : Masks.Jobs) (pol : DenseContest.Policy) (v : View) (e : Words)
    (eight : v.tops.length = 8) (r : Receipt) :
    capOK jobs r = true ↔ (r.words.take 136).drop 8 =
      ((DenseGkrPosted.wire jobs pol v e concrete).take 136).drop 8 := by
  have n : (DenseSavedCall.source jobs v concrete).tops.length = 8 := eight
  rw [cap_iff,received_cap,sent_statement jobs pol v e concrete eight,List.drop_left' n]
  have eq : (DenseSavedCall.source jobs v concrete).init = DenseBaseError.capOf jobs :=
    DenseBaseComplete.initial (DenseSerialFFT.columns jobs) v
  rw [eq]

def receiptOf (h : Verified v e ref tape calls reads actions y s) : Receipt :=
  ⟨v,e,ref,tape,calls,reads,actions,y,s,h⟩

/-- Same generated tape, arbitrary subsequent suffix and independently
supplied auxiliary streams. The first three exceptions are false as
predicates. The no-clearing conclusion is separate from the label. -/
theorem generated (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value = some pkt)
    (ys : Words)
    (read : Verified (baseView jobs v) e ref (wire jobs pol v e ++ ys)
      calls reads actions y s) :
    let r := receiptOf read
    sixthOK jobs r = true ∧ capOK jobs r = true ∧ pathsOK jobs r = true ∧
    ¬ chaining jobs r ∧ ¬ differentCap jobs r ∧ ¬ authentication jobs r ∧
    ¬ clears s jobs := by
  intro r
  have six : sixthOK jobs r = true :=
    (sixth_iff jobs r).mpr ((DenseFifthDelivery.readback top eight ok ys read).2.1 [])
  have same : r.view.init = DenseBaseError.capOf jobs :=
    DenseBaseComplete.initial (DenseSerialFFT.columns jobs) v
  have paths : pathsOK jobs r = true := shipped_paths top eight ok ys read
  obtain ⟨_,_,_,_,_,_,d⟩ := DenseNextCommit.delivery top eight ok
  have loss := (DenseNextCommit.no_loss top eight d read).2.2.2.2.2
  exact ⟨six,(cap_iff jobs r).mpr same,paths,no_chain six,fun ne => ne same,no_auth paths,loss⟩

/-- Recover the actual public caller's prefix from the physical run.
Authorization is needed only to identify the retained emission. -/
theorem physical_run (arb : Arbiter) (space : 192 ≤ m+10)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value = some pkt)
    (ys : Words)
    (read : Verified (baseView jobs v) e ref (wire jobs pol v e ++ ys)
      calls reads actions y s)
    (plan : DenseWorkers.inputs y.s st ev = some js)
    {os : List Observation} {endState : DenseWorkers.State} {count : Nat}
    (steps : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some endState)
    (done : DenseWorkers.done endState count = true) :
    let sel := DensePhysicalPrefix.pick arb
    let r := receiptOf read
    let o := (publicOffer m jobs v e sel (retained jobs v e) concrete).value
    Matches o jobs r.view r.external r.words ∧
    (actions.drop 17112).take 17 =
      DenseQuerySender.frame ((full js)[3]?.getD []) (send (physical (jobs 6)) [] (full js)) ∧
    ¬ chaining jobs r ∧ ¬ differentCap jobs r ∧ ¬ authentication jobs r ∧ ¬ clears s jobs ∧
    (authorize arb js os = true →
      ∃ t w d msg, pkt = DenseSqueeze.packet concrete w d ∧
        DenseRetainedPrior.Emitted m DenseBatchPosting.budget jobs pol v e false sel t w d msg) := by
  intro sel r o
  have matchOffer : Matches o jobs r.view r.external r.words := issued_offer space sel top eight ok ys
  obtain ⟨six,_,_,nc,nd,na,loss⟩ := generated top eight ok ys read
  refine ⟨matchOffer,(worker_iff jobs r plan).mp six,nc,nd,na,loss,?_⟩
  intro yes
  obtain ⟨z,f,keys,j,ops,_,_,delivery,_⟩ :=
    DensePhysicalPrefix.registered arb m top eight space ok ys read plan steps done yes
  obtain ⟨res,w,d,win,eq⟩ := DenseIssuedRun.iff_issued.mp ok
  obtain ⟨msg,emitted,_⟩ := DenseRetainedPrior.physical space top eight win delivery
  exact ⟨_,w,d,msg,eq,emitted⟩

end Execution


section Independent

open DenseJournal (Call)
open DenseVisitLabels (Offer)
open DenseFirstPopulation (message)
open DensePrefixRead (chunk)

/-- A comparison against the retained computation may fail. This
records its actual inputs and first four returns, without choosing a
fifth schedule or constraining any later words. -/
def fromFour (jobs : Masks.Jobs) (r : Receipt) :=
  ∃ b : Setup, ∃ z : DenseBatchPosting.Receipt,
    b.job = jobs 6 ∧ Masks.TopOK b.v.tops = true ∧ (DenseCausal.lead b.v).length = 138 ∧
    Returns b concrete z ∧ r.view = b.v ∧ r.external = b.e ∧
    r.words.take 9452 = (DenseRetainedPrior.projected b concrete z).words

theorem fromFour_excludes {r : Receipt} (same : fromFour jobs r) :
    ¬ clears r.session jobs := by
  obtain ⟨b,z,job,top,wide,w,view,ext,words⟩ := same
  have read := r.verified
  rw [view,ext] at read
  exact (four_returns job top wide w words read).2.2

/-- Every clearing event, including those with no assigned source, has
these restrictions. A failed comparison by itself is never a debit. -/
def survives (jobs : Masks.Jobs) (r : Receipt) :=
  proposalOK jobs r ≠ true ∧ ¬ fromFour jobs r ∧
    (sixthOK jobs r = true →
      leafMismatch jobs r ∧ (capOK jobs r ≠ true ∨ failedPath jobs r))

theorem necessary {r : Receipt} (c : clears r.session jobs) : survives jobs r := by
  refine ⟨fun ok => proposal_excludes ok c,fun same => fromFour_excludes same c,?_⟩
  intro ok
  refine ⟨needs_leaf c ok,?_⟩
  rcases must_conflict c ok with ne | bad
  · exact Or.inl fun cap => ne ((cap_iff jobs r).mp cap)
  · exact Or.inr ((failed_iff jobs r).mp bad)

/-- Preserve the digest equality test. An unequal six-word frame alone
does not constitute a chain disagreement. -/
def chainFault (jobs : Masks.Jobs) (r : Receipt) :=
  let pred := predict jobs r.view r.external (r.words.take 9446)
  let posted := chunk r.words 9446 6
  let seed : Seed := ⟨r.session.opening.outside.toArray⟩
  sixthOK jobs r ≠ true ∧
    (Blake.hashes.chain seed pred).get = (Blake.hashes.chain seed posted).get

theorem chain_iff (jobs : Masks.Jobs) (r : Receipt) :
    chainFault jobs r ↔ chaining jobs r := by
  have len : (DenseFirstPopulation.message jobs r).length = 6 := List.length_ofFn
  have size := (DenseWhir.commit_words r.verified.receipt.value).2.1
  have mismatch : (sixthOK jobs r ≠ true) ↔ DenseFirstPopulation.message jobs r ≠ r.session.opening.data :=
    not_congr (sixth_iff jobs r)
  dsimp only [chainFault]
  rw [mismatch,← predicted,← (DensePrefixQuery.before r.verified).2.2.1]
  exact ⟨fun h => ⟨len,size,h⟩,fun h => h.2.2⟩

/-- Original priority on an independent submission. The last branch
is the only one eligible for the existing sampled charge. -/
def route (jobs : Masks.Jobs) (p : Call Offer) (t : Blocks.Table m) (r : Receipt) : Label :=
  if chainFault jobs r then .chain
  else if capOK jobs r ≠ true then .cap
  else if failedPath jobs r then .auth
  else if unlinked jobs p t r then .unmatched else .sample

theorem route_eq (jobs : Masks.Jobs) (p : Call Offer) (t : Blocks.Table m) (r : Receipt) :
    route jobs p t r = label jobs p t r := by
  have diff : (capOK jobs r ≠ true) ↔ differentCap jobs r :=
    not_congr (cap_iff jobs r)
  have last : (if unlinked jobs p t r then Label.unmatched else Label.sample) =
      (if aligned jobs p t r then Label.sample else Label.unmatched) := by
    by_cases fit : aligned jobs p t r <;> simp [unlinked_iff,fit]
  simp only [route,chain_iff,diff,← failed_iff,last,label]

theorem after_auth {p : Call Offer} {t : Blocks.Table m} {r : Receipt}
    (c : clears r.session jobs)
    (late : route jobs p t r = .unmatched ∨ route jobs p t r = .sample) :
    sixthOK jobs r ≠ true := by
  intro ok
  have left : ¬ chainFault jobs r := fun bad => bad.1 ok
  rcases ((necessary (r := r) c).2.2 ok).2 with diff | auth
  · rw [route,ite_eq_right left,ite_eq_left diff] at late
    rcases late with h | h <;> cases h
  · rw [route,ite_eq_right left,ite_eq_left auth] at late
    split at late <;> rcases late with h | h <;> cases h

/-- The independently registered proof supplies its own verified
receipt, complete action inventory and later-fold survey. The jobs
remain universally quantified and there is no generator-success premise. -/
theorem registered {owner : Words} {startMem eventMem : List NC4.Sparse.Byte}
    (ok : DenseWhir.registered owner e ref tape calls reads actions startMem eventMem st ev = true) :
    ∃ v y s, ∃ h : Verified v e ref tape calls reads actions y s,
      owner = image v ∧ Masks.TopOK v.tops = true ∧
      DenseWhir.matchEvents y.s st ev = true ∧
      (∃ es fs, Blocks.WorkQuantum.ConcreteActions.Complete v e reads actions y es fs) ∧
      ∀ jobs, DenseFoldSeries.Independent v e ref tape calls reads actions y s jobs ∧
        (clears s jobs → survives jobs (receiptOf h)) := by
  obtain ⟨v,mem,y,s,rs,es,img,top,_,_,_,h,finished,events,_⟩ :=
    DenseFoldSeries.registered ok
  refine ⟨v,y,s,h,img,top,events,
    Blocks.WorkQuantum.ConcreteActions.complete (DenseReceived.replay h) finished,?_⟩
  intro jobs
  exact ⟨DenseFoldSeries.independent h top jobs,fun c => necessary (r := receiptOf h) c⟩

end Independent


section Accounting

open DenseFirstCoverage (Programs Plan History declared pick onClear cost entries)
variable {U A : Type}

def missedSources (as : List Source) (sel : Selection m) :=
  onClear sel fun x a r => ¬ seen as x a ∧ survives a.jobs r

def byClass (as : List Source) (sel : Selection m) (l : Label) :=
  onClear sel fun x a r => seen as x a ∧ survives a.jobs r ∧
    route a.jobs (a.caller m) (sample x) r = l

def residual (as : List Source) (sel : Selection m) :=
  onClear sel fun x a r => seen as x a ∧ survives a.jobs r ∧
    route a.jobs (a.caller m) (sample x) r ≠ .sample

theorem missed_eq (as : List Source) (sel : Selection m) :
    missedSources as sel = unresolved as sel := by
  funext x
  apply propext
  constructor
  · rintro ⟨a,r,s,c,off,_⟩
    exact ⟨a,r,s,c,off⟩
  · rintro ⟨a,r,s,c,off⟩
    exact ⟨a,r,s,c,off,necessary (r := r) c⟩

theorem byClass_eq (as : List Source) (sel : Selection m) (l : Label) :
    byClass as sel l = classified as sel l := by
  funext x
  apply propext
  constructor
  · rintro ⟨a,r,s,c,rep,_,tag⟩
    rw [route_eq] at tag
    exact ⟨a,r,s,c,rep,tag⟩
  · rintro ⟨a,r,s,c,rep,tag⟩
    exact ⟨a,r,s,c,rep,necessary (r := r) c,
      (route_eq a.jobs (a.caller m) (sample x) r).trans tag⟩

theorem residual_eq (as : List Source) (sel : Selection m) :
    residual as sel = DenseFirstCoverage.remaining as sel := by
  funext x
  apply propext
  constructor
  · rintro ⟨a,r,s,c,rep,_,tag⟩
    rw [route_eq] at tag
    exact ⟨a,r,s,c,rep,tag⟩
  · rintro ⟨a,r,s,c,rep,tag⟩
    refine ⟨a,r,s,c,rep,necessary (r := r) c,?_⟩
    rw [route_eq]
    exact tag

theorem receipt_cases (as : List Source) (sel : Selection m) (x : Population m) :
    residual as sel x ↔ byClass as sel .chain x ∨ byClass as sel .cap x ∨
      byClass as sel .auth x ∨ byClass as sel .unmatched x := by
  simp only [residual_eq,byClass_eq]
  exact DenseFirstCoverage.receipt_cases as sel x

/-- For an actually selected receipt, no clearing label remains after
a passing proposal test or a same-run fourth prefix. This includes the
unassigned branch and does not change the selection on any other draw. -/
theorem selected_exclusion {sel : Selection m} {x : Population m} {a : Source} {r : Receipt}
    (atX : sel x = some (a,r)) (same : proposalOK a.jobs r = true ∨ fromFour a.jobs r) :
    ¬ clearing sel x := by
  rintro ⟨b,t,atY,c⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (atX.symm.trans atY))
  exact same.elim (fun ok => proposal_excludes ok c) (fun ok => fromFour_excludes ok c)

theorem selected_sixth (as : List Source) {sel : Selection m} {x : Population m}
    {a : Source} {r : Receipt} (atX : sel x = some (a,r)) (ok : sixthOK a.jobs r = true) :
    ¬ byClass as sel .chain x ∧ ¬ byClass as sel .unmatched x ∧
    ¬ byClass as sel .sample x ∧
    (clearing sel x → leafMismatch a.jobs r ∧
      (capOK a.jobs r ≠ true ∨ failedPath a.jobs r)) := by
  simp only [byClass,DenseFirstCoverage.onClear_some atX]
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨_,_,_,tag⟩
    have off : ¬ chainFault a.jobs r := fun bad => bad.1 ok
    rw [route,ite_eq_right off] at tag
    split at tag <;> try contradiction
    split at tag <;> try contradiction
    split at tag <;> contradiction
  · rintro ⟨c,_,_,tag⟩
    exact after_auth (r := r) (p := a.caller m) (t := sample x) c (Or.inl tag) ok
  · rintro ⟨c,_,_,tag⟩
    exact after_auth (r := r) (p := a.caller m) (t := sample x) c (Or.inr tag) ok
  · rintro ⟨b,t,atY,c⟩
    obtain ⟨ab,rt⟩ := Prod.mk.inj (Option.some.inj (atX.symm.trans atY))
    rw [← ab,← rt] at c
    exact (necessary (r := r) c).2.2 ok

theorem partition (as : List Source) (sel : Selection m) :
    chance (clearing sel) = chance (missedSources as sel) + chance (residual as sel) +
      chance (byClass as sel .sample) := by
  rw [missed_eq,residual_eq,byClass_eq]
  exact DenseFirstCoverage.partition as sel

/-- The original finite population and source list, with duplicates.
Only the old sample term receives a numerical bound. -/
theorem withLedger (g : Programs) (p : DenseFirstCoverage.Plan U) (h : DenseFirstCoverage.History m A) (space : 192 ≤ m+10) :
    let as := DenseFirstCoverage.declared g p
    let sel := DenseFirstCoverage.pick g h
    chance (clearing sel) ≤ chance (missedSources as sel) + chance (residual as sel) +
      DenseFirstCoverage.cost as := by
  intro as sel
  rw [missed_eq,residual_eq]
  exact DenseFirstCoverage.withLedger g p h space

theorem units209 (g : Programs) (p : DenseFirstCoverage.Plan U) (h : DenseFirstCoverage.History m A) (space : 192 ≤ m+10)
    (small : (DenseFirstCoverage.entries p).length ≤ 4095) :
    let as := DenseFirstCoverage.declared g p
    let sel := DenseFirstCoverage.pick g h
    chance (clearing sel) ≤ chance (missedSources as sel) + chance (residual as sel) +
      (DenseFirstJoint.units as.length : ℚ) / 2^209 := by
  intro as sel
  rw [missed_eq,residual_eq]
  exact DenseFirstCoverage.units209 g p h space small

open DenseFirstCoverage (Recipe Attempt execute submitted)

theorem retained_caller (g : Programs) (d : Recipe) (sender : d.fields.sender = none) (m : Nat) :
    (execute g d).caller m = DenseFirstChronology.publicOffer m d.fields.jobs d.fields.base
      d.fields.extra (g.schedule d.fields.scheduler)
        (retained d.fields.jobs d.fields.base d.fields.extra) := by
  simp only [Source.caller,execute,sender]

/-- A surviving unmatched case at an actual coded dispatch on the
same sampled generator wire identifies a different block. No result
about another sample, caller or job family is transported. -/
theorem dispatched_unmatched (as : List Source) (g : Programs) (h : DenseFirstCoverage.History m A)
    (x : Population m) {j : Nat} {a : Attempt A} {d : Recipe} {r : Receipt}
    (focus : (h x).focus = some j) (atJ : (h x).rows[j]? = some a)
    (work : a.work = some (.coded d)) (receipt : a.receipt = some r)
    (sender : d.fields.sender = none)
    (space : 192 ≤ m+10) (top : Masks.TopOK d.fields.base.tops = true)
    {pol : DenseContest.Policy} {pkt : DenseSqueeze.Packet}
    (issued : DenseAnswerCut.issued (DenseIssuedRun.run d.fields.jobs pol d.fields.base
      d.fields.extra (oracle (sample x))).value = some pkt)
    (ys : Words)
    (view : r.view = DenseSavedCall.source d.fields.jobs d.fields.base (oracle (sample x)))
    (ext : r.external = d.fields.extra)
    (wire : r.words = DenseBaseCall.transmitted (DenseIssuedRun.run d.fields.jobs pol
      d.fields.base d.fields.extra (oracle (sample x))).value ++ ys) :
    byClass as (DenseFirstCoverage.pick g h) .unmatched x → blockMiss (oracle (sample x)) r := by
  have chosen : DenseFirstCoverage.pick g h x = some (execute g d,r) :=
    (submitted g h x _ _).mpr ⟨j,a,.coded d,focus,atJ,work,receipt,rfl⟩
  rw [byClass,DenseFirstCoverage.onClear_some chosen]
  rintro ⟨_,_,_,tag⟩
  rw [retained_caller g d sender m] at tag
  apply (issued_alignment space (g.schedule d.fields.scheduler) top d.top (sample x)
    issued ys r view ext wire).mp
  unfold route at tag
  split at tag <;> try contradiction
  split at tag <;> try contradiction
  split at tag <;> try contradiction
  split at tag
  · rename_i miss
    exact miss
  · contradiction

/-- Every observed selection retains its own row index. In particular,
the concrete fourth-return exclusion acts before the source audit. -/
theorem dispatched_four (g : Programs) (h : DenseFirstCoverage.History m A) (x : Population m)
    {j : Nat} {a : Attempt A} {d : Recipe} {r : Receipt}
    (focus : (h x).focus = some j) (atJ : (h x).rows[j]? = some a)
    (work : a.work = some (.coded d)) (receipt : a.receipt = some r)
    (sender : d.fields.sender = none) (space : 192 ≤ m+10)
    (top : Masks.TopOK d.fields.base.tops = true) {z : DenseBatchPosting.Receipt}
    (returns : Returns (DenseBatchPosting.config d.fields.jobs d.fields.base
      d.fields.extra false concrete) concrete z)
    (view : r.view = DenseSavedCall.source d.fields.jobs d.fields.base concrete)
    (ext : r.external = d.fields.extra)
    (copied : r.words.take 9452 = ((execute g d).caller m concrete).value.words.take 9452) :
    ¬ clearing (DenseFirstCoverage.pick g h) x := by
  have chosen : DenseFirstCoverage.pick g h x = some (execute g d,r) :=
    (submitted g h x _ _).mpr ⟨j,a,.coded d,focus,atJ,work,receipt,rfl⟩
  rw [retained_caller g d sender m] at copied
  have words := copied.trans
    (offered_prefix space (g.schedule d.fields.scheduler) top d.top returns).2.2.2
  apply selected_exclusion chosen
  right
  exact ⟨DenseBatchPosting.config d.fields.jobs d.fields.base d.fields.extra false concrete,
    z,rfl,top,DenseGkrPosted.lead_size d.fields.jobs d.fields.base concrete d.top,
    returns,view,ext,words⟩

end Accounting

#print axioms actionWords
#print axioms advanceCut
#print axioms gkr_cut
#print axioms work_cut
#print axioms fold_cut
#print axioms action_cuts
#print axioms frames
#print axioms proposal
#print axioms proposalOK
#print axioms proposal_iff
#print axioms no_clear
#print axioms proposal_excludes
#print axioms predict
#print axioms predicted
#print axioms sixthOK
#print axioms sixth_iff
#print axioms worker_iff
#print axioms no_chain
#print axioms leafMismatch
#print axioms needs_leaf
#print axioms must_conflict
#print axioms statement
#print axioms capOK
#print axioms cap_iff
#print axioms siblingOK
#print axioms no_conflict
#print axioms hitOK
#print axioms hit_sound
#print axioms pathsOK
#print axioms no_auth
#print axioms failedPath
#print axioms failed_iff
#print axioms actual_pair
#print axioms offered_prefix
#print axioms four_returns
#print axioms retained_excludes
#print axioms sampled_sixth
#print axioms sampled_chain
#print axioms issued_offer
#print axioms blocksAgree
#print axioms blockMiss
#print axioms offerFits
#print axioms unlinked
#print axioms alignment_iff
#print axioms unlinked_iff
#print axioms issued_alignment
#print axioms sent_siblings
#print axioms sent_leaf
#print axioms sent_history
#print axioms clean_history
#print axioms pathTest
#print axioms shipped_paths
#print axioms sent_statement
#print axioms received_cap
#print axioms cap_from_wire
#print axioms receiptOf
#print axioms generated
#print axioms physical_run
#print axioms fromFour
#print axioms fromFour_excludes
#print axioms survives
#print axioms necessary
#print axioms chainFault
#print axioms chain_iff
#print axioms route
#print axioms route_eq
#print axioms after_auth
#print axioms registered
#print axioms missedSources
#print axioms byClass
#print axioms residual
#print axioms missed_eq
#print axioms byClass_eq
#print axioms residual_eq
#print axioms receipt_cases
#print axioms selected_exclusion
#print axioms selected_sixth
#print axioms partition
#print axioms withLedger
#print axioms units209
#print axioms retained_caller
#print axioms dispatched_unmatched
#print axioms dispatched_four

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseFirstAgreement
