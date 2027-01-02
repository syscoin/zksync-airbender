import NativeWorkAppDenseMixTrace

/-!
Locate the mixed prefix by the occurrence of a worker event. Only
the worker projection needs to be checked through its final report.
The mixed scheduler is compared on the prefix up to the join.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixCut
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation Op)
open DenseWorkers (Job State)
open DenseDispatch (Oracle concrete input)
open DenseControl (expose)
attribute [local irreducible] DenseWorkers.advance DenseWorkers.move DenseWorkers.done
attribute [local irreducible] DenseWorkers.inputs DenseControl.expose DenseControl.erase
open DenseJournal (Call Checked)
open DenseDomain (oracle)
open DensePrior (Log)
open DenseExposure (seen Cell)
open DenseCountReply (visit ask)
open DenseCharges (longKey)
open DenseEightKeys (keys)
open Finset
open scoped Classical
attribute [local irreducible] DenseExposure.seen DenseDomain.domain Fintype.card
attribute [local irreducible] DenseCountReply.ask DenseCountReply.visit DenseEightKeys.keys
open DenseVisitLabels (Offer)
open DenseVisitChain (pause)
open DenseLinks (path block)
open DenseWorkerSeven (prior)
attribute [local irreducible] DenseVisitChain.root DenseVisitChain.pause DenseVisitFresh.key
attribute [local irreducible] DenseLinks.path DenseLinks.reads DenseLinks.block
attribute [local irreducible] DenseWorkerSeven.prior DenseDriver.Fits
open DenseWorkerReturn (returns already)
attribute [local irreducible] DenseWorkerReturn.returns DenseWorkerReturn.already
open DenseWorkerBucket (addresses crossed volume)
open DenseVisitReceipt (compatible Matches)
attribute [local irreducible] DenseWorkerBucket.addresses DenseWorkerBucket.volume
attribute [local irreducible] DenseVisitReceipt.compatible DenseVisitReceipt.Matches
attribute [local irreducible] DenseVisitFresh.later DenseVisitFresh.success
open DenseWorkerCharge (losses residual)
open DenseDriver (Controller Result)
attribute [local irreducible] DenseDriver.drive DenseWorkerCharge.losses DenseWorkerCharge.residual

open DenseReceived (Verified Session)
open DenseWhir (Fold)
open DenseWorkerFront (Front)
open DenseBatch (gamma)
open DenseBaseError (capOf conflict)
open DenseControl (controls)
attribute [local irreducible] DenseWorkerOffer.propose DenseWorkerCall.work DenseWorkerCall.follow
attribute [local irreducible] DenseControl.controls DenseControl.bill DenseCharges.chosen
attribute [local irreducible] DenseKeptTransfer.clears DenseDomain.restrict
attribute [local irreducible] DenseFramePath.request DensePrefixQuery.querySeed

open DenseDriver (Cursor Signal Choice)
open DenseWorkers (Holds)
attribute [local irreducible] DenseDriver.run DenseControl.view DenseDriver.next
attribute [local irreducible] DenseControl.report DenseDriver.prepend

open DenseJournal (nextCall fixed)
attribute [local irreducible] DenseSegment.step DenseJournal.nextCall DenseJournal.fixed
attribute [local irreducible] DenseJournal.read

open DenseMix (Notice Instruction Frame Policy)
attribute [local irreducible] DenseMix.advance DenseMix.run DenseMix.boot

open DenseMix (atJoin proceed)
attribute [local irreducible] DenseMix.atJoin DenseMix.proceed

open DenseMixTrace (Row nonwork posted)
attribute [local irreducible] DenseMixTrace.posted DenseMixTrace.bill DenseMixTrace.events

local notation "dec6" => Host.Tower.decode

variable {js : List Job} {os ys : List Observation} {xs : List DenseMixTrace.Row}
variable {s u : DenseWorkers.State} {j : Job} {o : Observation}

theorem split_at (eq : xs.flatMap DenseMixTrace.events = os ++ o::ys) :
    ∃ pre post, xs = pre ++ .worker o :: post ∧ pre.flatMap DenseMixTrace.events = os := by
  induction xs generalizing os with
  | nil => simp at eq
  | cons x xs ih =>
    cases x with
    | regular k =>
      simp only [List.flatMap_cons,DenseMixTrace.events,List.nil_append] at eq
      obtain ⟨pre,post,rfl,left⟩ := ih eq
      exact ⟨.regular k :: pre,post,rfl,by simpa only [List.flatMap_cons,DenseMixTrace.events,List.nil_append] using left⟩
    | worker b =>
      simp only [List.flatMap_cons,DenseMixTrace.events,List.cons_append,List.nil_append] at eq
      cases os with
      | nil =>
        cases (List.cons.inj eq).1
        exact ⟨[],xs,rfl,rfl⟩
      | cons c os =>
        rw [List.cons_append] at eq
        obtain ⟨rfl,right⟩ := List.cons.inj eq
        obtain ⟨pre,post,rfl,left⟩ := ih right
        refine ⟨.worker b :: pre,post,rfl,?_⟩
        simp only [List.flatMap_cons,DenseMixTrace.events,List.cons_append,List.nil_append,left]

theorem locate (cut : Front js os j)
    (eq : xs.flatMap DenseMixTrace.events = os ++ ys) :
    ∃ pre post, xs = pre ++ post ∧ pre.flatMap DenseMixTrace.events = os ∧
      DenseMixTrace.ends pre := by
  obtain ⟨earlier,last⟩ := cut.last
  rw [last,List.append_assoc,List.cons_append,List.nil_append] at eq
  obtain ⟨p,q,rfl,h⟩ := split_at eq
  refine ⟨p ++ [.worker (.event 8)],q,by simp,?_,DenseMixTrace.final_event _ _⟩
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,DenseMixTrace.events,
    List.append_nil,h,last]

theorem eighth (run : DenseWorkers.advance s (.event 8) = some u) :
    u.status = .waitDigest ∧ u.sid = 4 := by
  unfold DenseWorkers.advance at run
  split at run <;> try contradiction
  cases phase : s.status <;> rw [phase] at run <;> try contradiction
  · simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at run
    obtain ⟨_,pass,res⟩ := run
    split at pass <;> try contradiction
    rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have hh := h.1
    cases res
    exact ⟨rfl,show s.sid = 4 by omega⟩
  · simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at run
    obtain ⟨_,pass,_⟩ := run
    split at pass <;> try contradiction
    rename_i h
    have := beq_iff_eq.mp h
    omega

theorem state (cut : Front js os j)
    (run : os.foldlM DenseWorkers.advance ({rest := js} : DenseWorkers.State) = some u) :
    u.status = .waitDigest ∧ u.sid = 4 ∧
      DenseControl.view u = ⟨os.length,4,.verify (DenseControl.report j)⟩ := by
  have stats := DenseWorkers.run run
  have time : u.tick = os.length := by simpa only [Nat.zero_add] using stats.tick
  obtain ⟨before,last⟩ := cut.last
  rw [last,List.foldlM_append] at run
  simp only [Bind.bind,Option.bind_eq_some_iff,List.foldlM_cons,List.foldlM_nil] at run
  obtain ⟨_,_,_,one,eq⟩ := run
  cases eq
  obtain ⟨wait,sid⟩ := eighth one
  have rest : u.rest = js.drop u.sid := stats.jobs js rfl
  have head : u.rest[0]? = some j := by rw [rest,sid,List.getElem?_drop,Nat.add_zero,cut.pos]
  cases h : u.rest with
  | nil => rw [h] at head; contradiction
  | cons a tail =>
    rw [h] at head
    have hj : a = j := Option.some.inj head
    exact ⟨wait,sid,by simp only [DenseControl.view,h,wait,hj,time,sid]⟩


structure Fifth (js : List Job) (pre : List DenseMixTrace.Row) (j : Job) : Prop where
  front : Front js (pre.flatMap DenseMixTrace.events) j
  last : DenseMixTrace.ends pre
  good : ∀ y ∈ js, DenseControl.Authorized y
  prefixRun : ∃ q, (pre.flatMap DenseMixTrace.events).foldlM DenseWorkers.advance
    ({rest := js} : DenseWorkers.State) = some q

theorem extract {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (steps : (xs.flatMap DenseMixTrace.events).foldlM DenseWorkers.advance
      ({rest := js} : DenseWorkers.State) = some u) (done : DenseWorkers.done u n = true) :
    ∃ pre post j, xs = pre ++ post ∧ Fifth js pre j ∧
      ∃ ys, post.flatMap DenseMixTrace.events = .digest 8 j.digest :: .event 9 :: ys := by
  obtain ⟨os,j,ys,seq,front⟩ := DenseWorkerFront.extract plan steps done
  obtain ⟨pre,post,split,proj,last⟩ := locate front seq
  have valid := DenseControl.admitted plan steps done
  rw [split,List.flatMap_append] at steps seq
  rw [← proj] at seq
  have later := List.append_cancel_left seq
  simp only [List.foldlM_append,Bind.bind,Option.bind_eq_some_iff] at steps
  obtain ⟨q,run,_⟩ := steps
  exact ⟨pre,post,j,split,⟨by rw [proj]; exact front,last,valid,q,run⟩,ys,later⟩

theorem align {m : Nat} {p : Policy m} (cut : Fifth js xs j)
    (ok : posted p js xs DenseMix.boot) {n : Nat} (cap : xs.length ≤ n) :
    let y := DenseMix.run p n DenseMix.boot concrete
    y.value.cursor = ⟨(xs.flatMap DenseMixTrace.events).length,4,.verify (DenseControl.report j)⟩ ∧
    y.value.live = true ∧ y.value.records = xs.flatMap DenseMixTrace.events ∧
    y.value.other = xs.flatMap nonwork ∧ y.log = xs.flatMap (DenseMixTrace.bill js) := by
  obtain ⟨q,run⟩ := cut.prefixRun
  obtain ⟨wait,sid,view⟩ := state cut.front run
  have join : atJoin (DenseControl.view q) = true := by rw [view,atJoin]; rfl
  have init : DenseMix.boot.cursor = DenseControl.view ({rest := js} : DenseWorkers.State) := by
    rw [DenseMix.boot,DenseControl.view]; rfl
  have live : DenseMix.boot.live = true := by rw [DenseMix.boot]
  obtain ⟨a,b,c,d,e⟩ := DenseMixTrace.bridge cut.good (by rfl) init live run wait sid join
    cut.last ok n cap
  simp only [show DenseMix.boot.records = [] by rw [DenseMix.boot],
    show DenseMix.boot.other = [] by rw [DenseMix.boot],List.nil_append] at c d
  exact ⟨a.trans view,b,c,d,e⟩

#print axioms split_at
#print axioms locate
#print axioms eighth
#print axioms state
#print axioms extract
#print axioms align

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixCut
