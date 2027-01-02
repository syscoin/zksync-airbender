import NativeWorkAppDenseMixStop

/-!
The log claims an input for ordinary reads, never the answer.
Worker packets come from the audit stream, including delayed results.
Only the erased command is compared with the policy. The next state
comes from the executed instruction, never the supplied packet.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixTrace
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

local notation "dec6" => Host.Tower.decode

inductive Row where
  | regular (k : Words)
  | worker (o : Observation)

def events : Row → List Observation
  | .regular _ => []
  | .worker o => [o]

def nonwork : Row → Log
  | .regular k => [.full k (concrete k)]
  | .worker _ => []

def bill (js : List Job) : Row → Log
  | .regular k => [.full k (concrete k)]
  | .worker o => DenseControl.bill js o

variable {m : Nat} {js : List Job} {p : Policy m} {xs : List Row}
variable {s u : DenseWorkers.State} {f : Frame} {r : Row}

def requests (js : List Job) : Instruction m → Row → Prop
  | .regular k _, .regular a => k = a
  | .worker cmd, .worker o => some cmd = DenseControl.erase (js.map input) o
  | _,_ => False

def posted (p : Policy m) (js : List Job) : List Row → Frame → Prop
  | [],_ => True
  | r::rs,f => requests js (p f.history) r ∧
      posted p js rs (DenseMix.advance f (p f.history) concrete).value

def ends : List Row → Prop
  | [] => True
  | r::rs => (r::rs).flatMap events ≠ [] ∧ ends rs

theorem final_event (xs : List Row) (o : Observation) : ends (xs ++ [.worker o]) := by
  induction xs with
  | nil => simp [ends,events]
  | cons r rs ih =>
    rw [List.cons_append,ends]
    refine ⟨?_,ih⟩
    simp only [List.flatMap_cons,List.flatMap_append,events,List.flatMap_nil,List.append_nil]
    simp

theorem single (good : ∀ y ∈ js, DenseControl.Authorized y)
    (held : Holds js s) (atState : f.cursor = DenseControl.view s) (live : f.live = true)
    {a : Instruction m} (issued : requests js a r)
    (run : (events r).foldlM DenseWorkers.advance s = some u) :
    let y := DenseMix.advance f a concrete
    y.value.cursor = DenseControl.view u ∧ y.value.live = true ∧
      y.value.records = f.records ++ events r ∧ y.value.other = f.other ++ nonwork r ∧
      y.log = bill js r := by
  cases a <;> cases r <;> simp only [requests] at issued
  · rename_i k _ v
    cases issued
    cases Option.some.inj run
    have lane : (DenseJournal.read k concrete).value.get = concrete k := DenseCascade.lanes ..
    simp only [DenseMix.advance,nextCall,DenseJournal.fixed,DenseMix.regular,lane,atState,live,
      events,nonwork,bill,List.append_nil,true_and]
    rw [DenseJournal.read]
  · rename_i cmd o
    simp only [events,List.foldlM_cons,List.foldlM_nil,Bind.bind,Option.bind_eq_some_iff] at run
    obtain ⟨v,one,eq⟩ := run
    cases eq
    obtain ⟨state,record,reads,reason⟩ := DenseSegment.actual good held one issued
    simp only [DenseMix.advance,nextCall,DenseJournal.fixed,DenseMix.worker,atState,state,record,
      reads,reason,events,nonwork,bill,decide_true,List.append_nil,and_self]


theorem bridge (good : ∀ y ∈ js, DenseControl.Authorized y)
    (held : Holds js s) (atState : f.cursor = DenseControl.view s) (live : f.live = true)
    (run : (xs.flatMap events).foldlM DenseWorkers.advance s = some u)
    (mode : u.status = .waitDigest) (id : u.sid = 4) (join : atJoin (DenseControl.view u) = true)
    (last : ends xs) (ok : posted p js xs f) (n : Nat) (cap : xs.length ≤ n) :
    let y := DenseMix.run p n f concrete
    y.value.cursor = DenseControl.view u ∧ y.value.live = true ∧
      y.value.records = f.records ++ xs.flatMap events ∧
      y.value.other = f.other ++ xs.flatMap nonwork ∧ y.log = xs.flatMap (bill js) := by
  induction xs generalizing s f n with
  | nil =>
    cases Option.some.inj run
    rw [DenseMixStop.stopped p n f (by rw [atState,join])]
    simp only [atState,live,List.flatMap_nil,List.append_nil,and_self]
  | cons r rs ih =>
    cases n with
    | zero => simp at cap
    | succ n =>
      obtain ⟨need,last⟩ := last
      obtain ⟨issued,ok⟩ := ok
      have go : proceed f = true := by
        rw [proceed,live,atState,DenseMixStop.before run need mode id]; rfl
      simp only [List.flatMap_cons,List.foldlM_append,Bind.bind,Option.bind_eq_some_iff] at run
      obtain ⟨v,one,tail⟩ := run
      obtain ⟨state,alive,record,other,reads⟩ := single good held atState live issued one
      obtain ⟨a,b,c,d,e⟩ := ih ((DenseWorkers.run one).jobs js held) state alive tail
        last ok n (Nat.le_of_succ_le_succ cap)
      simp only [DenseMix.run,go,↓reduceIte,nextCall,a,b,c,d,e,record,other,reads,
        List.flatMap_cons,List.append_assoc,and_self]

#print axioms final_event
#print axioms single
#print axioms bridge

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMixTrace
