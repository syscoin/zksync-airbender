import NativeWorkAppDenseSegment

/-!
Re-evaluate the policy after each chronological instruction. Only
public notices and ordinary replies are supplied to the policy.
Absolute worker time, pending tickets and observations stay private.
Stop at the fifth join independently of the fuel limit. Invalid
instructions also stop the stream and retain earlier reads.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMix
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

local notation "dec6" => Host.Tower.decode

inductive Notice
  | regular (k : Words) (answer : Seed)
  | worker (s : Signal)

inductive Instruction (m : Nat)
  | regular (k : Words) (len : k.length ≤ m+10)
  | worker (a : Choice)
  | stop

abbrev Policy (m : Nat) := List Notice → Instruction m

structure Frame where
  cursor : Cursor
  history : List Notice
  records : List Observation
  other : Log
  live : Bool

def boot : Frame := ⟨DenseDriver.boot,[],[],[],true⟩

def regular (s : Frame) (k : Words) (v : Seed) : Frame :=
  {s with history := .regular k v :: s.history, other := s.other ++ [.full k v.get]}

/-- The audit packet contains the result word. No scheduling decision
needs it. Completion exposes the ticket and the Boolean test only. -/
def publicSignal : Signal → Notice
  | .worker (.complete t _ pass) => .worker (.worker (.complete t 0 pass))
  | x => .worker x

theorem completion (t : Nat) (a b : Word) (pass : Bool) :
    publicSignal (.worker (.complete t a pass)) = publicSignal (.worker (.complete t b pass)) := rfl

def worker (s : Frame) (r : Result) : Frame :=
  ⟨r.state,r.signals.map publicSignal ++ s.history,s.records ++ r.records,
    s.other,decide (r.reason = .fuel)⟩

variable {m : Nat}

def advance (s : Frame) : Instruction m → Call Frame
  | .regular k _ => nextCall (DenseJournal.read k) fun v => DenseJournal.fixed (regular s k v)
  | .worker a => nextCall (DenseSegment.step s.cursor (some a)) fun r => DenseJournal.fixed (worker s r)
  | .stop => DenseJournal.fixed {s with live := false}

def atJoin (c : Cursor) : Bool :=
  match c.mode with
  | .verify _ => c.sid == 4
  | _ => false

def proceed (s : Frame) : Bool := s.live && !atJoin s.cursor

def run (policy : Policy m) : Nat → Frame → Call Frame
  | 0,s => DenseJournal.fixed s
  | n+1,s =>
    if proceed s then nextCall (advance s (policy s.history)) (run policy n)
    else DenseJournal.fixed s

theorem admitted (a : Instruction m) (s : Frame) : Checked m (advance s a) := by
  cases a with
  | regular _ len =>
    rw [advance]
    exact DenseJournal.compose (DenseJournal.ordinary len) fun _ => DenseJournal.constant _ _
  | worker _ =>
    rw [advance]
    exact DenseJournal.compose (DenseSegment.checked _ _) fun _ => DenseJournal.constant _ _
  | stop =>
    rw [advance]
    exact DenseJournal.constant _ _

theorem checked (policy : Policy m) (n : Nat) (s : Frame) :
    Checked m (run policy n s) := by
  induction n generalizing s with
  | zero =>
    rw [run]
    exact DenseJournal.constant _ _
  | succ n ih =>
    rw [run]
    split
    · exact DenseJournal.compose (admitted _ _) ih
    · exact DenseJournal.constant _ _

theorem stable (policy : Policy m) (n : Nat) (s : Frame) (H G : Oracle) :
    run policy n s G = run policy n s H ↔
      DenseExposure.Same H G (seen (run policy n s H).log) :=
  DenseJournal.agrees (checked policy n s) H G

#print axioms completion
#print axioms admitted
#print axioms checked
#print axioms stable

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMix
