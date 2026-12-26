import NativeFinalizedLink
import PublicationEvents

/-!
SYSCOIN. An observed acceptance starts at the modeled 5757 singleton
transaction, with the prior record and pending batch as inputs. The
reduction counts unsuccessful histories too. There is no assumption
that a preliminary RPC response persists at execution.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
noncomputable section
namespace V33.NativeRoute.Finalized
open NativeChain NativeChain.Boundary
open V33.Guest (regs outputStatement receiptId)
open V33.Guest.Exit (Job ValidExecution)
open Release.Events
open Finset NativeSampler.Joint
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit Pinned.digest Guest.keccak

structure Submission where
  state : History.State
  archive : List History.Carrier
  db : Index
  ctx : Context
  diamond : Address
  previous : Stored
  pending : Pending

namespace Submission

def batch (o : Submission) := guestBatch o.previous o.pending

def observe (o : Submission) : Observation :=
  let s := outputStatement o.batch
  ⟨o.state, o.archive, o.db, o.ctx,
    ⟨o.batch, List.ofFn s, List.ofFn (regs s) ++ List.ofFn blank, typed (receiptId o.batch)⟩⟩

theorem job_matches (o : Submission) : o.observe.job.matches := ⟨rfl,rfl,rfl⟩

def fails (bits : Nat) (env : History.Policy) (app text : ByteArray) (budget : Nat)
    (o : Submission) : Prop :=
  History.Trace (Release.policy bits env) o.state o.archive ∧
  History.Persisted o.state o.db ∧
  execution o.db o.ctx o.diamond o.previous o.pending = some true ∧
  ¬ ValidExecution app text budget o.batch

variable {extra cap bits budget : Nat} {env : History.Policy} {app text : ByteArray}

theorem exact_path (o : Submission) :
    fails bits env app text budget o ↔ eligible o.diamond o.previous o.pending ∧
      Failure bits env app text budget o.observe := by
  rw [fails, execution_iff]
  unfold Failure
  exact ⟨fun ⟨run,db,⟨yes,ok⟩,bad⟩ => ⟨yes,run,db,ok,bad⟩,
    fun ⟨yes,run,db,ok,bad⟩ => ⟨run,db,⟨yes,ok⟩,bad⟩⟩

variable (space : 54 ≤ extra) (room : 64 ≤ cap)
  (choose : Selection extra (Domain cap)) (ask : Strategy256 extra (Domain cap)) (q : Nat)
  (sample : Oracle extra cap → Submission)

def wrong (bits : Nat) (env : History.Policy) (app text : ByteArray) (budget : Nat) :=
  univ.filter fun f => fails bits env app text budget (sample f)

def unpaid (bits : Nat) (env : History.Policy) (app text : ByteArray) (budget : Nat) :=
  (wrong sample bits env app text budget).filter fun f =>
    openCase space room choose ask q bits env app budget f (sample f).observe

theorem curve (platform : 32 ≤ bits) (program : Execution.Program app text) :
    let p := offers choose ask q
    (wrong sample bits env app text budget).card * 2^256 ≤
      Fintype.card (Oracle extra cap) *
        Curve.envelope q (Curve.lookups p ask q) (Curve.memories p ask q) +
      (unpaid space room choose ask q sample bits env app text budget).card * 2^256 := by
  intro p
  have sub : wrong sample bits env app text budget ⊆ charged choose ask q ∪
      unpaid space room choose ask q sample bits env app text budget := by
    intro f h
    have fail := ((exact_path _).mp (mem_filter.mp h).2).2
    rcases decompose space room choose ask q platform program f fail with paid|gap
    · exact mem_union_left _ paid
    exact mem_union_right _ (mem_filter.mpr ⟨h,gap⟩)
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_union_le _ _))).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add (Curve.priced p ask q (Curve.actual p ask q)) (Nat.le_refl _)

#print axioms job_matches
#print axioms exact_path
#print axioms curve
end Submission
end V33.NativeRoute.Finalized
end
