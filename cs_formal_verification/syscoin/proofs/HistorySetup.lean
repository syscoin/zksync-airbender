import NativeBoundSetup
import NativeSetupCalls
import NativeSubmissionWeights
import HistoryReadback

/-!
SYSCOIN. Inspect the *unpriced part* of the same history experiment.
When the raw carrier identifier agrees, keep the two distinct Blake
comparisons with their actual input sizes. The layer subtotal applies
only to a completed projection of this exact occurrence. It is never
subtracted from the probability of an unaccounted execution.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
noncomputable section
namespace V33.NativeRoute.Finalized.Submission.HistoryRun
open NativeChain NativeChain.Boundary RetainedEpilogue RetainedEpilogue.Unified.Statement
open V33.Guest (regs key outputStatement queryBytes)
open V33.Pinned.Anchors Release Release.Events Finset
open NativeSampler NativeSampler.DrawLayout NativeSampler.Joint NativeSampler.Joint.Return
open Ledger.QueryOracle
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit Pinned.digest Guest.keccak
local instance : Nonempty DrawLayout.Digest :=
  Fintype.card_pos_iff.mp (by rw [Paired.digest_size]; exact Nat.two_pow_pos _)

variable {extra cap bits budget : Nat} {env : NativeRoute.History.Policy}
  {app text : ByteArray} (p : Run extra cap)
  (space : 134 ≤ extra) (room : 64 ≤ cap) (f : Oracle extra cap)

def setupStatus (sl : CompleteSlice) (us : List (Counted.Call Main))
    (bl : List (Counted.Call Totals)) (r : Nat) :=
  blakeGap (by omega : 54 ≤ extra) p.next p.budget f
    [Pinned.approved,candidate (r-1) sl.h sl.xs] ∨
  SetupCalls.Gap space p.next p.budget f sl.h ∨ SetupRead sl us bl

def layerCost (sl : CompleteSlice) (r n k u b : Nat) (out : Receipt) : Prop :=
  ∀ (K : Type) (audit : Settlement.Local) (π : Projection K) (node : K),
    Root.exactCharge (Settlement.release audit) π node Pinned.digest sl Pinned.approved r n out →
    let ls := Root.path π node Pinned.digest sl
    let price := NativeWeights.budget ls + NativeWeights.slack (r-1) ls
    price + terminalBonus u b ≤ NativeWeights.unpairedCap ∧
    (k+2 ≤ n → price ≤ NativeWeights.profileCap)

def diagnosis (bits : Nat) (env : History.Policy) (app : ByteArray) (budget : Nat) : Prop :=
    let o := returned p f
    ∃ h bs tr sl us bl r n k,
      Published bits env o.db o.ctx o.batch h bs tr ∧
      Replay tr sl us bl r n k ∧ Readback bs tr sl r n k ∧ Equations sl us bl ∧
      layerCost sl r n k us.length bl.length tr.answer ∧
      (keccakGap p.next p.budget f room tr.answer o.batch ∨
        (tr.answer.digest = regs key ∧ tr.answer.statement = regs (outputStatement o.batch) ∧
        copyOut (raw tr.answer) = queryBytes o.batch ∧ setupStatus p space f sl us bl r ∧
        ∀ (K : Type) (audit : Settlement.Local) (π : Projection K)
          (select : CompleteSlice → Option K),
          unresolved (by omega : 54 ≤ extra) p.next p.budget f audit π select
            app budget o.observe.job sl r n tr.answer))

theorem inspect (failure : f ∈ unpaidOnly p (by omega : 54 ≤ extra) room bits env app text budget) :
    diagnosis p space room f bits env app budget := by
  obtain ⟨rem,outside⟩ := mem_sdiff.mp failure
  have clean : f ∉ Ledger.QueryOracle.Joint.firstHits p.next p.budget localDup :=
    fun hit => outside (mem_union_right _ hit)
  obtain ⟨_,h,bs,tr,sl,us,bl,r,n,k,pub,a,read,eqs,why⟩ := (mem_filter.mp rem).2
  refine ⟨h,bs,tr,sl,us,bl,r,n,k,pub,a,read,eqs,?_,?_⟩
  · intro K audit π node chargedPath
    have bill := a.completed_price chargedPath
    exact ⟨bill.1,bill.2.2⟩
  rcases why with missed|⟨id,stmt,wire,inner⟩
  · exact .inl missed
  refine .inr ⟨id,stmt,wire,?_,inner⟩
  rcases a.matching_setup pub id with imageDiff|setupDiff|matched
  · apply Or.inl
    apply blake_gap _ _ _ _ (fun _ _ _ _ => False) _ clean
    exact ⟨by simp,candidate (r-1) sl.h sl.xs,by simp,Pinned.approved,by simp,imageDiff⟩
  · exact .inr (.inl (SetupCalls.exact_gap space _ _ _ a.calls.matched.headlen setupDiff clean))
  exact .inr (.inr matched)

/-- Limit the remainder to actual failing tables outside the priced
event. It can still be as large as the entire set of failing tables. -/
def identified (bits : Nat) (env : History.Policy) (app text : ByteArray) (budget : Nat) :=
  (wrong (returned p) bits env app text budget \
    charged (Return.selected p) p.next p.budget).filter
    (fun g => diagnosis p space room g bits env app budget)

theorem split (platform : 32 ≤ bits) (program : Execution.Program app text) :
    identified p space room bits env app text budget =
      unpaidOnly p (by omega : 54 ≤ extra) room bits env app text budget := by
  unfold identified
  rw [difference p (by omega) room platform program]
  exact filter_true_of_mem fun g paid => inspect p space room g paid

/-- One exact failure count with two bounds for the priced part.
The final summand cannot be dropped without a separate reduction. -/
theorem audit (platform : 32 ≤ bits) (program : Execution.Program app text) :
    let priced := wrong (returned p) bits env app text budget ∩
      charged (Return.selected p) p.next p.budget
    let gaps := identified p space room bits env app text budget
    failed p bits env app text budget = priced.card + gaps.card ∧
    failed p bits env app text budget * 2^256 ≤ p.total (charge p) + gaps.card * 2^256 ∧
    p.total (charge p) ≤ Fintype.card (Oracle extra cap) *
      Curve.envelope p.budget (lookupWidth p) (memoryWidth p) := by
  dsimp only
  rw [split p space room platform program]
  exact ⟨accounting p (by omega) room platform program,
    bound p (by omega) room platform program,within_curve p⟩

#print axioms inspect
#print axioms split
#print axioms audit
end V33.NativeRoute.Finalized.Submission.HistoryRun
end
