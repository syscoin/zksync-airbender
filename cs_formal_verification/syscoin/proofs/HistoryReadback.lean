import NativeSubmissionCheck
import HistorySubmission

/-!
SYSCOIN. Use the same publication and decoded trace in every explanation
of an unpaid acceptance, even if the queried hash is missing. The weighted
and worst-case prices cover the same experiment. The residual can still
have full failure mass. Each failed table is counted once.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
noncomputable section
namespace V33.NativeRoute.Finalized.Submission.HistoryRun
open NativeChain NativeChain.Boundary RetainedEpilogue.Unified.Statement
open V33.Guest (regs key outputStatement queryBytes)
open Release Release.Events Finset NativeSampler NativeSampler.DrawLayout
open NativeSampler.Joint NativeSampler.Joint.Return Ledger.QueryOracle
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit Pinned.digest Guest.keccak
local instance : Nonempty DrawLayout.Digest :=
  Fintype.card_pos_iff.mp (by rw [Paired.digest_size]; exact Nat.two_pow_pos _)

variable {extra cap bits budget : Nat} {env : NativeRoute.History.Policy}
  {app text : ByteArray} (p : Run extra cap)
  (space : 54 ≤ extra) (room : 64 ≤ cap)

def outstanding (bits : Nat) (env : NativeRoute.History.Policy) (app : ByteArray)
    (budget : Nat) (f : Oracle extra cap) : Prop :=
  let o := returned p f
  (∀ i, used (Return.selected p) f i → i ∉ seen p.next f p.budget []) ∧
    ∃ h bs tr sl us bl r n k, Published bits env o.db o.ctx o.batch h bs tr ∧
      Replay tr sl us bl r n k ∧ Readback bs tr sl r n k ∧ Equations sl us bl ∧
      (keccakGap p.next p.budget f room tr.answer o.batch ∨
        (tr.answer.digest = regs key ∧ tr.answer.statement = regs (outputStatement o.batch) ∧
        copyOut (raw tr.answer) = queryBytes o.batch ∧
        ∀ (K : Type) (audit : Settlement.Local) (π : Projection K)
          (select : CompleteSlice → Option K),
          unresolved space p.next p.budget f audit π select app budget o.observe.job sl r n tr.answer))

theorem outstanding_iff (f : Oracle extra cap) :
    openCase space room (Return.selected p) p.next p.budget bits env app budget f
      (returned p f).observe ↔ outstanding p space room bits env app budget f := by
  constructor
  · rintro ⟨outside,h,bs,tr,pub,reason⟩
    obtain ⟨sl,us,bl,r,n,k,a⟩ := replay pub.parsed
    refine ⟨outside,h,bs,tr,sl,us,bl,r,n,k,pub,a,a.readback pub.parsed,a.equations,?_⟩
    rcases reason with gap|⟨keyEq,resultEq,bytes,all⟩
    · exact .inl gap
    exact .inr ⟨keyEq,resultEq,bytes,fun K audit π select =>
      (a.audit_iff.mp (all K audit π select)).2⟩
  · rintro ⟨outside,h,bs,tr,sl,us,bl,r,n,k,pub,a,source,_,reason⟩
    refine ⟨outside,h,bs,tr,pub,?_⟩
    rcases reason with gap|⟨keyEq,resultEq,bytes,all⟩
    · exact .inl gap
    exact .inr ⟨keyEq,resultEq,bytes,fun K audit π select =>
      a.audit_iff.mpr ⟨source,all K audit π select⟩⟩

def remainder (bits : Nat) (env : NativeRoute.History.Policy)
    (app text : ByteArray) (budget : Nat) :=
  (wrong (returned p) bits env app text budget).filter
    (outstanding p space room bits env app budget)

theorem remainder_eq :
    remainder p space room bits env app text budget =
      remaining p space room bits env app text budget := by
  ext f
  simp only [remainder,remaining,unpaid,mem_filter,outstanding_iff]

def unpaidOnly (bits : Nat) (env : NativeRoute.History.Policy)
    (app text : ByteArray) (budget : Nat) :=
  remainder p space room bits env app text budget \
    charged (Return.selected p) p.next p.budget

theorem difference (platform : 32 ≤ bits) (program : Execution.Program app text) :
    wrong (returned p) bits env app text budget \ charged (Return.selected p) p.next p.budget =
      unpaidOnly p space room bits env app text budget := by
  ext f
  rw [unpaidOnly,remainder,mem_sdiff,mem_sdiff,mem_filter]
  constructor
  · rintro ⟨bad,outside⟩
    have fail := ((exact_path _).mp (mem_filter.mp bad).2).2
    have why := decompose space room (Return.selected p) p.next p.budget platform program f fail
    exact ⟨⟨bad,(outstanding_iff p space room f).mp (why.resolve_left outside)⟩,outside⟩
  exact fun h => ⟨h.1.1,h.2⟩

/-- Split the actual failure count first. The price may still cover
additional tables which never return a failing submission. -/
theorem accounting (platform : 32 ≤ bits) (program : Execution.Program app text) :
    failed p bits env app text budget =
      (wrong (returned p) bits env app text budget ∩ charged (Return.selected p) p.next p.budget).card +
      (unpaidOnly p space room bits env app text budget).card := by
  rw [failed_eq,← difference p space room platform program,card_inter_add_card_sdiff]

theorem bound (platform : 32 ≤ bits) (program : Execution.Program app text) :
    failed p bits env app text budget * 2^256 ≤ p.total (charge p) +
      (unpaidOnly p space room bits env app text budget).card * 2^256 := by
  rw [accounting p space room platform program,Nat.add_mul]
  apply Nat.add_le_add_right
  exact (Nat.mul_le_mul_right _ (card_le_card inter_subset_right)).trans (averaged p)

theorem envelope (platform : 32 ≤ bits) (program : Execution.Program app text) :
    failed p bits env app text budget * 2^256 ≤
      Fintype.card (Oracle extra cap) * Curve.envelope p.budget (lookupWidth p) (memoryWidth p) +
      (unpaidOnly p space room bits env app text budget).card * 2^256 :=
  (bound p space room platform program).trans (Nat.add_le_add_right (within_curve p) _)

#print axioms outstanding_iff
#print axioms remainder_eq
#print axioms bound
#print axioms difference
#print axioms accounting
#print axioms envelope
end V33.NativeRoute.Finalized.Submission.HistoryRun
end
