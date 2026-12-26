import PublicationScope
import JointCurve

/-! SYSCOIN. A finite classical accounting result for the fixed release
reader and one coherent history-selected publication. A failed bounded
guest-execution claim, an unavailable opening and a disagreement with a
sampled hash response are different statements. Unpriced cases retain
their full mass. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
noncomputable section
namespace V33.NativeRoute.Release.Events
open NativeChain NativeChain.Boundary
open RetainedEpilogue.Unified.Statement (fixed CompleteSlice)
open V33.Guest (regs keccak key outputStatement queryBytes)
open V33.Guest.Exit (Job ValidExecution)
open Finset NativeSampler.Joint
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit Pinned.digest keccak

/-- Observations can depend on the table. No oracle, output receipt,
outer reader, callbacks, root selector or admitted child are provided. -/
structure Observation where
  state : History.State
  archive : List History.Carrier
  db : Index
  ctx : Context
  job : Job

variable {extra cap : Nat} {bits budget : Nat} {env : History.Policy}
  {app text : ByteArray}

def Failure (bits : Nat) (env : History.Policy) (app text : ByteArray) (budget : Nat)
    (o : Observation) : Prop :=
  History.Trace (policy bits env) o.state o.archive ∧
  History.Persisted o.state o.db ∧
  verify keccak o.db (prior o.ctx) o.ctx.active key [uint (outputStatement o.job.batch)] [] ∧
  ¬ ValidExecution app text budget o.job.batch

variable (space : 54 ≤ extra) (room : 64 ≤ cap)
  (choose : Selection extra (Domain cap)) (ask : Strategy256 extra (Domain cap)) (q : Nat)

def openCase (bits : Nat) (env : History.Policy) (app : ByteArray) (budget : Nat)
    (f : Oracle extra cap) (o : Observation) : Prop :=
  (∀ k, used choose f k → k ∉ Ledger.QueryOracle.seen ask f q []) ∧
  ∃ h bs tr, Published bits env o.db o.ctx o.job.batch h bs tr ∧
    (keccakGap ask q f room tr.answer o.job.batch ∨
      (tr.answer.digest = regs key ∧ tr.answer.statement = regs (outputStatement o.job.batch) ∧
       copyOut (raw tr.answer) = queryBytes o.job.batch ∧
       ∀ (K : Type) (audit : Settlement.Local) (p : Projection K)
         (select : CompleteSlice → Option K),
         sliceGap space ask q f audit p select app budget o.job bs tr))

/-- Fix the publication once, before considering any inner audit. Either
the common first-use union is hit, or an identified gap remains on this
same wire, including when neither colliding pair was supplied. -/
theorem decompose (platform : 32 ≤ bits) (program : Execution.Program app text)
    (f : Oracle extra cap) {o : Observation}
    (fail : Failure bits env app text budget o) :
    f ∈ charged choose ask q ∨ openCase space room choose ask q bits env app budget f o := by
  by_cases paid : f ∈ charged choose ask q
  · exact .inl paid
  right
  have noCollision : f ∉ Ledger.QueryOracle.Joint.firstHits ask q localDup :=
    fun hit => paid (mem_union_right _ hit)
  obtain ⟨run,stored,ok,invalid⟩ := fail
  obtain ⟨h,bs,tr,pub⟩ := from_hit platform run stored ok
  refine ⟨fun _ issue seen => paid (covered_root choose ask q seen issue),h,bs,tr,pub,?_⟩
  rcases pub.binding with diff|⟨id,out,bytes⟩
  · exact .inl (keccak_gap ask q f room diff noCollision)
  refine .inr ⟨id,out,bytes,?_⟩
  intro K audit p select
  have src := pub.parsed
  rw [← audit_irrelevant audit] at src
  have observed := Settlement.deriveRoot p select (v:=fixed) (app:=Pinned.app)
    (unr:=Pinned.unrolled) (bridge:=Pinned.bridge) (uni:=Pinned.unified)
    (j:=o.job) (budget:=budget) Pinned.registered program
    (RetainedEpilogue.FinalImage.to_checked src) id out
  exact scope_gap space ask q f pub observed invalid noCollision

variable (sample : Oracle extra cap → Observation)

def failures (bits : Nat) (env : History.Policy) (app text : ByteArray) (budget : Nat) :=
  univ.filter fun f => Failure bits env app text budget (sample f)

def residual (bits : Nat) (env : History.Policy) (app text : ByteArray) (budget : Nat) :=
  (failures sample bits env app text budget).filter fun f =>
    openCase space room choose ask q bits env app budget f (sample f)

private theorem by_price (platform : 32 ≤ bits) (program : Execution.Program app text)
    {cost : Nat} (priced : (charged choose ask q).card * 2^256 ≤
      Fintype.card (Oracle extra cap) * cost) :
    (failures sample bits env app text budget).card * 2^256 ≤
      Fintype.card (Oracle extra cap) * cost +
      (residual space room choose ask q sample bits env app text budget).card * 2^256 := by
  have sub : failures sample bits env app text budget ⊆ charged choose ask q ∪
      residual space room choose ask q sample bits env app text budget := by
    intro f h
    rcases decompose space room choose ask q platform program f (mem_filter.mp h).2 with paid|gap
    · exact mem_union_left _ paid
    exact mem_union_right _ (mem_filter.mpr ⟨h,gap⟩)
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_union_le _ _))).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add priced (Nat.le_refl _)

/-- The same query schedule covers both eligible primitive collision
events and the modeled lookup/memory tests. The 4095-component cap and
20 image occurrences are not substituted for the actual query budget. -/
theorem bound (platform : 32 ≤ bits) (program : Execution.Program app text)
    (b : Limits) (enough : 5*b.priorLinks + 10 ≤ Ledger.program * 2^46)
    (resources : ∀ f, Fits (offers choose ask q) ask q b f) :
    (failures sample bits env app text budget).card * 2^256 ≤
      Fintype.card (Oracle extra cap) * b.localPrice +
      (residual space room choose ask q sample bits env app text budget).card * 2^256 :=
  by_price space room choose ask q sample platform program
    (separate (offers choose ask q) ask q b enough resources)

/-- A schedule-dependent bound with no supplied width or price. Both
maxima range over all sampled tables, even on unsuccessful branches.
The entire unresolved mass on this experiment remains on the right. -/
theorem query_curve (platform : 32 ≤ bits) (program : Execution.Program app text) :
    let p := offers choose ask q
    (failures sample bits env app text budget).card * 2^256 ≤
      Fintype.card (Oracle extra cap) *
        Curve.envelope q (Curve.lookups p ask q) (Curve.memories p ask q) +
      (residual space room choose ask q sample bits env app text budget).card * 2^256 := by
  intro p
  exact by_price space room choose ask q sample platform program
    (Curve.priced p ask q (Curve.actual p ask q))

#print axioms decompose
#print axioms bound
#print axioms query_curve
end V33.NativeRoute.Release.Events
end
