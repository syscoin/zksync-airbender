import PinnedScope

/-!
SYSCOIN. Specialize the local path alternative from the wire model to
the pinned program and image hash. No honest-inner-proof premise is
added. A disagreement with the supplied table remains an explicit loss.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
namespace V33.Pinned.Calls
open RetainedEpilogue RetainedEpilogue.Root
open NativeChain NativeChain.Boundary
open NativeSampler.Joint
open Ledger.QueryOracle Ledger.QueryOracle.History
open NC4.Sidecar.Setup (Cache)
open scoped Classical
attribute [local irreducible] NativeSampler.limit Fintype.card V33.Pinned.digest

variable {extra : Nat} {D A B K : Type} [DecidableEq D] [Fintype D]
  (space : 54 ≤ extra) (ask : Strategy (Address extra D) NativeSampler.DrawLayout.Digest)
  (q : Nat) (f : Table extra D)
  {t : Cache} {g : ComponentChecks A B} {c : Checks}
  {wire carrier : NC4.Wire.Bytes} {keccak : Keccak}
  {tr : NC4.Sidecar.Receipt Receipt} {claim : Digest}

/-- Preserve the selected node, the successful terminal call and all
counter information. The only transformed alternative is the scoped
image collision, with all queried key and answer pairs explicit. -/
theorem from_wire (p : Projection K) (select : Slice A B → Option K)
    (source : checked t (terminal g (pinned c) V33.Pinned.digest) keccak wire carrier tr)
    (expected : tr.answer.digest = imageHash approved)
    (statement : tr.answer.statement = claim)
    {past : Past (Address extra D) NativeSampler.DrawLayout.Digest}
    (known : Ledger.QueryOracle.Joint.Recorded ask f q past) :
    ∃ s r n k, Matched t g s ∧ tr.events = s.events ∧
      tr.retained = s.h ++ s.middle ++ s.last ∧ coreProfile tr.answer r n ∧
      NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      n = k + RetainedEpilogue.unified s.h + s.b.toNat ∧ k < n ∧ n ≤ 4095 ∧
      Link (observed t g imageHash V33.Pinned.digest tr.events (r-1)) tr.answer (child s.h)
        (prev (r-1)) (layer V33.Pinned.digest s.h s.b) (image s.xs)
          (RetainedEpilogue.unified s.h + s.b.toNat) n ∧
      ((¬ ∃ node, Selected p (select s) s node) ∨
        ∃ node, Selected p (select s) s node ∧
          (Missing (pinned c) p node ∨
           PricedOrMissing space ask q f past (imagesOf p node s r) ∨
           (BaseChecked (pinned c) app claim ∧
            exactCharge (pinned c) p node V33.Pinned.digest s approved r n tr.answer))) := by
  obtain ⟨s,r,n,k,matched,events,kept,core,kd,count,lt,cap,link,branch⟩ :=
    fromWireChild (app := app) (unr := unrolled) (bridge := bridge) (uni := V33.Pinned.unified)
      p select source expected statement
  refine ⟨s,r,n,k,matched,events,kept,core,kd,count,lt,cap,link,?_⟩
  rcases branch with none|⟨node,chosen,what⟩
  · exact .inl none
  refine .inr ⟨node,chosen,?_⟩
  rcases what with absent|bad|verified
  · exact .inl absent
  · exact .inr (.inl (lift_collision space ask q f past known c bad))
  · exact .inr (.inr verified)

omit [DecidableEq D] [Fintype D] in
/-- The complete list has at most q calls. This number is independent of
the limit of twenty image occurrences on the selected recursive path. -/
theorem full_log :
    let past := Ledger.QueryOracle.Joint.issued ask f q []
    past.length ≤ q ∧ Ledger.QueryOracle.Joint.Recorded ask f q past :=
  ⟨Ledger.QueryOracle.Joint.issuance_bound ask f q [],List.Subset.refl _⟩

#print axioms from_wire
#print axioms full_log
end V33.Pinned.Calls
end
