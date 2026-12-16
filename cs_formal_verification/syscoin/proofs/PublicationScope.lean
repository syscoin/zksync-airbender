import PublicationKeccak

/-! SYSCOIN. Use only the slice and selected child of this exact
publication. The program predicate checks the supplied image and exit
layout. The conclusion keeps the missing middle computation explicit. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
noncomputable section
namespace V33.NativeRoute.Release.Events
open NativeChain NativeChain.Boundary
open RetainedEpilogue RetainedEpilogue.Counted
open RetainedEpilogue.Unified.Statement (fixed iterations CompleteSlice)
open V33.Guest (Buf regs keccak key outputStatement queryBytes)
open V33.Guest.Exit (Job ValidExecution)
open NativeSampler.Joint
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit Pinned.digest keccak

variable {extra cap : Nat} {K : Type}
variable (space : 54 ≤ extra) (ask : Strategy256 extra (Domain cap)) (q : Nat)
  (f : Oracle extra cap)

def blakeGap (xs : List Image) : Prop :=
  (Pinned.Calls.required space (Domain cap) xs).length ≤ 20 ∧
  ∃ x ∈ xs, ∃ y ∈ xs, Pinned.imageHash x = Pinned.imageHash y ∧ x ≠ y ∧
    (Pinned.Calls.Different space ask q f x ∨ Pinned.Calls.Different space ask q f y)

theorem blake_gap {xs : List Image} (audit : Settlement.Local)
    (clash : Settlement.imageConflict (Settlement.release audit) xs)
    (outside : f ∉ Ledger.QueryOracle.Joint.firstHits ask q localDup) :
    blakeGap space ask q f xs := by
  have item := Pinned.Calls.lift_collision space ask q f _
    (Pinned.Calls.full_log ask q f).2 (Settlement.release audit) clash
  exact ⟨item.1,Pinned.Calls.exact_gap space ask q f item outside⟩

/-- Keep all four alternatives tied to the selected occurrence. A
completed syntactic projection does not discharge guest execution. -/
def unresolved (audit : Settlement.Local) (p : Projection K)
    (select : CompleteSlice → Option K) (app : ByteArray) (budget : Nat)
    (j : Job) (s : CompleteSlice) (r n : Nat) (out : Receipt) : Prop :=
  (¬ ∃ node, Root.Selected p (select s) s node) ∨
  ∃ node, Root.Selected p (select s) s node ∧
    (Missing (Settlement.release audit) p node ∨
     blakeGap space ask q f (Pinned.Calls.imagesOf p node s r) ∨
     (BaseChecked (Settlement.release audit) Pinned.app (regs (outputStatement j.batch)) ∧
      Root.exactCharge (Settlement.release audit) p node Pinned.digest s Pinned.approved r n out ∧
      n = (NativeChain.components (Root.path p node Pinned.digest s)).length ∧
      (Root.path p node Pinned.digest s).length ≤ 10 ∧
      Execution.gap j app budget))

/-- All counts in the residual still come from the actual partition,
including the six-callback outer bound and strict NC1 descent. -/
def sliceGap (audit : Settlement.Local) (p : Projection K) (select : CompleteSlice → Option K)
    (app : ByteArray) (budget : Nat) (j : Job) (bs : Buf)
    (tr : NC4.Sidecar.Receipt Receipt) : Prop :=
  ∃ s us bl r n k, Partition Settlement.cache iterations s us bl ∧ tr.events = s.events ∧
    NC4.Sparse.ManyPilot.decode (bs.drop 4) = some tr.retained ∧
    tr.retained = s.h ++ s.middle ++ s.last ∧ coreProfile tr.answer r n ∧
    FinalImage.clean r (image s.xs) ∧
    NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
    n = k + us.length + bl.length ∧ k < n ∧ n ≤ k + 6 ∧ n ≤ 4095 ∧
    unresolved space ask q f audit p select app budget j s r n tr.answer

variable {audit : Settlement.Local} {p : Projection K} {select : CompleteSlice → Option K}
  {app text : ByteArray} {budget : Nat} {j : Job} {bs : Buf} {tr : NC4.Sidecar.Receipt Receipt}
  {bits h : Nat} {db : Index} {env : History.Policy} {ctx : Context}

theorem scope_gap (pub : Published bits env db ctx j.batch h bs tr)
    (root : Settlement.observedRoot Settlement.cache fixed (Settlement.release audit)
      p select Pinned.digest Pinned.approved app text budget j bs tr)
    (invalid : ¬ ValidExecution app text budget j.batch)
    (outside : f ∉ Ledger.QueryOracle.Joint.firstHits ask q localDup) :
    sliceGap space ask q f audit p select app budget j bs tr := by
  obtain ⟨s,us,bl,r,n,k,part,events,_,_,_,bytes,kept,core,childEq,count,lt,localCap,cap,_,rest⟩ := root
  have src := pub.parsed
  rw [← audit_irrelevant audit] at src
  have clean := ((FinalImage.wire_iff core).mp src.1).2
  rw [NC4.Sidecar.Receipt.retained,events,FinalImage.lastImage_eq part.matched] at clean
  refine ⟨s,us,bl,r,n,k,part,events,bytes,kept,core,clean,childEq,count,lt,localCap,cap,?_⟩
  rcases rest with no|⟨node,chosen,remainder⟩
  · exact .inl no
  refine .inr ⟨node,chosen,?_⟩
  rcases remainder with missing|pair|⟨base,charge,total,bound,incomplete|success⟩
  · exact .inl missing
  · exact .inr (.inl (blake_gap space ask q f audit pair outside))
  · exact .inr (.inr ⟨base,charge,total,bound,incomplete⟩)
  · exact (invalid success.1).elim

#print axioms blake_gap
#print axioms scope_gap
end V33.NativeRoute.Release.Events
end
