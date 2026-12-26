import NativeSameTrace
import NativeSubmissionTrace

/-!
SYSCOIN. Move the decoded cut outside the quantifiers over candidate
extractions. A single retained source fixes every callback and the
state seen by each projection, including the child and local charges.
The historical publication itself need not be unique.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
noncomputable section
namespace V33.NativeRoute.Finalized.Submission
open NativeChain NativeChain.Boundary
open RetainedEpilogue RetainedEpilogue.Counted RetainedEpilogue.Unified.Statement
open V33.Guest (Buf regs key outputStatement queryBytes)
open V33.Guest.Exit (Job)
open Release Release.Events NativeSampler.Joint
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit Pinned.digest Guest.keccak

variable {tr : NC4.Sidecar.Receipt Receipt} {sl : CompleteSlice}
  {us : List (Call Main)} {bl : List (Call Totals)} {r n k : Nat}

theorem Replay.unique (a : Replay tr sl us bl r n k)
    {s : CompleteSlice} {u : List (Call Main)} {b : List (Call Totals)} {i j d : Nat}
    (q : Partition Settlement.cache iterations s u b) (ev : tr.events = s.events)
    (prof : coreProfile tr.answer i j)
    (prior : NC1.decode (child s.h).wire = some (⟨0,i-1,0,3⟩,d)) :
    sl = s ∧ us = u ∧ bl = b ∧ r = i ∧ n = j ∧ k = d := by
  have same := (a.calls.source a.events false).symm.trans (q.source ev false)
  obtain ⟨rfl,rfl,rfl⟩ := a.calls.identical q same
  have depth := a.final.2.symm.trans prof.2
  cases depth
  have count := a.inherited.symm.trans prior
  cases count
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {extra cap budget : Nat} {K : Type} {space : 54 ≤ extra}
  {ask : Strategy256 extra (Domain cap)} {q : Nat} {f : Oracle extra cap}
  {app : ByteArray} {job : Job} {bs : Buf} {audit : Settlement.Local}
  {p : Projection K} {select : CompleteSlice → Option K}

def Readback (bs : Buf) (tr : NC4.Sidecar.Receipt Receipt)
    (sl : CompleteSlice) (r n k : Nat) : Prop :=
  NC4.Sparse.ManyPilot.decode (bs.drop 4) = some tr.retained ∧
    FinalImage.clean r (image sl.xs) ∧ n ≤ k + 6

theorem Replay.audit_iff (a : Replay tr sl us bl r n k) :
    sliceGap space ask q f audit p select app budget job bs tr ↔
      Readback bs tr sl r n k ∧ unresolved space ask q f audit p select app budget job sl r n tr.answer := by
  constructor
  · rintro ⟨s,u,b,i,j,d,part,ev,bytes,_,prof,clean,prior,_,_,cap,_,rest⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := a.unique part ev prof prior
    exact ⟨⟨bytes,clean,cap⟩,rest⟩
  · rintro ⟨⟨bytes,clean,cap⟩,rest⟩
    exact ⟨sl,us,bl,r,n,k,a.calls,a.events,bytes,a.kept,a.final,clean,a.inherited,a.charge,
      a.nonempty,cap,a.bounds.2.2.2,rest⟩

theorem Replay.readback {carrier : Buf} (a : Replay tr sl us bl r n k)
    (parsed : NativeChain.Boundary.checked Settlement.cache Release.plan Guest.keccak bs carrier tr) :
    Readback bs tr sl r n k := by
  have clean := ((FinalImage.wire_iff a.final).mp parsed.1).2
  rw [NC4.Sidecar.Receipt.retained,a.events,FinalImage.lastImage_eq a.calls.matched] at clean
  refine ⟨(NC4.Sparse.ManyPilot.retained parsed.1).1,clean,?_⟩
  rw [a.charge,Nat.add_assoc]
  exact Nat.add_le_add_left a.size.total k

#print axioms Replay.readback
#print axioms Replay.unique
#print axioms Replay.audit_iff
end V33.NativeRoute.Finalized.Submission
end
