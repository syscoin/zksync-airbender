import NativeSubmissionCheck
import NativeAnchorTerminal

/-!
SYSCOIN. Work with the already selected publication. The two BLAKE
comparisons are on the very same terminal header as the callback
partition. This lemma assumes agreement of the raw recursion identifier,
not injectivity of the carrier hash.
-/
set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 2000000
namespace V33.NativeRoute.Finalized.Submission
open NativeChain NativeChain.Boundary Release V33.Pinned.Anchors
open RetainedEpilogue RetainedEpilogue.Counted RetainedEpilogue.Unified.Statement
open V33.Guest (Buf regs key)
attribute [local irreducible] Pinned.digest

variable {tr : NC4.Sidecar.Receipt Receipt} {sl : CompleteSlice} {r n k : Nat}
  {us : List (Call Main)} {bl : List (Call Totals)}
  {bits h : Nat} {env : History.Policy} {db : Index} {ctx : Context}
  {batch : Guest.Batch} {bs : Buf}

theorem Replay.matching_setup (a : Replay tr sl us bl r n k)
    (pub : Published bits env db ctx batch h bs tr)
    (id : tr.answer.digest = regs key) :
    ImageDisagreement (r-1) sl.h sl.xs ∨ SetupDisagreement sl.h ∨ SetupRead sl us bl := by
  obtain ⟨s,u,b,i,j,d,part,ev,_,core,prior,setup⟩ := measured pub.parsed
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := a.unique part ev core prior
  exact setup id

#print axioms Replay.matching_setup
end V33.NativeRoute.Finalized.Submission
