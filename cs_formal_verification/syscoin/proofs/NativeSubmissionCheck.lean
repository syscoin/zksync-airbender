import NativeReadback
import NativeSubmissionBlake

/-!
SYSCOIN. The position checks and the charge use the identical ordered
call lists. An empty delegation list is valid; at least one unified
component is always present. These are the generated checks, not a
claim that their satisfaction implies a valid application witness.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace V33.NativeRoute.Finalized.Submission
open NativeChain NativeChain.Boundary Release RetainedEpilogue.Counted
open RetainedEpilogue.Unified RetainedEpilogue.Unified.Statement
open RetainedEpilogue.Unified.Delegation.Complete (join)

def Equations (sl : CompleteSlice) (us : List (Call Main)) (bl : List (Call Totals)) : Prop :=
  0 < us.length ∧
  (∀ i : Fin us.length, let x := us[i.val]
    x.index = i.val ∧ Gkr.Generated.Verified Settlement.cache (join fixed) sl.h i.val
      x.before x.after x.events) ∧
  (∀ i : Fin bl.length, let x := bl[i.val]
    x.index = i.val ∧ BlakeGates sl.h i.val x.before x.after x.events)

theorem Replay.equations {tr : NC4.Sidecar.Receipt Receipt} {sl : CompleteSlice}
    {us : List (Call Main)} {bl : List (Call Totals)} {r n k : Nat}
    (a : Replay tr sl us bl r n k) : Equations sl us bl := by
  refine ⟨a.unified_positions,?_,?_⟩
  · intro i
    obtain ⟨idx,ok,_⟩ := a.generated_at i
    exact ⟨idx,ok⟩
  · intro i
    obtain ⟨idx,ok,_⟩ := a.blake_at i
    exact ⟨idx,ok⟩

theorem decoded (o : Submission) {bits : Nat} {env : History.Policy}
    (platform : 32 ≤ bits)
    (run : History.Trace (policy bits env) o.state o.archive)
    (stored : History.Persisted o.state o.db)
    (yes : execution o.db o.ctx o.diamond o.previous o.pending = some true) :
    eligible o.diamond o.previous o.pending ∧
      ∃ h bs tr sl us bl r n k, Published bits env o.db o.ctx o.batch h bs tr ∧
        Replay tr sl us bl r n k ∧ Readback bs tr sl r n k ∧ Equations sl us bl := by
  obtain ⟨ok,h,bs,tr,sl,us,bl,r,n,k,pub,a⟩ := from_execution o platform run stored yes
  exact ⟨ok,h,bs,tr,sl,us,bl,r,n,k,pub,a,a.readback pub.parsed,a.equations⟩

#print axioms Replay.equations
#print axioms decoded
end V33.NativeRoute.Finalized.Submission
