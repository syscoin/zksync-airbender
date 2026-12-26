import NativeSubmissionTrace
import NativeGateAccepted

/-! SYSCOIN. Use the release gate implementation at any unified position
of the same replay. Each callback starts after the exact encoding-specific
prefix. Its result, events and unread suffix agree for both encodings. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace V33.NativeRoute.Finalized.Submission
open NativeChain NativeChain.Boundary Release
open RetainedEpilogue RetainedEpilogue.Counted RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Statement
open RetainedEpilogue.Unified.Delegation.Complete (join)
open NC4.Sidecar (run)

theorem generated_selection :
    (join fixed).gates = Gkr.Generated.checks ∧
    fixed.blakeGates = Delegation.Gate.emitted := ⟨rfl,rfl⟩

theorem splitAtCall {A : Type} (xs : List (Call A)) (i : Fin xs.length) :
    xs = xs.take i.val ++ xs[i.val] :: xs.drop (i.val+1) := by
  rw [← List.drop_eq_getElem_cons i.isLt,List.take_append_drop]

variable {tr : NC4.Sidecar.Receipt Receipt} {sl : CompleteSlice}
    {us : List (Call Main)} {bl : List (Call Totals)} {r n k : Nat}

theorem Replay.unified_positions (p : Replay tr sl us bl r n k) : 0 < us.length := by
  rw [p.calls.machineCount]
  exact (localCounts p.calls.matched.headOK).1

theorem Replay.generated_at (p : Replay tr sl us bl r n k) (i : Fin us.length) :
    let x := us[i.val]
    x.index = i.val ∧
    Gkr.Generated.Verified Settlement.cache (join fixed) sl.h i.val x.before x.after x.events ∧
    ∀ enc, run Settlement.cache enc (machineStep iterations sl.h i.val x.before)
      ((tr.source enc).drop (271 + (words enc (us.take i.val)).length)) =
      some ⟨x.after,x.events,words enc (us.drop (i.val+1)) ++ ([sl.b] ++ words enc bl ++ sl.last)⟩ := by
  obtain ⟨idx,eqs,both⟩ := Gkr.Generated.accepted_one (v:=join fixed) (trace:=tr)
    generated_selection.1 p.calls p.events (splitAtCall us i)
  rw [List.length_take_of_le i.isLt.le] at idx
  rw [idx] at eqs both
  exact ⟨idx,eqs,both⟩

#print axioms generated_selection
#print axioms splitAtCall
#print axioms Replay.unified_positions
#print axioms Replay.generated_at
end V33.NativeRoute.Finalized.Submission
