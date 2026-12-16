import NativeSubmissionGates
import NativeBlakeResult

/-! SYSCOIN. Expose the generated Blake gate equations within the very
same callback whose output feeds WHIR and the release accumulator.
The position requires an existing delegation, as zero is a valid count. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace V33.NativeRoute.Finalized.Submission
open NativeChain NativeChain.Boundary Release
open RetainedEpilogue RetainedEpilogue.Counted RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Statement
open NC4.Sidecar (Words Event Walk run)

def BlakeGates (hdr : Words) (i : Nat) (s z : Totals) (es : List Event) : Prop :=
  ∃ front first later p o value,
    es = front ++ (first ++ later) ∧
    Delegation.Readout front o ∧
    Delegation.Gate.Result Settlement.cache hdr p front o ∧
    Walk Settlement.cache (Delegation.initial p o) first value ∧
    Walk Settlement.cache (Whir.Later.verify Whir.Later.blake o.point value) later () ∧
    p.setup = Delegation.releaseSetup ∧ z = delegationStep i s p o

variable {tr : NC4.Sidecar.Receipt Receipt} {sl : CompleteSlice}
    {us : List (Call Main)} {bl : List (Call Totals)} {r n k : Nat}

theorem Replay.blake_at (p : Replay tr sl us bl r n k) (i : Fin bl.length) :
    let x := bl[i.val]
    x.index = i.val ∧
    BlakeGates sl.h i.val x.before x.after x.events ∧
    ∀ enc, run Settlement.cache enc (Delegation.callback fixed.delegation sl.h i.val x.before)
      ((tr.source enc).drop (271 + (words enc us).length + 1 + (words enc (bl.take i.val)).length)) =
      some ⟨x.after,x.events,words enc (bl.drop (i.val+1)) ++ sl.last⟩ := by
  obtain ⟨idx,both,front,first,later,b,out,value,cut,_,read,walk,ini,finish,setup,update⟩ :=
    Delegation.Complete.accepted_one (v:=fixed) (trace:=tr) p.calls p.events (splitAtCall bl i)
  rw [List.length_take_of_le i.isLt.le] at idx
  rw [idx] at both update
  exact ⟨idx,⟨front,first,later,b.init,out,value,cut,read,Delegation.Gate.result walk,
    ini,finish,setup,update⟩,both⟩

#print axioms Replay.blake_at
end V33.NativeRoute.Finalized.Submission
