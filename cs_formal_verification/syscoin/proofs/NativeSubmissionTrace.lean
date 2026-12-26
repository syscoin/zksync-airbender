import NativeSubmission
import NativeReplayHit
import CountChildStore

/-!
SYSCOIN. Use one publication and one terminal decomposition throughout.
The local work charge counts exactly the callbacks whose blocks are
used by the host replay. The compiled child check is conditional on
arrival at the counter window, with the correct inputs and program.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000
namespace V33.NativeRoute.Finalized.Submission
open NativeChain NativeChain.Boundary Release
open RetainedEpilogue RetainedEpilogue.Counted RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Statement
open RetainedEpilogue.Unified.Host.Tower.Replay (fromBlocks blocks exact_inputs check_from_inputs)
open RetainedEpilogue.Unified.Delegation.Complete (Replays join Meter meter inspect_all)
open RetainedEpilogue.Unified.Host.Tower (checkMemory)
open V33.Guest (Buf keccak)

structure Replay (tr : NC4.Sidecar.Receipt Receipt)
    (sl : CompleteSlice) (us : List (Call Main)) (bl : List (Call Totals))
    (r n k : Nat) : Prop where
  calls : Partition Settlement.cache iterations sl us bl
  events : tr.events = sl.events
  kept : tr.retained = sl.h ++ sl.middle ++ sl.last
  main : Whir.Complete.Replays Settlement.cache (join fixed) sl us bl tr
  delegated : Replays Settlement.cache fixed sl us bl tr
  size : Meter sl.h us.length bl.length tr.retained.length tr.full.length
  charge : n = k + us.length + bl.length
  nonempty : k < n
  bounds : 4 ≤ r + 3 ∧ r + 3 ≤ 10 ∧ r + 3 ≤ n ∧ n ≤ 4095
  final : coreProfile tr.answer r n
  inherited : NC1.decode (child sl.h).wire = some (⟨0,r-1,0,3⟩,k)
  memory : ∀ enc, let d := fromBlocks sl.h sl.b (blocks enc us) (blocks enc bl)
                  d = sl.d ∧ checkMemory sl.h sl.b d sl.lo sl.hi = true ∧
                  sampled sl (Blake.hashes.hash d.message)
  store : let p := childProgram (r-1)
          ∀ s, placed p s ⟨0,r-1,0,3⟩ k → p.storeLoaded s.rom = true →
            RV.ROM_END ≤ (p.destination s).toNat →
            ∃ u, RV.run (p.ops.length + 5) s = some u ∧ u.pc = p.stop + 20 ∧
              u.rom = s.rom ∧ u.input = s.input ∧
              (RV.read u.loadView (p.destination s) 4).toNat = (child sl.h).wire.word

theorem replay {bs carrier : Buf} {tr : NC4.Sidecar.Receipt Receipt}
    (src : NativeChain.Boundary.checked Settlement.cache Release.plan keccak bs carrier tr) :
    ∃ sl us bl r n k, Replay tr sl us bl r n k := by
  obtain ⟨sl,r,n,k,matched,prior,events,kept,core,total,lt,cap,store⟩ :=
    compiled_child_store src
  obtain ⟨us,bl,part⟩ := partition (v:=iterations) matched
  obtain ⟨_,_,small,le,_⟩ := (NC1.decode_spec ..).mp core.2
  have atEnd : NC1.depth ⟨0,r,0,3⟩ = r + 3 := by simp [NC1.depth,NC1.bits]; omega
  rw [atEnd] at small le
  refine ⟨sl,us,bl,r,n,k,part,events,kept,
    Whir.Complete.inspect_all (v:=join fixed) part events,
    inspect_all (v:=fixed) part events,
    meter (v:=fixed) (FinalImage.to_checked src).1 part events,?_,lt,
    ⟨by have := core.1; omega,small,le,cap⟩,core,prior,?_,store⟩
  · rw [part.machineCount,part.blakeCount,total]
  · intro enc
    refine ⟨exact_inputs enc part,check_from_inputs enc part,?_⟩
    rw [exact_inputs enc part,(exact_message enc part).1]
    exact sampled_at part enc

theorem from_execution (o : Submission) {bits : Nat} {env : History.Policy}
    (platform : 32 ≤ bits)
    (run : History.Trace (policy bits env) o.state o.archive)
    (stored : History.Persisted o.state o.db)
    (yes : execution o.db o.ctx o.diamond o.previous o.pending = some true) :
    eligible o.diamond o.previous o.pending ∧
      ∃ h bs tr sl us bl r n k, Published bits env o.db o.ctx o.batch h bs tr ∧
        Replay tr sl us bl r n k := by
  obtain ⟨go,hit⟩ := (execution_iff ..).mp yes
  obtain ⟨h,bs,tr,pub⟩ := from_hit platform run stored hit
  obtain ⟨sl,us,bl,r,n,k,detail⟩ := replay pub.parsed
  exact ⟨go,h,bs,tr,sl,us,bl,r,n,k,pub,detail⟩

#print axioms replay
#print axioms from_execution
end V33.NativeRoute.Finalized.Submission
