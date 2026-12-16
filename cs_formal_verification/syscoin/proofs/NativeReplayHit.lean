import NativeComponents
import NativeTowerInputs

/-!
SYSCOIN. A historical hit in the model supplies the block boundaries
for replay. The two accumulator inputs are read from that invocation,
with no additional partition, nonce or intermediate product supplied.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace V33.NativeRoute.Release
open NativeChain NativeChain.Boundary
open RetainedEpilogue RetainedEpilogue.Counted RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Statement
open RetainedEpilogue.Unified.Host.Tower.Replay (fromBlocks blocks exact_inputs check_from_inputs)
open RetainedEpilogue.Unified.Delegation.Complete (Replays)
open V33.Guest (key keccak outputStatement)
open RetainedEpilogue.Unified.Host.Tower (checkMemory)

theorem replay_from_hit {bits : Nat} {db : Index} {ctx : Context}
    {state : History.State} {archive : List History.Carrier}
    {env : History.Policy} {b : Guest.Batch} (platform : 32 ≤ bits)
    (run : History.Trace (policy bits env) state archive)
    (stored : History.Persisted state db)
    (ok : verify keccak db (prior ctx) ctx.active key [uint (outputStatement b)] []) :
    ∃ h bs tr sl us bl, Published bits env db ctx b h bs tr ∧
      Partition Settlement.cache iterations sl us bl ∧ tr.events = sl.events ∧
      Replays Settlement.cache fixed sl us bl tr ∧
      ∀ enc, let d := fromBlocks sl.h sl.b (blocks enc us) (blocks enc bl)
             d = sl.d ∧ checkMemory sl.h sl.b d sl.lo sl.hi = true ∧
             sampled sl (Blake.hashes.hash d.message) := by
  obtain ⟨h,bs,tr,pub⟩ := from_hit platform run stored ok
  obtain ⟨sl,us,bl,q,events,_,replays,_,_,both⟩ := components_of_wire pub.parsed
  refine ⟨h,bs,tr,sl,us,bl,pub,q,events,replays,?_⟩
  intro enc
  refine ⟨exact_inputs enc q,check_from_inputs enc q,?_⟩
  rw [exact_inputs enc q,(both enc).1]
  exact (both enc).2.2

#print axioms replay_from_hit
end V33.NativeRoute.Release
