import NativeBlakeAccepted
import NativeBlakeFinal
import NativeGateValues

/-! SYSCOIN. Specialize the two generated gate families, leaving explicit
only the value operations at the surrounding statement boundary. These
callbacks cannot issue sidecar instructions. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace RetainedEpilogue.Unified.Delegation.Gate
open NC4.Sidecar (Word Words)
open NC4.Sidecar.Setup (Cache)
open NC4.Wire (Bytes)
open NativeChain NativeChain.Boundary Counted

structure Residual (A B : Type) where
  init : Words → A
  update : Nat → Bool → A → Initial → Gkr.Output → A
  initBlake : Words → A → Word → B
  blakeUpdate : Nat → B → Initial → Gkr.Output → B
  memory : Words → A → Word → B → Word → Word → Bool

variable {A B : Type} {t : Cache} {v : Residual A B}

def values (v : Residual A B) : Complete.Values A B where
  init := v.init
  gates := Gkr.Generated.checks
  update := v.update
  initBlake := v.initBlake
  blakeGates := emitted
  blakeUpdate := v.blakeUpdate
  memory := v.memory

theorem accepted_abi {c : NativeChain.Checks} {digest : Words → Digest}
    {hash : Keccak} {wire carrier : Bytes} (bits : Nat) (platform : 32 ≤ bits) (bad : Word → Word)
    (ok : ABI.accepts (· % (2^bits)) hash bad t (terminal (components (Complete.model (values v))) c digest)
      wire carrier = true) :
    ∃ tr sl us bs r n k,
      checked t (terminal (components (Complete.model (values v))) c digest) hash wire carrier tr ∧
      NC4.Sparse.ManyPilot.decode (wire.drop 4) = some tr.retained ∧
      Partition t (Complete.model (values v)) sl us bs ∧ tr.events = sl.events ∧
      Whir.Complete.Replays t (Complete.join (values v)) sl us bs tr ∧ Complete.Replays t (values v) sl us bs tr ∧
      Complete.Meter sl.h us.length bs.length tr.retained.length tr.full.length ∧
      1 ≤ us.length ∧ us.length + bs.length ≤ 6 ∧ bs.length ≤ 5 ∧
      coreProfile tr.answer r n ∧ NC1.decode (child sl.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      r + 3 ≤ 10 ∧ r + 3 ≤ n ∧ n = k + us.length + bs.length ∧
      k < n ∧ n ≤ k + 6 ∧ n ≤ 4095 :=
  Complete.accepted_abi (v:=values v) bits platform bad ok

#print axioms accepted_abi
end RetainedEpilogue.Unified.Delegation.Gate
