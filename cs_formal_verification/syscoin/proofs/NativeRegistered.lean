import NativeProgram
import GuestKeccak

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace V33.Pinned

/-- All eight slots participate, including zero slots. The two programs
using the unified machine are different roles in the recursion image. -/
theorem registered : V33.Guest.regs V33.Guest.key = imageHash approved := by
  have check : List.ofFn (V33.Guest.regs V33.Guest.key) = List.ofFn (imageHash approved) := by
    decide +kernel
  exact List.ofFn_injective check

#print axioms registered
end V33.Pinned
