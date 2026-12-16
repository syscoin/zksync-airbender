import NativeSettlement
import NativeFinalPinned
import NativeStatementFold
import NativeAnchorArray

/-!
SYSCOIN. A single, fixed outer reader. The audited relation for *inner*
invocations is deliberately absent from the executable. Neither the caller
nor the extraction relation can choose the callbacks or the setup tables.

The equality below covers Option.none and false, including inputs rejected
before a callback is made. It compares two Lean definitions. It is not a
refinement theorem about compiled Rust or the surrounding native ABI.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace V33.NativeRoute.Release
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Word Words Plan)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue RetainedEpilogue.Counted
open RetainedEpilogue.Unified.Statement (fixed iterations CompleteSlice)
open V33.Guest (Buf regs outputStatement key keccak receiptId queryBytes abi_input)
open V33.Guest.Exit

variable {bits : Nat} {db : Index} {ctx : Context} {state : History.State}
  {archive : List History.Carrier} {image text : ByteArray} {j : Job} {K : Type}

/-- The final stage uses just the hash field. No inner layer is
certified by the outer reader alone. -/
def plan : Plan Receipt :=
  FinalImage.exactTerminal (Counted.components iterations)
    (Settlement.release fun _ _ _ _ => False) Pinned.digest

theorem audit_irrelevant (audit : Settlement.Local) :
    FinalImage.exactTerminal (Counted.components iterations)
      (Settlement.release audit) Pinned.digest = plan := by
  rfl

def evidence (wire : Buf) :=
  Entry.check Settlement.cache plan wire

def output (bits : Nat) (bad : Word → Word) (wire : Buf) :=
  returnBytes (machine bits) Pinned.Anchors.fastTables bad plan wire

def accepts (bits : Nat) (bad : Word → Word) (wire carrier : Buf) :=
  ABI.accepts (machine bits) keccak bad Pinned.Anchors.fastTables plan wire carrier

theorem all_outputs (platform : 32 ≤ bits) (bad : Word → Word) (wire : Buf) :
    output bits bad wire = evidence wire := by
  rw [output,return_exact,Pinned.Anchors.fast_eq,evidence,← ABI.output_exact bad]
  exact FinalImage.output_eq platform (Settlement.limits Settlement.cache fixed)

theorem all_inputs (platform : 32 ≤ bits) (bad : Word → Word) (wire carrier : Buf) :
    accepts bits bad wire carrier = Entry.accept keccak Settlement.cache plan wire carrier := by
  have eq := all_outputs platform bad wire
  rw [output,return_exact,evidence] at eq
  unfold accepts
  rw [ABI.accepts,eq,Entry.accept]
  cases Entry.check Settlement.cache plan wire <;> rfl

theorem accepts_iff (platform : 32 ≤ bits) (bad : Word → Word) (wire carrier : Buf) :
    accepts bits bad wire carrier = true ↔
      ∃ tr, checked Settlement.cache plan keccak wire carrier tr := by
  rw [all_inputs platform,Entry.accept_iff]

theorem payload_of_checked {wire carrier : Buf} {tr : NC4.Sidecar.Receipt Receipt}
    (platform : 32 ≤ bits) (bad : Word → Word)
    (src : checked Settlement.cache plan keccak wire carrier tr) :
    output bits bad wire = some (copyOut (raw tr.answer)) := by
  obtain ⟨r,n,core⟩ := src.2.1
  rw [all_outputs platform,evidence,Entry.check_iff]
  exact ⟨tr,r,n,src.1,core,copy_exact _⟩

/-- The history input still describes the block environment, activation,
association of the two chains and the error word. Its reader is fixed. -/
def policy (bits : Nat) (environment : History.Policy) : History.Policy :=
  { environment with
    count := machine bits
    hash := keccak
    cache := Pinned.Anchors.fastTables
    plan := plan }

#print axioms audit_irrelevant
#print axioms all_outputs
#print axioms all_inputs
#print axioms accepts_iff
#print axioms payload_of_checked
end V33.NativeRoute.Release
