import NativeWhirLeaf

/-! SYSCOIN. The release tables use the bytes extracted from the pinned
source tree during the check. Hex pairs keep the operands compact in the
kernel, without an opaque evaluator or millions of numeral expressions. -/
set_option autoImplicit false
namespace V33.Pinned.Anchors
open NC4.Sidecar (Byte)
open NC4.Sidecar.Setup
open RetainedEpilogue.Unified

def numeral (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n
def digit (x : Nat) : Nat := if x ≤ 57 then x - 48 else x - 87
def combine (a b : Nat) : Byte := BitVec.ofNat 8 (digit a * 16 + digit b)

private theorem single (n : Nat) : digit (numeral n) = n := by
  unfold numeral digit
  split <;> split <;> omega

theorem roundtrip (n : Nat) :
    combine (numeral (n / 16)) (numeral (n % 16)) = BitVec.ofNat 8 n := by
  rw [combine, single, single, Nat.mul_comm, Nat.div_add_mod]

def load (s : ByteArray) : Anchor := fun i =>
  combine (s[2*i]?.getD 0).toNat (s[2*i+1]?.getD 0).toNat

def machineBytes := (include_str "unified.hex").toUTF8
def blakeBytes := (include_str "blake.hex").toUTF8
def machine : Anchor := load machineBytes
def blake : Anchor := load blakeBytes
def tables := builtin machine blake Whir.parent

#guard machineBytes.size == 2 * WIDTH * 32 && blakeBytes.size == 2 * WIDTH * 32
#guard machine 0 == 0xf1 && machine (WIDTH * 32 - 1) == 0xa0
#guard blake 0 == 0x5c && blake (WIDTH * 32 - 1) == 0x09

#print axioms roundtrip
end V33.Pinned.Anchors
