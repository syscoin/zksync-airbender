import GuestABI
import Human.ISA.Keccak

/-!
SYSCOIN. Concrete Keccak-256 byte function for the application boundary.
Use Airbender's existing natural-lane-index permutation. This is a specification
and an executable test oracle, not a proof of hash security or Rust equivalence.
-/
set_option autoImplicit false
namespace V33.Guest
open NC4.Sparse NativeChain.Boundary

/-- Ethereum Keccak padding, including the one-byte case. -/
def pad (data : Buf) : Buf :=
  let n := 136 - data.length % 136
  data ++ (if n = 1 then [0x81] else [1] ++ List.replicate (n-2) 0 ++ [0x80])

theorem pad_size (x : Buf) : (pad x).length = 136 * (x.length / 136 + 1) := by
  dsimp only [pad]
  split <;> simp <;> omega

theorem pad_start (x : Buf) : (pad x).take x.length = x := by
  simp [pad]

/-- The lane index in Spec.keccakF is x + 5*y. -/
def laneLE (data : Array Byte) (atByte : Nat) : Spec.Lane :=
  (List.range 8).foldr
    (fun i word => (word <<< 8) ||| (data[atByte+i]?.getD 0).zeroExtend 64) 0

def absorb (a : Array Byte) (s : Vector Spec.Lane 25) (block : Nat) : Vector Spec.Lane 25 :=
  Spec.keccakF (Vector.ofFn fun i =>
    if i.val < 17 then s[i] ^^^ laneLE a (136*block+8*i.val) else s[i])

/-- Keep the sponge result shared across the 32 byte reads in the interpreter. -/
@[noinline] def squeeze (state : Vector Spec.Lane 25) : Hash :=
  fun i => (state[i.val / 8]'(by omega)).extractLsb' (8*(i.val % 8)) 8

def hashVector (x : Buf) : Vector Byte 32 :=
  let input := (pad x).toArray
  let state := (List.range (input.size / 136)).foldl (absorb input) (Vector.replicate 25 0)
  Vector.ofFn (squeeze state)

def keccak (x : Buf) : Hash := (hashVector x).get

/-- Direct one-batch profile. -/
def outputStatement (b : Batch) := claim keccak b

def key : Hash :=
  let v := be 32 0x5a752aa7920add421d7ed8c1608cda26ecc8aafcc465c86bce268e54175f99c0
  fun i => v[i.val]'(by simp [v])

def queryBytes (b : Batch) := List.ofFn key ++ List.ofFn (outputStatement b)
def receiptId (b : Batch) := keccak (queryBytes b)

/-- Materialize the intermediate outputs once in the interpreter. -/
def inputBytes (b : Batch) : Buf :=
  let a := hashVector config
  let f := hashVector (out b)
  List.ofFn b.prior ++ List.ofFn b.next ++ List.ofFn a.get ++ List.ofFn f.get

def outputBytes (b : Batch) : Buf :=
  let q := hashVector (inputBytes b)
  List.ofFn q.get

def typedBytes (b : Batch) : Buf :=
  let v := hashVector (List.ofFn key ++ outputBytes b)
  typed v.get

theorem inputBytes_eq (b : Batch) : inputBytes b = preimage keccak b := rfl
theorem outputBytes_eq (b : Batch) : outputBytes b = List.ofFn (outputStatement b) := rfl
theorem typedBytes_eq (b : Batch) : typedBytes b = typed (receiptId b) := rfl

/-- This statement binds the two state commitments and every represented
batch field unless the concrete Keccak function collides at a named input. -/
theorem receipt_binding (a b : Batch) (h : receiptId a = receiptId b) :
    a = b ∨ Clash keccak (queryBytes a) (queryBytes b) ∨
      Clash keccak (preimage keccak a) (preimage keccak b) ∨ Clash keccak (out a) (out b) := by
  by_cases e : queryBytes a = queryBytes b
  · have eq : outputStatement a = outputStatement b := ofFn_eq (List.append_inj e rfl).2
    rcases binding keccak a b (congrArg regs eq) with same | other
    · exact .inl same
    · exact .inr (.inr other)
  · exact .inr (.inl ⟨e,h⟩)

#print axioms pad_size
#print axioms pad_start
#print axioms inputBytes_eq
#print axioms outputBytes_eq
#print axioms typedBytes_eq
#print axioms receipt_binding
end V33.Guest
