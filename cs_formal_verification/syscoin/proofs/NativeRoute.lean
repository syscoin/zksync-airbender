import NativeReturn
import GuestABI

/-! SYSCOIN. Return-value route for the fixed native profile. The guest ABI
and the Core serializer are modeled separately. No statement about a compiler,
pointer validity or the security of a digest follows from byte layout. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

namespace V33.NativeRoute
open NativeChain NativeChain.Boundary
open RetainedEpilogue
open NC4.Sidecar (Word Words Plan)
open NC4.Sidecar.Setup (Cache)
open NC4.Sparse (bytesOf)
open V33.Guest (Buf be number regs abi_input)

/-- Registers x10 through x25, before Core's output loop. -/
def raw (r : Receipt) : Words := List.ofFn r.statement ++ List.ofFn r.digest

/-- src/native/src/lib.rs, the two output slices, each word written LE. -/
def copyOut (ws : Words) : Buf := bytesOf (ws.drop 8 ++ ws.take 8)

theorem digest_length (d : Digest) : (bytesOf (List.ofFn d)).length = 32 := by
  have four (ws : Words) : (bytesOf ws).length = 4 * ws.length := by
    induction ws with
    | nil => rfl
    | cons x xs ih =>
      change (NC4.Sparse.le x ++ bytesOf xs).length = _
      rw [List.length_append,ih,List.length_cons]
      have len : (NC4.Sparse.le x).length = 4 := rfl
      omega
  rw [four, List.length_ofFn]

theorem copy_exact (r : Receipt) :
    copyOut (raw r) = payload r.digest r.statement := by
  rw [copyOut,raw,List.drop_left' List.length_ofFn,List.take_left' List.length_ofFn]
  rfl

theorem copy_halves (r : Receipt) :
    (raw r).length = 16 ∧ (bytesOf (raw r)).length = 64 ∧
    (copyOut (raw r)).length = 64 ∧
    copyOut (raw r) = (bytesOf (raw r)).drop 32 ++ (bytesOf (raw r)).take 32 := by
  have h (a b : Digest) : bytesOf (List.ofFn a ++ List.ofFn b) =
      bytesOf (List.ofFn a) ++ bytesOf (List.ofFn b) := List.flatMap_append
  rw [copy_exact,raw,h, List.drop_left' (digest_length _),List.take_left' (digest_length _)]
  unfold payload
  rw [h]
  simp only [List.length_append,List.length_ofFn,digest_length]
  simp

def returnBytes (count : Nat → Nat) (cache : Cache) (bad : Word → Word)
    (plan : Plan Receipt) (wire : Buf) : Option Buf := do
  let r ← NC4.Sidecar.Cursor.readWire count cache bad plan wire
  let (state, _) ← NC1.decode r.wire
  if state.unrolled = 0 ∧ 0 < state.unified ∧ state.compression = 0 ∧ state.word = 3 then
    some (copyOut (raw r))
  else none

theorem return_exact (count : Nat → Nat) (cache : Cache) (bad : Word → Word)
    (plan : Plan Receipt) (wire : Buf) :
    returnBytes count cache bad plan wire = ABI.output count cache bad plan wire := by
  simp only [returnBytes,ABI.output,copy_exact]

/-- Server 3b9849da reads the finalized receipt using U256::from_be_bytes
(node/bin/src/prover_api/direct_receipts.rs:235–239). The Solidity uint256
encoding preserves leading zero bytes. -/
theorem bytes_number (bs : Buf) :
    be bs.length (number bs) = bs ∧ number bs < 256^bs.length := by
  suffices h : ∀ xs : Buf, be xs.reverse.length (number xs.reverse) = xs.reverse ∧
      number xs.reverse < 256^xs.reverse.length by
    simpa using h bs.reverse
  intro xs
  induction xs with
  | nil => exact ⟨rfl,by decide⟩
  | cons x xs ih =>
    have s : number (xs.reverse ++ [x]) = 256 * number xs.reverse + x.toNat := by
      simp [number,List.foldl_append]
    have lt : x.toNat < 256 := x.isLt
    have div : (256 * number xs.reverse + x.toNat) / 256 = number xs.reverse := by omega
    have low : BitVec.ofNat 8 (256 * number xs.reverse + x.toNat) = x := by
      apply BitVec.toNat_inj.mp
      rw [BitVec.toNat_ofNat]
      omega
    rw [List.reverse_cons,List.length_append,List.length_singleton,s,be,div,low,ih.1,Nat.pow_succ]
    exact ⟨rfl,by omega⟩

def uint (s : Hash) : BitVec 256 := BitVec.ofNat 256 (number (List.ofFn s))

theorem uint_bytes (s : Hash) : be 32 (uint s).toNat = List.ofFn s := by
  have h := bytes_number (List.ofFn s)
  rw [List.length_ofFn] at h
  have fit : number (List.ofFn s) < 2^256 := h.2
  rw [uint,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  exact h.1

def abiWords (identity : Hash) (s : BitVec 256) : Buf :=
  List.ofFn identity ++ be 32 s.toNat

theorem abi_copy (r : Receipt) (i s : Hash)
    (d : r.digest = regs i) (x : r.statement = regs s) :
    copyOut (raw r) = abiWords i (uint s) := by
  rw [copy_exact,d,x,abi_input,abiWords,uint_bytes]

#print axioms digest_length
#print axioms copy_exact
#print axioms copy_halves
#print axioms return_exact
#print axioms bytes_number
#print axioms uint_bytes
#print axioms abi_copy
end V33.NativeRoute
