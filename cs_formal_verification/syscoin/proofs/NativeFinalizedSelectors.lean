import NativeRouteIndex
import GuestKeccak

/-! SYSCOIN. Exact selectors of the four view calls in Server check_at,
the inner Sysgeth query and the v33.2 verification-key commitment.
Each digest uses the already modeled Keccak permutation and byte padding. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
namespace V33.NativeRoute.Finalized
open V33.Guest (Buf be hashVector key)
open NativeChain.Boundary (Hash)

def signature (s : String) : Buf := s.toUTF8.data.toList.map UInt8.toBitVec
def method (s : String) := (hashVector (signature s)).toList.take 4
def verifyId : Buf := [0xb8,0x64,0xf5,0xa9]

theorem verify_method : method "verify(uint256[],uint256[])" = verifyId := by
  decide +kernel

theorem proof_method : method "receipt(bytes32)" = selector := by
  decide +kernel

theorem chain_method : method "getChainId()" = [0x34,0x08,0xe4,0x70] := by
  decide +kernel

theorem verifier_method : method "getVerifier()" = [0x46,0x65,0x7f,0xe9] := by
  decide +kernel

theorem vk_method : method "verificationKeyHash()" = [0x9e,0x89,0x45,0xd2] := by
  decide +kernel

def keyMaterial (recursion : Hash) := be 32 0x67 ++ List.ofFn recursion

def expectedVK : Buf :=
  be 32 0x784c21f27251e134f498cdc7fc48c6c59d4764c034077a16fc40aef49a5fc673

theorem verification_key :
    (hashVector (keyMaterial key)).toList = expectedVK := by
  decide +kernel

theorem key_bytes : List.ofFn (V33.Guest.keccak (keyMaterial key)) = expectedVK := by
  rw [← verification_key,V33.Guest.keccak,← Vector.toList_ofFn]
  apply congrArg Vector.toList
  ext i h
  rw [Vector.getElem_ofFn]
  rfl

theorem selector_arg (q : Hash) :
    method "receipt(bytes32)" ++ List.ofFn q = query q := by rw [proof_method];rfl

#print axioms verify_method
#print axioms proof_method
#print axioms chain_method
#print axioms verifier_method
#print axioms vk_method
#print axioms verification_key
#print axioms key_bytes
#print axioms selector_arg
end V33.NativeRoute.Finalized
