import NativeFinalizedRead

/-! SYSCOIN. Runtime body extracted from the 993-byte creation code
pinned by Era 03ddca08. The three immutable slots begin at byte 72,
142 and 270. The artifact provenance and EVM CREATE semantics are
external. The actual Keccak calculation here uses the release key. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 850000
namespace V33.NativeRoute.Finalized
open V33.Guest (Buf be key keccak hashVector)
open NativeChain.Boundary (Hash)

def runtime (id : Hash) : Buf :=
  be 32 0x608060405234801561000f575f5ffd5b506004361061003f575f3560e01c8063 ++
  be 32 0x7f429cba146100435780639e8945d21461007d578063b864f5a9146100cc575b ++
  be 8 0x5f5ffd5b61006a7f ++
  List.ofFn id ++
  be 32 0x81565b6040519081526020015b60405180910390f35b60408051606760208083 ++
  be 6 0x01919091527f ++
  List.ofFn id ++
  be 32 0x828401528251808303840181526060909201909252805191012061006a565b61 ++
  be 32 0x00df6100da366004610272565b6100ef565b6040519015158152602001610074 ++
  be 32 0x565b5f6001841415806100ff57508115155b1561010b57505f610222565b5f7f ++
  List.ofFn id ++
  be 32 0x86865f81811061013f5761013f6102de565b9050602002013560405160200161 ++
  be 32 0x0160929190918252602082015260400190565b604080517fffffffffffffffff ++
  be 32 0xffffffffffffffffffffffffffffffffffffffffffffffe08184030181529190 ++
  be 32 0x5280516020909101209050801580159061021e57506040517f198a27aa000000 ++
  be 32 0x0000000000000000000000000000000000000000000000000081526004810182 ++
  be 32 0x9052819060679063198a27aa90602401602060405180830381865afa15801561 ++
  be 32 0x01f8573d5f5f3e3d5ffd5b505050506040513d601f19601f8201168201806040 ++
  be 32 0x525081019061021c919061030b565b145b9150505b949350505050565b5f5f83 ++
  be 32 0x601f84011261023a575f5ffd5b50813567ffffffffffffffff81111561025157 ++
  be 32 0x5f5ffd5b6020830191508360208260051b850101111561026b575f5ffd5b9250 ++
  be 32 0x929050565b5f5f5f5f60408587031215610285575f5ffd5b843567ffffffffff ++
  be 32 0xffffff81111561029b575f5ffd5b6102a78782880161022a565b909550935050 ++
  be 32 0x602085013567ffffffffffffffff8111156102c6575f5ffd5b6102d287828801 ++
  be 32 0x61022a565b95989497509550505050565b7f4e487b7100000000000000000000 ++
  be 32 0x0000000000000000000000000000000000005f52603260045260245ffd5b5f60 ++
  be 32 0x20828403121561031b575f5ffd5b505191905056fea264697066735822122034 ++
  be 32 0x5e346fadc17580eec44ac58bbeb0c382960da1ce1bcde40627881da4a147cb64 ++
  be 10 0x736f6c634300081c0033

theorem runtime_size : (runtime key).length = 856 := by
  decide +kernel

theorem runtime_digest : (hashVector (runtime key)).toList = runtimeDigest := by
  decide +kernel

theorem runtime_check : List.ofFn (keccak (runtime key)) = runtimeDigest := by
  rw [← runtime_digest,keccak,← Vector.toList_ofFn]
  apply congrArg Vector.toList
  ext i h
  rw [Vector.getElem_ofFn]
  rfl

theorem installed (r : Provider) (a : Deployment) (v : View)
    (chain : r.view v a.diamond [0x34,0x08,0xe4,0x70] = some (word 5757))
    (target : r.view v a.diamond [0x46,0x65,0x7f,0xe9] = some (word a.adapter.toNat))
    (code : r.code v a.adapter = some (runtime key))
    (vk : r.view v a.adapter [0x9e,0x89,0x45,0xd2] =
      some (List.ofFn (keccak (keyMaterial key)))) :
    preflight r a v = true := by
  have ne : runtime key ≠ [] := by
    intro eq
    have size := runtime_size
    rw [eq,List.length_nil] at size
    contradiction
  rw [key_bytes] at vk
  exact (preflight_iff _ _ _).mpr ⟨chain,target,⟨_,code,ne,runtime_check⟩,vk⟩

#print axioms runtime_size
#print axioms runtime_digest
#print axioms runtime_check
#print axioms installed
end V33.NativeRoute.Finalized
