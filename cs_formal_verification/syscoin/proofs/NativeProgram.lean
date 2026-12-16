import NativeUnifiedHash

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace V33.Pinned
open RetainedEpilogue.Unified
open NativeChain
open NC4.Sidecar (Word Words)

def digest (ws : Words) : Digest := (Blake.hashes.hash ws).get

def flatten (i : Image) : Words :=
  [i.app, i.unrolled, i.moreUnrolled, i.bridge, i.unified, i.firstCompression,
    i.moreCompression, i.finalCompression].flatMap List.ofFn

def imageHash (i : Image) : Digest := digest (flatten i)

def app : Digest := fun i =>
  (#[0x336f754a, 0x6550bb65, 0xc49d9dd, 0x9868e573,
     0xb3c8c774, 0x433b8957, 0xcd7a4dc2, 0x8a096caa] : Array Word)[i.val]?.getD 0

def unrolled : Digest := fun i =>
  (#[0xa399523e, 0xaadbfcb4, 0x170a5d2d, 0x1695374a,
     0x136e089b, 0x9e736a64, 0xc9b2670c, 0xb36eb328] : Array Word)[i.val]?.getD 0

def bridge : Digest := fun i =>
  (#[0x1f34f58b, 0xee400b30, 0xc95293be, 0xeda4b315,
     0xfffd0ab5, 0xe756d551, 0xa9e83cf0, 0x75282588] : Array Word)[i.val]?.getD 0

def unified : Digest := fun i =>
  (#[0x83d5ea54, 0x8a67aa6d, 0xe9195733, 0x55a3638f,
     0x7f457a57, 0xa1aec1f6, 0xda25a30a, 0xc0f65ef2] : Array Word)[i.val]?.getD 0

def approved := trusted app unrolled bridge unified

theorem image_length (i : Image) : (flatten i).length = 64 := by
  simp [flatten]

#print axioms image_length
end V33.Pinned
