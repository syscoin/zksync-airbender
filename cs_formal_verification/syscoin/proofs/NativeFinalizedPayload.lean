import NativeFinalizedRead

/-! SYSCOIN. The direct proof payload carries two inline nine-word tuples,
a single-element dynamic array and an empty proof. Project only the three
fields used by the ZKsync OS branch after checking the canonical framing.
Batch hash admission and storage correspondences are separate premises. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace V33.NativeRoute.Finalized
open V33.Guest (Buf)
open NativeChain.Boundary (Hash)

structure Stored where
  number : BitVec 64
  state : Hash
  l1 : BitVec 64
  priority : Hash
  dependencies : Hash
  logs : Hash
  commitment : Hash

def wide (x : BitVec 64) : Scalar := BitVec.ofNat 256 x.toNat

def fields (s : Stored) : Scalars :=
  [wide s.number,uint s.state,0,wide s.l1,uint s.priority,uint s.dependencies,
    uint s.logs,0,uint s.commitment]

/-- Offsets are measured from the tuple head, excluding the version byte. -/
def tuple (old next : Stored) : Scalars :=
  fields old ++ [11*32,21*32,1] ++ fields next ++ [0]

def proofPayload (old next : Stored) : Buf := 1 :: body (tuple old next)

theorem payload_length (old next : Stored) : (proofPayload old next).length = 705 := by
  rw [proofPayload,List.length_cons,(sizes _).1]
  rfl

structure Opening where
  prior : Scalar
  next : Scalar
  commitment : Scalar

def projection (old next : Stored) : Opening :=
  ⟨uint old.state,uint next.state,uint next.commitment⟩

/-- Specialization of the proof decoder to a canonical singleton with
no proof words. Only the accessed projection is returned. -/
def openTuple (lo hi : Scalar) (xs : Scalars) : Option Opening :=
  match xs with
  | [_,prior,_,_,_,_,_,_,_,a,b,n,bn,next,_,_,_,_,_,_,out,m] =>
    if a = 352 ∧ b = 672 ∧ n = 1 ∧ m = 0 ∧ bn = lo ∧ bn = hi
    then some ⟨prior,next,out⟩ else none
  | _ => none

def unpack (lo hi : Scalar) : Buf → Option Opening
  | [] => none
  | version :: rest =>
    if version = 1 then
      (readMany 22 rest).bind (fun p =>
        if p.2.isEmpty then openTuple lo hi p.1 else none)
    else none

theorem unpacked (old next : Stored) (lo hi : Scalar) :
    unpack lo hi (proofPayload old next) =
    if wide next.number = lo ∧ wide next.number = hi
      then some (projection old next) else none := by
  have decoded : readMany 22 (body (tuple old next)) = some (tuple old next,[]) :=
    many_iff.mpr ⟨rfl,(List.append_nil _).symm⟩
  rw [proofPayload,unpack,ite_eq_left rfl,decoded,Option.bind_some]
  simp only [List.isEmpty_nil,↓reduceIte,tuple,fields,List.cons_append,List.nil_append,openTuple,
    show (11*32 : Scalar) = 352 by decide,show (21*32 : Scalar) = 672 by decide,
    true_and,projection]

def proveId : Buf := [0x92,0x71,0xe4,0x50]

theorem prove_method :
    method "proveBatchesSharedBridge(address,uint256,uint256,bytes)" = proveId := by
  decide +kernel

def prefixBytes (diamond : Address) (lo hi : Scalar) : Buf :=
  proveId ++ word diamond.toNat ++ scalar lo ++ scalar hi ++ word 128 ++ word 705

def pad : Buf := List.replicate 31 0

def proveCall (diamond : Address) (old next : Stored) : Buf :=
  prefixBytes diamond (wide next.number) (wide next.number) ++ (proofPayload old next ++ pad)

theorem prefix_size (d : Address) (lo hi : Scalar) : (prefixBytes d lo hi).length = 164 := by
  simp only [prefixBytes,List.length_append,scalar,word_length]
  rfl

theorem total (diamond : Address) (old next : Stored) :
    (proveCall diamond old next).length = 900 := by
  rw [proveCall,List.length_append,prefix_size,List.length_append,payload_length,pad,
    List.length_replicate]

/-- Canonical call under an expected diamond and batch range. This is a
narrower decoder than the general contract ABI decoder. -/
def payloadFrom (diamond : Address) (lo hi : Scalar) (call : Buf) : Option Buf :=
  if call.take 164 == prefixBytes diamond lo hi && call.length == 900 &&
      (call.drop 164).drop 705 == pad
  then some ((call.drop 164).take 705) else none

private theorem sections (pre p : Buf) (hp : pre.length = 164) (hb : p.length = 705) :
    let call := pre ++ (p ++ pad)
    call.take 164 = pre ∧ (call.drop 164).take 705 = p ∧
    (call.drop 164).drop 705 = pad := by
  dsimp only
  rw [← hp,← hb,List.take_left,List.drop_left,List.take_left,List.drop_left]
  exact ⟨rfl,rfl,rfl⟩

theorem envelope (d : Address) (old next : Stored) :
    payloadFrom d (wide next.number) (wide next.number) (proveCall d old next) =
      some (proofPayload old next) := by
  obtain ⟨a,b,c⟩ := sections _ _ (prefix_size d (wide next.number) (wide next.number))
    (payload_length old next)
  rw [payloadFrom,total,proveCall,a,b,c]
  simp only [beq_self_eq_true,Bool.and_self,↓reduceIte]

def openCall (d : Address) (lo hi : Scalar) (call : Buf) : Option Opening :=
  (payloadFrom d lo hi call).bind (unpack lo hi)

theorem call_projection (d : Address) (old next : Stored) :
    openCall d (wide next.number) (wide next.number) (proveCall d old next) =
      some (projection old next) := by
  rw [openCall,envelope,Option.bind_some,unpacked,ite_eq_left ⟨rfl,rfl⟩]

#print axioms payload_length
#print axioms unpacked
#print axioms prove_method
#print axioms prefix_size
#print axioms total
#print axioms envelope
#print axioms call_projection
end V33.NativeRoute.Finalized
