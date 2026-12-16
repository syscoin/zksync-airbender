import NativeFinalizedPayload

/-! SYSCOIN. Specialized to the direct 0.33 scheme-5 branch on 5757/57.
The prior record and fresh pending fields supply both the read and the
sender. The execution side recomputes its own statement from the decoded
packet and the expected chain settings. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
namespace V33.NativeRoute.Finalized
open V33.Guest (Buf Batch be keccak key outputStatement receiptId)
open NativeChain.Boundary (Hash typed)

/-- The host's counts are u64. SyscoinPoDA, SL 57 and chain 5757 are
fixed here. An absent system upgrade is encoded as the zero word. -/
structure Pending where
  number : BitVec 64
  state : Hash
  firstTime : BitVec 64
  lastTime : BitVec 64
  da : Hash
  l1 : BitVec 64
  l2 : BitVec 64
  priority : Hash
  logs : Hash
  upgrade : Option Hash
  dependencies : Hash

def guestBatch (old : Stored) (p : Pending) : Batch :=
  ⟨old.state,p.state,p.firstTime,p.lastTime,p.da,wide p.l1,wide p.l2,
    p.priority,p.logs,p.upgrade.getD zero,p.dependencies⟩

def packedOutput (p : Pending) : Buf :=
  be 8 p.firstTime.toNat ++ be 8 p.lastTime.toNat ++ word 5 ++
  List.ofFn p.da ++ word p.l1.toNat ++ word p.l2.toNat ++ List.ofFn p.priority ++
  List.ofFn p.logs ++ List.ofFn (p.upgrade.getD zero) ++ List.ofFn p.dependencies ++ word 57

theorem widen (x : BitVec 64) : (wide x).toNat = x.toNat := by
  rw [wide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact Nat.lt_trans x.isLt (by decide)

theorem output_fields (old : Stored) (p : Pending) :
    packedOutput p = Guest.out (guestBatch old p) ∧ (packedOutput p).length = 304 := by
  constructor
  · simp only [Guest.out,guestBatch,widen,packedOutput,word]
  · simp only [packedOutput,List.length_append,Guest.be_size,word_length,List.length_ofFn]

def intoStored (p : Pending) : Stored :=
  ⟨p.number,p.state,p.l1,p.priority,p.dependencies,p.logs,keccak (packedOutput p)⟩

def server (old : Stored) (p : Pending) (configHash : Hash) := keccak
  (List.ofFn old.state ++ List.ofFn p.state ++ List.ofFn configHash ++
    List.ofFn (keccak (packedOutput p)))

def configHash := keccak Guest.config

theorem server_statement (old : Stored) (p : Pending) :
    server old p configHash = outputStatement (guestBatch old p) := by
  rw [server,(output_fields old p).1]
  rfl

def settings (chain gas mode : Scalar) := keccak
  (scalar chain ++ word 0 ++ scalar gas ++ scalar mode)

theorem profile : settings 5757 (2^24) 0 = configHash := by
  unfold settings configHash Guest.config scalar word
  congr 2

def eraInput (chain gas mode : Scalar) (o : Opening) := uint (keccak
  (scalar o.prior ++ scalar o.next ++ List.ofFn (settings chain gas mode) ++ scalar o.commitment))

theorem era_statement (old : Stored) (p : Pending) :
    eraInput 5757 (2^24) 0 (projection old (intoStored p)) =
      uint (server old p configHash) := by
  rw [eraInput,profile]
  simp only [projection,intoStored,scalar,word,uint_bytes,server]

def eraCall (d : Address) (lo hi : Scalar) (call : Buf) : Option Buf :=
  (openCall d lo hi call).map (fun o => encode [eraInput 5757 (2^24) 0 o] [])

theorem era_calldata (d : Address) (old : Stored) (p : Pending) :
    eraCall d (wide p.number) (wide p.number) (proveCall d old (intoStored p)) =
      some (direct (outputStatement (guestBatch old p))) := by
  change eraCall d (wide (intoStored p).number) (wide (intoStored p).number) _ = _
  rw [eraCall,call_projection,Option.map_some,era_statement,server_statement]
  rfl

/-- On the specialized branch, both comparison values are hashes
represented by their bytes and the adjacency test does not wrap. -/
def prepare (d : Address) (old : Stored) (p : Pending) (config statement : Hash) :
    Option Buf :=
  if d ≠ 0 ∧ old.number.toNat + 1 = p.number.toNat ∧
      List.ofFn (server old p config) = List.ofFn statement
  then some (proveCall d old (intoStored p)) else none

theorem prepared {d : Address} {old : Stored} {p : Pending} {config statement : Hash}
    {bs : Buf} :
    prepare d old p config statement = some bs ↔
      d ≠ 0 ∧ old.number.toNat + 1 = p.number.toNat ∧
      server old p config = statement ∧ bs = proveCall d old (intoStored p) := by
  unfold prepare
  split
  · rename_i pass
    exact ⟨fun e => ⟨pass.1,pass.2.1,NativeChain.Boundary.ofFn_eq pass.2.2,
      (Option.some.inj e).symm⟩, fun h => congrArg some h.2.2.2.symm⟩
  · rename_i fail
    refine iff_of_false (by simp) ?_
    exact fun h => fail ⟨h.1,h.2.1,congrArg List.ofFn h.2.2.1⟩

theorem on_checked_statement (d : Address) (old : Stored) (p : Pending) :
    let s := outputStatement (guestBatch old p)
    (prepare d old p configHash s).bind (eraCall d (wide p.number) (wide p.number)) =
      if d ≠ 0 ∧ old.number.toNat + 1 = p.number.toNat then some (direct s) else none := by
  dsimp only
  rw [prepare,server_statement]
  simp only [and_true]
  split
  · rw [Option.bind_some,era_calldata]
  · rfl

#print axioms widen
#print axioms output_fields
#print axioms server_statement
#print axioms profile
#print axioms era_statement
#print axioms era_calldata
#print axioms prepared
#print axioms on_checked_statement
end V33.NativeRoute.Finalized
