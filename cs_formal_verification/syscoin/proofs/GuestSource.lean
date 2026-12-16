import GuestABI

/-!
SYSCOIN. A closed grammar for this one output hash. The guest checker compares
the rendered fragments to external source digests outside the kernel. The grammar
assumes the documented primitive types and library operations. This is not
a semantics for arbitrary Rust, Solidity, LLVM or generated machine code.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
namespace V33.Guest.Source

inductive Field
  | first | last | scheme | da | l1 | l2 | priority | logs | upgrade | interop | settlement

open Field

def layout := [first,last,scheme,da,l1,l2,priority,logs,upgrade,interop,settlement]

def rustField : Field → String
  | first => "&self.first_block_timestamp.to_be_bytes()"
  | last => "&self.last_block_timestamp.to_be_bytes()"
  | scheme => "[self.da_commitment_scheme as u8]"
  | da => "self.pubdata_commitment.as_u8_ref()"
  | l1 => "self.number_of_layer_1_txs.to_be_bytes::<32>()"
  | l2 => "self.number_of_layer_2_txs.to_be_bytes::<32>()"
  | priority => "self.priority_operations_hash.as_u8_ref()"
  | logs => "self.l2_logs_tree_root.as_u8_ref()"
  | upgrade => "self.upgrade_tx_hash.as_u8_ref()"
  | interop => "self.interop_roots_rolling_hash.as_u8_ref()"
  | settlement => "self.settlement_layer_chain_id.to_be_bytes::<32>()"

def rustUpdate (f : Field) : String :=
  let pad := match f with
    | scheme => "        // Encode DA commitment scheme as U256 BE\n        hasher.update([0u8; 31]);\n"
    | _ => ""
  pad ++ "        hasher.update(" ++ rustField f ++ ");\n"

def rust (fields : List Field) : String := String.join (fields.map rustUpdate)

def eraField : Field → String
  | first => "_newBatch.firstBlockTimestamp"
  | last => "_newBatch.lastBlockTimestamp"
  | scheme => "uint256(_newBatch.daCommitmentScheme)"
  | da => "_newBatch.daCommitment"
  | l1 => "_newBatch.numberOfLayer1Txs"
  | l2 => "_newBatch.numberOfLayer2Txs"
  | priority => "_newBatch.priorityOperationsHash"
  | logs => "_newBatch.l2LogsTreeRoot"
  | upgrade => "_expectedSystemContractUpgradeTxHash"
  | interop => "_newBatch.dependencyRootsRollingHash"
  | settlement => "_newBatch.slChainId"

def era (fields : List Field) : String :=
  "                " ++ String.intercalate ",\n                " (fields.map eraField) ++ "\n"

/-- Each side supplies its own values. Their agreement is required.
In particular the expected upgrade hash comes from Era, not the operator. -/
def field (b : Batch) (rustStyle : Bool) : Field → Buf
  | first => be 8 b.firstTime.toNat
  | last => be 8 b.lastTime.toNat
  | scheme => if rustStyle then List.replicate 31 0 ++ [5] else be 32 5
  | da => List.ofFn b.da
  | l1 => be 32 b.countL1.toNat
  | l2 => be 32 b.countL2.toNat
  | priority => List.ofFn b.priority
  | logs => List.ofFn b.logs
  | upgrade => List.ofFn b.upgrade
  | interop => List.ofFn b.interop
  | settlement => be 32 57

def packed (b : Batch) (rustStyle : Bool) : Buf := layout.flatMap (field b rustStyle)

theorem scheme_bytes : List.replicate 31 (0 : BitVec 8) ++ [5] = be 32 5 := by rfl

theorem both_match (b : Batch) : packed b true = out b ∧ packed b false = out b := by
  constructor <;> simp only [packed,layout,List.flatMap_cons,List.flatMap_nil,field,out,
    List.append_nil,Bool.false_eq_true,ite_true,ite_false,scheme_bytes,List.append_assoc]

/-- Fixed 16-byte timeline at the very start on either side. -/
theorem timeline (b : Batch) (side : Bool) :
    (packed b side).take 16 = be 8 b.firstTime.toNat ++ be 8 b.lastTime.toNat := by
  have hb : packed b side = out b := by cases side; exact (both_match b).2; exact (both_match b).1
  rw [hb]
  let timeline := be 8 b.firstTime.toNat ++ be 8 b.lastTime.toNat
  have h : timeline.length = 16 := by simp [timeline]
  unfold out
  rw [← h]
  simp only [timeline, List.append_assoc]
  rw [← List.append_assoc (be 8 b.firstTime.toNat) (be 8 b.lastTime.toNat)]
  exact List.take_left

#print axioms scheme_bytes
#print axioms both_match
#print axioms timeline
end V33.Guest.Source
