import GuestMetadataCut
import Proven.KernelRfl

/-!
SYSCOIN. For a one-block job the ABI uses the same timestamp twice.
Use the time read from the machine, independently of the supplied batch.
The remaining commitments and transaction counts still come from that
batch. No successful exit or later guest computation is assumed here.
-/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

namespace V33.Guest.Metadata
open RV V33.Guest.Exit V33.Guest.Boot NativeChain.Boundary

def wireTime (f : Fields) : BitVec 64 := f 27 ++ f 26

/-- The low and high u32 limbs are stored in reverse address order. -/
def timestamp (s : State) : BitVec 64 :=
  read s.mem 0x22f8d68 4 ++ read s.mem 0x22f8d6c 4

def stamp (b : Batch) (time : BitVec 64) : Batch :=
  { b with firstTime := time, lastTime := time }

/-- Reconstruct the claim using both machine checkpoints. -/
def projected (header saved : State) (b : Batch) : Hash :=
  keccak (List.ofFn b.prior ++ List.ofFn b.next ++
    List.ofFn (keccak (machineConfig header)) ++ List.ofFn (keccak (out (stamp b (timestamp saved)))))

/-- Share each intermediate digest across all byte reads in the interpreter. -/
def projectedVector (header saved : State) (b : Batch) : Vector NC4.Sparse.Byte 32 :=
  let a := hashVector (machineConfig header)
  let c := hashVector (out (stamp b (timestamp saved)))
  hashVector (List.ofFn b.prior ++ List.ofFn b.next ++ List.ofFn a.get ++ List.ofFn c.get)

theorem projectedVector_eq (header saved : State) (b : Batch) :
    (projectedVector header saved b).get = projected header saved b := rfl

variable {image : ByteArray}

theorem extract_time (s : State) (f : Fields)
    (view : observe s = List.ofFn f) : timestamp s = wireTime f := by
  let pick := fun xs : List Word => (xs[27]?.getD 0) ++ (xs[26]?.getD 0)
  have lhs : timestamp s = pick (observe s) := by kernel_rfl
  have rhs : pick (List.ofFn f) = wireTime f := by kernel_rfl
  exact lhs.trans ((congrArg pick view).trans rhs)

theorem machine_time (ok : metadataOK image) (f : Fields) (rest : List Word) :
    timestamp (afterFields image f rest) = wireTime f :=
  extract_time _ _ (congrArg (fun q => q.2.2.2) (read_metadata ok f rest).2.2)

/-- Check timestamps before hashing. Equality of output hashes alone
would not permit this reverse direction. -/
theorem abi_iff (ok : metadataOK image) (f : Fields) (rest : List Word) (b : Batch) :
    out (stamp b (timestamp (afterFields image f rest))) = out b ↔
      b.firstTime = wireTime f ∧ b.lastTime = wireTime f := by
  rw [machine_time ok]
  constructor
  · intro h
    have same := encoded_eq (stamp b (wireTime f)) b rfl rfl h
    exact ⟨congrArg Batch.firstTime same.symm,congrArg Batch.lastTime same.symm⟩
  · rintro ⟨first,last⟩
    have same : stamp b (wireTime f) = b := by
      cases b
      simp only at first last
      simp only [stamp,first,last]
    rw [same]

/-- The timestamp and configuration fields come from a continuous run
on the same tape. Other batch fields are parameters. -/
theorem from_machine (ok : metadataOK image) (f : Fields) (rest : List Word) (b : Batch) :
    projected (afterHeader image (reply f rest)) (afterFields image f rest) b =
    outputStatement (stamp b (wireTime f)) := by
  have header : headerOK image := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  rw [projected,machine_time ok,config_bytes (read_config header (reply f rest)).2.2]
  rfl

theorem matched (ok : metadataOK image) (f : Fields) (rest : List Word) (b : Batch)
    (first : b.firstTime = wireTime f) (last : b.lastTime = wireTime f) :
    projected (afterHeader image (reply f rest)) (afterFields image f rest) b = outputStatement b := by
  have header : headerOK image := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  rw [projected,(abi_iff ok f rest b).mpr ⟨first,last⟩,
    config_bytes (read_config header (reply f rest)).2.2]
  rfl

#print axioms projectedVector_eq
#print axioms extract_time
#print axioms machine_time
#print axioms abi_iff
#print axioms from_machine
#print axioms matched
end V33.Guest.Metadata
