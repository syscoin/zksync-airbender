import NativeStatementColumns
import NativeResidue
import DrawLayout

/-! SYSCOIN. Instantiate the existing abstract sampler at the executable
ten-round hash. Reconcile the memory check with the exact six-limb tower
encoding. The cardinality result below counts the preimages of the raw
word reduction, without postulating independent digest blocks. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000
namespace RetainedEpilogue.Unified.Statement
open NC4.Sidecar (Word Words)
open NativeSampler
open Syscoin.BabyBear6.E39610A6

def encode (x : Word) : DrawLayout.Word := x.toFin
def asWord (x : DrawLayout.Word) : Word := BitVec.ofFin x
def digest (s : Seed) : DrawLayout.Digest := fun i => encode (s i)
def nonce (lo hi : Word) : DrawLayout.Nonce := ⟨packedNonce lo hi,(limbs lo hi).1⟩
def hash : DrawLayout.Hash := fun xs => digest (Blake.hashes.hash (xs.map asWord))
def result (s : Seed) (lo hi : Word) := DrawLayout.stream hash (digest s) (nonce lo hi)

theorem input (s : Seed) (lo hi : Word) :
    (DrawLayout.input (digest s) (nonce lo hi)).map asWord = List.ofFn s ++ [lo,hi] := by
  have l : DrawLayout.lo (nonce lo hi) = encode lo := Fin.ext (limbs lo hi).2.1
  have r : DrawLayout.hi (nonce lo hi) = encode hi := Fin.ext (limbs lo hi).2.2
  rw [DrawLayout.input,l,r,List.map_append,List.map_ofFn]
  rfl

theorem step (s : Seed) (k : Nat) :
    advance s (k+1) = Blake.hashes.hash (List.ofFn (advance s k)) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [advance,ih]
    rfl

theorem concrete (s : Seed) (lo hi : Word) (k : Nat) :
    result s lo hi k = digest (advance (workSeed s lo hi) k) := by
  induction k with
  | zero =>
    change digest (Blake.hashes.hash ((DrawLayout.input (digest s) (nonce lo hi)).map asWord)) = _
    rw [input]
    rfl
  | succ k ih =>
    change hash (List.ofFn (result s lo hi k)) = _
    rw [ih,step,hash,List.map_ofFn]
    rfl

theorem accepted_work {hdr : Words} {s : Seed} {lo hi : Word} (h : challengeOK hdr s lo hi) :
    DrawLayout.work (result s lo hi) < 8192 := by
  rw [←DrawLayout.memory_gate,DrawLayout.work,concrete]
  exact (challengeOK_iff.mp h).1

def stored (hdr : Words) (j : Fin 7) :=
  List.ofFn fun i : Fin 6 => (Ext.get (externalWords hdr) j.val i).toNat

def sample (s : Seed) (lo hi : Word) (j : Fin 7) :=
  words (DrawLayout.sample (result s lo hi) j.val)

theorem coefficient_words {hdr : Words} {s : Seed} {lo hi : Word}
    (h : challengeOK hdr s lo hi) (j : Fin 7) :
    (sample s lo hi j).map reduce = stored hdr j := by
  rw [stored,sample,words,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  dsimp only [Function.comp_apply,DrawLayout.sample,DrawLayout.position]
  rw [column h,concrete,(reduction _ (Fin.isLt _)).1,Nat.mul_comm 6 j.val,← Nat.add_assoc]
  rfl

theorem tower {hdr : Words} {s : Seed} {lo hi : Word}
    (h : challengeOK hdr s lo hi) (j : Fin 7) :
    Native.coeffs (Native.point (sample s lo hi j)) = stored hdr j ∧
    Native.point (stored hdr j) = Native.point (sample s lo hi j) := by
  have exactEncoding : Native.coeffs (Native.point (sample s lo hi j)) = stored hdr j :=
    (DrawLayout.coefficients (result s lo hi) j.val).trans (coefficient_words h j)
  exact ⟨exactEncoding,by rw [←exactEncoding,Native.point_coeffs]⟩

theorem possible {hdr : Words} {s : Seed} {lo hi : Word}
    (h : challengeOK hdr s lo hi) (j : Fin 7) :
    let xs := stored hdr j
    sample s lo hi j ∈ Residue.lifts xs ∧ (Residue.lifts xs).Nodup ∧
    (Residue.lifts xs).length =
      3 ^ xs.countP Residue.small * 2 ^ xs.countP (fun x => !Residue.small x) := by
  have rawDomain : ∀ x ∈ sample s lo hi j, x < limit := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (DrawLayout.sample (result s lo hi) j.val i).isLt
  dsimp only
  exact ⟨Residue.all_lifts.mpr ⟨rawDomain,coefficient_words h j⟩,Residue.distinct _,
    Residue.exact_count _ (by rw [←(tower h j).1];exact Native.coeffs_range _)⟩

/-- Exactly the six-u32 encodings of an accepted Ext6 value. -/
theorem exact_preimage {hdr : Words} {s : Seed} {lo hi : Word}
    (h : challengeOK hdr s lo hi) (j : Fin 7) (xs : List Nat) :
    xs ∈ Residue.lifts (stored hdr j) ↔ xs.length = 6 ∧
    (∀ x ∈ xs, x < limit) ∧ Native.point xs = Native.point (stored hdr j) := by
  rw [Residue.all_lifts]
  constructor
  · rintro ⟨dom,eq⟩
    have len := congrArg List.length eq
    rw [List.length_map,stored,List.length_ofFn] at len
    exact ⟨len,dom,by rw [← eq,← Native.exactPoint xs len dom,Native.point_coeffs]⟩
  · rintro ⟨len,dom,eq⟩
    refine ⟨dom,?_⟩
    rw [← Native.exactPoint xs len dom,eq,(tower h j).2,(tower h j).1]

#print axioms input
#print axioms concrete
#print axioms accepted_work
#print axioms coefficient_words
#print axioms tower
#print axioms possible
#print axioms exact_preimage
end RetainedEpilogue.Unified.Statement
