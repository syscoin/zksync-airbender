import NativeUnifiedRound

/-! SYSCOIN. The Sec152 memory-delegation check uses a ten-round
BLAKE2s digest of the eight-word memory seed and the low/high nonce
words. The first digest lane is checked as an unsigned word, then
discarded. The next 42 raw lanes are reduced as Montgomery encodings.
The last five lanes of the sixth digest remain unused. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace RetainedEpilogue.Unified.Statement
open NC4.Sidecar (Word Words)

def workBits : Nat := 19
def threshold := (2^32-1 : Nat) >>> workBits

def packedNonce (lo hi : Word) : Nat := lo.toNat + hi.toNat*2^32

theorem limbs (lo hi : Word) :
    packedNonce lo hi < 2^64 ∧ packedNonce lo hi % 2^32 = lo.toNat ∧
    packedNonce lo hi / 2^32 = hi.toNat := by
  have l := lo.isLt
  have h := hi.isLt
  unfold packedNonce
  omega

def workSeed (seed : Seed) (lo hi : Word) : Seed :=
  Blake.hashes.hash (List.ofFn seed ++ [lo,hi])

def raw (p : Seed) : Words :=
  (((Gkr.draw Blake.hashes p 6).1).drop 1).take 42

def challenges (p : Seed) : Words := (raw p).map reduceRaw

def challengeOK (hdr : Words) (seed : Seed) (lo hi : Word) : Bool :=
  let p := workSeed seed lo hi
  decide ((p 0).toNat ≤ threshold) && externalWords hdr == challenges p

theorem work_bits : threshold = 8191 ∧ (threshold + 1)*2^workBits = 2^32 := by
  decide +kernel

theorem challengeOK_iff {hdr : Words} {seed : Seed} {lo hi : Word} :
    challengeOK hdr seed lo hi = true ↔
    ((workSeed seed lo hi) 0).toNat ≤ 8191 ∧
    externalWords hdr = challenges (workSeed seed lo hi) := by
  simp only [challengeOK,work_bits.1,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]

theorem raw_length (p : Seed) : (raw p).length = 42 := by
  have h (s : Seed) (n : Nat) : (Gkr.draw Blake.hashes s n).1.length = 8*n := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      rw [Gkr.draw]
      split
      · subst n; simp
      · rw [List.length_append,List.length_ofFn,ih]; omega
  rw [raw,List.length_take,List.length_drop,h]
  rfl

theorem canonical_draw (p : Seed) :
    (challenges p).length = 42 ∧ (challenges p).all canonical = true := by
  refine ⟨by rw [challenges,List.length_map,raw_length],List.all_eq_true.mpr ?_⟩
  intro w hw
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
  rw [canonical,decide_eq_true_eq,(reduce_raw x).1]
  exact Nat.mod_lt _ (by decide +kernel)

#print axioms limbs
#print axioms work_bits
#print axioms challengeOK_iff
#print axioms raw_length
#print axioms canonical_draw
end RetainedEpilogue.Unified.Statement
