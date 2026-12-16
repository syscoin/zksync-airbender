import LookupWork
import BabyBear6Encoding

/-!
Native BLAKE2s draws at 589a85a9. The hash takes the active little-endian
u32 words, so list length distinguishes the ten-word nonce input from an
eight-word chaining input. Model the lookup draw (including zero work bits)
and the 19-bit memory draw. Memory's zero-work branch uses a different layout.
This is a word-level specification, with no Rust refinement, compression
correctness, freshness or independence assumption.

Rust references: transcript/src/blake2s.rs (nonce, hash chain, iterator),
verifier_generator/src/utils/transcript.rs (buffer and base offsets),
prover/src/definitions/mod.rs (six linear terms and one additive term).
-/
set_option autoImplicit false
namespace NativeSampler.DrawLayout
open Finset
open Syscoin.BabyBear6.E39610A6.Native

abbrev Word := Fin limit
abbrev Digest := Fin 8 → Word
abbrev Nonce := Fin (limit * limit)
abbrev Hash := List Word → Digest
abbrev Stream := Nat → Digest

def lo (n : Nonce) : Word := ⟨n.val % limit, Nat.mod_lt _ (by decide)⟩
def hi (n : Nonce) : Word := ⟨n.val / limit, (Nat.div_lt_iff_lt_mul (by decide)).2 n.isLt⟩
def input (s : Digest) (n : Nonce) := List.ofFn s ++ [lo n, hi n]

theorem nonce_words (n : Nonce) :
    (lo n).val + limit * (hi n).val = n.val := Nat.mod_add_div _ _

theorem input_injective {s t : Digest} {n m : Nonce} (eq : input s n = input t m) :
    s = t ∧ n = m := by
  obtain ⟨seeds, limbs⟩ := List.append_inj eq (by simp)
  obtain ⟨l, h⟩ := List.cons.inj limbs
  apply And.intro (List.ofFn_injective seeds)
  apply Fin.ext
  rw [← nonce_words n, ← nonce_words m, l, (List.cons.inj h).1]

theorem input_lengths (s t : Digest) (n : Nonce) :
    (input s n).length = 10 ∧ (List.ofFn t).length = 8 ∧ input s n ≠ List.ofFn t := by
  have len : (input s n).length = 10 := by simp [input]
  exact ⟨len, List.length_ofFn, fun eq => by simp [eq] at len⟩

def chain (H : Hash) (first : Digest) : Stream
  | 0 => first
  | k+1 => H (List.ofFn (chain H first k))

def stream (H : Hash) (s : Digest) (n : Nonce) := chain H (H (input s n))

theorem recurrence (H : Hash) (s : Digest) (n : Nonce) (k : Nat) :
    stream H s n 0 = H (input s n) ∧
    stream H s n (k+1) = H (List.ofFn (stream H s n k)) := ⟨rfl, rfl⟩

def work (d : Stream) := (d 0 0).val

theorem work_check (d : Stream) {bits : Nat} (ok : bits ≤ 32) :
    work d ≤ (limit - 1) >>> bits ↔ work d < 2^(32-bits) := by
  rw [Nat.shiftRight_eq_div_pow, LookupWork.threshold ok]

theorem memory_gate (d : Stream) :
    work d ≤ (limit - 1) >>> 19 ↔ work d < 8192 := work_check d (by decide : 19 ≤ 32)

def position (i : Nat) (j : Fin 6) : Nat × Fin 8 :=
  let k := 1 + i * 6 + j.val
  (k / 8, ⟨k % 8, Nat.mod_lt _ (by decide)⟩)

theorem positions (i i' : Nat) (j j' : Fin 6) :
    position i j ≠ (0,0) ∧ (position i j = position i' j' ↔ i = i' ∧ j = j') := by
  simp only [Ne, position, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
  omega

def sample (d : Stream) (i : Nat) : Draw limit :=
  fun j => d (position i j).1 (position i j).2

attribute [local irreducible] limit support LookupWork.all LookupWork.domain

theorem in_support (d : Stream) (i : Nat) : words (sample d i) ∈ support limit := by
  rw [support]
  exact mem_image.mpr ⟨sample d i, mem_univ _, rfl⟩

theorem coefficients (d : Stream) (i : Nat) :
    coeffs (point (words (sample d i))) = (words (sample d i)).map reduce :=
  exactPoint _ (valid (in_support d i)).1 (valid (in_support d i)).2

def lookup (d : Stream) : LookupWork.Pair := (words (sample d 0), words (sample d 1))

theorem lookup_trial (d : Stream) : (work d, lookup d) ∈ LookupWork.all := by
  rw [LookupWork.all, LookupWork.domain, mem_product, mem_product, mem_range]
  exact ⟨(d 0 0).isLt, in_support d 0, in_support d 1⟩

theorem lookup_gate (d : Stream) (bits : Nat) (event : Finset LookupWork.Pair) :
    (work d, lookup d) ∈ LookupWork.trials bits event ↔
      work d ≤ (limit - 1) >>> bits ∧ lookup d ∈ event := by
  rw [LookupWork.trials, mem_product, LookupWork.accepted, mem_filter, mem_range,
    Nat.shiftRight_eq_div_pow]
  exact and_congr (and_iff_right (d 0 0).isLt) Iff.rfl

/-- α, then the additive challenge. The second sample crosses a digest boundary. -/
theorem lookup_words (d : Stream) :
    lookup d = ([(d 0 1).val,(d 0 2).val,(d 0 3).val,(d 0 4).val,(d 0 5).val,(d 0 6).val],
      [(d 0 7).val,(d 1 0).val,(d 1 1).val,(d 1 2).val,(d 1 3).val,(d 1 4).val]) := rfl

/-- Address, timestamp and value (low then high), then the additive term. -/
def memory (d : Stream) : (Fin 6 → List Nat) × List Nat :=
  (fun i => words (sample d i.val), words (sample d 6))

/-- TranscriptStateU32Iterator advances only on demand at the digest boundary.
Return the last digest, as into_seed does when the iterator is dropped. -/
def consume (d : Stream) : Nat → Nat → Nat → List Nat × Digest
  | 0, i, _ => ([], d i)
  | k+1, i, off =>
    if h : off < 8 then
      let rest := consume d k i (off + 1)
      ((d i ⟨off,h⟩).val :: rest.1, rest.2)
    else
      let rest := consume d k (i+1) 1
      ((d (i+1) 0).val :: rest.1, rest.2)

/-- Whole-digest buffer, rounded up from 1 + 6n words. -/
def buffer (d : Stream) (n : Nat) :=
  (List.range ((1 + n*6 + 7) / 8)).flatMap fun i => List.ofFn fun j => (d i j).val

theorem lookup_layout (d : Stream) :
    let used := work d :: (lookup d).1 ++ (lookup d).2
    consume d 13 0 0 = (used, d 1) ∧
    buffer d 2 = used ++ [(d 1 5).val,(d 1 6).val,(d 1 7).val] := by
  exact ⟨rfl, rfl⟩

theorem memory_layout (d : Stream) :
    let used := work d :: (List.ofFn (memory d).1).flatten ++ (memory d).2
    consume d 43 0 0 = (used, d 5) ∧
    buffer d 7 = used ++ [(d 5 3).val,(d 5 4).val,(d 5 5).val,(d 5 6).val,(d 5 7).val] := by
  exact ⟨rfl, rfl⟩

private theorem upper (n : Nat) : Fintype.card (Fin 8 → Fin n) = n ^ 8 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- For a fixed hash all outputs factor through the first digest. -/
theorem range_bound {B : Type} [DecidableEq B] (H : Hash) (project : Stream → B) :
    ∃ S : Finset B, (∀ s n, project (stream H s n) ∈ S) ∧
      S.card ≤ 2^256 := by
  refine ⟨univ.image (fun d : Digest => project (chain H d)), fun s n =>
    mem_image.mpr ⟨H (input s n), mem_univ _, rfl⟩, card_image_le.trans ?_⟩
  rw [card_univ, upper]
  decide +kernel

/-- The lookup pair alone ranges over fewer values than the full ideal pair space. -/
theorem lookup_range (H : Hash) :
    ∃ S : Finset LookupWork.Pair, (∀ s n, lookup (stream H s n) ∈ S) ∧
      S.card < LookupWork.domain.card := by
  obtain ⟨S, cover, size⟩ := range_bound H lookup
  exact ⟨S, cover, size.trans_lt (by rw [LookupWork.pairs]; decide +kernel)⟩

#print axioms nonce_words
#print axioms input_injective
#print axioms input_lengths
#print axioms recurrence
#print axioms work_check
#print axioms memory_gate
#print axioms positions
#print axioms in_support
#print axioms coefficients
#print axioms lookup_trial
#print axioms lookup_gate
#print axioms lookup_words
#print axioms lookup_layout
#print axioms memory_layout
#print axioms range_bound
#print axioms lookup_range
end NativeSampler.DrawLayout
