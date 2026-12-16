import NativeEpilogue

/-!
SYSCOIN. The post-memory, non-base UnifiedWithDelegation image check in
unified_circuit_statement.rs:213–296 and recursion_chain.rs:410–451,500–630.
This is a functional model of successful returns. It does not model panics,
resource use, or the order of reads on failure. The head, local meter and
64-word preimage are supplied by the surrounding reader.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

namespace RetainedEpilogue.FinalImage
open NativeChain
open NC4.Sidecar (Word Words)

/-- Milestones are parsed by NC1.decode. The four bits are 1, 2, 4 and 8. -/
def counters (s : NC1.Regs) : Prop :=
  (s.unrolled ≠ 0 → s.word % 2 = 1) ∧
  (s.unified ≠ 0 → s.word / 2 % 2 = 1) ∧
  (s.word / 4 % 2 = 1 → s.unified ≠ 0) ∧
  (s.compression ≠ 0 → s.word / 4 % 2 = 1) ∧
  s.compression ≤ 2 ∧
  (s.word / 8 % 2 = 1 → s.compression = 1)

instance (s : NC1.Regs) : Decidable (counters s) := by unfold counters; infer_instance

/-- In slot order, including both single and repeatable positions. An
occupied position need not be nonzero. The base has a separate presence check. -/
def emptySlots (s : NC1.Regs) (i : Image) : Prop :=
  (s.word % 2 ≠ 1 → List.ofFn i.unrolled = List.ofFn blank) ∧
  (s.unrolled = 0 → List.ofFn i.moreUnrolled = List.ofFn blank) ∧
  (s.word / 2 % 2 ≠ 1 → List.ofFn i.bridge = List.ofFn blank) ∧
  (s.unified = 0 → List.ofFn i.unified = List.ofFn blank) ∧
  (s.word / 4 % 2 ≠ 1 → List.ofFn i.firstCompression = List.ofFn blank) ∧
  (s.compression = 0 → List.ofFn i.moreCompression = List.ofFn blank) ∧
  (s.word / 8 % 2 ≠ 1 → List.ofFn i.finalCompression = List.ofFn blank)

instance (s : NC1.Regs) (i : Image) : Decidable (emptySlots s i) := by
  unfold emptySlots; infer_instance

/-- The successful counter update is RetainedEpilogue.advance. When the
bridge bit is absent the first record goes into the bridge slot, even
though the unified counter is also zero. Otherwise only the first repeat
writes the unified slot. Repeats compare all eight words. -/
def write (s : NC1.Regs) (i : Image) (id : Digest) : Option Image :=
  if List.ofFn i.app = List.ofFn blank ∨ s.word / 4 % 2 = 1 then none else
  if s.word / 2 % 2 = 1 then
    if 2^32 ≤ s.unified+1 then none else
    if s.unified = 0 then some {i with unified := id}
    else if List.ofFn id = List.ofFn i.unified then some i else none
  else if NC1.allowed (s.word ||| 2) then some {i with bridge := id}
  else none

def full (c : Checks) (digest : Words → Digest) (h : Words) (b : Word) (xs : Words) :
    Option Receipt := do
  let (s,total) ← NC1.inherit (unified h + b.toNat) (child h).wire
  let i := image xs
  if ¬ counters s ∨ ¬ emptySlots s i then none else
  if List.ofFn (c.hash i) ≠ List.ofFn (child h).digest then none else
  let next ← write s i (program digest h)
  let wire ← NC1.finish (advance s) total
  return ⟨(child h).statement,c.hash next,wire⟩

/-- The additional checks recoverable from the final preimage at Core's
positive round count. The slot at index 4 is unused on entry to round 1. -/
def clean (r : Nat) (i : Image) : Prop :=
  i.moreUnrolled = blank ∧ (r = 1 → i.unified = blank) ∧
  i.firstCompression = blank ∧ i.moreCompression = blank ∧ i.finalCompression = blank

private theorem eqBlank (d : Digest) : List.ofFn d = List.ofFn blank ↔ d = blank :=
  ⟨Boundary.ofFn_eq,congrArg List.ofFn⟩

theorem canonical_slots (k : Nat) (i : Image) :
    emptySlots ⟨0,k,0,3⟩ i ↔ clean (k+1) i := by
  simp only [emptySlots,eqBlank]
  simp [clean]

theorem canonical_counters (k : Nat) : counters ⟨0,k,0,3⟩ := by
  simp [counters]

/-- Both branches of the unified-with-delegation transition. -/
theorem transition (s : NC1.Regs) (i : Image) (id : Digest) :
    (if s.word / 2 % 2 = 1 then
       advance s = {s with unified := s.unified+1}
     else advance s = {s with word := s.word ||| 2}) ∧
    (∀ j, write s i id = some j →
      (j.app = i.app ∧ j.app ≠ blank) ∧
      (if s.word / 2 % 2 = 1 then
         (s.unified+1 < 2^32 ∧ j.unified = id ∧ j.bridge = i.bridge)
       else (NC1.allowed (s.word ||| 2) ∧ j.bridge = id ∧ j.unified = i.unified))) := by
  constructor
  · unfold advance; split <;> rfl
  intro j ok
  unfold write at ok
  split at ok
  · contradiction
  rename_i h
  have base : i.app ≠ blank := fun e => h (.inl (congrArg List.ofFn e))
  split at ok
  · rename_i bit
    rw [ite_eq_left bit]
    split at ok
    · contradiction
    rename_i size
    split at ok
    · cases Option.some.inj ok
      exact ⟨⟨rfl,base⟩,Nat.lt_of_not_le size,rfl,rfl⟩
    split at ok
    · rename_i same
      cases Option.some.inj ok
      exact ⟨⟨rfl,base⟩,Nat.lt_of_not_le size,(Boundary.ofFn_eq same).symm,rfl⟩
    contradiction
  · rename_i no
    rw [ite_eq_right no]
    split at ok
    · rename_i hm
      cases Option.some.inj ok
      exact ⟨⟨rfl,base⟩,hm,rfl,rfl⟩
    contradiction

#print axioms canonical_slots
#print axioms canonical_counters
#print axioms transition
end RetainedEpilogue.FinalImage
