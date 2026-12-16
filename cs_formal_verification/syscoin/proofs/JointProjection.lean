import TaggedModel

/-! SYSCOIN. Identify the two tests of a shared input with the existing
work word, signed tuple event and memory equality models. Both consult the
same function on the same bytes, even when another primitive is interleaved. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 1024
noncomputable section
namespace NativeSampler.Joint
open Finset DrawLayout Ledger Ledger.QueryOracle
open Syscoin.BabyBear6.E39610A6
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] limit support LookupWork.accepted Fintype.card
variable {extra : Nat} {B : Type}

def lookupIssue (d : Stream) (x : Lookup) :=
  work d ≤ (limit-1) >>> (table .ff09 x.kind).work ∧
  lookup d ∈ LookupWork.exceptions x.terms

def memoryIssue (d : Stream) (t : Memory.Trace) :=
  work d ≤ (limit-1) >>> 19 ∧ t.reads ≠ t.writes ∧
    Memory.accumulated (Memory.value Native.encoding) (Memory.challenges d) t.reads =
    Memory.accumulated (Memory.value Native.encoding) (Memory.challenges d) t.writes

def shared (f : Table extra B) (s : Digest) (n : Nonce) :=
  stream (Paired.tableHash (blake f)) s n

theorem pair_test (f : Table extra B) (s : Digest) (n : Nonce) (x : Lookup) :
    let k := start extra B s n
    (f k, f (branch extra B (f k))) ∈ x.bad ↔ lookupIssue (shared f s n) x := by
  change ((blake f) (Paired.root extra s n),
    (blake f) (Paired.link extra ((blake f) (Paired.root extra s n)))) ∈
    x.bad ↔ _
  rw [Lookup.bad,Paired.covered,mem_filter,and_iff_right (mem_univ _),
    Paired.project_exact,lookup_gate]
  rfl

theorem six_test (f : Table extra B) (s : Digest) (n : Nonce) (t : Memory.Trace) :
    Block.run f (branch extra B) 6 (start extra B s n) ∈ Memory.paid t ↔
      memoryIssue (shared f s n) t := by
  rw [start,same_stream]
  exact Memory.test (blake f) t s n

theorem union_test (m : Menu) (f : Table extra B) (s : Digest) (n : Nonce) :
    hit m (branch extra B) (start extra B s n) f ↔
      (∃ x ∈ m.lookups, lookupIssue (shared f s n) x) ∨
      (∃ t ∈ m.memories, memoryIssue (shared f s n) t) := by
  unfold hit
  simp only [pair_test f s n,six_test f s n]

def Includes (big small : Menu) :=
  small.lookups ⊆ big.lookups ∧ small.memories ⊆ big.memories

theorem enlarge {m u : Menu} (sub : Includes u m) (f : Table extra B)
    (k : Address extra B) (yes : hit m (branch extra B) k f) :
    hit u (branch extra B) k f := by
  rcases yes with ⟨x,h,e⟩|⟨t,h,e⟩
  · exact Or.inl ⟨x,sub.1 h,e⟩
  · exact Or.inr ⟨t,sub.2 h,e⟩

#print axioms pair_test
#print axioms six_test
#print axioms union_test
#print axioms enlarge
end NativeSampler.Joint
end
