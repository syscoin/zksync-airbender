import DrawLayout
import QueryHistory

/-!
SYSCOIN. A single table, keyed by exact bounded lists of u32s, including
their lengths. A caller can use the same table for any other queries of
up to 10 + extra words. No extra domain separation by purpose.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace NativeSampler.DrawLayout.Paired
open Finset
open scoped Classical

abbrev Key (extra : Nat) := (n : Fin (extra+11)) × (Fin n.val → Word)

def key (extra : Nat) (xs : List Word) (h : xs.length ≤ extra+10) : Key extra :=
  ⟨⟨xs.length,Nat.lt_succ_of_le h⟩,xs.get⟩

def unpack {extra : Nat} (k : Key extra) : List Word := List.ofFn k.2

theorem recover (extra : Nat) (xs : List Word) (h : xs.length ≤ extra+10) :
    unpack (key extra xs h) = xs := List.ofFn_get _

def root (extra : Nat) (s : Digest) (n : Nonce) : Key extra :=
  key extra (input s n) (by simp [input])

def link (extra : Nat) (x : Digest) : Key extra :=
  key extra (List.ofFn x) (by simp)

theorem link_injective (extra : Nat) : Function.Injective (link extra) := by
  intro x y h
  have eq := congrArg unpack h
  rw [link,link,recover,recover] at eq
  exact List.ofFn_injective eq

theorem root_eq (extra : Nat) (s t : Digest) (n m : Nonce) :
    root extra s n = root extra t m ↔ s = t ∧ n = m := by
  constructor
  · intro h
    have eq := congrArg unpack h
    rw [root,root,recover,recover] at eq
    exact input_injective eq
  · rintro ⟨rfl,rfl⟩
    rfl

def roots (extra : Nat) : Finset (Key extra) :=
  univ.filter fun k => k.1.val = 10

theorem in_roots (extra : Nat) (s : Digest) (n : Nonce) :
    root extra s n ∈ roots extra :=
  mem_filter.mpr ⟨mem_univ _,(input_lengths s s n).1⟩

theorem separate (extra : Nat) (x : Digest) : link extra x ∉ roots extra := by
  intro h
  have err : (List.ofFn x).length = 10 := (mem_filter.mp h).2
  simp at err

/-- The default is unreachable on a modeled lookup. Only lengths through
10 + extra participate in the finite oracle experiment. -/
def tableHash {extra : Nat} (f : Key extra → Digest) : Hash := fun xs =>
  if h : xs.length ≤ extra+10 then f (key extra xs h) else fun _ => ⟨0,by decide⟩

theorem lookup_prefix {extra : Nat} (f : Key extra → Digest) (s : Digest) (n : Nonce) :
    let d := stream (tableHash f) s n
    let k := root extra s n
    d 0 = f k ∧ d 1 = f (link extra (f k)) := by
  have nonce : tableHash f (input s n) = f (root extra s n) := by
    rw [tableHash,dite_eq_left (by simp [input])]
    rfl
  have chainStep (x : Digest) : tableHash f (List.ofFn x) = f (link extra x) := by
    rw [tableHash,dite_eq_left (by simp)]
    rfl
  obtain ⟨first,next⟩ := recurrence (tableHash f) s n 0
  exact ⟨first.trans nonce,next.trans ((chainStep _).trans (by rw [first,nonce]))⟩

#print axioms recover
#print axioms link_injective
#print axioms root_eq
#print axioms in_roots
#print axioms separate
#print axioms lookup_prefix
end NativeSampler.DrawLayout.Paired
end
