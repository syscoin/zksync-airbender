import JointBranch
import MemoryBridge

/-!
SYSCOIN. One tagged table. Primitive tags separate mathematical hash
functions. All purposes of the same function share each input and answer.
The second domain can, for example, be exact bounded Keccak byte strings.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 1024
noncomputable section
namespace NativeSampler.Joint
open Finset DrawLayout Ledger Ledger.QueryOracle Ledger.QueryOracle.History
open scoped Classical

abbrev Bytes (cap : Nat) := (n : Fin (cap+1)) × (Fin n.val → Fin 256)
abbrev Address (extra : Nat) (B : Type) := Paired.Key extra ⊕ B
abbrev Schedule (extra : Nat) (B : Type) := Rule (Address extra B) Digest Menu
abbrev Table (extra : Nat) (B : Type) := Address extra B → Digest

variable {extra : Nat} {B : Type}

def blake (f : Table extra B) (k : Paired.Key extra) := f (.inl k)

def branch (extra : Nat) (B : Type) (x : Digest) : Address extra B :=
  .inl (Paired.link extra x)

def start (extra : Nat) (B : Type) (s : Digest) (n : Nonce) : Address extra B :=
  .inl (Paired.root extra s n)

def IsRoot : Address extra B → Prop
  | .inl k => k ∈ Paired.roots extra
  | .inr _ => False

theorem branch_injective : Function.Injective (branch extra B) :=
  fun _ _ h => Paired.link_injective extra (Sum.inl.inj h)

theorem valid (s : Digest) (n : Nonce) : IsRoot (start extra B s n) :=
  Paired.in_roots _ _ _

theorem apart {k : Address extra B} (ready : IsRoot k) (x : Digest) :
    branch extra B x ≠ k := by
  intro eq
  subst k
  exact Paired.separate extra x ready

theorem same_stream (f : Table extra B) (n : Nat) (u : Paired.Key extra) :
    Block.run f (branch extra B) n (.inl u) =
      Block.run (blake f) (Paired.link extra) n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Block.run,Block.run,branch,ih]
    rfl

def exception (p : Schedule extra B) : QueryOracle.Joint.Test (Address extra B) Digest :=
  fun h k f => IsRoot k ∧ hit (p h k) (branch extra B) k f

variable [DecidableEq B]
def debitAt (p : Schedule extra B) : Rule (Address extra B) Digest Nat :=
  fun h k => if IsRoot k then
    debit (p h k) (Block.children (branch extra B) (QueryOracle.Joint.prior h)).card else 0

theorem metered (p : Schedule extra B) :
    QueryOracle.Joint.Priced (exception p) (debitAt p) := by
  intro h k pool avail fresh
  unfold debitAt
  by_cases root : IsRoot k
  · rw [ite_eq_left root]
    apply le_trans _ (summed (p h k) branch_injective (apart root) avail fresh)
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro f hf
    obtain ⟨a,_,b⟩ := QueryOracle.Joint.captured.mp hf
    exact QueryOracle.Joint.captured.mpr ⟨a,b⟩
  · rw [ite_eq_right root]
    have absent : QueryOracle.Joint.capture pool (exception p h k) = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun f hf => root (QueryOracle.Joint.captured.mp hf).2.1
    rw [absent,card_empty,Nat.zero_mul,Nat.mul_zero]

#print axioms branch_injective
#print axioms valid
#print axioms apart
#print axioms same_stream
#print axioms metered
end NativeSampler.Joint
end
