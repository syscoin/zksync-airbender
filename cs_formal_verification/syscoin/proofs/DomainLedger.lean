import JointResources
import DomainCollision

/-!
SYSCOIN. Separate resource limits for the two primitive domains.
Use a single strategy, history and table. No independence of the selected
events is needed. The coincidence term here is for same-primitive outputs.
A caller needing cross-tag equality can use the full-scope price instead.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 1024
noncomputable section
namespace NativeSampler.Joint
open Finset DrawLayout Ledger Ledger.QueryOracle Ledger.QueryOracle.History
open scoped Classical
attribute [local irreducible] limit Fintype.card

abbrev Event (extra : Nat) (B : Type) := QueryOracle.Joint.Test (Address extra B) Digest
abbrev Cost (extra : Nat) (B : Type) := Rule (Address extra B) Digest Nat

structure Limits where
  lookupUnits : Nat
  memoryTests : Nat
  lookupOnly : Nat
  priorLinks : Nat
  blakeQueries : Nat
  keccakQueries : Nat

def Limits.challenges (b : Limits) :=
  (b.lookupUnits + b.memoryTests * program) * 2^47 + b.lookupOnly * b.priorLinks

def Limits.localPrice (b : Limits) :=
  b.challenges + (b.blakeQueries.choose 2 + b.keccakQueries.choose 2)

def Limits.fullPrice (b : Limits) :=
  b.challenges + (b.blakeQueries + b.keccakQueries).choose 2

variable {extra : Nat} {B : Type} [DecidableEq B] [Fintype B]

def firstDomain (extra : Nat) (B : Type) [Fintype B] :=
  (univ : Finset (Address extra B)).filter fun k => k.isLeft

def secondDomain (extra : Nat) (B : Type) [Fintype B] :=
  (univ : Finset (Address extra B)).filter fun k => k.isRight

def localDup : Event extra B :=
  fun h k f => QueryOracle.Joint.duplicate (firstDomain extra B) h k f ∨
    QueryOracle.Joint.duplicate (secondDomain extra B) h k f

def localCost : Cost extra B :=
  fun h k => QueryOracle.Joint.countPairs (firstDomain extra B) h k +
    QueryOracle.Joint.countPairs (secondDomain extra B) h k

theorem same_primitive :
    QueryOracle.Joint.Priced (localDup (extra := extra) (B := B)) localCost :=
  QueryOracle.Joint.either (QueryOracle.Joint.duplicate_price _)
    (QueryOracle.Joint.duplicate_price _)

variable (p : Schedule extra B) (ask : Strategy (Address extra B) Digest) (q : Nat)
    (b : Limits) (f : Table extra B)

def Fits : Prop :=
  units p ask q f ≤ b.lookupUnits ∧ tests p ask q f ≤ b.memoryTests ∧
  shortWalks p ask q f ≤ b.lookupOnly ∧ children ask q f ≤ b.priorLinks ∧
  (seen ask f q [] ∩ firstDomain extra B).card ≤ b.blakeQueries ∧
  (seen ask f q [] ∩ secondDomain extra B).card ≤ b.keccakQueries

theorem shared_price (room : 5*b.priorLinks+10 ≤ program * 2^46)
    (ok : Fits p ask q b f) :
    QueryOracle.Joint.bill ask q (debitAt p) f ≤ b.challenges := by
  obtain ⟨l,m,r,c,_⟩ := ok
  exact (compact p ask q f b.priorLinks c room).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add l (Nat.mul_le_mul_right _ m)))
      (Nat.mul_le_mul_right _ r))

theorem scoped_price (ok : Fits p ask q b f) :
    QueryOracle.Joint.bill ask q localCost f ≤ b.blakeQueries.choose 2 + b.keccakQueries.choose 2 := by
  obtain ⟨_,_,_,_,u,v⟩ := ok
  have first := QueryOracle.Joint.pair_bill ask q f (firstDomain extra B)
  have second := QueryOracle.Joint.pair_bill ask q f (secondDomain extra B)
  unfold localCost QueryOracle.Joint.bill
  rw [sum_add_distrib]
  exact Nat.add_le_add (first.le.trans (Nat.choose_le_choose 2 u))
    (second.le.trans (Nat.choose_le_choose 2 v))

theorem domain_partition (s : Finset (Address extra B)) :
    s.card = (s ∩ firstDomain extra B).card + (s ∩ secondDomain extra B).card := by
  have cover : s = s ∩ firstDomain extra B ∪ s ∩ secondDomain extra B := by
    ext k
    cases k <;> simp [firstDomain,secondDomain]
  have apart : Disjoint (s ∩ firstDomain extra B) (s ∩ secondDomain extra B) := by
    apply disjoint_left.mpr
    intro k
    cases k <;> simp [firstDomain,secondDomain]
  exact (congrArg Finset.card cover).trans (card_union_of_disjoint apart)

theorem all_scopes (ok : Fits p ask q b f) :
    QueryOracle.Joint.bill ask q (QueryOracle.Joint.countPairs univ) f ≤
      (b.blakeQueries + b.keccakQueries).choose 2 := by
  obtain ⟨_,_,_,_,u,v⟩ := ok
  rw [QueryOracle.Joint.pair_bill,inter_univ]
  exact Nat.choose_le_choose 2 ((domain_partition _).le.trans (Nat.add_le_add u v))

#print axioms same_primitive
#print axioms shared_price
#print axioms scoped_price
#print axioms domain_partition
#print axioms all_scopes
end NativeSampler.Joint
end
