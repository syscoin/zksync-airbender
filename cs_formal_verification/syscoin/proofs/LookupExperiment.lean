import LookupBridge
import LookupPoles
import QueryReuse
import NativeExperiment

/-!
SYSCOIN. One table for the two digest lookup draw. Include every pole of
the modeled denominator list and every regular agreement with a nonzero
aggregate field discrepancy. All modeled faults outside those first-visit
hits are retained, separating changes of test on a repeated input.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1024
noncomputable section
namespace NativeSampler.DrawLayout.Paired
open Finset Ledger Ledger.QueryOracle Ledger.QueryOracle.History
open Syscoin.BabyBear6.E39610A6 Syscoin.BabyBear6.E39610A6.Native
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact

variable {extra : Nat}

abbrev Terms (plan : Plan extra) :=
  (h : Past (Key extra) Digest) → (k : Key extra) → List (L × LookupWork.Tuple (plan h k))

variable (plan : Plan extra) (xs : Terms plan) (ask : Strategy (Key extra) Digest) (q : Nat)

def listed : Events extra := fun h k => LookupWork.exceptions (xs h k)

def Within : Prop :=
  ∀ h k, (xs h k).length ≤ (lookupLayout (plan h k)).fractions

def paidHits : Finset (Key extra → Digest) :=
  Chain.exposure ask q (roots extra) (badPairs plan (listed plan xs)) (link extra)

def passing (f : Key extra → Digest) (s : Digest) (n : Nonce) (h : Past (Key extra) Digest) :=
  let k := root extra s n
  let d := stream (tableHash f) s n
  work d ≤ (limit - 1) >>> (table .ff09 (plan h k)).work ∧
    lookup d ∈ LookupWork.exceptions (xs h k)

theorem paid_first (f : Key extra → Digest) (s : Digest) (n : Nonce)
    (seenK : root extra s n ∈ seen ask f q [])
    (ok : passing plan xs f s n (before ask f (root extra s n) q [])) :
    f ∈ paidHits plan xs ask q :=
  Chain.at_root (in_roots extra s n)
    ((event plan (listed plan xs) ask f q s n).mpr ⟨seenK,ok⟩)

theorem lookup_calls (size : Within plan xs) :
    (paidHits plan xs ask q).card * 2^256 ≤
      (q * (25433366102802432 * 2^47) + (q - 25433366102802432 * 2^47)^2 / 4) * Fintype.card (Key extra → Digest) :=
  calls plan (listed plan xs) ask q fun h k => LookupWork.layout_exceptions (size h k)

def anyUse (f : Key extra → Digest) :=
  ∃ s n h, visit ask f h (root extra s n) q [] ∧ passing plan xs f s n h

open NativeChain.Experiment
variable {N : Type} (v : Profile) (out : (Key extra → Digest) → Outcome N)

def outside := univ.filter fun f => Fault v (out f) ∧ f ∉ paidHits plan xs ask q

def retested := (outside plan xs ask q v out).filter (anyUse plan xs ask q)

def remaining := (outside plan xs ask q v out).filter fun f => ¬ anyUse plan xs ask q f

theorem exact_residual :
    (outside plan xs ask q v out).card =
      (retested plan xs ask q v out).card + (remaining plan xs ask q v out).card :=
  (card_filter_add_card_filter_not _).symm

theorem retest_origin (f : Key extra → Digest) (hit : f ∈ retested plan xs ask q v out) :
    ∃ s n h, visit ask f h (root extra s n) q [] ∧ root extra s n ∈ h.map Prod.fst ∧
      passing plan xs f s n h ∧
      ¬ passing plan xs f s n (before ask f (root extra s n) q []) := by
  obtain ⟨unpaid,s,n,h,hist,pass⟩ := mem_filter.mp hit
  have miss := (mem_filter.mp unpaid).2.2
  obtain ⟨seenK,early⟩ := visit_origin ask f h (root extra s n) q [] hist
  have noFirst := mt (paid_first plan xs ask q f s n seenK) miss
  refine ⟨s,n,h,hist,?_,pass,noFirst⟩
  by_contra fresh
  rw [(early fresh).1] at noFirst
  exact noFirst pass

/-- One sufficient consistency criterion, stated on actual visits.
This is still an obligation for a concrete transcript binding. -/
theorem retest_zero (coherent : ∀ f s n h, visit ask f h (root extra s n) q [] →
    root extra s n ∈ h.map Prod.fst → passing plan xs f s n h →
    passing plan xs f s n (before ask f (root extra s n) q [])) :
    retested plan xs ask q v out = ∅ := by
  apply eq_empty_of_forall_notMem
  intro f h
  obtain ⟨s,n,past,hist,old,pass,miss⟩ := retest_origin plan xs ask q v out f h
  exact miss (coherent f s n past hist old pass)

/-- All other losses remain, including those in the projection from real
execution, unaffected by a bound for the lookup term alone. -/
theorem lookup_experiment (size : Within plan xs) :
    (failures v out).card * 2^256 ≤
      (q * (25433366102802432 * 2^47) + (q - 25433366102802432 * 2^47)^2 / 4) * Fintype.card (Key extra → Digest) +
      ((retested plan xs ask q v out).card + (remaining plan xs ask q v out).card) * 2^256 := by
  have cut : failures v out ⊆ paidHits plan xs ask q ∪ outside plan xs ask q v out := by
    intro f hf
    by_cases h : f ∈ paidHits plan xs ask q
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ f,
        false_implies_fault v (mem_filter.mp hf).2,h⟩)
  apply (Nat.mul_le_mul_right _ ((card_le_card cut).trans (card_union_le _ _))).trans
  rw [Nat.add_mul,exact_residual]
  exact Nat.add_le_add (lookup_calls plan xs ask q size) (Nat.le_refl _)

#print axioms paid_first
#print axioms lookup_calls
#print axioms exact_residual
#print axioms retest_origin
#print axioms retest_zero
#print axioms lookup_experiment
end NativeSampler.DrawLayout.Paired
end
