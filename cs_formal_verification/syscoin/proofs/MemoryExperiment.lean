import MemoryBridge
import NativeExperiment
import QueryReuse

/-!
SYSCOIN. One shared memory test chosen before a first root answer.
A repeated input tested against a different list may need new payment.
Any other native fault is charged at full mass. This theorem places
no bound on either residual or on concrete Fiat–Shamir queries.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 900
noncomputable section
namespace NativeSampler.Memory
open DrawLayout DrawLayout.Paired Ledger Ledger.QueryOracle Ledger.QueryOracle.History Finset
open NativeChain.Experiment
open scoped Classical
attribute [local irreducible] limit support LookupWork.accepted Fintype.card

variable {extra : Nat} (plan : Plan extra) (ask : Strategy (Key extra) Digest) (q : Nat)

theorem room_large {q : Nat} (size : q ≤ 2^93) : 5*q + 15 ≤ program * 2^46 :=
  (Nat.add_le_add_right (Nat.mul_le_mul_left 5 size) 15).trans (by decide +kernel)

def passes (f : Key extra → Digest) (s : Digest) (n : Nonce) (h : Past (Key extra) Digest) :=
  received f s n ∈ paid (plan h (root extra s n))

theorem counted (f : Key extra → Digest) (s : Digest) (n : Nonce)
    (used : root extra s n ∈ seen ask f q [])
    (hit : passes plan f s n (before ask f (root extra s n) q [])) :
    f ∈ firstHits plan ask q :=
  mem_biUnion.mpr ⟨_,in_roots extra s n,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,used⟩,hit⟩⟩

def anytime (f : Key extra → Digest) :=
  ∃ s n h, visit ask f h (root extra s n) q [] ∧ passes plan f s n h

variable {N : Type} (v : Profile) (out : (Key extra → Digest) → Outcome N)
def unpaid := univ.filter fun f => Fault v (out f) ∧ f ∉ firstHits plan ask q

def retest := (unpaid plan ask q v out).filter (anytime plan ask q)
def other := (unpaid plan ask q v out).filter fun f => ¬ anytime plan ask q f

theorem split_loss : (unpaid plan ask q v out).card =
    (retest plan ask q v out).card + (other plan ask q v out).card :=
  (card_filter_add_card_filter_not _).symm

theorem changed (f : Key extra → Digest) (hit : f ∈ retest plan ask q v out) :
    ∃ s n h, visit ask f h (root extra s n) q [] ∧ root extra s n ∈ h.map Prod.fst ∧
      passes plan f s n h ∧ ¬ passes plan f s n (before ask f (root extra s n) q []) := by
  obtain ⟨lost,s,n,h,hist,pass⟩ := mem_filter.mp hit
  obtain ⟨used,early⟩ := visit_origin ask f h (root extra s n) q [] hist
  have miss := mt (counted plan ask q f s n used) (mem_filter.mp lost).2.2
  refine ⟨s,n,h,hist,?_,pass,miss⟩
  by_contra fresh
  rw [(early fresh).1] at miss
  exact miss pass

theorem same_trace (coherent : ∀ f s n h, visit ask f h (root extra s n) q [] →
    root extra s n ∈ h.map Prod.fst →
    plan h (root extra s n) = plan (before ask f (root extra s n) q []) (root extra s n)) :
    retest plan ask q v out = ∅ := by
  apply eq_empty_of_forall_notMem
  intro f hit
  obtain ⟨s,n,h,hist,old,pass,miss⟩ := changed plan ask q v out f hit
  unfold passes at pass
  rw [coherent f s n h hist old] at pass
  exact miss pass

theorem failure_bound (room : 5*q + 15 ≤ program * 2^46) :
    (failures v out).card * 2^209 ≤ Fintype.card (Key extra → Digest) * q * program +
      ((retest plan ask q v out).card + (other plan ask q v out).card) * 2^209 := by
  have cut : failures v out ⊆ firstHits plan ask q ∪ unpaid plan ask q v out := by
    intro f hf
    by_cases h : f ∈ firstHits plan ask q
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ f,
        false_implies_fault v (mem_filter.mp hf).2,h⟩)
  apply (Nat.mul_le_mul_right _ ((card_le_card cut).trans (card_union_le _ _))).trans
  rw [Nat.add_mul,split_loss]
  exact Nat.add_le_add (credited plan ask q room) (Nat.le_refl _)

#print axioms room_large
#print axioms counted
#print axioms split_loss
#print axioms changed
#print axioms same_trace
#print axioms failure_bound
end NativeSampler.Memory
end
