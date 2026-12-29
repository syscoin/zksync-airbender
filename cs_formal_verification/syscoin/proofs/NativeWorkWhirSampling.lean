import NativeWorkWhirPacking
import NativeWorkExchange

/-!
On the full ideal product, derive the work, prefix and last-block laws
used by the first WHIR shift. The agreement set may use the work word
and context. The list of vectors may also use all 159 packed words.
Neither may inspect the final lane. No accepted-only sample is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WhirLocal.Packing
open Finset
open NativeSampler.Memory (Lane)
open RetainedEpilogue.Unified.Whir (cfg bitsAt)
open Syscoin.BabyBear6.E39610A6 (L)
open scoped Classical
attribute [local irreducible] Fintype.card unpack bitsAt words

abbrev Pool (R : Type) := R × Word × Input × Lane

structure Lists (R : Type) where
  agree : R → Word → Finset Nat
  vectors : R → Word → Input → Finset (Nat → L)

variable {Ω R : Type} (e : Ω ≃ Pool R) (a : Lists R)

def trial (w : Ω) : Trial :=
  let p := e w
  ⟨p.2.1.val,bitsAt (words p.2.2.1),NativeSampler.words p.2.2.2,
    a.agree p.1 p.2.1,a.vectors p.1 p.2.1 p.2.2.1⟩

def pay (w : Ω) (x : Word) := e.symm ((e w).1,x,(e w).2.2)

def last (w : Ω) (x : Lane) := e.symm ((e w).1,(e w).2.1,(e w).2.2.1,x)

def field (i : Fin 201) (w : Ω) := (unpack (e w).2.2.1).2 i

def changeField (i : Fin 201) (w : Ω) (x : Query) :=
  let p := e w
  let u := unpack p.2.2.1
  e.symm (p.1,p.2.1,unpack.symm (u.1,Function.update u.2 i x),p.2.2.2)

theorem at_field (i : Fin 201) (w : Ω) : (trial e a w).raw i.val = (field e i w).val :=
  address _ i

theorem get (i : Fin 201) (w : Ω) (x : Query) :
    field e i (changeField e i w x) = x := by
  simp only [field,changeField,Equiv.apply_symm_apply,Function.update_self]

theorem put (i : Fin 201) (w : Ω) (x : Query) :
    changeField e i (changeField e i w x) (field e i w) = w := by
  simp only [field,changeField,Equiv.apply_symm_apply,Function.update_idem,
    Function.update_eq_self,Prod.mk.eta,Equiv.symm_apply_apply]

theorem earlier (i j : Fin 201) (lt : j < i) (w : Ω) (x : Query) :
    (trial e a (changeField e i w x)).raw j.val = (trial e a w).raw j.val := by
  rw [at_field,at_field]
  simp only [field,changeField,Equiv.apply_symm_apply,Function.update_of_ne (ne_of_lt lt)]

variable [Fintype Ω]

theorem work :
    (paid univ (trial e a)).card * 2^cfg.queryBits ≤ (univ : Finset Ω).card := by
  have le := replace_bound (paid univ (trial e a)) univ (range (2^13))
    (fun w => (e w).2.1) (pay e) Fin.val Fin.val_injective
    (by
      intro w hw
      have p := (mem_filter.mp hw).2
      change (e w).2.1.val ≤ 8191 at p
      exact mem_range.mpr (Nat.lt_succ_of_le p))
    (fun _ _ _ => mem_univ _)
    (by intro w x; simp only [pay,Equiv.apply_symm_apply])
    (by intro w x; simp only [pay,Equiv.apply_symm_apply,Prod.mk.eta,Equiv.symm_apply_apply])
  rw [Fintype.card_fin,card_range] at le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^13 by decide)
  rw [Nat.mul_assoc]
  exact le

theorem queries (i : Nat) (hi : i < cfg.count) :
    PointCap (streak univ (trial e a) i) (fun w => (trial e a w).agree)
      (fun w => (trial e a w).raw i) (2^cfg.width) := by
  let k : Fin 201 := ⟨i,hi⟩
  rw [show 2^cfg.width = Fintype.card Query by exact (Fintype.card_fin _).symm]
  refine cap_of_replace _ _ _ (field e k) (changeField e k) Fin.val Fin.val_injective
    (at_field e a k) ?_ (get e k) (put e k)
  intro w hw x
  have pref := (mem_filter.mp hw).2
  have eq : (trial e a (changeField e k w x)).agree = (trial e a w).agree := by
    simp only [trial,changeField,Equiv.apply_symm_apply]
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,eq⟩
  · simpa only [passes,trial,changeField,Equiv.apply_symm_apply] using pref.1
  · intro j hj
    rw [eq,earlier e a k ⟨j,Nat.lt_trans hj hi⟩ hj]
    exact pref.2 j hj

theorem fresh :
    PointCap (paid univ (trial e a)) (fun w => (trial e a w).vectors)
      (fun w => (trial e a w).block) (2^192) := by
  rw [← NativeSampler.Memory.lane_size]
  refine cap_of_replace _ _ _ (fun w => (e w).2.2.2) (last e) NativeSampler.words
    (NativeSampler.words_injective _) (fun _ => rfl) ?_ ?_ ?_
  · intro w hw x
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simpa only [passes,trial,last,Equiv.apply_symm_apply] using (mem_filter.mp hw).2
    · simp only [trial,last,Equiv.apply_symm_apply]
  · intro w x
    simp only [last,Equiv.apply_symm_apply]
  · intro w x
    simp only [last,Equiv.apply_symm_apply,Prod.mk.eta,Equiv.symm_apply_apply]

theorem laws
    (prox : ∀ w ∈ paid univ (trial e a), (trial e a w).agree.card ≤ 5 * 2^22)
    (list : ∀ w ∈ paid univ (trial e a),
      ((trial e a w).vectors.card : ℝ) ≤ Whir.listSize nextRound) :
    Laws univ (trial e a) :=
  ⟨work e a,prox,queries e a,list,fresh e a⟩

#print axioms at_field
#print axioms get
#print axioms put
#print axioms earlier
#print axioms work
#print axioms queries
#print axioms fresh
#print axioms laws
end Ledger.NativeAdaptiveOracle.WhirLocal.Packing
end
