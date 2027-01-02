import NativeStreamBound

/-!
SYSCOIN. Bound overlap on adaptive visits. At most five digest outputs
per visited key can become child addresses. Charge all five even for
the shorter lookup and count internal pairs in both orders. Only
ten-word roots and the corresponding chained reads are modeled.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks
open NativeSampler.DrawLayout NativeSampler.DrawLayout.Paired
open NativeMemoryTrials (Draw space)
open Finset QueryOracle QueryOracle.History FreshTrials
open scoped Classical
attribute [local irreducible] Fintype.card draws space NativeSampler.limit

variable {J : Type} [DecidableEq J]

def olds (h : Past J Raw) : Finset Digest :=
  (h.toFinset ×ˢ (univ : Finset (Fin 5))).image fun p => p.1.2.1 p.2.castSucc

def others (x : Raw) (i : Fin 5) :=
  (univ.erase i).image fun j => x.1 j.castSucc

def repeatAt (h : Past J Raw) (i : Fin 5) : Finset Raw :=
  univ.filter fun x => x.1 i.castSucc ∈ olds h ∪ others x i

def repeats (h : Past J Raw) (_ : J) : Finset Raw :=
  univ.biUnion (repeatAt h)

private def flip (i : Fin 5) : Raw × Digest ≃ Raw × Digest :=
  let f := fun w : Raw × Digest =>
    ((Function.update w.1.1 i.castSucc w.2,w.1.2),w.1.1 i.castSucc)
  have inv : Function.Involutive f := by
    rintro ⟨⟨b,p⟩,d⟩
    simp [f]
  ⟨f,f,inv,inv⟩

private theorem unchanged (x : Raw) (d : Digest) (i : Fin 5) :
    others ((flip i) (x,d)).1 i = others x i := by
  apply image_congr
  intro k hk
  have ne : k.castSucc ≠ i.castSucc := fun h => (mem_erase.mp hk).1 (Fin.castSucc_injective _ h)
  exact Function.update_of_ne ne _ _

private theorem one (h : Past J Raw) (i : Fin 5) :
    (repeatAt h i).card * Fintype.card Digest ≤ (5*h.length + 4) * Fintype.card Raw := by
  let seenAt := fun x => olds h ∪ others x i
  have size (x : Raw) : (seenAt x).card ≤ 5*h.length + 4 := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · refine card_image_le.trans ?_
      rw [card_product,card_univ,Fintype.card_fin,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (List.toFinset_card_le _)
    · refine card_image_le.trans ?_
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [← card_univ,← card_product]
  have eq : ((repeatAt h i) ×ˢ (univ : Finset Digest)).card =
      (((univ : Finset Raw) ×ˢ (univ : Finset Digest)).filter fun w => w.2 ∈ seenAt w.1).card := by
    apply card_equiv (flip i)
    rintro ⟨x,d⟩
    simp only [mem_product,mem_filter,repeatAt,mem_univ,and_true,true_and,seenAt,unchanged]
    rfl
  rw [eq,card_filter,sum_product]
  simp only [sum_boole,filter_mem_eq_inter,univ_inter]
  apply (sum_le_sum (g := fun _ => 5*h.length + 4) (fun x _ => size x)).trans
  rw [sum_const,smul_eq_mul,card_univ,Nat.mul_comm]

theorem repeat_price (h : Past J Raw) (j : J) :
    (repeats h j).card * Fintype.card Digest ≤ 5 * (5*h.length + 4) * Fintype.card Raw := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  apply (sum_le_sum (fun i _ => one h i)).trans
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,Nat.mul_assoc]

variable (next : Strategy J Raw) (y : J → Raw)

private theorem old (j : J) (n : Nat) (h : Past J Raw) : h ⊆ before next y j n h := by
  induction n generalizing h with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    rw [before]
    split
    · exact List.Subset.refl _
    split
    · exact List.Subset.refl _
    · exact fun _ mem => ih _ (List.mem_cons_of_mem _ mem)

private theorem order (i j : J) (ne : i ≠ j) (n : Nat) (h : Past J Raw)
    (a : i ∈ seen next y n h) (b : j ∈ seen next y n h) :
    (i,y i) ∈ before next y j n h ∨ (j,y j) ∈ before next y i n h := by
  induction n generalizing h with
  | zero => simp [seen] at a
  | succ n ih =>
    cases e : next h with
    | none => simp [seen,e] at a
    | some k =>
      by_cases x : k = i
      · subst k
        left
        simp only [before,e,ne,↓reduceIte]
        exact old _ _ _ _ _ (by simp)
      by_cases z : k = j
      · subst k
        right
        simp only [before,e,Ne.symm ne,↓reduceIte]
        exact old _ _ _ _ _ (by simp)
      simp only [seen,e,mem_insert,Ne.symm x,Ne.symm z,false_or] at a b
      simp only [before,e,x,z,↓reduceIte]
      exact ih _ a b

variable [Fintype J]

private theorem witness {A : Type} [Fintype A] (ask : Strategy J A) (y : J → A) (q : Nat)
    (fault : Rule J A (Finset A)) (u : J) (hu : u ∈ seen ask y q [])
    (bad : y u ∈ fault (before ask y u q []) u) : y ∈ anyHitAt ask q fault :=
  mem_biUnion.mpr ⟨u,mem_univ _,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,bad⟩⟩

theorem distinct (q : Nat) (ok : y ∉ anyHitAt next q repeats)
    {i j : J} (hi : i ∈ seen next y q []) (hj : j ∈ seen next y q [])
    {a b : Fin 5} (same : (y i).1 a.castSucc = (y j).1 b.castSucc) :
    i = j ∧ a = b := by
  have fresh (u : J) (hu : u ∈ seen next y q []) (k : Fin 5) :
      (y u).1 k.castSucc ∉ olds (before next y u q []) ∪ others (y u) k := by
    intro bad
    apply ok
    apply witness next y q repeats u hu
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  by_cases eq : i = j
  · subst j
    refine ⟨rfl,?_⟩
    by_contra ne
    exact fresh i hi a (mem_union_right _ (mem_image.mpr
      ⟨b,mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩,same.symm⟩))
  exfalso
  rcases order next y i j eq q [] hi hj with h | h
  · exact fresh j hj b (mem_union_left _ (mem_image.mpr
      ⟨((i,y i),a),mem_product.mpr ⟨List.mem_toFinset.mpr h,mem_univ _⟩,same⟩))
  · exact fresh i hi a (mem_union_left _ (mem_image.mpr
      ⟨((j,y j),b),mem_product.mpr ⟨List.mem_toFinset.mpr h,mem_univ _⟩,same.symm⟩))

omit [Fintype J] in
private theorem length (k : J) (n : Nat) (h : Past J Raw) :
    (before next y k n h).length ≤ h.length + n := by
  induction n generalizing h with
  | zero => simp [before]
  | succ n ih =>
    rw [before]
    split
    · omega
    split
    · omega
    · exact (ih _).trans (by simp [Nat.add_assoc,Nat.add_comm 1])

def allowance (q : Nat) := q * (5 * (5*q + 4))

theorem repeats_bound (q : Nat) :
    (anyHitAt next q repeats).card * 2^256 ≤ allowance q * Fintype.card (J → Raw) := by
  rw [← digest_size]
  have : Nonempty Word := ⟨⟨0,by unfold NativeSampler.limit; decide⟩⟩
  apply bounded_at next q repeats (fun _ _ => 5 * (5*q+4)) _ _ Fintype.card_pos
  · intro f j _
    apply (repeat_price _ j).trans
    have le := length next f j q []
    simp only [List.length_nil,Nat.zero_add] at le
    exact Nat.mul_le_mul_right _ (by omega)
  · intro f
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (QueryOracle.count _ _ _ _)

variable (req : J → Request) (mode : J → Bool) (ask : Strategy J (Reply Draw)) (q : Nat)

def reveal (h : Past J Raw) : Log J :=
  h.map fun p => (p.1,(reply (mode p.1) p.2).val)

def liftAsk : Strategy J Raw := fun h => ask (reveal mode h)

omit [Fintype J] [DecidableEq J] in
private theorem visited (h : Past J Raw) (n : Nat) :
    (Procedure.terminal ask (fun j => (answers mode y j).val) n (reveal mode h)).map Prod.fst =
      (Procedure.terminal (liftAsk mode ask) y n h).map Prod.fst := by
  induction n generalizing h with
  | zero => simp [Procedure.terminal,reveal,List.map_map,Function.comp_def]
  | succ n ih =>
    cases e : ask (reveal mode h) with
    | none =>
      rw [Procedure.terminal,Procedure.terminal,liftAsk,e]
      simp [reveal,List.map_map,Function.comp_def]
    | some i =>
      simp only [Procedure.terminal,liftAsk,e]
      exact ih ((i,y i)::h)

theorem separate_of_fresh (e : Nat) (unique : Function.Injective req)
    (ok : y ∉ anyHitAt (liftAsk mode ask) q repeats) : Separate req mode ask q e y := by
  have access (k : J) (h : k ∈ (log mode ask q y).map Prod.fst) :
      k ∈ seen (liftAsk mode ask) y q [] := by
    rw [log,show ([] : Log J) = reveal mode [] from rfl,visited,← List.mem_toFinset,
      Procedure.keys] at h
    simpa using h
  rintro ⟨i,a⟩ ⟨hi,_⟩ ⟨j,b⟩ ⟨hj,_⟩ eq
  change address e (req i) (y i).1 a = address e (req j) (y j).1 b at eq
  induction a using Fin.cases <;> induction b using Fin.cases <;>
    simp only [address,Fin.cases_zero,Fin.cases_succ] at eq
  · have same := (root_eq _ _ _ _ _).mp eq
    exact Prod.ext (unique (Prod.ext same.1 same.2)) rfl
  · exact False.elim (separate e _ (eq ▸ in_roots _ _ _))
  · exact False.elim (separate e _ (eq.symm ▸ in_roots _ _ _))
  · obtain ⟨rfl,rfl⟩ := distinct (liftAsk mode ask) y q ok (access i hi) (access j hj)
      (link_injective _ eq)
    rfl

/-- Only the addresses actually visited have to be distinct. There is
no factor for the size of the dictionary of all possible root requests. -/
theorem overlap_bound (e : Nat) (unique : Function.Injective req) :
    (overlap req mode ask q e).card * 2^256 ≤ allowance q * Fintype.card (J → Raw) := by
  refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans (repeats_bound (liftAsk mode ask) q)
  intro y mem
  exact Classical.byContradiction fun fresh => (mem_filter.mp mem).2
    (separate_of_fresh y req mode ask q e unique fresh)

#print axioms repeat_price
#print axioms distinct
#print axioms repeats_bound
#print axioms separate_of_fresh
#print axioms overlap_bound
end Ledger.NativeAdaptiveOracle.Blocks
end
