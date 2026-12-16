import JointPrice

/-!
SYSCOIN. Append a finite list of final verifier requests to a fixed
number of adaptive queries. That list may depend on the entire prefix,
including repeated answers. It must be supplied before these final
requests. Both stages use one strategy and one common table.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Ledger.QueryOracle.Joint
open Finset History
open scoped Classical
variable {K A : Type}

abbrev Caller (K A : Type) := Past K A → K
abbrev CheckList (K A : Type) := Past K A → List K

variable (ask : Caller K A) (targets : CheckList K A)

def recorded (f : K → A) : Nat → Past K A → Past K A
  | 0, h => h
  | n+1, h => recorded f n ((ask h,f (ask h))::h)

def checkAfter (q : Nat) : Strategy K A := fun h =>
  if h.length < q then some (ask h)
  else
    let i := h.length - q
    ((targets (h.drop i)).drop i).head?

variable [DecidableEq K]

private theorem suffix (f : K → A) (q budget : Nat) (h : Past K A)
    (after : q ≤ h.length)
    (fits : (targets (h.drop (h.length-q))).length ≤ h.length-q + budget) :
    seen (checkAfter ask targets q) f budget h =
      ((targets (h.drop (h.length-q))).drop (h.length-q)).toFinset := by
  induction budget generalizing h with
  | zero =>
    rw [Nat.add_zero] at fits
    rw [seen,List.drop_eq_nil_of_le fits,List.toFinset_nil]
  | succ n ih =>
    let i := h.length-q
    let init := h.drop i
    have choice : checkAfter ask targets q h = ((targets init).drop i).head? := by
      simp only [checkAfter,not_lt.mpr after,↓reduceIte,i,init]
    rw [seen,choice]
    change _ = ((targets init).drop i).toFinset
    cases rest : (targets init).drop i with
    | nil => rfl
    | cons k tail =>
      let next := (k,f k)::h
      have counter : next.length-q = i+1 := by simp only [next,i,List.length_cons]; omega
      have fixed : next.drop (next.length-q) = init := by rw [counter]; rfl
      have cap : (targets (next.drop (next.length-q))).length ≤ next.length-q+n := by
        rw [fixed,counter]
        change (targets init).length ≤ i+(n+1) at fits
        omega
      have complete := ih next (by simp only [next,List.length_cons]; omega) cap
      rw [fixed,counter,← List.drop_drop,rest] at complete
      change seen (checkAfter ask targets q) f n next = tail.toFinset at complete
      change insert k (seen (checkAfter ask targets q) f n next) = _
      rw [complete,List.toFinset_cons]

theorem joined (f : K → A) (q left budget : Nat) (h : Past K A)
    (offset : h.length + left = q)
    (fits : (targets (recorded ask f left h)).length ≤ budget) :
    seen (checkAfter ask targets q) f (left+budget) h =
      seen (fun g => some (ask g)) f left h ∪ (targets (recorded ask f left h)).toFinset := by
  induction left generalizing h with
  | zero =>
    rw [Nat.add_zero] at offset
    subst q
    simpa only [Nat.zero_add,seen,empty_union,recorded,Nat.sub_self,List.drop_zero] using
      suffix ask targets f h.length budget h (Nat.le_refl _)
        (by simpa only [Nat.sub_self,List.drop_zero,Nat.zero_add,recorded] using fits)
  | succ n ih =>
    let next := (ask h, f (ask h)) :: h
    have choice : checkAfter ask targets q h = some (ask h) := ite_eq_left (by omega)
    have step := ih next (by simp only [next,List.length_cons]; omega) fits
    rw [Nat.succ_add,seen,choice,seen,recorded]
    change insert (ask h) (seen (checkAfter ask targets q) f (n+budget) next) =
      insert (ask h) (seen (fun g => some (ask g)) f n next) ∪ (targets (recorded ask f n next)).toFinset
    rw [step,insert_union]

theorem final_set (f : K → A) (q budget : Nat)
    (fits : (targets (recorded ask f q [])).length ≤ budget) :
    seen (checkAfter ask targets q) f (q+budget) [] =
      seen (fun g => some (ask g)) f q [] ∪ (targets (recorded ask f q [])).toFinset :=
  joined ask targets f q q budget [] (by simp) fits

theorem requested (f : K → A) (q budget : Nat)
    (fits : (targets (recorded ask f q [])).length ≤ budget) {k : K}
    (needed : k ∈ targets (recorded ask f q [])) :
    k ∈ seen (checkAfter ask targets q) f (q+budget) [] := by
  rw [final_set ask targets f q budget fits]
  exact mem_union_right _ (List.mem_toFinset.mpr needed)

#print axioms joined
#print axioms final_set
#print axioms requested
end Ledger.QueryOracle.Joint
end
