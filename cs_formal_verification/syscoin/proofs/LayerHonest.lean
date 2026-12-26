import LayerCount

/-!
SYSCOIN. An explicit strategy for the positive path. The Boolean table
extended from the gate outputs is generally *not* the product of the
extended inputs away from Boolean points. The initial weighted relation
uses the former and the terminal check uses the latter. Honest rows here
are the mathematical coefficients. The Rust prover may have additional
preconditions (e.g. a normalization by a nonzero equality weight).
-/

set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer
open Finset Polynomial
open scoped Classical

variable {K : Type} [Field K] [DecidableEq K]

def bit (b : Bool) : K := if b then 1 else 0

omit [DecidableEq K] in
theorem table_value (f : List Bool → K) (xs : List Bool) :
    interp f (xs.map bit) = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [List.map_cons,interp,bit, Bool.false_eq_true,
      ite_false,ite_true, sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add] <;> apply ih

omit [DecidableEq K] in
theorem weighted_table (f : List K → K) (ps : List K) :
    weighted ps f = interp (fun xs => f (xs.map bit)) ps := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    rw [weighted,interp,ih,ih]
    rfl

def booleanRows : List (ProductTerm K) → List Bool → K
  | [], _ => 0
  | (a,f,g) :: ts, bits => a * (f bits * g bits) + booleanRows ts bits

omit [DecidableEq K] in
theorem gate_values (terms : List (ProductTerm K)) (bits : List Bool) :
    relation terms (bits.map bit) = booleanRows terms bits := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨a,f,g⟩
    rw [relation,table_value,table_value,ih,booleanRows]

omit [DecidableEq K] in
theorem gate_claim (terms : List (ProductTerm K)) (ps : List K) :
    weighted ps (relation terms) = interp (booleanRows terms) ps := by
  rw [weighted_table]
  have he : (fun xs => relation terms (xs.map bit)) = booleanRows terms :=
    funext (gate_values terms)
  rw [he]

omit [DecidableEq K] in
theorem horner₃ (u : K[X]) (du : u.natDegree ≤ 3) (x : K) :
    u.coeff 0 + (u.coeff 1 + (u.coeff 2 + u.coeff 3 * x) * x) * x = u.eval x := by
  have eq := u.as_sum_range_C_mul_X_pow' (n:=4) (by omega)
  have h := congrArg (fun v : K[X] => v.eval x) eq
  simp only [sum_range_succ,sum_range_zero,eval_add,eval_zero,eval_mul,eval_C,
    eval_pow,eval_X] at h
  exact Eq.trans (by ring) h.symm

/-- Only the already seen draws may select the next row. Histories put the
newest draw first. The initial branch thus depends on their last element. -/
def join (row : List K) (next : List Nat → Reply K) : Reply K := fun past =>
  match past.reverse with
  | [] => row
  | x :: xs => next x xs.reverse

omit [Field K] [DecidableEq K] in
theorem after_join (row : List K) (next : List Nat → Reply K)
    (past : History) (x : List Nat) :
    join row next (past ++ [x]) = next x past := by
  simp [join]

variable (D : Finset (List Nat)) (e : Encoding K)

theorem at_right (row : List K) (next : List Nat → Reply K)
    (xs : List Nat) (ps : List K) (f : List K → K) (past : History) (q w : K) :
    surviving D e (join row next) ps f (past ++ [xs]) q w =
      surviving D e (next xs) ps f past q w := by
  induction ps generalizing f past q w with
  | nil => rfl
  | cons p ps ih =>
    rw [surviving,surviving,after_join]
    split
    · rfl
    · apply sum_congr rfl
      intro r _
      exact ih _ (r::past) _ _

/-- All challenge histories satisfy a correct layer. In particular this
counts histories in which a new equality factor is zero. -/
theorem complete (ps : List K) (f : List K → K) (short : Along 2 f) (w : K) :
    ∃ reply, surviving D e reply ps f [] (weighted ps f * w) w = D.card^ps.length := by
  induction ps generalizing f w with
  | nil =>
    refine ⟨fun _ => [],?_⟩
    simp [surviving,weighted]
  | cons p ps ih =>
    obtain ⟨u,du,ends,eval⟩ := honest_cubic short p ps
    have row := horner₃ u du
    let pre := NC4.retained w (u.coeff 0) (u.coeff 1) (u.coeff 2) (u.coeff 3) []
    have read : NC4.checkedGkr (weighted (p :: ps) f * w) w pre =
        some ((u.coeff 0,u.coeff 1,u.coeff 2,u.coeff 3),[]) := by
      rw [← ends]
      apply (NC4.gkr_exact ..).mpr
      rw [← row,← row]
      ring
    have suffix : ∀ xs : List Nat, ∃ reply,
        surviving D e reply ps (fixHead f (e.point xs)) [] (u.eval (e.point xs))
          (factor p (e.point xs)) = D.card^ps.length := by
      intro xs
      rw [eval]
      exact ih _ (short.restrict _) _
    choose next ok using suffix
    refine ⟨join pre next,?_⟩
    have root : join pre next [] = pre := rfl
    rw [surviving,root,read,List.length_cons,pow_succ',← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro xs _
    dsimp only
    rw [row]
    exact (at_right D e pre next xs ps _ [] _ _).trans (ok xs)

#print axioms table_value
#print axioms weighted_table
#print axioms gate_values
#print axioms gate_claim
#print axioms horner₃
#print axioms after_join
#print axioms at_right
#print axioms complete
end NativeSampler.Layer
end
