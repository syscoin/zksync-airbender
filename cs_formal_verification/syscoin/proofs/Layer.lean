import NativeRound

/-!
SYSCOIN. For a sum of products of two multilinear functions, fixing the
previous draws and summing over the tail leaves a quadratic in the remaining
coordinate. Multiplying by the equality line produces the cubic whose two
endpoints the verifier checks. All identities are over the base type K.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer
open Polynomial
variable {K : Type} [CommRing K]

def Along (n : Nat) (f : List K → K) : Prop :=
  ∀ pre post, ∃ p : K[X], p.natDegree ≤ n ∧ ∀ x, p.eval x = f (pre ++ x :: post)

def fixHead (f : List K → K) (r : K) (tail : List K) := f (r :: tail)

theorem Along.restrict {f : List K → K} {d : Nat} (a : Along d f) (r : K) :
    Along d (fixHead f r) := fun pre post => a (r :: pre) post

theorem Along.constant (a : K) (d : Nat) : Along d (fun _ => a) :=
  fun _ _ => ⟨C a, by simp, fun x => eval_C⟩

theorem Along.add {f g : List K → K} {d : Nat} (a : Along d f) (b : Along d g) :
    Along d (fun xs => f xs + g xs) := by
  intro pre post
  obtain ⟨u,du,hu⟩ := a pre post
  obtain ⟨v,dv,hv⟩ := b pre post
  exact ⟨u+v,natDegree_add_le_of_degree_le du dv,fun x => by rw [eval_add,hu,hv]⟩

theorem Along.scale {f : List K → K} {d : Nat} (a : Along d f) (k : K) :
    Along d (fun xs => k * f xs) := by
  intro pre post
  obtain ⟨u,du,hu⟩ := a pre post
  exact ⟨C k * u, le_trans (natDegree_C_mul_le _ _) du,fun x => by rw [eval_mul,eval_C,hu]⟩

theorem Along.product {f g : List K → K} (a : Along 1 f) (b : Along 1 g) :
    Along 2 (fun xs => f xs * g xs) := by
  intro pre post
  obtain ⟨u,du,hu⟩ := a pre post
  obtain ⟨v,dv,hv⟩ := b pre post
  exact ⟨u*v,le_trans natDegree_mul_le (Nat.add_le_add du dv),fun x => by rw [eval_mul,hu,hv]⟩

def interp (table : List Bool → K) : List K → K
  | [] => table []
  | p :: ps => (1-p) * interp (fun bits => table (false :: bits)) ps +
                p * interp (fun bits => table (true :: bits)) ps

theorem interp_degree (table : List Bool → K) : Along 1 (interp table) := by
  intro pre post
  induction pre generalizing table with
  | nil =>
    let a := interp (fun bits => table (false :: bits)) post
    let b := interp (fun bits => table (true :: bits)) post
    refine ⟨C a + C (b-a)*X,natDegree_add_le_of_degree_le (by simp)
      (le_trans (natDegree_C_mul_le _ _) natDegree_X_le),?_⟩
    intro x
    rw [List.nil_append,interp,eval_add,eval_C,eval_mul,eval_C,eval_X]
    change a+(b-a)*x = (1-x)*a + x*b
    ring
  | cons z zs ih =>
    obtain ⟨u,du,hu⟩ := ih (fun bits => table (false :: bits))
    obtain ⟨v,dv,hv⟩ := ih (fun bits => table (true :: bits))
    refine ⟨C (1-z)*u + C z*v,natDegree_add_le_of_degree_le
      (le_trans (natDegree_C_mul_le _ _) du) (le_trans (natDegree_C_mul_le _ _) dv),?_⟩
    intro x
    rw [List.cons_append,interp,eval_add,eval_mul,eval_mul,eval_C,eval_C,hu,hv]

abbrev ProductTerm (K : Type) := K × (List Bool → K) × (List Bool → K)

def relation : List (ProductTerm K) → List K → K
  | [], _ => 0
  | (a,f,g) :: rest, input => a * (interp f input * interp g input) + relation rest input

theorem relation_degree (terms : List (ProductTerm K)) : Along 2 (relation terms) := by
  induction terms with
  | nil => exact Along.constant 0 2
  | cons t rest ih =>
    rcases t with ⟨a,f,g⟩
    exact (((interp_degree f).product (interp_degree g)).scale a).add ih

def weighted : List K → (List K → K) → K
  | [], f => f []
  | p :: ps, f => (1-p) * weighted ps (fixHead f 0) + p * weighted ps (fixHead f 1)

theorem line {f : List K → K} (short : Along 2 f) (ps : List K) :
    ∃ poly : K[X], poly.natDegree ≤ 2 ∧
      ∀ x, poly.eval x = weighted ps (fixHead f x) := by
  suffices stronger : ∀ xs, ∃ poly : K[X], poly.natDegree ≤ 2 ∧
      ∀ x, poly.eval x = weighted ps (fun ys => f (x :: (xs ++ ys))) by
    exact stronger []
  induction ps with
  | nil =>
    intro xs
    simpa only [weighted,List.append_nil,List.nil_append] using short [] xs
  | cons z zs ih =>
    intro xs
    obtain ⟨u,du,hu⟩ := ih (xs ++ [0])
    obtain ⟨v,dv,hv⟩ := ih (xs ++ [1])
    refine ⟨C (1-z)*u + C z*v,natDegree_add_le_of_degree_le
      (le_trans (natDegree_C_mul_le _ _) du) (le_trans (natDegree_C_mul_le _ _) dv),?_⟩
    intro x
    rw [weighted,eval_add,eval_mul,eval_mul,eval_C,eval_C,hu,hv]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    rfl

def factor (p x : K) := x*p + x*p - x - p + 1

theorem honest_cubic {f : List K → K} (short : Along 2 f) (p : K) (ps : List K) :
    ∃ poly : K[X], poly.natDegree ≤ 3 ∧
      poly.eval 0 + poly.eval 1 = weighted (p :: ps) f ∧
      ∀ x, poly.eval x = weighted ps (fixHead f x) * factor p x := by
  obtain ⟨u,du,hu⟩ := line short ps
  refine ⟨u * eqLine p,le_trans natDegree_mul_le (Nat.add_le_add du (eq_degree p)),?_,?_⟩
  · rw [weighted,eval_mul,eval_mul,hu,hu,eq_eval,eq_eval]
    ring
  · intro x
    rw [eval_mul,hu,eq_eval]
    rfl

#print axioms interp_degree
#print axioms relation_degree
#print axioms line
#print axioms honest_cubic
end NativeSampler.Layer
end
