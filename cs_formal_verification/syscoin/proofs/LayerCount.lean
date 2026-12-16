import Layer
/-!
SYSCOIN. Native GKR single-layer experiment. Source correspondence:
verifier/src/generated/common_native140/mod.rs, verify_sumcheck_rounds and
verify_final_step_check. The current claim becomes the Horner result; the
weight becomes the new equality factor and is never multiplied into that
result. The next message can depend on all prior draws but not the fresh
draw. The final relation here is the true one. Relating it to an opening,
Fiat–Shamir, work credit and the complete Rust verifier are separate.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer
open Finset Polynomial
open scoped Classical

/-- Immediate coincidences can have arbitrary continuations. Every other
branch satisfies the smaller bound starting with the updated state. -/
theorem branches {A : Type} [DecidableEq A] (domain hit : Finset A)
    (n b : Nat) (f : A → Nat)
    (few : hit.card ≤ b)
    (all : ∀ x ∈ domain, f x ≤ domain.card^n)
    (rest : ∀ x ∈ domain, x ∉ hit →
      f x * domain.card ≤ n*b*domain.card^n) :
    (∑ x ∈ domain, f x) * domain.card ≤ (n+1)*b*domain.card^(n+1) := by
  have sub : (domain.filter (· ∈ hit)) ⊆ hit := fun _ hx => (mem_filter.mp hx).2
  have cover := (card_le_card sub).trans few
  rw [sum_mul]
  calc
    _ ≤ ∑ x ∈ domain, ((if x ∈ hit then domain.card^n*domain.card else 0)
                         + n*b*domain.card^n) := by
      refine sum_le_sum fun x hx => ?_
      by_cases h : x ∈ hit
      · rw [ite_eq_left h]
        exact le_trans (Nat.mul_le_mul_right _ (all x hx)) (Nat.le_add_right _ _)
      · rw [ite_eq_right h, zero_add]
        exact rest x hx h
    _ = (domain.filter (· ∈ hit)).card * (domain.card^n*domain.card) +
          domain.card * (n*b*domain.card^n) := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const]
      simp only [smul_eq_mul]
    _ ≤ b * (domain.card^n*domain.card) + domain.card * (n*b*domain.card^n) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ cover) (le_refl _)
    _ = _ := by ring

variable {K : Type} [Field K] [DecidableEq K]

abbrev History := List (List Nat)
abbrev Reply (K : Type) := History → List K

variable (D : Finset (List Nat))

def surviving (e : Encoding K) (reply : Reply K) :
    List K → (List K → K) → History → K → K → Nat
  | [], f, _, q, w => if q = f [] * w then 1 else 0
  | p :: ps, f, past, q, w =>
    match NC4.checkedGkr q w (reply past) with
    | none => 0
    | some ((a,b,c,d),_) =>
      ∑ xs ∈ D,
        let r := e.point xs
        surviving e reply ps (fixHead f r) (xs :: past)
          (a + (b + (c + d*r)*r)*r) (factor p r)

attribute [local irreducible] support

variable (e : Encoding K) (reply : Reply K)

theorem ceiling (ps : List K) (f : List K → K) (past : History) (q w : K) :
    surviving D e reply ps f past q w ≤ D.card ^ ps.length := by
  induction ps generalizing f past q w with
  | nil =>
    rw [surviving,List.length_nil,pow_zero]
    split <;> simp
  | cons p ps ih =>
    rw [surviving]
    split
    · exact Nat.zero_le _
    · rw [List.length_cons,pow_succ',← smul_eq_mul,← sum_const]
      exact sum_le_sum fun xs _ => ih _ _ _ _

def collisions (u v : K[X]) :=
  D.filter fun xs => u.eval (e.point xs) = v.eval (e.point xs)

theorem few (hd : D ⊆ support limit) {u v : K[X]} (du : u.natDegree ≤ 3) (dv : v.natDegree ≤ 3)
    (different : u.eval 0 + u.eval 1 ≠ v.eval 0 + v.eval 1) :
    (collisions D e u v).card ≤ 729 * 3 := by
  let hit := collisions D e u v
  have inc : ∀ x ∈ hit.toList, x ∈ D ∧ u.eval (e.point x) = v.eval (e.point x) :=
    fun _ hx => mem_filter.mp (mem_toList.mp hx)
  have bound := one_round e u v 3 du dv different hit.toList hit.nodup_toList
    (fun x hx => (valid (hd (inc x hx).1)).1)
    (fun x hx => (valid (hd (inc x hx).1)).2)
    (fun x hx => (inc x hx).2)
  rwa [length_toList] at bound

theorem propagation (hd : D ⊆ support limit) (ps : List K) (f : List K → K) (past : History) (q w : K)
    (short : Along 2 f) (hne : q ≠ weighted ps f * w) :
    surviving D e reply ps f past q w * D.card ≤
      ps.length * (729*3) * D.card ^ ps.length := by
  induction ps generalizing f past q w with
  | nil =>
    rw [weighted] at hne
    rw [surviving,ite_eq_right hne,zero_mul]
    exact Nat.zero_le _
  | cons p ps ih =>
    rw [surviving,List.length_cons]
    cases h : NC4.checkedGkr q w (reply past) with
    | none => simp
    | some cfs =>
      obtain ⟨⟨a,b,c,d⟩,unused⟩ := cfs
      obtain ⟨actual,degree,endpoints,update⟩ := honest_cubic short p ps
      let u := cubic a b c d
      have neq : u.eval 0 + u.eval 1 ≠ actual.eval 0 + actual.eval 1 := by
        intro heq
        apply hne
        have parsed := (NC4.gkr_stream h).2
        rw [← endpoints,← heq]
        simp only [u,cubic_eval]
        exact parsed.symm.trans (by ring)
      refine branches D (collisions D e u actual) ps.length (729*3)
        (fun xs => surviving D e reply ps (fixHead f (e.point xs)) (xs :: past)
          (a + (b + (c + d*e.point xs)*e.point xs)*e.point xs) (factor p (e.point xs)))
        (few D e hd (cubic_degree a b c d) degree neq)
        (fun _ _ => ceiling D e reply _ _ _ _ _) ?_
      intro x hx miss
      refine ih _ _ _ _ (short.restrict _) ?_
      intro heq
      apply miss
      refine mem_filter.mpr ⟨hx,?_⟩
      rw [update]
      exact (cubic_eval a b c d _).trans heq

theorem native_count (ps : List K) (terms : List (ProductTerm K)) (claim : K)
    (diff : claim ≠ weighted ps (relation terms)) :
    surviving (support limit) e reply ps (relation terms) [] claim 1 * 2^192 ≤
      ps.length * (729*3) * (2^192)^ps.length := by
  have h := propagation (support limit) e reply (by intro x hx; exact hx) ps (relation terms) [] claim 1 (relation_degree terms)
    (by rwa [mul_one])
  rw [size,ext6_scale] at h
  exact h

#print axioms branches
#print axioms ceiling
#print axioms few
#print axioms propagation
#print axioms native_count
end NativeSampler.Layer
end
