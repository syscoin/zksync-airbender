import LayerLedger
/-!
SYSCOIN. Leave the final evaluation vector to the next layer. The final
step sees every earlier challenge and may depend on all of them. It has
a fixed number of possible continuations. Only branches on which the
current claim is still false must establish the suffix bound.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer
open Finset
open scoped Classical
variable {K : Type} [Field K] [DecidableEq K]

abbrev Continuation (K : Type) := List K → History → K → K → Nat

variable (D : Finset (List Nat)) (e : Encoding K) (reply : Reply K)
variable (finish : Continuation K)

def play : List K → List K → History → K → K → Nat
  | [], acc, past, q, w => finish acc past q w
  | p :: ps, acc, past, q, w =>
    match NC4.checkedGkr q w (reply past) with
    | none => 0
    | some ((a,b,c,d),_) =>
      ∑ xs ∈ D,
        let r := e.point xs
        play ps (acc ++ [r]) (xs :: past)
          (a + (b + (c + d*r)*r)*r) (factor p r)

theorem play_ceiling (t : Nat) (cap : ∀ acc past q w, finish acc past q w ≤ t)
    (ps acc : List K) (past : History) (q w : K) :
    play D e reply finish ps acc past q w ≤ D.card ^ ps.length * t := by
  induction ps generalizing acc past q w with
  | nil => simpa [play] using cap acc past q w
  | cons p ps ih =>
    rw [play]
    split
    · exact Nat.zero_le _
    · rw [List.length_cons,pow_succ',Nat.mul_assoc,← smul_eq_mul,← sum_const]
      exact sum_le_sum (fun _ _ => ih _ _ _ _)

theorem lift_continuation (t c : Nat) (cap : ∀ acc past q w, finish acc past q w ≤ t)
    (ps : List K) (f : List K → K) (acc : List K) (past : History) (q w : K)
    (bound : ∀ tail h x y, x ≠ f tail * y → finish (acc ++ tail) h x y * D.card ≤ c * t) :
    play D e reply finish ps acc past q w * D.card ≤
      surviving D e reply ps f past q w * (t * D.card) + D.card^ps.length * (c*t) := by
  induction ps generalizing f acc past q w with
  | nil =>
    rw [play,surviving,List.length_nil,pow_zero,one_mul]
    by_cases eq : q = f [] * w
    · rw [ite_eq_left eq,one_mul]
      exact (Nat.mul_le_mul_right _ (cap acc past q w)).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right eq,zero_mul,zero_add]
      simpa only [List.append_nil] using bound [] past q w eq
  | cons p ps ih =>
    rw [play,surviving]
    cases h : NC4.checkedGkr q w (reply past) with
    | none => rw [zero_mul]; exact Nat.zero_le _
    | some cfs =>
      obtain ⟨⟨a,b,z,d⟩,rest⟩ := cfs
      have sums : D.card ^ (ps.length+1) * (c*t) = ∑ _ ∈ D, D.card ^ ps.length * (c*t) := by
        rw [sum_const,smul_eq_mul,pow_succ',Nat.mul_assoc]
      rw [List.length_cons,sums,sum_mul,sum_mul,← sum_add_distrib]
      refine sum_le_sum fun xs _ => ih _ _ _ _ _ ?_
      intro tail h x y bad
      rw [List.append_assoc,List.singleton_append]
      exact bound _ h x y bad

attribute [local irreducible] support

theorem play_bound (hd : D ⊆ support limit) (t c : Nat)
    (cap : ∀ acc past q w, finish acc past q w ≤ t)
    (ps : List K) (f : List K → K) (claim : K)
    (short : Along 2 f) (bad : claim ≠ weighted ps f)
    (bound : ∀ tail h x y, x ≠ f tail * y → finish tail h x y * D.card ≤ c * t) :
    play D e reply finish ps [] [] claim 1 * D.card ≤
      (ps.length * (729*3) + c) * (D.card^ps.length * t) := by
  refine (lift_continuation D e reply finish t c cap ps f [] [] claim 1 bound).trans ?_
  have h := propagation D e reply hd ps f [] claim 1 short (by rwa [mul_one])
  rw [Nat.mul_comm t D.card,← Nat.mul_assoc]
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right t h) (Nat.le_refl _)) ?_
  exact le_of_eq (by ring)

#print axioms play_ceiling
#print axioms lift_continuation
#print axioms play_bound
end NativeSampler.Layer
end
