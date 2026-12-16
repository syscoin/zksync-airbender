import Lines
/-!
SYSCOIN. A reduction consists of one batch, coordinate rounds, the
final-step check on the physical pair buffer, and one new low-bit draw.
The state passed to the suffix contains the folded physical claims. The
next batch belongs to that suffix. This models independent six-word draws,
with the second draw hidden until the pair buffer has been fixed.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer
open Finset
open scoped Classical
variable {K : Type} [Field K]

structure Stage (K : Type) where
  ops : List (Reduce K)
  physical : List (Table K)
  mix : K → List (K × K) → K

def Stage.Aligned (s : Stage K) : Prop :=
  ∀ x point, s.mix x (linesAt s.physical point) = reduceAt x s.ops point

structure Messages (K : Type) where
  rounds : History → List Nat → Reply K
  buf : History → List Nat → History → List (K × K)

variable (D : Finset (List Nat)) (e : Encoding K)

structure Budgeted (ts : List (Table K)) (t c : Nat) (next : Next K) : Prop where
  cap : ∀ h point xs, next h point xs ≤ t
  wrong : ∀ h point xs, xs ≠ valuesAt ts point → next h point xs * D.card ≤ c*t

attribute [local irreducible] support
variable [DecidableEq K]

def Stage.game (s : Stage K) (m : Messages K) (rest : Next K) (h : History)
    (ps xs : List K) (beta : List Nat) : Nat :=
  play D e (m.rounds h beta)
    (checkLines D e (s.mix (e.point beta)) (m.buf h beta)
      (fun history => rest (history ++ beta :: h)))
    ps [] [] (horner (e.point beta) xs) 1

def Stage.run (s : Stage K) (m : Messages K) (rest : Next K) (n : Nat) : Next K :=
  fun h ps xs =>
    if ps.length = n ∧ xs.length = (outputs s.ops).length then
      ∑ beta ∈ D, s.game D e m rest h ps xs beta
    else 0

def Stage.price (s : Stage K) (n : Nat) := 729 * ((outputs s.ops).length + 3*n + 1)

theorem Stage.game_cap (s : Stage K) (m : Messages K) (rest : Next K)
    (t c : Nat) (rb : Budgeted D s.physical t c rest)
    (h : History) (ps xs : List K) (beta : List Nat) :
    s.game D e m rest h ps xs beta ≤ D.card^ps.length * (D.card*t) := by
  unfold game
  exact play_ceiling D e _ _ _ (check_cap D e _ _ _ _ (fun _ _ _ => rb.cap _ _ _)) _ _ _ _ _

theorem Stage.game_bound (hd : D ⊆ support limit)
    (s : Stage K) (align : s.Aligned) (m : Messages K) (rest : Next K)
    (t c : Nat) (rb : Budgeted D s.physical t c rest)
    (h : History) (ps xs : List K) (beta : List Nat)
    (neq : horner (e.point beta) xs ≠ horner (e.point beta) (truth s.ops ps)) :
    s.game D e m rest h ps xs beta * D.card ≤
      (ps.length * (729*3) + (729+c)) * (D.card^ps.length * (D.card*t)) := by
  unfold game
  refine play_bound D e _ _ hd _ _
    (check_cap D e _ _ _ _ (fun _ _ _ => rb.cap _ _ _)) _ _ _
    (reduction_degree (e.point beta) s.ops) ?_ ?_
  · rw [reduction_claim]
    exact neq
  · exact check_bound D e hd s.physical _ _ (align _) _ _ t c
      (fun _ _ _ => rb.cap _ _ _) (fun _ _ _ => rb.wrong _ _ _)

theorem Stage.compose (hd : D ⊆ support limit)
    (s : Stage K) (align : s.Aligned) (m : Messages K) (rest : Next K)
    (n t c : Nat) (rb : Budgeted D s.physical t c rest) :
    Budgeted D (outputs s.ops) (D.card^(n+2) * t) (s.price n + c) (s.run D e m rest n) := by
  constructor
  · intro h ps xs
    unfold run
    split
    case isFalse => exact Nat.zero_le _
    case isTrue ok =>
      obtain ⟨rfl, hw⟩ := ok
      have hc : (∑ beta ∈ D, s.game D e m rest h ps xs beta) ≤
          ∑ _ ∈ D, D.card ^ ps.length * (D.card*t) :=
        sum_le_sum fun beta _ => s.game_cap D e m rest t c rb h ps xs beta
      rw [sum_const,smul_eq_mul] at hc
      exact hc.trans_eq (by rw [pow_add]; ring)
  · intro h ps xs diff
    unfold run
    split
    case isFalse => rw [zero_mul]; exact Nat.zero_le _
    case isTrue ok =>
      obtain ⟨rfl, hw⟩ := ok
      have width : xs.length = (truth s.ops ps).length := by rw [truth,List.length_map,hw]
      have hh := extend D (sameBatch D e xs (truth s.ops ps)) (729*xs.length)
        (ps.length * (729*3) + (729+c)) (D.card^ps.length * (D.card*t))
        (s.game D e m rest h ps xs) (batch_count D e hd width diff)
        (fun _ _ => s.game_cap D e m rest t c rb h ps xs _)
        (fun _ hv miss => s.game_bound D e hd align m rest t c rb h ps xs _
          (fun eq => miss (matched hv eq)))
      exact hh.trans_eq (by rw [hw,price,pow_add]; ring)

#print axioms Stage.game_cap
#print axioms Stage.game_bound
#print axioms Stage.compose
end NativeSampler.Layer
end
