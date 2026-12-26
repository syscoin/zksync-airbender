import Cascade
/-!
SYSCOIN. A non-reducing layer has a prefix of active output claims and
a suffix of zero claims. Those zero claims keep their own distinct powers
of the batching challenge. They are checked against the actual relation.
The next vector consists of the active evaluations after any checked
cache substitution. It is fixed after the cubic rounds of this layer.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer
open Finset
open scoped Classical
variable {K : Type} [Field K]

structure Main (K : Type) where
  inputs : List (Table K)
  slots : List (Table K)
  live : Nat
  mix : K → List K → K

def Main.algebra (s : Main K) (x : K) (point : List K) :=
  s.mix x (valuesAt s.inputs point)

structure Main.Valid (s : Main K) : Prop where
  fits : s.live ≤ s.slots.length
  degree : ∀ x, Along 2 (s.algebra x)
  claim : ∀ x ps, weighted ps (s.algebra x) = horner x (valuesAt s.slots ps)

def Main.active (s : Main K) := s.slots.take s.live
def Main.padded (s : Main K) (xs : List K) :=
  xs ++ List.replicate (s.slots.length - s.live) 0

theorem Main.padded_len (s : Main K) (v : s.Valid) {xs : List K} (hw : xs.length = s.live) :
    (s.padded xs).length = s.slots.length := by
  rw [padded,List.length_append,List.length_replicate,hw,Nat.add_sub_of_le v.fits]

theorem Main.padded_diff (s : Main K) (ps xs : List K) (hw : xs.length = s.live)
    (diff : xs ≠ valuesAt s.active ps) : s.padded xs ≠ valuesAt s.slots ps := by
  intro eq
  apply diff
  rw [active,valuesAt,List.map_take]
  change xs = (valuesAt s.slots ps).take s.live
  rw [← eq, padded, ← hw, List.take_left]

structure Responses (K : Type) where
  rounds : History → List Nat → Reply K
  values : History → List Nat → History → List K

variable (D : Finset (List Nat)) (e : Encoding K)
attribute [local irreducible] support
variable [DecidableEq K]

def Main.check (s : Main K) (x : K) (msg : History → List K) (next : Next K) :
    Continuation K :=
  fun point h q w =>
    if q = s.mix x (msg h) * w then next h point (msg h) else 0

theorem Main.check_cap (s : Main K) (x : K) (msg : History → List K)
    (next : Next K) (t : Nat) (cap : ∀ h ps xs, next h ps xs ≤ t)
    (point : List K) (h : History) (q w : K) : s.check x msg next point h q w ≤ t := by
  unfold check
  split
  · exact cap _ _ _
  · exact Nat.zero_le _

theorem Main.check_bound (s : Main K) (x : K) (msg : History → List K)
    (next : Next K) (t c : Nat)
    (bound : ∀ h point ys, ys ≠ valuesAt s.inputs point → next h point ys * D.card ≤ c*t)
    (point : List K) (h : History) (q w : K) (bad : q ≠ s.algebra x point * w) :
    s.check x msg next point h q w * D.card ≤ c*t := by
  unfold check
  split
  case isFalse => rw [zero_mul]; exact Nat.zero_le _
  case isTrue ok =>
    apply bound
    intro eq
    apply bad
    rwa [eq] at ok

def Main.game (s : Main K) (m : Responses K) (rest : Next K) (h : History)
    (ps xs : List K) (beta : List Nat) : Nat :=
  play D e (m.rounds h beta) (s.check (e.point beta) (m.values h beta)
      (fun history => rest (history ++ beta :: h)))
    ps [] [] (horner (e.point beta) (s.padded xs)) 1

def Main.run (s : Main K) (m : Responses K) (rest : Next K) (n : Nat) : Next K :=
  fun h ps xs =>
    if ps.length = n ∧ xs.length = s.live then
      ∑ beta ∈ D, s.game D e m rest h ps xs beta
    else 0

theorem Main.game_cap (s : Main K) (m : Responses K) (rest : Next K)
    (t c : Nat) (rb : Budgeted D s.inputs t c rest)
    (h : History) (ps xs : List K) (beta : List Nat) :
    s.game D e m rest h ps xs beta ≤ D.card^ps.length * t := by
  unfold game
  exact play_ceiling D e _ _ _ (s.check_cap _ _ _ _ (fun _ _ _ => rb.cap _ _ _)) _ _ _ _ _

theorem Main.game_bound (hd : D ⊆ support limit)
    (s : Main K) (v : s.Valid) (m : Responses K) (rest : Next K)
    (t c : Nat) (rb : Budgeted D s.inputs t c rest)
    (h : History) (ps xs : List K) (beta : List Nat)
    (neq : horner (e.point beta) (s.padded xs) ≠ horner (e.point beta) (valuesAt s.slots ps)) :
    s.game D e m rest h ps xs beta * D.card ≤
      (ps.length * (729*3) + c) * (D.card^ps.length * t) := by
  unfold game
  refine play_bound D e _ _ hd _ _
    (s.check_cap _ _ _ _ (fun _ _ _ => rb.cap _ _ _)) _ _ _
    (v.degree (e.point beta)) ?_ ?_
  · rw [v.claim]
    exact neq
  · exact s.check_bound D _ _ _ t c (fun _ _ _ => rb.wrong _ _ _)

theorem Main.all_cap (s : Main K) (m : Responses K) (rest : Next K)
    (n t c : Nat) (rb : Budgeted D s.inputs t c rest)
    (h : History) (ps xs : List K) :
    s.run D e m rest n h ps xs ≤ D.card^(n+1) * t := by
  unfold run
  split
  case isFalse => exact Nat.zero_le _
  case isTrue ok =>
    obtain ⟨rfl, _⟩ := ok
    have hc : (∑ beta ∈ D, s.game D e m rest h ps xs beta) ≤
        ∑ _ ∈ D, D.card ^ ps.length * t :=
      sum_le_sum fun beta _ => s.game_cap D e m rest t c rb h ps xs beta
    rw [sum_const,smul_eq_mul] at hc
    exact hc.trans_eq (by rw [pow_succ]; ring)

def Main.price (s : Main K) (n : Nat) := 729 * (s.slots.length + 3*n)

/-- An error in either the live claims or the zero suffix suffices. -/
theorem Main.all_wrong (hd : D ⊆ support limit)
    (s : Main K) (v : s.Valid) (m : Responses K) (rest : Next K)
    (n t c : Nat) (rb : Budgeted D s.inputs t c rest)
    (h : History) (ps xs : List K) (bad : s.padded xs ≠ valuesAt s.slots ps) :
    s.run D e m rest n h ps xs * D.card ≤ (s.price n + c) * (D.card^(n+1)*t) := by
  unfold run
  split
  case isFalse => rw [zero_mul]; exact Nat.zero_le _
  case isTrue ok =>
    obtain ⟨rfl, hw⟩ := ok
    have width : (s.padded xs).length = (valuesAt s.slots ps).length := by
      rw [valuesAt,List.length_map,s.padded_len v hw]
    have hh := extend D (sameBatch D e (s.padded xs) (valuesAt s.slots ps))
      (729*(s.padded xs).length) (ps.length * (729*3) + c) (D.card^ps.length*t)
      (s.game D e m rest h ps xs) (batch_count D e hd width bad)
      (fun _ _ => s.game_cap D e m rest t c rb h ps xs _)
      (fun _ hv miss => s.game_bound D e hd v m rest t c rb h ps xs _
        (fun eq => miss (matched hv eq)))
    exact hh.trans_eq (by rw [s.padded_len v hw,price,pow_succ]; ring)

theorem Main.compose (hd : D ⊆ support limit)
    (s : Main K) (v : s.Valid) (m : Responses K) (rest : Next K)
    (n t c : Nat) (rb : Budgeted D s.inputs t c rest) :
    Budgeted D s.active (D.card^(n+1)*t) (s.price n + c) (s.run D e m rest n) := by
  refine ⟨s.all_cap D e m rest n t c rb, ?_⟩
  intro h ps xs miss
  by_cases hw : xs.length = s.live
  · exact s.all_wrong D e hd v m rest n t c rb h ps xs (s.padded_diff ps xs hw miss)
  · simp [run,hw]

#print axioms Main.all_cap
#print axioms Main.all_wrong
#print axioms Main.compose
#print axioms Main.padded_len
#print axioms Main.padded_diff
#print axioms Main.check_cap
#print axioms Main.check_bound
#print axioms Main.game_cap
#print axioms Main.game_bound
end NativeSampler.Layer
end
