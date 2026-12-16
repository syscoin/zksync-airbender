import Continuation
/-!
SYSCOIN. The line buffer has already been committed when the low-order
coordinate is drawn. A common random point folds every pair in physical
order. A wrong buffer needs only one differing pair for this count.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer
open Finset
open scoped Classical
variable {K : Type} [Field K]

def linesAt (ts : List (Table K)) (ps : List K) := ts.map (fun t => halves t ps)
def valuesAt (ts : List (Table K)) (ps : List K) := ts.map (fun t => interp t ps)

variable (D : Finset (List Nat)) (e : Encoding K)
attribute [local irreducible] support

theorem lines_count (hd : D ⊆ support limit)
    {xs ys : List (K × K)} (different : xs ≠ ys) :
    (D.filter (fun v => xs.map (foldPair (e.point v)) =
       ys.map (foldPair (e.point v)))).card ≤ 729 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact (different rfl).elim
    | cons => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      by_cases eq : a = b
      · subst b
        refine (card_le_card ?_).trans (ih (ys:=ys) (fun h => different (congrArg _ h)))
        intro v hv
        have p := mem_filter.mp hv
        exact mem_filter.mpr ⟨p.1,(List.cons.inj p.2).2⟩
      · refine (card_le_card ?_).trans (pair_count D e hd eq)
        intro v hv
        have p := mem_filter.mp hv
        exact mem_filter.mpr ⟨p.1,(List.cons.inj p.2).1⟩

abbrev Next (K : Type) := History → List K → List K → Nat

/-- `mix` combines physical pair entries in the order prescribed by the
layer. Its value on true entries is the only required correspondence. -/
def checkLines (mix : List (K × K) → K)
    (source : History → List (K × K)) (next : Next K) : Continuation K :=
  fun point past q w =>
    let buf := source past
    if q = mix buf * w then
      ∑ v ∈ D, next (v :: past) (e.point v :: point) (buf.map (foldPair (e.point v)))
    else 0

theorem check_cap (mix : List (K × K) → K)
    (source : History → List (K × K)) (next : Next K)
    (t : Nat) (cap : ∀ h point xs, next h point xs ≤ t) (point : List K) (h : History) (q w : K) :
    checkLines D e mix source next point h q w ≤ D.card * t := by
  unfold checkLines
  dsimp only
  split
  · rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun _ _ => cap _ _ _)
  · exact Nat.zero_le _

theorem check_bound (hd : D ⊆ support limit)
    (ts : List (Table K)) (mix : List (K × K) → K) (f : List K → K)
    (corr : ∀ u, mix (linesAt ts u) = f u)
    (source : History → List (K × K)) (next : Next K)
    (t c : Nat) (cap : ∀ h point xs, next h point xs ≤ t)
    (tail : ∀ h point xs, xs ≠ valuesAt ts point → next h point xs * D.card ≤ c*t)
    (point : List K) (h : History) (q w : K) (bad : q ≠ f point * w) :
    checkLines D e mix source next point h q w * D.card ≤ (729+c)*(D.card*t) := by
  unfold checkLines
  dsimp only
  split
  case isFalse => rw [zero_mul]; exact Nat.zero_le _
  case isTrue ok =>
    have diff : source h ≠ linesAt ts point := by
      intro eq
      apply bad
      rwa [eq,corr] at ok
    refine extend D _ 729 c t _
      (lines_count D e hd diff) (fun _ _ => cap _ _ _) ?_
    intro v hv miss
    apply tail
    intro eq
    apply miss
    apply mem_filter.mpr
    refine ⟨hv,?_⟩
    rw [linesAt,next_all]
    exact eq

#print axioms lines_count
#print axioms check_cap
#print axioms check_bound
end NativeSampler.Layer
end
