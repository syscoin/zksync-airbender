import NativeReturn
import NC4Round
import NC4RawReplay

/-! SYSCOIN. Successful walks admit structural upper bounds on implicit words.
Do not assume a matching setup cap, sorted openings or a predetermined branch.
A cache miss at a lower level costs explicit input, already charged to the wire.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000

namespace RetainedEpilogue.ABI
open NC4.Sidecar NC4.Sidecar.Setup NC4.Sidecar.Path NC4.Sidecar.Stack Counted
variable {R S : Type} {t : Cache} {n m : Nat}

def Limit (t : Cache) (n : Nat) (p : Plan R) : Prop :=
  ∀ {es r}, Walk t p es r → implicitWords es ≤ n

theorem Limit.grow {p : Plan R} (le : n ≤ m) (h : Limit t n p) : Limit t m p :=
  fun walk => Nat.le_trans (h walk) le

theorem Limit.reject : Limit t n (Plan.reject : Plan R) := by
  intro _ _ walk; cases walk

theorem Limit.done (x : R) : Limit t n (.done x) := by
  intro es r walk; cases walk; exact Nat.zero_le _

theorem charge_append (a b : List Event) :
    implicitWords (a ++ b) = implicitWords a + implicitWords b := by
  simp only [implicitWords,List.countP_append]
  omega

theorem charge_reads (ws : Words) : implicitWords (ws.map Event.explicit) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [implicitWords, List.map_cons, List.countP_cons, isTail, isHit,
      Bool.false_eq_true, ↓reduceIte] at *
    omega

theorem Limit.thenBind {a : Plan R} {b : R → Plan S}
    (p : Limit t n a) (q : ∀ x, Limit t m (b x)) : Limit t (n + m) (bind a b) := by
  intro es r walk
  obtain ⟨x,front,tail,rfl,h,k⟩ := splitBind walk
  rw [charge_append]
  exact Nat.add_le_add (p h) (q x k)

theorem Limit.read {k : Words → Plan R} (width : Nat) (h : ∀ ws, Limit t n (k ws)) :
    Limit t n (readN width k) := by
  intro es r walk
  obtain ⟨ws,tail,_,rfl,after⟩ := splitRead walk
  rw [charge_append, charge_reads, zero_add]
  exact h ws after

theorem Limit.ordinary {k : Words → Plan R} (width : Nat) (h : ∀ ws, Limit t n (k ws)) :
    Limit t n (readWords width k) := by
  induction width generalizing k with
  | zero => exact h []
  | succ width ih =>
    intro es r walk
    rw [readWords] at walk
    cases walk with
    | @explicit _ w _ tail _ _ after =>
      have bound := ih (k := fun rest => k (w::rest)) (fun rest => h _) after
      simpa only [implicitWords,List.countP_cons,isHit,isTail,Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero] using bound

theorem Limit.ask (u : Nodes) (i level : Nat) {k : Words → Plan R}
    (h : ∀ ws, Limit t n (k ws)) :
    Limit t ((if level < 9 then 0 else 8) + n) (request (queryAt u i level) k) := by
  intro es r walk
  cases walk with
  | @cached _ _ tail _ next =>
    cases e : sibling t (queryAt u i level) with
    | none =>
      rw [e] at next
      have cost := Limit.ordinary 8 h next
      simp only [implicitWords,List.countP_cons,isTail,isHit,Bool.false_eq_true,
        ↓reduceIte] at cost ⊢
      omega
    | some d =>
      have hi : ¬ level < 9 := fun lo => by
        have z := Path.ordinary (t := t) u i level lo
        rw [e] at z
        cases z
      rw [e] at next
      have cost := h (List.ofFn d) next
      rw [ite_eq_right hi]
      simp only [implicitWords,List.countP_cons,isTail,isHit,Bool.false_eq_true,
        ↓reduceIte] at cost ⊢
      omega

theorem Limit.path (c : Compress) (u : Nodes) (i j : Nat)
    {finish : List Item → Plan R} (h : ∀ s, Limit t m (finish s))
    (fuel level : Nat) (s : List Item) (d : Digest) :
    Limit t (8 * (level + fuel - max level 9) + m)
      (climb c u i j finish fuel level s d) := by
  induction fuel generalizing level s d with
  | zero =>
    rw [climb]
    split
    · exact Limit.grow (by omega) (h s)
    · exact Limit.reject
  | succ fuel ih =>
    rw [climb]
    split
    · exact Limit.grow (by omega) (ih _ _ _)
    · split
      · exact Limit.grow (by omega) (h _)
      · exact Limit.reject
    · apply Limit.grow (n := (if level < 9 then 0 else 8) +
          (8 * (level + 1 + fuel - max (level + 1) 9) + m)) (by split <;> omega)
      exact Limit.ask u i level (fun _ => ih _ _ _)

theorem Limit.round (terminal : Nat) (c : Compress) (u : Nodes) (opening : Nat → Digest)
    (xs : List Nat) (prev : Option Nat) (s : List Item) (held : Option Digest) :
    Limit t (96 * xs.length) (verify terminal c u opening xs prev s held) := by
  induction xs generalizing prev s held with
  | nil =>
    rw [verify]
    split
    · exact Limit.done _
    · exact Limit.reject
  | cons i xs ih =>
    rw [verify]
    split
    · dsimp only
      split
      · exact Limit.grow (by simp only [List.length_cons]; omega) (ih _ _ _)
      · exact Limit.grow (by simp only [List.length_cons]; omega)
          (Limit.path c u i _ (fun out => ih (some i) out none) 21 0 _ _)
    · exact Limit.reject

open NC4.Raw NC4.Replay Syscoin.BabyBear6.E39610A6
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact

theorem at_most_one (req : Request L) (b : Block L) :
    implicitWords (steps req b) ≤ 6 := by
  have literal (x : L) : implicitWords (literals x) = 0 := charge_reads _
  have tail (x : Tail) : implicitWords [.inferred x] = 6 := by rfl
  cases req <;> cases b <;>
    simp only [steps, charge_append, literal, tail, zero_add]
  all_goals first | exact Nat.le_refl _ | exact Nat.zero_le _ | split <;> simp [literal,tail]

theorem Limit.sum {k : Block L → Plan R} (req : Request L) (h : ∀ b, Limit t n (k b)) :
    Limit t (6 + n) (oneBlock req k) := by
  intro _ _ walk
  obtain ⟨b,tail,_,rfl,after⟩ := one_cases walk
  rw [charge_append]
  exact Nat.add_le_add (at_most_one req b) (h b after)

theorem Limit.rounds (machine : Machine L S) (count : Nat) (s : S)
    {finish : Trace L S → Plan R} (h : ∀ x, Limit t n (finish x)) :
    Limit t (6 * count + n) (execute machine count s finish) := by
  induction count generalizing s finish with
  | zero => rw [Nat.mul_zero, Nat.zero_add, execute]; exact h []
  | succ count ih =>
    rw [execute]
    rw [show 6 * (count+1) + n = 6 + (6 * count + n) by omega]
    apply Limit.sum
    intro b
    exact ih _ (fun _ => h _)

#print axioms Limit.thenBind
#print axioms Limit.read
#print axioms Limit.ask
#print axioms Limit.path
#print axioms Limit.round
#print axioms at_most_one
#print axioms Limit.rounds
end RetainedEpilogue.ABI
