import MLECollision
import Stage

/-!
SYSCOIN. All initial multilinear evaluations share a single random point.
The tables and one differing slot and vertex are fixed before these draws.
The continuation may see the whole history, point and claimed vector.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer.MLE
open Finset
open scoped Classical
attribute [local irreducible] support

variable (D : Finset (List Nat))

def drawSum : Nat → (History → Nat) → Nat
  | 0, run => run []
  | n+1, run => ∑ x ∈ D, drawSum n (fun tail => run (x :: tail))

variable {K : Type} (e : Encoding K)

/-- Charge the cap on branches where the selected evaluations agree.
Elsewhere invoke the suffix bound. No independence between these events
and the behavior of the continuation is necessary. -/
theorem lift_count (n t c : Nat) (f g : List K → K) (run : History → Nat)
    (cap : ∀ raw, run raw ≤ t)
    (wrong : ∀ raw, f (raw.map e.point) ≠ g (raw.map e.point) →
      run raw * D.card ≤ c*t) :
    drawSum D n run * D.card ≤
      count D e n f g * D.card * t + D.card^n * (c*t) := by
  induction n generalizing f g run with
  | zero =>
    rw [drawSum,count,pow_zero,one_mul]
    by_cases eq : f [] = g []
    · rw [ite_eq_left eq,one_mul,Nat.mul_comm D.card t]
      exact (Nat.mul_le_mul_right _ (cap [])).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right eq,zero_mul,zero_mul,zero_add]
      exact wrong [] eq
  | succ n ih =>
    have suffix : D.card^(n+1) * (c*t) = ∑ _ ∈ D, D.card^n * (c*t) := by
      rw [sum_const,smul_eq_mul,pow_succ',Nat.mul_assoc]
    rw [drawSum,count,suffix,sum_mul,sum_mul,sum_mul,← sum_add_distrib]
    exact sum_le_sum fun x _ => ih (fixHead f (e.point x)) (fixHead g (e.point x))
      (fun raw => run (x :: raw)) (fun raw => cap _) (fun raw h => wrong (x :: raw) h)

variable [Field K]

theorem at_slot (actual claimed : List (Table K)) (i : Nat)
    (ha : i < actual.length) (hc : i < claimed.length) (point : List K)
    (diff : interp claimed[i] point ≠ interp actual[i] point) :
    valuesAt claimed point ≠ valuesAt actual point := by
  intro eq
  have h := congrArg (fun xs : List K => xs[i]?) eq
  simp only [valuesAt,List.getElem?_map,List.getElem?_eq_getElem hc,
    List.getElem?_eq_getElem ha,Option.map_some,Option.some.injEq] at h
  exact diff h

/-- The point is in interpolation order. The history policy accounts for
both prefix-in-order and most-recent-first consumers of the raw words. -/
def initialWith (insert : History → History → History) (n : Nat)
    (claimed : List (Table K)) (next : Next K) (h : History) : Nat :=
  drawSum D n fun raw =>
    let point := raw.map e.point
    next (insert raw h) point (valuesAt claimed point)

theorem initial_bound (insert : History → History → History)
    (actual claimed : List (Table K)) (t c : Nat) (next : Next K)
    (rb : Budgeted (support limit) actual t c next) (h : History)
    (i : Nat) (ha : i < actual.length) (hc : i < claimed.length)
    (b : List Bool) (diff : claimed[i] b ≠ actual[i] b) :
    initialWith (support limit) e insert b.length claimed next h * 2^192 ≤
      (b.length*729+c) * ((2^192)^b.length*t) := by
  have r := lift_count (support limit) e b.length t c (interp claimed[i]) (interp actual[i])
    (fun raw => next (insert raw h) (raw.map e.point) (valuesAt claimed (raw.map e.point)))
    (fun _ => rb.cap _ _ _)
    (fun _ ne => rb.wrong _ _ _ (at_slot actual claimed i ha hc _ ne))
  rw [size,ext6_scale] at r
  exact r.trans ((Nat.add_le_add
    (Nat.mul_le_mul_right t (native_count e b diff)) (Nat.le_refl _)).trans_eq (by ring))

def joint (claimed : List (Table K)) (next : Next K) (h : History) :=
  initialWith D e (· ++ ·) 4 claimed next h

theorem joint_order (claimed : List (Table K)) (next : Next K) (h : History) :
    joint D e claimed next h =
    ∑ x ∈ D, ∑ y ∈ D, ∑ z ∈ D, ∑ w ∈ D,
      let p := [e.point x,e.point y,e.point z,e.point w]
      next (x :: y :: z :: w :: h) p (valuesAt claimed p) := by
  rfl

theorem joint_bound (actual claimed : List (Table K)) (t c : Nat) (next : Next K)
    (rb : Budgeted (support limit) actual t c next) (h : History)
    (i : Nat) (ha : i < actual.length) (hc : i < claimed.length)
    (v : Fin 16) (diff : claimed[i] (bits v) ≠ actual[i] (bits v)) :
    joint (support limit) e claimed next h * 2^192 ≤
      (4*729+c) * ((2^192)^4*t) :=
  initial_bound e (· ++ ·) actual claimed t c next rb h i ha hc (bits v) diff

theorem newest_first (actual claimed : List (Table K)) (t c : Nat) (next : Next K)
    (rb : Budgeted (support limit) actual t c next) (h : History)
    (i : Nat) (ha : i < actual.length) (hc : i < claimed.length)
    (v : Fin 16) (diff : claimed[i] (bits v) ≠ actual[i] (bits v)) :
    (∑ x ∈ support limit, ∑ y ∈ support limit, ∑ z ∈ support limit, ∑ w ∈ support limit,
      let p := [e.point x,e.point y,e.point z,e.point w]
      next (w :: z :: y :: x :: h) p (valuesAt claimed p)) * 2^192 ≤
      (4*729+c) * ((2^192)^4*t) :=
  initial_bound e (fun raw old => raw.reverse ++ old) actual claimed t c next rb h i ha hc (bits v) diff

#print axioms lift_count
#print axioms at_slot
#print axioms initial_bound
#print axioms joint_order
#print axioms joint_bound
#print axioms newest_first
end NativeSampler.Layer.MLE

namespace Syscoin.BabyBear6.E39610A6.Native
open NativeSampler NativeSampler.Layer NativeSampler.Layer.MLE
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact

theorem mle_joint (actual claimed : List (Table L)) (t c : Nat) (next : Next L)
    (rb : Budgeted (support limit) actual t c next) (h : History)
    (i : Nat) (ha : i < actual.length) (hc : i < claimed.length)
    (v : Fin 16) (diff : claimed[i] (bits v) ≠ actual[i] (bits v)) :
    joint (support limit) encoding claimed next h * 2^192 ≤
      (4*729+c) * ((2^192)^4*t) :=
  joint_bound encoding actual claimed t c next rb h i ha hc v diff

#print axioms mle_joint
end Syscoin.BabyBear6.E39610A6.Native
end
