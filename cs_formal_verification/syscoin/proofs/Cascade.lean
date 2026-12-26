import Indexed
/-!
SYSCOIN. Induction across an arbitrary sequence of dimension-reducing
layers. The last layer hands its claims in physical order to the main
circuit. The suffix premise is explicit. For comparison, an exact
terminal check discharges it with zero cost.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer
open scoped Classical

abbrev Levels (K : Type) := List (List Gate × Messages K)
variable {K : Type} [Field K]

def target (bottom : List (Table K)) : Levels K → List (Table K)
  | [] => bottom
  | (gs,_) :: ls => outputs (indexed (target bottom ls) gs).ops

def draws (n : Nat) : Levels K → Nat
  | [] => 0
  | _ :: ls => n + 2 + draws (n + 1) ls

def charge (n : Nat) : Levels K → Nat
  | [] => 0
  | (gs,_) :: ls => width gs + 3*n + 1 + charge (n + 1) ls

variable (D : Finset (List Nat)) (e : Encoding K)
variable [DecidableEq K]
def runAll (bottom : List (Table K)) (last : Next K) (n : Nat) : Levels K → Next K
  | [] => last
  | (gs,m) :: ls => Stage.run D e (indexed (target bottom ls) gs) m
                    (runAll bottom last (n + 1) ls) n

attribute [local irreducible] support
theorem cascade (hd : D ⊆ support limit)
    (bottom : List (Table K)) (last : Next K) (t cost : Nat)
    (binding : Budgeted D bottom t cost last)
    (n : Nat) (ls : Levels K) :
    Budgeted D (target bottom ls) (D.card ^ draws n ls * t)
      (729 * charge n ls + cost) (runAll D e bottom last n ls) := by
  induction ls generalizing n with
  | nil => simpa only [target,runAll,draws,charge,pow_zero,one_mul,mul_zero,zero_add] using binding
  | cons a ls ih =>
    obtain ⟨gs,m⟩ := a
    have h := Stage.compose D e hd _ (indexed_aligned (target bottom ls) gs) m _ n _ _ (ih (n+1))
    rw [Stage.price,indexed_width] at h
    rw [target,runAll,draws,charge,pow_add,Nat.mul_assoc, Nat.mul_add 729,Nat.add_assoc]
    exact h

def exactTail (ts : List (Table K)) : Next K :=
  fun _ ps xs => if xs = valuesAt ts ps then 1 else 0

theorem exact_binding (ts : List (Table K)) : Budgeted D ts 1 0 (exactTail ts) := by
  constructor
  · intro _ _ _
    unfold exactTail
    split <;> simp
  · intro h ps xs bad
    simp [exactTail,bad]

theorem reduction_stack (hd : D ⊆ support limit)
    (bottom : List (Table K)) (n : Nat) (ls : Levels K)
    (h : History) (ps xs : List K) (diff : xs ≠ valuesAt (target bottom ls) ps) :
    runAll D e bottom (exactTail bottom) n ls h ps xs * D.card ≤
      729 * charge n ls * D.card ^ draws n ls := by
  have r := cascade D e hd bottom _ 1 0 (exact_binding D bottom) n ls
  simpa only [mul_one,add_zero] using r.wrong h ps xs diff

#print axioms cascade
#print axioms exact_binding
#print axioms reduction_stack
end NativeSampler.Layer

namespace Syscoin.BabyBear6.E39610A6.Native
attribute [local instance] pPrime quadFact cubicFact
open scoped Classical
open NativeSampler NativeSampler.Layer
attribute [local irreducible] support

theorem all_reductions (bottom : List (Table L)) (n : Nat)
    (ls : Levels L) (h : History) (ps xs : List L)
    (diff : xs ≠ valuesAt (target bottom ls) ps) :
    runAll (support limit) encoding bottom (exactTail bottom) n ls h ps xs * 2^192 ≤
      729 * charge n ls * (2^192) ^ draws n ls := by
  have r := reduction_stack (support limit) encoding (by intro _ hx; exact hx) bottom n ls h ps xs diff
  rw [size,ext6_scale] at r
  exact r

#print axioms all_reductions
end Syscoin.BabyBear6.E39610A6.Native
end
