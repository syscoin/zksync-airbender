import Stage
/-!
SYSCOIN. The physical array and the order of the Horner slots need not
agree. Gate indices refer to physical pairs. The dot product that passes
claims to the next layer always uses physical order. Both sides below use
the same total lookup. Source correspondence requires in-range indices and
the intended product or numerator/denominator role at each slot.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer
open scoped Classical
variable {K : Type} [Field K]

inductive Gate where
  | product (i : Nat)
  | fraction (i j : Nat)

def pick {A : Type} (fallback : A) : Nat → List A → A
  | _, [] => fallback
  | 0, x :: _ => x
  | n+1, _ :: xs => pick fallback n xs

theorem pick_map {A B : Type} (xs : List A) (f : A → B) (a : A) (i : Nat) :
    pick (f a) i (xs.map f) = f (pick a i xs) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih n

def zeroTable (_ : List Bool) : K := 0

theorem empty_halves (p : List K) : halves zeroTable p = (0,0) := by
  have z : interp zeroTable p = 0 := by
    induction p with
    | nil => rfl
    | cons x xs ih =>
      change (1-x)*interp zeroTable xs + x*interp zeroTable xs = 0
      rw [ih,mul_zero,mul_zero,add_zero]
  exact Prod.ext z z

theorem read_lines (ts : List (Table K)) (point : List K) (i : Nat) :
    pick (0,0) i (linesAt ts point) =
      halves (pick zeroTable i ts) point := by
  have h := pick_map ts (fun t => halves t point) zeroTable i
  rw [empty_halves] at h
  exact h

def Gate.inputs (ts : List (Table K)) : Gate → Reduce K
  | .product i => .product (pick zeroTable i ts)
  | .fraction i j => .fraction (pick zeroTable i ts) (pick zeroTable j ts)

def mixPhysical (x : K) (buf : List (K × K)) : List Gate → K
  | [] => 0
  | .product i :: rest =>
    let a := pick (0,0) i buf
    a.1*a.2 + mixPhysical x buf rest * x
  | .fraction i j :: rest =>
    let a := pick (0,0) i buf
    let b := pick (0,0) j buf
    (a.1*b.2 + a.2*b.1) + (b.1*b.2 + mixPhysical x buf rest * x) * x

def indexed (ts : List (Table K)) (gs : List Gate) : Stage K where
  ops := gs.map (Gate.inputs ts)
  physical := ts
  mix x buf := mixPhysical x buf gs

theorem indexed_aligned (ts : List (Table K)) (gs : List Gate) :
    (indexed ts gs).Aligned := by
  intro x p
  change mixPhysical x (linesAt ts p) gs = reduceAt x (gs.map (Gate.inputs ts)) p
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp only [mixPhysical,List.map_cons,Gate.inputs,reduceAt,read_lines,ih]

def width : List Gate → Nat
  | [] => 0
  | .product _ :: gs => width gs + 1
  | .fraction _ _ :: gs => width gs + 2

theorem indexed_width (ts : List (Table K)) (gs : List Gate) :
    (outputs (indexed ts gs).ops).length = width gs := by
  change (outputs (gs.map (Gate.inputs ts))).length = width gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp only [List.map_cons,Gate.inputs,outputs,List.length_cons,width,ih]

#print axioms pick_map
#print axioms empty_halves
#print axioms read_lines
#print axioms indexed_aligned
#print axioms indexed_width
end NativeSampler.Layer
end
