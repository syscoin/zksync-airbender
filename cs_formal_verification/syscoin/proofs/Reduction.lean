import Batching

/-!
SYSCOIN. The dimension-reducing layers fold two evaluations from each
input. The two products from a rational row are the numerator and
denominator identities, with no assumption about division. Supplied
indices must select the intended inputs and preserve the output order.
-/
set_option autoImplicit false

namespace NativeSampler.Layer
noncomputable section
open Polynomial
open scoped Classical
variable {K : Type} [Field K]

abbrev Table (K : Type) := List Bool → K

def halves (t : Table K) (ps : List K) : K × K :=
  (interp (fun xs => t (false::xs)) ps, interp (fun xs => t (true::xs)) ps)

theorem next_point (t : Table K) (ps : List K) (x : K) :
    foldPair x (halves t ps) = interp t (x :: ps) := rfl

theorem next_all (ts : List (Table K)) (ps : List K) (x : K) :
    (ts.map (fun t => halves t ps)).map (foldPair x) =
      ts.map (fun t => interp t (x :: ps)) := by
  rw [List.map_map]
  rfl

inductive Reduce (K : Type)
  | product (x : Table K)
  | fraction (x y : Table K)

def outputs : List (Reduce K) → List (Table K)
  | [] => []
  | .product x :: rest =>
    (fun bs => x (false::bs) * x (true::bs)) :: outputs rest
  | .fraction x y :: rest =>
    (fun bs => x (false::bs) * y (true::bs) + x (true::bs) * y (false::bs)) ::
    (fun bs => y (false::bs) * y (true::bs)) :: outputs rest

def reduceAt (x : K) : List (Reduce K) → List K → K
  | [], _ => 0
  | .product f :: next, ps =>
    let a := halves f ps
    a.1 * a.2 + reduceAt x next ps * x
  | .fraction f g :: next, ps =>
    let a := halves f ps
    let b := halves g ps
    (a.1 * b.2 + a.2 * b.1) + (b.1 * b.2 + reduceAt x next ps * x) * x

theorem reduction_degree (x : K) (inputs : List (Reduce K)) :
    Along 2 (reduceAt x inputs) := by
  induction inputs with
  | nil => exact Along.constant 0 2
  | cons a xs ih =>
    have lo (t : Table K) : Along 1 (fun ps => (halves t ps).1) :=
      interp_degree _
    have hi (t : Table K) : Along 1 (fun ps => (halves t ps).2) :=
      interp_degree _
    have mul (f : List K → K) (h : Along 2 f) : Along 2 (fun ps => f ps * x) := by
      simpa only [mul_comm x] using h.scale x
    cases a with
    | product f => exact ((lo f).product (hi f)).add (mul _ ih)
    | fraction f g =>
      exact (((lo f).product (hi g)).add ((hi f).product (lo g))).add
        (mul _ (((lo g).product (hi g)).add (mul _ ih)))

theorem halves_at (f : Table K) (bs : List Bool) :
    halves f (bs.map bit) = (f (false :: bs),f (true :: bs)) := by
  rw [halves,table_value,table_value]

theorem boolean_reduction (x : K) (inputs : List (Reduce K)) (bs : List Bool) :
    reduceAt x inputs (bs.map bit) = horner x ((outputs inputs).map (fun t => t bs)) := by
  induction inputs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp only [reduceAt,outputs,List.map_cons,halves_at,horner,ih]

theorem interpolate_batch (x : K) (ts : List (Table K)) (ps : List K) :
    interp (fun bs => horner x (ts.map (fun t => t bs))) ps =
      horner x (ts.map (fun t => interp t ps)) := by
  induction ps generalizing ts with
  | nil => rfl
  | cons a ps ih =>
    let lo (t : Table K) (bs : List Bool) := t (false::bs)
    let hi (t : Table K) (bs : List Bool) := t (true::bs)
    have left := ih (ts.map lo)
    have right := ih (ts.map hi)
    simp only [List.map_map,Function.comp_def,lo,hi] at left right
    rw [interp,left,right]
    clear left right
    induction ts with
    | nil => simp [horner]
    | cons f rest step =>
      simp only [List.map_cons,horner]
      rw [← step,interp]
      ring

/-- The verifier starts with the batch of the output table claims. Its
terminal polynomial contains products of separately extended inputs. -/
theorem reduction_claim (x : K) (inputs : List (Reduce K)) (ps : List K) :
    weighted ps (reduceAt x inputs) = horner x ((outputs inputs).map
      (fun t => interp t ps)) := by
  rw [weighted_table]
  have eq : (fun bs => reduceAt x inputs (bs.map bit)) =
      (fun bs => horner x ((outputs inputs).map (fun t => t bs))) :=
    funext (boolean_reduction x inputs)
  rw [eq,interpolate_batch]

attribute [local irreducible] support
variable [DecidableEq K]

theorem reduction_bound (e : Encoding K) (reply : Reply K) (ps : List K)
    (inputs : List (Reduce K)) (x claim : K)
    (diff : claim ≠ horner x ((outputs inputs).map (fun t => interp t ps))) :
    surviving (support limit) e reply ps (reduceAt x inputs) [] claim 1 * 2^192 ≤
      ps.length * (729*3) * (2^192)^ps.length := by
  have h := propagation (support limit) e reply (by intro y hy;exact hy)
    ps _ [] claim 1 (reduction_degree x inputs) (by rwa [mul_one,reduction_claim])
  rw [size,ext6_scale] at h
  exact h

#print axioms next_point
#print axioms next_all
#print axioms reduction_degree
#print axioms halves_at
#print axioms boolean_reduction
#print axioms interpolate_batch
#print axioms reduction_claim
#print axioms reduction_bound
end
end NativeSampler.Layer
