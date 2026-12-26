import LayerHonest

/-!
SYSCOIN. Batching and one extra coordinate of a dimension reduction.
`compute_claim` evaluates the slot vector by reverse Horner. The zero and
two-slot cases participate at distinct powers. The claims are fixed before
the draw. The second part covers the affine fold on pairs of evaluations.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer
open Polynomial Finset
variable {K : Type} [Field K]
open scoped Classical

def batchPoly : List K → K[X]
  | [] => 0
  | x :: tail => C x + batchPoly tail * X

def horner (r : K) : List K → K
  | [] => 0
  | x :: xs => x + horner r xs * r

theorem batch_eval (xs : List K) (r : K) : (batchPoly xs).eval r = horner r xs := by
  induction xs with
  | nil => simp [batchPoly,horner]
  | cons x xs ih => rw [batchPoly,horner,eval_add,eval_C,eval_mul,eval_X,ih]

theorem batch_degree (xs : List K) : (batchPoly xs).natDegree ≤ xs.length := by
  induction xs with
  | nil => simp [batchPoly]
  | cons x xs ih =>
    rw [List.length_cons,batchPoly]
    exact natDegree_add_le_of_degree_le (by simp)
      (le_trans natDegree_mul_le (Nat.add_le_add ih natDegree_X_le))

theorem batch_injective {xs ys : List K} (width : xs.length = ys.length)
    (eq : batchPoly xs = batchPoly ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero width.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at width
    | cons y ys =>
      have h := congrArg (fun f : K[X] => f.eval 0) eq
      have xy : x = y := by simpa [batchPoly] using h
      subst y
      rw [batchPoly,batchPoly,add_right_inj] at eq
      exact congrArg (List.cons x) (ih (Nat.succ.inj width)
        (mul_right_cancel₀ X_ne_zero eq))

inductive Slots (K : Type) where
  | zero
  | single (a : K)
  | pair (a b : K)

def expand : List (Slots K) → List K
  | [] => []
  | .zero :: xs => 0 :: expand xs
  | .single a :: xs => a :: expand xs
  | .pair a b :: xs => a :: b :: expand xs

def step (r v : K) : Slots K → K
  | .zero => v * r
  | .single a => a + v * r
  | .pair a b => a + (b + v * r) * r

theorem reverse_horner (ds : List (Slots K)) (r : K) :
    ds.reverse.foldl (step r) 0 = horner r (expand ds) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    cases d <;> simp [horner,expand,step]

theorem capacity (ds : List (Slots K)) : (expand ds).length ≤ 2 * ds.length := by
  induction ds with
  | nil => simp [expand]
  | cons d ds ih => cases d <;> simp only [expand,List.length_cons] <;> omega

attribute [local irreducible] support

variable (D : Finset (List Nat)) (e : Encoding K)

theorem root_count (hd : D ⊆ support limit) (f : K[X]) (nz : f ≠ 0) :
    (D.filter (fun x => f.eval (e.point x) = 0)).card ≤ 729 * f.natDegree := by
  let hit := D.filter (fun x => f.eval (e.point x) = 0)
  have hx : ∀ x ∈ hit.toList, x ∈ D ∧ f.eval (e.point x) = 0 :=
    fun _ h => mem_filter.mp (mem_toList.mp h)
  have h := one_polynomial e f nz hit.toList hit.nodup_toList
    (fun y k => (valid (hd (hx y k).1)).1)
    (fun y k => (valid (hd (hx y k).1)).2) (fun _ k => (hx _ k).2)
  rwa [length_toList] at h

theorem batch_count (hd : D ⊆ support limit) {xs ys : List K}
    (width : xs.length = ys.length) (diff : xs ≠ ys) :
    (D.filter (fun x => horner (e.point x) xs = horner (e.point x) ys)).card ≤
      729 * xs.length := by
  have nz : batchPoly xs - batchPoly ys ≠ 0 :=
    sub_ne_zero.mpr (fun h => diff (batch_injective width h))
  have deg : (batchPoly xs - batchPoly ys).natDegree ≤ xs.length :=
    le_trans (natDegree_sub_le _ _) (max_le (batch_degree xs) (width.symm ▸ batch_degree ys))
  have bound := (root_count D e hd _ nz).trans (Nat.mul_le_mul_left _ deg)
  simpa only [eval_sub,batch_eval,sub_eq_zero] using bound

theorem slots_count (hd : D ⊆ support limit) {ds es : List (Slots K)}
    (width : (expand ds).length = (expand es).length) (diff : expand ds ≠ expand es) :
    (D.filter (fun x => ds.reverse.foldl (step (e.point x)) 0 =
                        es.reverse.foldl (step (e.point x)) 0)).card ≤
        729 * (2 * ds.length) := by
  have h := (batch_count D e hd width diff).trans (Nat.mul_le_mul_left _ (capacity ds))
  simpa only [reverse_horner] using h

def foldPair (r : K) (ab : K × K) : K := (1-r)*ab.1 + r*ab.2

def pairLine (ab : K × K) : K[X] := C ab.1 + C (ab.2-ab.1) * X

theorem pair_eval (ab : K × K) (r : K) : (pairLine ab).eval r = foldPair r ab := by
  simp [pairLine,foldPair]
  ring

theorem pair_degree (ab : K × K) : (pairLine ab).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le (by simp) (le_trans (natDegree_C_mul_le _ _) natDegree_X_le)

theorem pair_count (hd : D ⊆ support limit) {ab cd : K × K} (diff : ab ≠ cd) :
    (D.filter (fun x => foldPair (e.point x) ab = foldPair (e.point x) cd)).card ≤ 729 := by
  have nz : pairLine ab - pairLine cd ≠ 0 := by
    intro h
    have q := sub_eq_zero.mp h
    have x := congrArg (fun f : K[X] => f.eval 0) q
    have y := congrArg (fun f : K[X] => f.eval 1) q
    apply diff
    exact Prod.ext (by simpa [pair_eval,foldPair] using x) (by simpa [pair_eval,foldPair] using y)
  have deg := le_trans (natDegree_sub_le (pairLine ab) (pairLine cd))
      (max_le (pair_degree ab) (pair_degree cd))
  have h := (root_count D e hd _ nz).trans (Nat.mul_le_mul_left _ deg)
  simpa only [eval_sub,pair_eval,sub_eq_zero,Nat.mul_one] using h

/-- The variable and the two vectors have been fixed before this single
draw. The event of matching all rows is contained in the event of matching
one differing row, independent of the number of rows. -/
theorem folded_count {I : Type} (hd : D ⊆ support limit)
    {f g : I → K × K} (diff : f ≠ g) :
    (D.filter (fun x => ∀ i, foldPair (e.point x) (f i) =
          foldPair (e.point x) (g i))).card ≤ 729 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
  refine (card_le_card ?_).trans (pair_count D e hd hi)
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 i⟩

#print axioms batch_eval
#print axioms batch_degree
#print axioms batch_injective
#print axioms reverse_horner
#print axioms capacity
#print axioms root_count
#print axioms batch_count
#print axioms slots_count
#print axioms pair_eval
#print axioms pair_degree
#print axioms pair_count
#print axioms folded_count
end NativeSampler.Layer
end
