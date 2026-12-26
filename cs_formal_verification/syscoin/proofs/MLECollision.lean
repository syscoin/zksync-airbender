import Batching

/-!
SYSCOIN. Compare fixed tables on a fresh product of six-word coordinates.
The explicit differing vertex is fixed together with the tables before the
sample. No claim about a real transcript, accepted openings, or work credit.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer.MLE
open Polynomial Finset
open scoped Classical
attribute [local irreducible] support

variable {K : Type} [Field K]

/-- The innermost indicator tests equality at the sampled point. Each outer
sum corresponds to an independent draw with replacement. -/
def count (D : Finset (List Nat)) (e : Encoding K) :
    Nat → (List K → K) → (List K → K) → Nat
  | 0, f, g => if f [] = g [] then 1 else 0
  | n + 1, f, g => ∑ x ∈ D,
      count D e n (fixHead f (e.point x)) (fixHead g (e.point x))

variable (D : Finset (List Nat)) (e : Encoding K)

omit [Field K] in
theorem ceiling (n : Nat) (f g : List K → K) :
    count D e n f g ≤ D.card ^ n := by
  induction n generalizing f g with
  | zero => rw [count,pow_zero]; split <;> simp
  | succ n ih =>
    rw [count,pow_succ',← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ _ => ih _ _

/-- At most 729 raw six-word samples erase a fixed discrepancy on a line.
Differing at either one vertex suffices even when the endpoint sums agree. -/
theorem one_step (hd : D ⊆ support limit) {f g : List K → K}
    (hf : Along 1 f) (hg : Along 1 g) (x : K) (tail : List K)
    (diff : f (x :: tail) ≠ g (x :: tail)) :
    (D.filter fun a => f (e.point a :: tail) = g (e.point a :: tail)).card ≤ 729 := by
  obtain ⟨u,du,hu⟩ := hf [] tail
  obtain ⟨v,dv,hv⟩ := hg [] tail
  simp only [List.nil_append] at hu hv
  have nz : u - v ≠ 0 := sub_ne_zero.mpr (fun eq =>
    diff ((hu x).symm.trans (eq ▸ hv x)))
  have deg := (natDegree_sub_le u v).trans (max_le du dv)
  have h := (root_count D e hd _ nz).trans (Nat.mul_le_mul_left _ deg)
  simpa only [eval_sub,hu,hv,sub_eq_zero,Nat.mul_one] using h

/-- Fix the untouched coordinates at their witness values. A draw on the
resulting nonzero line can erase this witness, in which case count every
completion. Otherwise its tail is still a witness for the restricted pair. -/
theorem along_count (hd : D ⊆ support limit) (w : List K) {f g : List K → K}
    (hf : Along 1 f) (hg : Along 1 g) (diff : f w ≠ g w) :
    count D e w.length f g * D.card ≤ w.length * 729 * D.card ^ w.length := by
  induction w generalizing f g with
  | nil => simp only [List.length_nil,count,ite_eq_right diff,zero_mul,le_refl]
  | cons x tail ih =>
    rw [List.length_cons,count]
    refine branches D _ tail.length 729 _
      (one_step D e hd hf hg x tail diff) (fun _ _ => ceiling D e _ _ _) ?_
    intro a ha miss
    exact ih (hf.restrict (e.point a)) (hg.restrict (e.point a))
      (fun eq => miss (mem_filter.mpr ⟨ha,eq⟩))

def vertex (b : List Bool) : List K := b.map fun x => if x then 1 else 0

theorem at_vertex (t : List Bool → K) (b : List Bool) :
    interp t (vertex b) = t b := by
  induction b generalizing t with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [vertex,List.map_cons,Bool.false_eq_true,ite_false,
      ite_true,interp,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add] <;> exact ih _

theorem native_count (b : List Bool) {s t : List Bool → K} (diff : s b ≠ t b) :
    count (support limit) e b.length (interp s) (interp t) * 2^192 ≤
      b.length * 729 * (2^192)^b.length := by
  have ne : interp s (vertex b) ≠ interp t (vertex b) := by
    rw [at_vertex,at_vertex]
    exact diff
  have h := along_count (support limit) e (fun _ hx => hx) (vertex b)
    (interp_degree s) (interp_degree t) ne
  simpa only [vertex,List.length_map,size,ext6_scale] using h

def mass (n : Nat) (s t : List Bool → K) : ℚ :=
  (count (support limit) e n (interp s) (interp t) : ℚ) / ((2:ℚ)^192)^n

theorem native_mass (b : List Bool) {s t : List Bool → K} (diff : s b ≠ t b) :
    mass e b.length s t ≤ b.length * 729 / (2:ℚ)^192 := by
  have pos : (0:ℚ) < 2^192 := pow_pos (by decide) _
  apply (div_le_div_iff₀ (pow_pos pos b.length) pos).mpr
  have h := (Nat.cast_le (α := ℚ)).mpr (native_count e b diff)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h

/-- Slot i is at Boolean coordinates 0,1,2,3 of i, least significant first.
Only lists of length four contribute to a four-coordinate interpolation. -/
def bits (i : Fin 16) : List Bool :=
  [i.val.testBit 0, i.val.testBit 1, i.val.testBit 2, i.val.testBit 3]

def slot : List Bool → Fin 16
  | [a,b,c,d] => Fin.ofNat 16 (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat)
  | _ => 0

theorem slot_bits : ∀ i : Fin 16, slot (bits i) = i := by decide +kernel

theorem bits_slot : ∀ a b c d : Bool, bits (slot [a,b,c,d]) = [a,b,c,d] := by decide +kernel

def table (v : Vector K 16) (b : List Bool) : K := v.get (slot b)

theorem table_vertex (v : Vector K 16) (i : Fin 16) :
    interp (table v) (vertex (bits i)) = v.get i := by
  rw [at_vertex,table,slot_bits]

/-- Direct interpretation as the number of hits in the fourfold product. -/
theorem four_draws (s t : List Bool → K) :
    count D e 4 (interp s) (interp t) =
    ∑ x ∈ D, ∑ y ∈ D, ∑ z ∈ D, ∑ w ∈ D,
      if interp s [e.point x,e.point y,e.point z,e.point w] =
         interp t [e.point x,e.point y,e.point z,e.point w] then 1 else 0 := by
  simp only [count,fixHead]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  split_ifs with h
  · exact ite_eq_left h
  · exact ite_eq_right h

theorem vector_table_count (v : Vector K 16) (t : List Bool → K) (i : Fin 16)
    (diff : v.get i ≠ t (bits i)) :
    count (support limit) e 4 (interp (table v)) (interp t) ≤ 4 * 729 * (2^192)^3 := by
  have h : table v (bits i) ≠ t (bits i) := by rw [table,slot_bits]; exact diff
  have bound := native_count e (bits i) h
  rw [show (bits i).length = 4 from rfl,pow_succ (2^192 : Nat) 3,← Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_right bound (Nat.pow_pos (by decide))

theorem vector_table (v : Vector K 16) (t : List Bool → K) (i : Fin 16)
    (diff : v.get i ≠ t (bits i)) :
    mass e 4 (table v) t ≤ (4:ℚ)*729 / 2^192 := by
  have h : table v (bits i) ≠ t (bits i) := by rw [table,slot_bits]; exact diff
  have bound := native_mass e (bits i) h
  simpa only [show (bits i).length = 4 from rfl,Nat.cast_ofNat] using bound

theorem vectors (v w : Vector K 16) (i : Fin 16) (diff : v.get i ≠ w.get i) :
    mass e 4 (table v) (table w) ≤ (4:ℚ)*729 / 2^192 := by
  apply vector_table e v (table w) i
  rwa [table,slot_bits]

#print axioms ceiling
#print axioms one_step
#print axioms along_count
#print axioms at_vertex
#print axioms native_count
#print axioms native_mass
#print axioms slot_bits
#print axioms bits_slot
#print axioms table_vertex
#print axioms four_draws
#print axioms vector_table_count
#print axioms vector_table
#print axioms vectors
end NativeSampler.Layer.MLE

namespace Syscoin.BabyBear6.E39610A6.Native
open NativeSampler.Layer.MLE
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact

theorem mle_sixteen (v : Vector L 16) (t : List Bool → L) (i : Fin 16)
    (diff : v.get i ≠ t (bits i)) :
    mass encoding 4 (table v) t ≤ (4:ℚ)*729 / 2^192 :=
  vector_table encoding v t i diff

#print axioms mle_sixteen
end Syscoin.BabyBear6.E39610A6.Native
end
