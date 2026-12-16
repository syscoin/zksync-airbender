import SlotAdapter
import MLECollision

/-!
Two additional coordinates of the BLAKE extended-control native140 verifier.
Each committed set starts its own groups of four. Adjacent entries differ
in the first appended bit. Both coordinates are shared across all groups.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer.Pack4
open Finset
open scoped Classical
attribute [local irreducible] support
variable {K : Type} [Field K]

abbrev Cell (α : Type) := Fin 4 → α

def bits (i : Fin 4) : List Bool :=
  [i.val.testBit 0, i.val.testBit 1]

def slot : List Bool → Fin 4
  | [a,b] => Fin.ofNat 4 (a.toNat + 2*b.toNat)
  | _ => 0

theorem slot_bits : ∀ i : Fin 4, slot (bits i) = i := by decide +kernel

theorem bits_slot : ∀ a b : Bool, bits (slot [a,b]) = [a,b] := by decide +kernel

def table (v : Cell K) (b : List Bool) : K := v (slot b)

def bind2 (a b r : K) : K := (b-a)*r + a

def open4 (v : Cell K) (x y : K) : K :=
  bind2 (bind2 (v 0) (v 1) x) (bind2 (v 2) (v 3) x) y

theorem coefficients (v : Cell K) (x y : K) :
    open4 v x y = (1-x)*(1-y)*v 0 + x*(1-y)*v 1 + (1-x)*y*v 2 + x*y*v 3 := by
  unfold open4 bind2
  ring

theorem interp_open (v : Cell K) (x y : K) : interp (table v) [x,y] = open4 v x y := by
  change (1-x) * ((1-y)*v 0 + y*v 2) + x * ((1-y)*v 1 + y*v 3) = _
  rw [coefficients]
  ring

theorem vertex_open (v : Cell K) (i : Fin 4) :
    interp (table v) (MLE.vertex (bits i)) = v i := by
  rw [MLE.at_vertex,table,slot_bits]

/-- Each pass halves the live prefix, inserting a zero only if its last
entry has no partner. The input is a single nonempty group of at most four. -/
def pass (r : K) : List K → List K
  | [] => []
  | [a] => [bind2 a 0 r]
  | a :: b :: xs => bind2 a b r :: pass r xs

def fill4 (xs : List K) : Cell K := fun i => xs[i.val]?.getD 0

theorem two_passes (xs : List K) (x y : K) (pos : 0 < xs.length) (fit : xs.length ≤ 4) :
    pass y (pass x xs) = [open4 (fill4 xs) x y] := by
  match xs with
  | [] => simp at pos
  | [_] => simp [pass,open4,fill4,bind2]
  | [_,_] => simp [pass,open4,fill4,bind2]
  | [_,_,_] => rfl
  | [_,_,_,_] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at fit; omega

/-- The contiguous column blocks supply the high bits of the packed table. -/
def joined (n : Nat) (cols : Cell (Table K)) : Table K :=
  fun b => cols (slot (b.drop n)) (b.take n)

theorem open_appended (cols : Cell (Table K)) (ps : List K) (x y : K) :
    interp (joined ps.length cols) (ps ++ [x,y]) =
      open4 (fun i => interp (cols i) ps) x y := by
  induction ps generalizing cols with
  | nil => exact interp_open (fun i => cols i []) x y
  | cons z ps ih =>
    let lo : Cell (Table K) := fun i b => cols i (false :: b)
    let hi : Cell (Table K) := fun i b => cols i (true :: b)
    change (1-z) * interp (joined ps.length lo) (ps ++ [x,y]) +
      z * interp (joined ps.length hi) (ps ++ [x,y]) = _
    rw [ih lo,ih hi,coefficients,coefficients,coefficients]
    simp only [lo,hi,interp]
    ring

/-! Count complete pairs under the same fixed history. -/
def hits {α : Type} (D : Finset (List Nat)) (e : Encoding K) (f g : K → K → α) : Nat :=
  ∑ u ∈ D, ∑ v ∈ D, if f (e.point u) (e.point v) = g (e.point u) (e.point v) then 1 else 0

def probability {α : Type} (e : Encoding K) (f g : K → K → α) : ℚ :=
  (hits (support limit) e f g : ℚ) / ((2:ℚ)^192)^2

variable (D : Finset (List Nat)) (e : Encoding K)

omit [Field K] in
theorem hits_mono {α β : Type} {f g : K → K → α} {p q : K → K → β}
    (project : ∀ x y, f x y = g x y → p x y = q x y) :
    hits D e f g ≤ hits D e p q := by
  unfold hits
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  split_ifs with h h'
  · exact le_rfl
  · exact False.elim (h' (project _ _ h))
  · exact Nat.zero_le _
  · exact le_rfl

theorem hits_mle (v w : Cell K) :
    hits D e (open4 v) (open4 w) = MLE.count D e 2 (interp (table v)) (interp (table w)) := by
  simp only [hits,MLE.count,fixHead,interp_open]

theorem count_cell (v w : Cell K) (i : Fin 4) (diff : v i ≠ w i) :
    hits (support limit) e (open4 v) (open4 w) ≤ 2 * 729 * 2^192 := by
  have d : table v (bits i) ≠ table w (bits i) := by
    rw [table,table,slot_bits]
    exact diff
  have bound := MLE.native_count e (bits i) d
  rw [show (bits i).length = 2 from rfl, pow_succ (2^192 : Nat) 1,
    pow_one,← Nat.mul_assoc] at bound
  rw [hits_mle]
  exact Nat.le_of_mul_le_mul_right bound (Nat.pow_pos (by decide))

omit [Field K] in
theorem probability_of_count {α : Type} (f g : K → K → α)
    (c : hits (support limit) e f g ≤ 2 * 729 * 2^192) :
    probability e f g ≤ (2:ℚ)*729 / 2^192 := by
  have pos : (0:ℚ) < 2^192 := pow_pos (by decide) _
  apply (div_le_div_iff₀ (pow_pos pos 2) pos).mpr
  have h := (Nat.cast_le (α := ℚ)).mpr c
  rw [pow_two,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ pos.le
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h

theorem cell_bound (v w : Cell K) (i : Fin 4) (diff : v i ≠ w i) :
    probability e (open4 v) (open4 w) ≤ (2:ℚ)*729 / 2^192 :=
  probability_of_count e _ _ (count_cell e v w i diff)

/-! A flattened memory / witness / setup vector. Start a new group after each
set, even if that leaves zero lanes at the end of the preceding group. -/

abbrev Unpacked (α : Type) := Fin 769 → α
abbrev Packed (α : Type) := Fin 194 → α

def start (j : Fin 194) : Nat :=
  if j.val < 57 then 4*j.val else
  if j.val < 192 then 225 + 4*(j.val-57) else 763 + 4*(j.val-192)

def stop (j : Fin 194) : Nat :=
  if j.val < 57 then 225 else if j.val < 192 then 763 else 769

def live (j : Fin 194) : Nat := min 4 (stop j - start j)

theorem bounds (j : Fin 194) :
    j.val ≤ start j ∧ start j < stop j ∧ stop j ≤ 769 ∧
    0 < live j ∧ live j ≤ 4 ∧ start j + live j ≤ stop j := by
  unfold live start stop
  split_ifs <;> omega

theorem starts (j k : Fin 194) (lt : j < k) : start j + live j ≤ start k := by
  unfold live start stop
  split_ifs <;> omega

theorem tails (j : Fin 194) : live j =
    if j = 56 then 1 else if j = 191 ∨ j = 193 then 2 else 4 := by
  unfold live start stop
  split_ifs <;> omega

def source (j : Fin 194) (k : Fin 4) : Option (Fin 769) :=
  if h : k.val < live j then some ⟨start j + k.val, by have := bounds j; omega⟩
  else none

def group (i : Fin 769) : Fin 194 :=
  if i.val < 225 then ⟨i.val / 4,by omega⟩ else
  if i.val < 763 then ⟨57 + (i.val - 225)/4,by omega⟩ else
  ⟨192 + (i.val - 763)/4,by omega⟩

def lane (i : Fin 769) : Fin 4 :=
  let localIndex := if i.val < 225 then i.val else
    if i.val < 763 then i.val - 225 else i.val - 763
  ⟨localIndex % 4,Nat.mod_lt _ (by decide)⟩

theorem decode (i : Fin 769) :
    (lane i).val < live (group i) ∧ start (group i) + (lane i).val = i.val := by
  by_cases a : i.val < 225
  · simp only [lane,group,a,ite_true,live,stop,start]
    split_ifs <;> omega
  · by_cases b : i.val < 763
    · simp only [lane,group,a,b,ite_true,ite_false,live,stop,start]
      split_ifs <;> omega
    · simp only [lane,group,a,b,ite_false,live,stop,start]
      split_ifs <;> omega

theorem lookup (i : Fin 769) : source (group i) (lane i) = some i := by
  rw [source,dite_eq_left (decode i).1]
  exact congrArg some (Fin.ext (decode i).2)

theorem unique_source (j : Fin 194) (k : Fin 4) (i : Fin 769)
    (h : source j k = some i) : group i = j ∧ lane i = k := by
  have hj : k.val < live j ∧ start j + k.val = i.val := by
    unfold source at h
    split at h
    · exact ⟨by assumption,congrArg Fin.val (Option.some.inj h)⟩
    · contradiction
  have di := decode i
  rcases lt_trichotomy (group i) j with hlt|he|hgt
  · have := starts _ _ hlt
    omega
  · rw [he] at di
    exact ⟨he,Fin.ext (by omega)⟩
  · have := starts _ _ hgt
    omega

def gather {α : Type} (z : α) (v : Unpacked α) (j : Fin 194) : Cell α :=
  fun k => ((source j k).map v).getD z

theorem recovered {α : Type} (z : α) (v : Unpacked α) (i : Fin 769) :
    gather z v (group i) (lane i) = v i := by
  rw [gather,lookup]
  rfl

def chunk {α : Type} (v : Unpacked α) (j : Fin 194) : List α :=
  ((List.ofFn v).drop (start j)).take (live j)

theorem chunk_len {α : Type} (v : Unpacked α) (j : Fin 194) :
    (chunk v j).length = live j := by
  simp only [chunk,List.length_take,List.length_drop,List.length_ofFn]
  have := bounds j
  omega

theorem chunk_values (v : Unpacked K) (j : Fin 194) :
    fill4 (chunk v j) = gather 0 v j := by
  funext k
  unfold fill4 chunk gather source
  rw [List.getElem?_take,List.getElem?_drop,List.getElem?_ofFn]
  have := bounds j
  split_ifs <;> first | rfl | omega

def packed (v : Unpacked K) (x y : K) : Packed K :=
  fun j => open4 (gather 0 v j) x y

theorem group_steps (v : Unpacked K) (j : Fin 194) (x y : K) :
    pass y (pass x (chunk v j)) = [packed v x y j] := by
  have := bounds j
  have h := chunk_len v j
  rw [two_passes _ _ _ (by omega) (by omega),chunk_values]
  rfl

/-- These are the 194 packed tables before opening. An absent lane
in a short group denotes the all-zero table. -/
def joinedAll (n : Nat) (cols : Unpacked (Table K)) : Packed (Table K) :=
  fun j => joined n (gather (fun _ => 0) cols j)

def evaluations {n : Nat} (cols : Fin n → Table K) (p : List K) : Fin n → K :=
  fun i => interp (cols i) p

theorem gather_eval (cols : Unpacked (Table K)) (ps : List K) (j : Fin 194) :
    (fun i => interp (gather (fun _ => 0) cols j i) ps) =
    gather 0 (evaluations cols ps) j := by
  funext i
  unfold gather
  cases source j i with
  | none => exact MainSlot.interp_const 0 ps
  | some c => rfl

theorem packed_open (cols : Unpacked (Table K)) (ps : List K) (x y : K) :
    evaluations (joinedAll ps.length cols) (ps ++ [x,y]) =
      packed (evaluations cols ps) x y := by
  funext j
  unfold evaluations joinedAll
  rw [open_appended,gather_eval]
  rfl

theorem packed_list (cols : Unpacked (Table K)) (ps : List K) (x y : K) :
    valuesAt (List.ofFn (joinedAll ps.length cols)) (ps ++ [x,y]) =
      List.ofFn (packed (evaluations cols ps) x y) := by
  rw [← packed_open,valuesAt,List.map_ofFn]
  rfl

/-- It suffices to choose one differing entry before both draws. All columns
use the same coordinates, so equality of the whole vector implies equality
at the chosen packed column. -/
theorem count_packed (v w : Unpacked K) (i : Fin 769) (diff : v i ≠ w i) :
    hits (support limit) e (packed v) (packed w) ≤ 2 * 729 * 2^192 := by
  have h : gather 0 v (group i) (lane i) ≠ gather 0 w (group i) (lane i) := by
    rw [recovered,recovered]
    exact diff
  refine le_trans ?_ (count_cell e _ _ _ h)
  apply hits_mono
  exact fun _ _ eq => congrFun eq (group i)

theorem packed_bound (v w : Unpacked K) (i : Fin 769) (diff : v i ≠ w i) :
    probability e (packed v) (packed w) ≤ (2:ℚ)*729 / 2^192 :=
  probability_of_count e _ _ (count_packed e v w i diff)

theorem opening_bound (v : Unpacked K) (cols : Unpacked (Table K)) (ps : List K)
    (i : Fin 769) (diff : v i ≠ interp (cols i) ps) :
    probability e (packed v)
      (fun x y => evaluations (joinedAll ps.length cols) (ps ++ [x,y])) ≤
        (2:ℚ)*729 / 2^192 := by
  simp only [packed_open]
  exact packed_bound e v (evaluations cols ps) i diff

/-! Lists matching the input and output of the main layer. The caller checks
that the selected input is exactly the prefix of 769 committed columns. -/

def prefix769 {α : Type} (z : α) (xs : List α) : Unpacked α :=
  fun i => xs[i.val]?.getD z

theorem prefix_exact {α : Type} (z : α) (xs : List α) (width : xs.length = 769) :
    List.ofFn (prefix769 z xs) = xs := by
  apply List.ext_getElem
  · rw [List.length_ofFn,width]
  · intro i _ hi
    rw [List.getElem_ofFn,prefix769,List.getElem?_eq_getElem hi]
    rfl

theorem eval_prefix (ts : List (Table K)) (p : List K) :
    evaluations (prefix769 (fun _ => 0) ts) p = prefix769 0 (valuesAt ts p) := by
  funext i
  unfold evaluations prefix769 valuesAt
  rw [List.getElem?_map]
  cases ts[i.val]? with
  | none => exact MainSlot.interp_const 0 p
  | some t => rfl

def merge (xs : List K) (x y : K) : List K :=
  List.ofFn (packed (prefix769 0 xs) x y)

def packRows (n : Nat) (ts : List (Table K)) : List (Table K) :=
  List.ofFn (joinedAll n (prefix769 (fun _ => 0) ts))

theorem packed_length (xs : List K) (x y : K) : (merge xs x y).length = 194 :=
  List.length_ofFn

theorem packRows_length (n : Nat) (ts : List (Table K)) : (packRows n ts).length = 194 :=
  List.length_ofFn

theorem values_merge (ts : List (Table K)) (ps : List K) (x y : K) :
    valuesAt (packRows ps.length ts) (ps ++ [x,y]) =
      merge (valuesAt ts ps) x y := by
  rw [packRows,packed_list,eval_prefix,merge]

theorem list_witness (u v : List K) (hu : u.length = 769) (hv : v.length = 769)
    (diff : u ≠ v) : ∃ i, prefix769 0 u i ≠ prefix769 0 v i := by
  by_contra! h
  apply diff
  have he : prefix769 0 u = prefix769 0 v := funext h
  exact (prefix_exact 0 u hu).symm.trans ((congrArg List.ofFn he).trans (prefix_exact 0 v hv))

theorem list_count (ts : List (Table K)) (ps xs : List K)
    (ht : ts.length = 769) (hx : xs.length = 769) (diff : xs ≠ valuesAt ts ps) :
    hits (support limit) e (merge xs)
      (fun x y => valuesAt (packRows ps.length ts) (ps ++ [x,y])) ≤ 2 * 729 * 2^192 := by
  obtain ⟨i,hi⟩ := list_witness xs (valuesAt ts ps) hx (by simp [valuesAt,ht]) diff
  refine le_trans ?_ (count_packed e _ _ i hi)
  apply hits_mono
  intro x y eq
  rw [values_merge] at eq
  exact List.ofFn_injective eq

theorem list_bound (ts : List (Table K)) (ps xs : List K)
    (ht : ts.length = 769) (hx : xs.length = 769) (diff : xs ≠ valuesAt ts ps) :
    probability e (merge xs)
      (fun x y => valuesAt (packRows ps.length ts) (ps ++ [x,y])) ≤ (2:ℚ) * 729 / 2^192 :=
  probability_of_count e _ _ (list_count e ts ps xs ht hx diff)

/-! Counting version for a restricted raw domain. Multiplication by its
cardinality keeps the empty-domain case meaningful without division. -/

theorem count_cell_for (hd : D ⊆ support limit) (v w : Cell K)
    (i : Fin 4) (diff : v i ≠ w i) :
    hits D e (open4 v) (open4 w) * D.card ≤ 2 * 729 * D.card^2 := by
  have h : interp (table v) (MLE.vertex (bits i)) ≠ interp (table w) (MLE.vertex (bits i)) := by
    rw [vertex_open,vertex_open]
    exact diff
  have bound := MLE.along_count D e hd (MLE.vertex (bits i))
    (interp_degree _) (interp_degree _) h
  rw [hits_mle]
  simpa only [MLE.vertex,List.length_map,show (bits i).length = 2 from rfl] using bound

theorem count_packed_for (hd : D ⊆ support limit) (v w : Unpacked K)
    (i : Fin 769) (diff : v i ≠ w i) :
    hits D e (packed v) (packed w) * D.card ≤ 2 * 729 * D.card^2 := by
  have h : gather 0 v (group i) (lane i) ≠ gather 0 w (group i) (lane i) := by
    rw [recovered,recovered]
    exact diff
  refine le_trans (Nat.mul_le_mul_right _ ?_) (count_cell_for D e hd _ _ _ h)
  apply hits_mono
  exact fun _ _ eq => congrFun eq (group i)

theorem list_count_for (hd : D ⊆ support limit) (ts : List (Table K)) (ps xs : List K)
    (ht : ts.length = 769) (hx : xs.length = 769) (diff : xs ≠ valuesAt ts ps) :
    hits D e (merge xs)
      (fun x y => valuesAt (packRows ps.length ts) (ps ++ [x,y])) * D.card ≤
        2 * 729 * D.card^2 := by
  obtain ⟨i,hi⟩ := list_witness xs (valuesAt ts ps) hx (by simp [valuesAt,ht]) diff
  refine le_trans (Nat.mul_le_mul_right _ ?_) (count_packed_for D e hd _ _ i hi)
  apply hits_mono
  intro x y eq
  rw [values_merge] at eq
  exact List.ofFn_injective eq

/-- Equality at index 769 is supplied by the separate virtual-table check.
It is required here because this position has no packed lane. -/
theorem project_virtual (ts : List (Table K)) (ps xs : List K)
    (ht : ts.length = 770) (hx : xs.length = 770)
    (checked : xs[769]? = (valuesAt ts ps)[769]?) (diff : xs ≠ valuesAt ts ps) :
    xs.take 769 ≠ valuesAt (ts.take 769) ps := by
  intro eq
  rw [valuesAt,List.map_take] at eq
  have hv : (valuesAt ts ps).length = 770 := by rw [valuesAt,List.length_map,ht]
  apply diff
  apply List.ext_getElem
  · exact hx.trans hv.symm
  · intro i hi hi'
    have h : xs[i]? = (valuesAt ts ps)[i]? := by
      by_cases lt : i < 769
      · have htake := congrArg (fun ys => ys[i]?) eq
        simpa only [List.getElem?_take,ite_eq_left lt,valuesAt] using htake
      · obtain rfl : i = 769 := by omega
        exact checked
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi'] at h
    exact Option.some.inj h

theorem virtual_count_for (hd : D ⊆ support limit) (ts : List (Table K)) (ps xs : List K)
    (ht : ts.length = 770) (hx : xs.length = 770)
    (checked : xs[769]? = (valuesAt ts ps)[769]?) (diff : xs ≠ valuesAt ts ps) :
    hits D e (merge (xs.take 769))
      (fun x y => valuesAt (packRows ps.length (ts.take 769)) (ps ++ [x,y])) * D.card ≤
        2 * 729 * D.card^2 :=
  list_count_for D e hd _ _ _ (by rw [List.length_take,ht]; rfl)
    (by rw [List.length_take,hx]; rfl) (project_virtual ts ps xs ht hx checked diff)

#print axioms slot_bits
#print axioms bits_slot
#print axioms coefficients
#print axioms interp_open
#print axioms vertex_open
#print axioms two_passes
#print axioms open_appended
#print axioms hits_mle
#print axioms count_cell
#print axioms cell_bound
#print axioms bounds
#print axioms starts
#print axioms tails
#print axioms lookup
#print axioms unique_source
#print axioms chunk_values
#print axioms group_steps
#print axioms packed_open
#print axioms packed_list
#print axioms count_packed
#print axioms packed_bound
#print axioms opening_bound
#print axioms prefix_exact
#print axioms values_merge
#print axioms list_count
#print axioms list_bound
#print axioms count_cell_for
#print axioms count_packed_for
#print axioms list_count_for
#print axioms project_virtual
#print axioms virtual_count_for
end NativeSampler.Layer.Pack4

namespace Syscoin.BabyBear6.E39610A6.Native
open NativeSampler NativeSampler.Layer NativeSampler.Layer.Pack4
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] support

theorem mle_packed4 (v w : Cell L) (i : Fin 4) (diff : v i ≠ w i) :
    probability encoding (open4 v) (open4 w) ≤ (2:ℚ)*729 / 2^192 :=
  cell_bound encoding v w i diff

theorem blake4_opening (ts : List (Table L)) (ps xs : List L)
    (ht : ts.length = 769) (hx : xs.length = 769) (diff : xs ≠ valuesAt ts ps) :
    probability encoding (merge xs)
      (fun x y => valuesAt (packRows ps.length ts) (ps ++ [x,y])) ≤ (2:ℚ) * 729 / 2^192 :=
  list_bound encoding ts ps xs ht hx diff

theorem blake4_with_virtual (ts : List (Table L)) (ps xs : List L)
    (ht : ts.length = 770) (hx : xs.length = 770)
    (checked : xs[769]? = (valuesAt ts ps)[769]?) (diff : xs ≠ valuesAt ts ps) :
    probability encoding (merge (xs.take 769))
      (fun x y => valuesAt (packRows ps.length (ts.take 769)) (ps ++ [x,y])) ≤
        (2:ℚ) * 729 / 2^192 :=
  blake4_opening _ _ _ (by rw [List.length_take,ht]; rfl)
    (by rw [List.length_take,hx]; rfl) (project_virtual ts ps xs ht hx checked diff)

#print axioms mle_packed4
#print axioms blake4_opening
#print axioms blake4_with_virtual
end Syscoin.BabyBear6.E39610A6.Native
end
