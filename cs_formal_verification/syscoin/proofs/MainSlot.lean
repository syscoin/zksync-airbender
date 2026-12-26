import Layer
import Batching

/-!
Single-slot semantics for a main native GKR layer. A triple is a coefficient
and two zero-based indices into the list of active rows. Exactly the row count
denotes the constant one. The total interpretation gives larger indices zero,
but correspondence to generated code requires valid indices. Coefficients
are already interpreted in the field, with the external parameters fixed.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer.MainSlot
variable {K : Type} [Field K]

abbrev Rows (K : Type) := List (List Bool → K)
abbrev Slot (K : Type) := List (K × Nat × Nat)
abbrev Affine (K : Type) := List (K × Nat)

def Valid (width : Nat) (s : Slot K) : Prop :=
  ∀ t ∈ s, t.2.1 ≤ width ∧ t.2.2 ≤ width

def Fits (width : Nat) (a : Affine K) : Prop :=
  ∀ t ∈ a, t.2 ≤ width

def read (xs : List K) (i : Nat) : K :=
  if i = xs.length then 1 else xs[i]?.getD 0

theorem read_one (xs : List K) : read xs xs.length = 1 := by simp [read]

theorem read_row (xs : List K) (i : Nat) (h : i < xs.length) :
    read xs i = xs[i] := by
  simp [read, Nat.ne_of_lt h, List.getElem?_eq_getElem h]

theorem read_outside (xs : List K) (i : Nat) (h : xs.length < i) :
    read xs i = 0 := by
  simp [read, (Nat.ne_of_lt h).symm, List.getElem?_eq_none h.le]

def values (ts : Rows K) (point : List K) : List K :=
  ts.map fun t => interp t point

def bitsAt (ts : Rows K) (bits : List Bool) : List K :=
  ts.map fun t => t bits

def select (ts : Rows K) (i : Nat) : List Bool → K :=
  fun bits => read (bitsAt ts bits) i

theorem interp_const (a : K) (p : List K) :
    interp (fun _ => a) p = a := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [interp, ih]
    ring

theorem interp_add (f g : List Bool → K) (p : List K) :
    interp (fun b => f b + g b) p = interp f p + interp g p := by
  induction p generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [interp]
    rw [ih (fun b => f (false :: b)) (fun b => g (false :: b)),
        ih (fun b => f (true :: b)) (fun b => g (true :: b))]
    ring

theorem interp_scale (f : List Bool → K) (a : K) (p : List K) :
    interp (fun b => a * f b) p = a * interp f p := by
  induction p generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [interp]
    rw [ih (fun b => f (false :: b)), ih (fun b => f (true :: b))]
    ring

theorem select_one (ts : Rows K) : select ts ts.length = (fun _ => 1) := by
  funext b
  simp [select, bitsAt, read]

theorem select_row (ts : Rows K) (i : Nat) (h : i < ts.length) :
    select ts i = ts[i] := by
  funext b
  simp [select, bitsAt, read, Nat.ne_of_lt h, List.getElem?_map, List.getElem?_eq_getElem h]

theorem interp_select (ts : Rows K) (p : List K) (i : Nat) :
    interp (select ts i) p = read (values ts p) i := by
  rcases Nat.lt_trichotomy i ts.length with h|h|h
  · rw [select_row ts i h]
    simp [read, values, Nat.ne_of_lt h, List.getElem?_map, List.getElem?_eq_getElem h]
  · subst i
    rw [select_one, interp_const]
    simp [read, values]
  · have f : select ts i = fun _ => 0 := by
      funext b
      exact read_outside _ _ (by simpa [bitsAt] using h)
    rw [f, interp_const, read_outside _ _ (by simpa [values] using h)]

def eval (xs : List K) : Slot K → K
  | [] => 0
  | (a,i,j) :: rest => a * (read xs i * read xs j) + eval xs rest

def terms (ts : Rows K) : Slot K → List (ProductTerm K)
  | [] => []
  | (a,i,j) :: rest => (a,select ts i,select ts j) :: terms ts rest

def output (ts : Rows K) (s : Slot K) : List Bool → K :=
  fun b => eval (bitsAt ts b) s

theorem relation_terms (ts : Rows K) (s : Slot K) (p : List K) :
    relation (terms ts s) p = eval (values ts p) s := by
  induction s with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨a,i,j⟩
    rw [terms,relation,interp_select,interp_select,ih,eval]

theorem actual_rows (ts : Rows K) (s : Slot K) :
    booleanRows (terms ts s) = output ts s := by
  induction s with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨a,i,j⟩
    funext b
    rw [terms,booleanRows,ih]
    rfl

theorem slot_claim (ts : Rows K) (s : Slot K) (p : List K) :
    weighted p (relation (terms ts s)) = interp (output ts s) p := by
  rw [gate_claim, actual_rows]

theorem position_forms (xs : List K) (a : K) (i : Nat) (hi : i < xs.length) :
    eval xs [(a,xs.length,xs.length)] = a ∧
    eval xs [(a,i,xs.length)] = a * xs[i] ∧
    eval xs [(a,xs.length,i)] = a * xs[i] := by
  simp [eval, read_one, read_row xs i hi]

/-! Projection of affine cache rows. A constant uses the one-sentinel. -/

def linear (xs : List K) : Affine K → K
  | [] => 0
  | (a,i) :: l => a * read xs i + linear xs l

def cacheTable (ts : Rows K) (a : Affine K) : List Bool → K :=
  fun bits => linear (bitsAt ts bits) a

def lifted (ts : Rows K) (wires : List (Affine K)) : Rows K :=
  wires.map (cacheTable ts)

def wiresAt (xs : List K) (wires : List (Affine K)) : List K :=
  wires.map (linear xs)

theorem cache_interp (ts : Rows K) (a : Affine K) (p : List K) :
    interp (cacheTable ts a) p = linear (values ts p) a := by
  induction a with
  | nil => exact interp_const 0 p
  | cons t rest ih =>
    rcases t with ⟨c,i⟩
    change interp (fun b => c * select ts i b + cacheTable ts rest b) p = _
    rw [interp_add,interp_scale,interp_select,ih,linear]

theorem values_lifted (ts : Rows K) (wires : List (Affine K)) (p : List K) :
    values (lifted ts wires) p = wiresAt (values ts p) wires := by
  change (wires.map (cacheTable ts)).map (fun t => interp t p) = _
  rw [List.map_map]
  exact List.map_congr_left (fun a _ => cache_interp ts a p)

theorem bits_lifted (ts : Rows K) (wires : List (Affine K)) (b : List Bool) :
    bitsAt (lifted ts wires) b = wiresAt (bitsAt ts b) wires := by
  unfold bitsAt lifted
  rw [List.map_map]
  rfl

def wire (width : Nat) (wires : List (Affine K)) (i : Nat) : Affine K :=
  if i = wires.length then [(1,width)] else wires[i]?.getD []

theorem wire_eval (xs : List K) (wires : List (Affine K)) (i : Nat) :
    linear xs (wire xs.length wires i) = read (wiresAt xs wires) i := by
  by_cases h : i = wires.length
  · simp [wire,h,linear,wiresAt,read]
  · simp only [wire,wiresAt,read,List.length_map,List.getElem?_map,ite_eq_right h]
    cases wires[i]? <;> rfl

theorem wire_fits (w : Nat) (wires : List (Affine K))
    (h : ∀ l ∈ wires, Fits w l) (i : Nat) : Fits w (wire w wires i) := by
  unfold wire
  split
  · simp [Fits]
  · cases hget : wires[i]? with
    | none => simp [Fits]
    | some a =>
      apply h
      obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
      exact he ▸ List.getElem_mem hi

def cross (a : K) (u v : Affine K) : Slot K :=
  u.flatMap fun x => v.map fun y => (a*x.1*y.1,x.2,y.2)

def substitute (width : Nat) (wires : List (Affine K)) (s : Slot K) : Slot K :=
  s.flatMap fun t => cross t.1 (wire width wires t.2.1) (wire width wires t.2.2)

theorem eval_append (xs : List K) (s t : Slot K) :
    eval xs (s ++ t) = eval xs s + eval xs t := by
  induction s with
  | nil => simp [eval]
  | cons a s ih =>
    rcases a with ⟨k,i,j⟩
    rw [List.cons_append,eval,eval,ih,add_assoc]

theorem eval_times (xs : List K) (v : Affine K) (a : K) (i : Nat) :
    eval xs (v.map (fun y => (a*y.1,i,y.2))) = a * read xs i * linear xs v := by
  induction v with
  | nil => simp [eval,linear]
  | cons x v ih =>
    rcases x with ⟨c,j⟩
    rw [List.map_cons,eval,ih,linear]
    ring

theorem eval_cross (xs : List K) (a : K) (u v : Affine K) :
    eval xs (cross a u v) = a * (linear xs u * linear xs v) := by
  induction u with
  | nil => simp [cross,eval,linear]
  | cons x u ih =>
    rcases x with ⟨c,i⟩
    change eval xs (v.map (fun y => (a*c*y.1,i,y.2)) ++ cross a u v) = _
    rw [eval_append,eval_times,ih,linear]
    ring

theorem substitute_eval (xs : List K) (wires : List (Affine K)) (s : Slot K) :
    eval xs (substitute xs.length wires s) = eval (wiresAt xs wires) s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rcases x with ⟨a,i,j⟩
    change eval xs (cross a (wire xs.length wires i) (wire xs.length wires j) ++
      substitute xs.length wires s) = _
    rw [eval_append,eval_cross,wire_eval,wire_eval,ih,eval]

theorem substitute_valid (w : Nat) (wires : List (Affine K)) (s : Slot K)
    (h : ∀ l ∈ wires, Fits w l) : Valid w (substitute w wires s) := by
  intro t ht
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp ht
  obtain ⟨u,hu,hmu⟩ := List.mem_flatMap.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hmu
  exact ⟨wire_fits w wires h x.2.1 u hu, wire_fits w wires h x.2.2 v hv⟩

theorem substitute_output (ts : Rows K) (wires : List (Affine K)) (s : Slot K) :
    output ts (substitute ts.length wires s) = output (lifted ts wires) s := by
  funext b
  have h := substitute_eval (bitsAt ts b) wires s
  rw [show (bitsAt ts b).length = ts.length from List.length_map _] at h
  unfold output
  rw [bits_lifted,h]

theorem substitute_relation (ts : Rows K) (wires : List (Affine K)) (s : Slot K)
    (p : List K) :
    relation (terms ts (substitute ts.length wires s)) p =
    relation (terms (lifted ts wires) s) p := by
  have h := substitute_eval (values ts p) wires s
  rw [show (values ts p).length = ts.length from List.length_map _] at h
  rw [relation_terms,relation_terms,values_lifted,h]

theorem substitute_claim (ts : Rows K) (wires : List (Affine K)) (s : Slot K)
    (p : List K) :
    weighted p (relation (terms ts (substitute ts.length wires s))) =
    interp (output (lifted ts wires) s) p := by
  rw [slot_claim,substitute_output]

/-! Batch in logical slot order. Explicit powers retain equal or zero entries. -/

def scaled (a : K) (s : Slot K) : Slot K :=
  s.map fun t => (a*t.1,t.2.1,t.2.2)

def combine (r : K) : List (Slot K) → Slot K
  | [] => []
  | s :: ss => s ++ scaled r (combine r ss)

def batchTerms (ts : Rows K) (r : K) (ss : List (Slot K)) : List (ProductTerm K) :=
  terms ts (combine r ss)

def dotFrom (r : K) : Nat → List K → K
  | _, [] => 0
  | j, x :: xs => r ^ j * x + dotFrom r (j+1) xs

theorem dot_horner (r : K) (j : Nat) (xs : List K) :
    dotFrom r j xs = r ^ j * horner r xs := by
  induction xs generalizing j with
  | nil => simp [dotFrom,horner]
  | cons x xs ih =>
    rw [dotFrom,horner,ih,pow_succ]
    ring

theorem eval_scaled (xs : List K) (a : K) (s : Slot K) :
    eval xs (scaled a s) = a * eval xs s := by
  induction s with
  | nil => simp [eval,scaled]
  | cons t s ih =>
    rcases t with ⟨c,i,j⟩
    change eval xs ((a*c,i,j) :: scaled a s) = _
    rw [eval,eval,ih]
    ring

theorem combine_eval (xs : List K) (r : K) (ss : List (Slot K)) :
    eval xs (combine r ss) = horner r (ss.map (eval xs)) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [combine,eval_append,eval_scaled,ih,List.map_cons,horner,mul_comm r]

theorem batch_relation (ts : Rows K) (r : K) (ss : List (Slot K)) (p : List K) :
    relation (batchTerms ts r ss) p = horner r (ss.map (eval (values ts p))) := by
  rw [batchTerms,relation_terms,combine_eval]

theorem batch_dot (ts : Rows K) (r : K) (ss : List (Slot K)) (p : List K) :
    relation (batchTerms ts r ss) p = dotFrom r 0 (ss.map (eval (values ts p))) := by
  rw [batch_relation,dot_horner,pow_zero,one_mul]

theorem batch_along (ts : Rows K) (r : K) (ss : List (Slot K)) :
    Along 2 (relation (batchTerms ts r ss)) :=
  relation_degree _

theorem batch_cache (ts : Rows K) (r : K) (wires : List (Affine K))
    (ss : List (Slot K)) (p raw : List K) (checked : raw = wiresAt (values ts p) wires) :
    relation (batchTerms ts r (ss.map (substitute ts.length wires))) p =
      horner r (ss.map (eval raw)) := by
  rw [batch_relation,List.map_map,checked]
  apply congrArg (horner r)
  refine List.map_congr_left (fun s _ => ?_)
  have h := substitute_eval (values ts p) wires s
  rw [show (values ts p).length = ts.length from List.length_map _] at h
  exact h

theorem batch_substitution (ts : Rows K) (r : K) (wires : List (Affine K))
    (ss : List (Slot K)) :
    relation (batchTerms ts r (ss.map (substitute ts.length wires))) =
    relation (batchTerms (lifted ts wires) r ss) := by
  funext p
  rw [batch_relation (lifted ts wires)]
  exact batch_cache ts r wires ss p _ (values_lifted ts wires p)

theorem interp_horner (ts : Rows K) (r : K) (p : List K) :
    interp (fun b => horner r (bitsAt ts b)) p = horner r (values ts p) := by
  induction ts with
  | nil => exact interp_const 0 p
  | cons t ts ih =>
    have h : (fun b => horner r (bitsAt (t :: ts) b)) =
        (fun b => t b + r * horner r (bitsAt ts b)) := by
      funext b
      change t b + horner r (bitsAt ts b) * r = _
      rw [mul_comm]
    rw [h,interp_add,interp_scale,ih,mul_comm r]
    rfl

theorem bits_output (ts : Rows K) (ss : List (Slot K)) (b : List Bool) :
    bitsAt (ss.map (output ts)) b = ss.map (eval (bitsAt ts b)) := by
  unfold bitsAt
  rw [List.map_map]
  rfl

theorem batch_weighted (ts : Rows K) (r : K) (ss : List (Slot K)) (p : List K) :
    weighted p (relation (batchTerms ts r ss)) =
      horner r (values (ss.map (output ts)) p) := by
  have h : output ts (combine r ss) =
      (fun b => horner r (bitsAt (ss.map (output ts)) b)) := by
    funext b
    rw [bits_output]
    exact combine_eval _ _ _
  rw [batchTerms,slot_claim,h,interp_horner]

theorem batch_weighted_dot (ts : Rows K) (r : K) (ss : List (Slot K)) (p : List K) :
    weighted p (relation (batchTerms ts r ss)) =
      dotFrom r 0 (values (ss.map (output ts)) p) := by
  rw [batch_weighted,dot_horner,pow_zero,one_mul]

theorem interp_at_length (f g : List Bool → K) (p : List K)
    (h : ∀ b, b.length = p.length → f b = g b) : interp f p = interp g p := by
  induction p generalizing f g with
  | nil => exact h [] rfl
  | cons x p ih =>
    rw [interp,interp]
    have step (u : Bool) :
        interp (fun b => f (u :: b)) p = interp (fun b => g (u :: b)) p :=
      ih _ _ (fun b hb => h (u :: b) (congrArg Nat.succ hb))
    rw [step false,step true]

def padded (ts : Rows K) (active zeros : Nat) : Rows K :=
  ts.take active ++ List.replicate zeros (fun _ => 0)

theorem bits_padded (ts : Rows K) (active zeros : Nat) (b : List Bool) :
    bitsAt (padded ts active zeros) b =
      (bitsAt ts b).take active ++ List.replicate zeros 0 := by
  simp only [bitsAt,padded,List.map_append,List.map_take,List.map_replicate]

theorem values_padded (ts : Rows K) (active zeros : Nat) (p : List K) :
    values (padded ts active zeros) p =
      (values ts p).take active ++ List.replicate zeros 0 := by
  simp only [values,padded,List.map_append,List.map_take,List.map_replicate,interp_const]

/-- A Boolean-cube alignment hypothesis suffices. Unused cache entries in the
claim suffix disappear, whereas constraints retain their original positions. -/
theorem batch_padded (ts claims : Rows K) (r : K) (ss : List (Slot K))
    (p : List K) (active zeros : Nat)
    (aligned : ∀ b : List Bool, b.length = p.length →
      ss.map (eval (bitsAt ts b)) =
      (bitsAt claims b).take active ++ List.replicate zeros 0) :
    weighted p (relation (batchTerms ts r ss)) =
      horner r ((values claims p).take active ++ List.replicate zeros 0) := by
  rw [batchTerms,slot_claim,← values_padded,← interp_horner]
  apply interp_at_length
  intro b hb
  unfold output
  rw [combine_eval,aligned b hb,bits_padded]

theorem batch_padded_cache (ts claims : Rows K) (r : K) (wires : List (Affine K))
    (ss : List (Slot K)) (p : List K) (active zeros : Nat)
    (aligned : ∀ b : List Bool, b.length = p.length →
      ss.map (eval (wiresAt (bitsAt ts b) wires)) =
      (bitsAt claims b).take active ++ List.replicate zeros 0) :
    weighted p (relation (batchTerms ts r (ss.map (substitute ts.length wires)))) =
      horner r ((values claims p).take active ++ List.replicate zeros 0) := by
  rw [batch_substitution]
  apply batch_padded
  intro b hb
  rw [bits_lifted]
  exact aligned b hb

/-! The generated claim descriptors may elide a suffix of zero constraints.
Only the claims admit this simplification. Gate polynomials stay in place. -/

theorem horner_zeros (r : K) (z : Nat) : horner r (List.replicate z 0) = 0 := by
  induction z with
  | zero => rfl
  | succ z ih => simp [List.replicate_succ,horner,ih]

theorem horner_pad (xs : List K) (z : Nat) (r : K) :
    horner r (xs ++ List.replicate z 0) = horner r xs := by
  induction xs with
  | nil => simp [horner_zeros,horner]
  | cons x xs ih => rw [List.cons_append,horner,ih,horner]

theorem interior_zero (x y r : K) : dotFrom r 0 [x,0,y] = x + r^2 * y := by
  simp [dotFrom]

theorem repeated_slot (x r : K) : dotFrom r 0 [x,x] = x + r * x := by
  simp [dotFrom]

theorem batch_descriptor (ts claims : Rows K) (r : K) (wires : List (Affine K))
    (ss : List (Slot K)) (p : List K) (active zeros : Nat) (ds : List (Slots K))
    (hprefix : expand ds = (values claims p).take active)
    (aligned : ∀ b : List Bool, b.length = p.length →
      ss.map (eval (wiresAt (bitsAt ts b) wires)) =
      (bitsAt claims b).take active ++ List.replicate zeros 0) :
    weighted p (relation (batchTerms ts r (ss.map (substitute ts.length wires)))) =
      ds.reverse.foldl (step r) 0 := by
  rw [batch_padded_cache ts claims r wires ss p active zeros aligned,horner_pad,
    reverse_horner,hprefix]

theorem width_of_alignment (ts claims : Rows K) (ss : List (Slot K))
    (p : List K) (active zeros : Nat) (fit : active ≤ claims.length)
    (aligned : ∀ b : List Bool, b.length = p.length →
      ss.map (eval (bitsAt ts b)) =
      (bitsAt claims b).take active ++ List.replicate zeros 0) :
    ss.length = active + zeros := by
  have h := congrArg List.length (aligned (List.replicate p.length false) (by simp))
  simpa [bitsAt,Nat.min_eq_left fit] using h

/-! The canonical prefix followed by an affine suffix is pulled back to
physical wire order. The route contains the physical gate inputs only. -/

def units (n : Nat) : List (Affine K) :=
  (List.range n).map (fun i => [(1,i)])

theorem units_eval (xs : List K) : wiresAt xs (units xs.length) = xs := by
  apply List.ext_getElem
  · simp [wiresAt,units]
  · intro i _ hi
    simp [wiresAt,units,linear,read_row xs i hi]

def project (width : Nat) (suffix : List (Affine K)) (route : List Nat) :
    List (Affine K) :=
  route.map (wire width (units width ++ suffix))

theorem project_eval (xs : List K) (suffix : List (Affine K)) (route : List Nat) :
    wiresAt xs (project xs.length suffix route) =
      route.map (read (xs ++ wiresAt xs suffix)) := by
  have pre : wiresAt xs (units xs.length ++ suffix) = xs ++ wiresAt xs suffix := by
    change (units xs.length ++ suffix).map (linear xs) = _
    rw [List.map_append]
    exact congrArg (· ++ wiresAt xs suffix) (units_eval xs)
  unfold project
  change (route.map _).map (linear xs) = _
  rw [List.map_map]
  refine List.map_congr_left (fun i _ => ?_)
  exact (wire_eval xs _ i).trans (congrArg (fun ys => read ys i) pre)

theorem project_fits (width : Nat) (suffix : List (Affine K)) (route : List Nat)
    (fit : ∀ row ∈ suffix, Fits width row) :
    ∀ row ∈ project width suffix route, Fits width row := by
  intro row hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  apply wire_fits
  intro l hl
  rcases List.mem_append.mp hl with h|h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    simpa [Fits] using (List.mem_range.mp hj).le
  · exact fit l h

theorem batch_project (ts : Rows K) (r : K) (suffix : List (Affine K))
    (route : List Nat) (ss : List (Slot K)) (p raw merged : List K)
    (checked : merged = values ts p ++ wiresAt (values ts p) suffix)
    (routed : raw = route.map (read merged)) :
    relation (batchTerms ts r (ss.map (substitute ts.length (project ts.length suffix route)))) p =
      horner r (ss.map (eval raw)) := by
  apply batch_cache
  have h := project_eval (values ts p) suffix route
  rw [show (values ts p).length = ts.length from List.length_map _] at h
  rw [routed,checked,h]

/-! The extractor sorts the two input indices and collects like monomials.
A coefficient certificate suffices even when equal monomials cancel. -/

def coeff (u v : Nat) : Slot K → K
  | [] => 0
  | (a,i,j) :: s =>
      (if u = min i j then if v = max i j then a else 0 else 0) + coeff u v s

theorem eval_coeff (xs : List K) (s : Slot K) (h : Valid xs.length s) :
    eval xs s = ∑ u ∈ Finset.range (xs.length + 1), ∑ v ∈ Finset.range (xs.length + 1),
      coeff u v s * (read xs u * read xs v) := by
  induction s with
  | nil => simp [eval,coeff]
  | cons t s ih =>
    rcases t with ⟨a,i,j⟩
    have bounds : i ≤ xs.length ∧ j ≤ xs.length := h (a,i,j) (by simp)
    have lo : min i j < xs.length + 1 := by omega
    have hi : max i j < xs.length + 1 := by omega
    have swap : read xs (min i j) * read xs (max i j) = read xs i * read xs j := by
      rcases le_total i j with hij | hji
      · rw [min_eq_left hij,max_eq_right hij]
      · rw [min_eq_right hji,max_eq_left hji,mul_comm]
    rw [eval, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp only [coeff,add_mul,Finset.sum_add_distrib]
    congr 1
    simp [ite_mul,Finset.mem_range,lo,hi,swap]

theorem eval_eq_of_coeff (xs : List K) (s t : Slot K)
    (hs : Valid xs.length s) (ht : Valid xs.length t)
    (heq : ∀ i ≤ xs.length, ∀ j ≤ xs.length, coeff i j s = coeff i j t) :
    eval xs s = eval xs t := by
  rw [eval_coeff xs s hs,eval_coeff xs t ht]
  refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
  rw [heq i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) j
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

def SameCoeffs (width : Nat) (s t : Slot K) : Prop :=
  Valid width s ∧ Valid width t ∧ ∀ i ≤ width, ∀ j ≤ width, coeff i j s = coeff i j t

theorem same_batch (ts : Rows K) (r : K) (ss tt : List (Slot K))
    (cert : List.Forall₂ (SameCoeffs ts.length) ss tt) :
    relation (batchTerms ts r ss) = relation (batchTerms ts r tt) := by
  funext p
  rw [batch_relation,batch_relation]
  apply congrArg (horner r)
  induction cert with
  | nil => rfl
  | @cons s t ss tt h _ ih =>
    have he : SameCoeffs (values ts p).length s t := by
      simpa only [values,List.length_map] using h
    rw [List.map_cons,List.map_cons,ih,
      eval_eq_of_coeff (values ts p) s t he.1 he.2.1 he.2.2]

theorem projected_descriptor (ts claims : Rows K) (r : K) (wires : List (Affine K))
    (ss projected : List (Slot K)) (p : List K) (active zeros : Nat) (ds : List (Slots K))
    (cert : List.Forall₂ (SameCoeffs ts.length)
      (ss.map (substitute ts.length wires)) projected)
    (hprefix : expand ds = (values claims p).take active)
    (aligned : ∀ b : List Bool, b.length = p.length →
      ss.map (eval (wiresAt (bitsAt ts b) wires)) =
      (bitsAt claims b).take active ++ List.replicate zeros 0) :
    weighted p (relation (batchTerms ts r projected)) =
      ds.reverse.foldl (step r) 0 := by
  rw [← same_batch ts r _ projected cert]
  exact batch_descriptor ts claims r wires ss p active zeros ds hprefix aligned

#print axioms read_one
#print axioms position_forms
#print axioms relation_terms
#print axioms slot_claim
#print axioms substitute_eval
#print axioms values_lifted
#print axioms substitute_valid
#print axioms batch_relation
#print axioms batch_dot
#print axioms batch_along
#print axioms batch_weighted_dot
#print axioms batch_padded_cache
#print axioms batch_descriptor
#print axioms width_of_alignment
#print axioms project_eval
#print axioms project_fits
#print axioms batch_project
#print axioms eval_eq_of_coeff
#print axioms same_batch
#print axioms projected_descriptor
end NativeSampler.Layer.MainSlot
end
