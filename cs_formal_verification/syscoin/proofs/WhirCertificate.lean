import Budget
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Exact arithmetic of the mixed WHIR calculator on native140
(Soundcalc 2af5e7dfc01e4aef1bc0e544a3b75c1940b1dded). The model takes
729/2^192 as inverse effective field size, uses one OOD opening, degree three
and the stated grind factors. It makes no assertion that these model the
probability of any protocol event. Schedules and regime choices are inputs.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace Ledger.Whir

structure Term where
  x : Nat
  y : Nat
  sub : Nat
  den : Nat

noncomputable def Term.value (t : Term) : ℝ :=
  (Real.sqrt t.x + Real.sqrt t.y - t.sub) / t.den

/-- Both sides of the second squaring must be nonnegative. -/
def fits (a b c : Nat) : Bool :=
  decide (a + b ≤ c ^ 2) && decide (4 * a * b ≤ (c ^ 2 - (a + b)) ^ 2)

theorem fits_iff (a b c : Nat) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : u ^ 2 = a) (hb : v ^ 2 = b) :
    fits a b c = true ↔ u + v ≤ (c : ℝ) := by
  have h2 : (u + v)^2 = (a : ℝ) + b + 2 * u * v := by rw [← ha, ← hb]; ring
  have h4 : (2 * u * v)^2 = 4 * (a : ℝ) * b := by rw [← ha, ← hb]; ring
  have hp : 0 ≤ 2 * u * v := by positivity
  have hc : (0 : ℝ) ≤ c := by positivity
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq]
  rw [← sq_le_sq₀ (add_nonneg hu hv) hc, h2]
  constructor
  · rintro ⟨sign, check⟩
    have s : (a : ℝ) + b ≤ (c : ℝ)^2 := by exact_mod_cast sign
    have q := Nat.cast_le (α := ℝ) |>.mpr check
    rw [Nat.cast_pow, Nat.cast_sub sign, Nat.cast_pow, Nat.cast_add,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at q
    rw [← h4, sq_le_sq₀ hp (sub_nonneg.mpr s)] at q
    linarith
  · intro h
    have s : (a : ℝ) + b ≤ (c : ℝ)^2 := by linarith
    have sign : a + b ≤ c ^ 2 := by exact_mod_cast s
    refine ⟨sign, ?_⟩
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow, Nat.cast_sub sign, Nat.cast_pow, Nat.cast_add,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← h4, sq_le_sq₀ hp (sub_nonneg.mpr s)]
    linarith

def Term.upper (t : Term) (b : Nat) : Bool :=
  let z := 2^b
  fits (t.x * z^2) (t.y * z^2) (t.den + t.sub * z)

theorem upper_iff (t : Term) (b : Nat) (h : 0 < t.den) :
    t.upper b = true ↔ t.value ≤ 1 / (2:ℝ)^b := by
  have hd : (0 : ℝ) < t.den := by exact_mod_cast h
  have sq (n : Nat) : (Real.sqrt n * (2:ℝ)^b)^2 = ((n * (2^b)^2 : Nat) : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  unfold Term.upper Term.value
  rw [fits_iff _ _ _ _ _ (by positivity) (by positivity) (sq t.x) (sq t.y),
    div_le_div_iff₀ hd (by positivity)]
  push_cast
  rw [sub_mul,add_mul,one_mul,sub_le_iff_le_add]

def Term.cert (t : Term) (b : Nat) : Bool :=
  decide (0 < t.den) && t.upper b && decide (t.upper (b+1) ≠ true)

def Exact (t : Term) (b : Nat) : Prop :=
  1 / (2:ℝ)^(b+1) < t.value ∧ t.value ≤ 1 / (2:ℝ)^b

theorem cert_sound (t : Term) (b : Nat) (h : t.cert b = true) : Exact t b := by
  simp only [Term.cert, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨lt_of_not_ge (fun he => h.2 ((upper_iff t _ h.1.1).mpr he)),
    (upper_iff t _ h.1.1).mp h.1.2⟩

/-! Generated from the six native140 layouts. The base is uniquely decoded (m = 0).
An initial fold count of zero models virtual packing with no charged base fold.
The explicit nonzero m values and column bounds are calculator choices. -/

structure Round where
  rateLog : Nat
  m : Nat
  folds : Nat
  foldWork : Nat
  queries : Nat
  queryWork : Nat
  oodWork : Nat

structure Schedule where
  width : Nat
  columns : Nat
  batchWork : Nat
  base : Round
  inner : List Round

inductive Layout where
  | l20_2x
  | l22_2x
  | l22_8x
  | l23_2x
  | l24_2x
  | l24_4x

def config : Layout → Schedule
  | .l20_2x => ⟨20, 1024, 2, ⟨1, 0, 1, 0, 328, 18, 0⟩,
      [⟨6, 3, 4, 17, 52, 15, 8⟩,
       ⟨7, 3, 4, 16, 44, 15, 5⟩,
       ⟨8, 3, 4, 14, 38, 15, 2⟩,
       ⟨9, 3, 4, 13, 34, 15, 0⟩]⟩
  | .l22_2x => ⟨22, 512, 10, ⟨1, 0, 0, 0, 328, 20, 0⟩,
      [⟨3, 8, 6, 17, 100, 18, 9⟩,
       ⟨8, 3, 5, 17, 38, 17, 8⟩,
       ⟨10, 3, 5, 17, 30, 17, 6⟩,
       ⟨12, 3, 5, 17, 25, 17, 5⟩]⟩
  | .l22_8x => ⟨22, 512, 10, ⟨3, 0, 0, 0, 164, 19, 0⟩,
      [⟨4, 6, 4, 17, 74, 17, 9⟩,
       ⟨6, 3, 4, 15, 51, 18, 7⟩,
       ⟨7, 3, 4, 15, 43, 17, 6⟩,
       ⟨8, 3, 4, 14, 38, 17, 4⟩,
       ⟨9, 3, 4, 13, 33, 18, 3⟩]⟩
  | .l23_2x => ⟨23, 128, 9, ⟨1, 0, 1, 5, 328, 20, 0⟩,
      [⟨3, 8, 5, 17, 100, 18, 9⟩,
       ⟨8, 3, 5, 18, 38, 17, 8⟩,
       ⟨10, 3, 5, 18, 30, 17, 7⟩,
       ⟨12, 3, 4, 18, 25, 17, 5⟩]⟩
  | .l24_2x => ⟨24, 128, 11, ⟨1, 0, 1, 7, 328, 21, 0⟩,
      [⟨2, 12, 5, 19, 150, 18, 11⟩,
       ⟨8, 3, 5, 19, 38, 17, 10⟩,
       ⟨10, 3, 5, 19, 30, 17, 8⟩,
       ⟨12, 3, 4, 19, 25, 17, 7⟩,
       ⟨13, 3, 3, 19, 23, 17, 5⟩]⟩
  | .l24_4x => ⟨24, 128, 10, ⟨2, 0, 1, 6, 201, 19, 0⟩,
      [⟨3, 8, 4, 18, 99, 18, 10⟩,
       ⟨7, 3, 4, 18, 43, 17, 9⟩,
       ⟨8, 3, 4, 17, 38, 17, 7⟩,
       ⟨9, 3, 4, 16, 33, 18, 6⟩,
       ⟨10, 3, 4, 15, 30, 17, 4⟩]⟩

def saved : Layout → List Nat
  | .l20_2x => ff09_20_2x
  | .l22_2x => ff09_22_2x
  | .l22_8x => ff09_22_8x
  | .l23_2x => ff09_23_2x
  | .l24_2x => ff09_24_2x
  | .l24_4x => ff09_24_4x

def layout : Kind → Layout
  | .add_sub_lui_auipc_mop => .l24_2x
  | .bigint_with_extended_control => .l22_2x
  | .blake2_g_function => .l22_2x
  | .blake2_with_extended_control => .l22_8x
  | .inits_and_teardowns => .l24_2x
  | .jump_branch_slt => .l24_2x
  | .keccak_chi5 => .l22_2x
  | .keccak_column_parity => .l22_2x
  | .keccak_special5 => .l22_2x
  | .keccak_theta_rho => .l22_2x
  | .mem_subword_only => .l24_2x
  | .mem_word_only => .l24_2x
  | .sha256_group4 => .l20_2x
  | .shift_binop => .l24_2x
  | .unified_reduced_machine => .l24_4x
  | .unsigned_mul_div => .l23_2x

def all : List Layout := [.l20_2x, .l22_2x, .l22_8x, .l23_2x, .l24_2x, .l24_4x]

def ratio (n d : Nat) : Term := ⟨n^2, 0, 0, d⟩

def Round.inv (r : Round) := 2 ^ r.rateLog
def Round.u (r : Round) := 2 * r.m + 1

/-- Radicand and denominator of the query error before work.
The Johnson expression is ((2m+1)√R / (2mR))^queries, R = inverse rate. -/
def query (r : Round) : Nat × Nat :=
  if r.m = 0 then ((r.inv + 1)^(2*r.queries), (2*r.inv)^r.queries)
  else ((r.u^2 * r.inv)^r.queries, (2*r.m*r.inv)^r.queries)

def finalTerm (r : Round) : Term :=
  let q := query r
  ⟨q.1,0,0,q.2 * 2^r.queryWork⟩

def batchTerm (a : Schedule) : Term :=
  ratio (729 * (2^a.width * (a.base.inv-1) + 2) * (a.columns-1)) (2^(193+a.batchWork))

def oodTerm (width : Nat) (r : Round) : Term :=
  ratio (729 * r.u^2 * r.inv * 2^width) (2^(195+r.oodWork))

def shiftTerm (before after : Round) : Term :=
  let q := query before
  let c := (before.queries+1) * 729 * after.u * q.2
  ⟨q.1 * (2^193)^2, c^2 * after.inv, 0, q.2 * 2^(193 + before.queryWork)⟩

/-- Dimension is taken after this fold. The degree-three list term uses
the previous dimension, which gives the same list size at fixed rate. -/
def foldTerm (dim : Nat) (r : Round) : Term :=
  if r.m = 0 then ratio (729 * (dim*(r.inv-1)+8)) (2^(193+r.foldWork))
  else
    let a := 729 * (dim*r.m*(r.u^5*r.inv^2 + 24*r.u*r.inv) + 96*r.m*r.u)
    let b := 729 * (dim * 12 * r.u^2 * r.inv)
    ⟨a^2 * r.inv, 0, b, 48 * r.m * 2^(192+r.foldWork)⟩

def oods (width : Nat) : List Round → List Term
  | [] => []
  | r :: rs => oodTerm width r :: oods (width - r.folds) rs

def shifts (r : Round) : List Round → List Term
  | [] => []
  | s :: ss => shiftTerm r s :: shifts s ss

def folds (width : Nat) : List Round → List Term
  | [] => []
  | r :: rs => (List.range r.folds).map (fun j => foldTerm (2^(width-(j+1))) r) ++
      folds (width-r.folds) rs

/-- Same order as the named terms in BudgetInputs. Virtual packing uses
the real width and contributes no artificial fold. -/
def terms (a : Schedule) : List Term :=
  oods (a.width-a.base.folds) a.inner ++ shifts a.base a.inner ++
  [batchTerm a, finalTerm (a.inner.getLastD a.base)] ++ folds a.width (a.base :: a.inner)

def check : List Term → List Nat → Bool
  | [], [] => true
  | t :: ts, b :: bs => t.cert b && check ts bs
  | _, _ => false

theorem check_sound {ts : List Term} {bs : List Nat} (h : check ts bs = true) :
    List.Forall₂ Exact ts bs := by
  induction ts generalizing bs with
  | nil => cases bs with
    | nil => exact .nil
    | cons b bs => simp [check] at h
  | cons t ts ih => cases bs with
    | nil => simp [check] at h
    | cons b bs =>
      simp only [check,Bool.and_eq_true] at h
      exact .cons (cert_sound t b h.1) (ih h.2)

theorem sized : (all.map (fun l => (terms (config l)).length)).sum = 188 := by decide +kernel

theorem all_certified (l : Layout) : check (terms (config l)) (saved l) = true := by
  cases l <;> decide +kernel

theorem all_exact (l : Layout) : List.Forall₂ Exact (terms (config l)) (saved l) :=
  check_sound (all_certified l)

theorem table_exact (k : Kind) :
    List.Forall₂ Exact (terms (config (layout k))) (table .ff09 k).floors := by
  have he : (table .ff09 k).floors = saved (layout k) := by cases k <;> rfl
  rw [he]
  exact all_exact _

noncomputable section
open Real

/-- Inverse effective field size, a model parameter. -/
def mass : ℝ := 729 / 2^192

def rate (r : Round) : ℝ := 1 / r.inv

def miss (r : Round) : ℝ :=
  if r.m = 0 then 1 - (1 - rate r)/2
  else sqrt (rate r) + sqrt (rate r) / (2 * r.m)

def listSize (r : Round) : ℝ :=
  if r.m = 0 then 1 else (r.m + 1/2) / sqrt (rate r)

/-- Unique-decoding or Johnson linear proximity expression, before grinding.
Power batching multiplies this by one less than the number of functions. -/
def linear (r : Round) (d : ℝ) : ℝ :=
  let ρ := rate r
  let n := d / ρ
  let h := (r.m : ℝ) + 1/2
  if r.m = 0 then ((1-ρ)/2 * n + 1) * mass
  else ((2*h^5 + 3*h*((1-miss r)*ρ)) * n / (3*ρ*sqrt ρ) + h / sqrt ρ) * mass

theorem inv_pos (r : Round) : 0 < (r.inv : ℝ) := by
  exact_mod_cast (pow_pos (by decide : (0:Nat) < 2) r.rateLog)

theorem sqrt_power (x : ℝ) (h : 0 ≤ x) (n : Nat) : sqrt (x^n) = sqrt x ^ n := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt h]

theorem list_size_eq (r : Round) (hm : r.m ≠ 0) :
    listSize r = r.u * sqrt r.inv / 2 := by
  simp only [listSize, ite_eq_right hm, rate, Round.u]
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  push_cast
  rw [div_div_eq_mul_div,div_one]
  ring

theorem miss_eq (r : Round) :
    miss r = if r.m = 0 then (r.inv + 1) / (2 * (r.inv:ℝ))
    else r.u * sqrt r.inv / (2 * r.m * (r.inv:ℝ)) := by
  have h := inv_pos r
  unfold miss rate
  by_cases hm : r.m = 0
  · rw [ite_eq_left hm,ite_eq_left hm]
    field_simp
    ring
  · have m : 0 < (r.m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [ite_eq_right hm,ite_eq_right hm, Real.sqrt_div (by norm_num), Real.sqrt_one, Round.u]
    push_cast
    have z : 0 < sqrt r.inv := by positivity
    field_simp
    nlinarith [congrArg (fun x => (r.m:ℝ)*x) (Real.sq_sqrt h.le), Real.sq_sqrt h.le]

theorem query_value (r : Round) :
    sqrt (query r).1 / ((query r).2:ℝ) = miss r ^ r.queries := by
  rw [miss_eq]
  by_cases hm : r.m = 0
  · simp only [query, ite_eq_left hm]
    push_cast
    rw [pow_mul, sqrt_power _ (by positivity), Real.sqrt_sq (by positivity), div_pow]
  · simp only [query, ite_eq_right hm]
    push_cast
    rw [sqrt_power _ (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), div_pow]

theorem ratio_value (n d : Nat) : (ratio n d).value = (n:ℝ) / d := by
  simp only [Term.value, ratio, Nat.cast_pow, Real.sqrt_sq (by positivity : 0 ≤ (n:ℝ)),
    Nat.cast_zero, Real.sqrt_zero, add_zero, sub_zero]

theorem final_value (r : Round) : (finalTerm r).value = miss r ^ r.queries / 2^r.queryWork := by
  rw [← query_value]
  simp only [finalTerm,Term.value,Nat.cast_zero,Real.sqrt_zero, add_zero,sub_zero]
  push_cast
  rw [div_div]

theorem query_den (r : Round) : 0 < ((query r).2 : ℝ) := by
  have h := inv_pos r
  by_cases hm : r.m = 0
  · simp only [query, ite_eq_left hm]
    push_cast
    positivity
  · have m : 0 < (r.m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    simp only [query, ite_eq_right hm]
    push_cast
    positivity

theorem shift_value (r s : Round) (hs : s.m ≠ 0) :
    (shiftTerm r s).value =
      (miss r ^ r.queries + listSize s * (r.queries + 1) * mass) / 2^r.queryWork := by
  rw [← query_value, list_size_eq s hs]
  have hd := query_den r
  simp only [shiftTerm, Term.value, Nat.cast_zero, sub_zero, mass]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),pow_add]
  field_simp

theorem batch_value (a : Schedule) (h : a.base.m = 0) (hc : 1 ≤ a.columns) :
    (batchTerm a).value =
      linear a.base (2^a.width) * (a.columns-1:ℝ) / 2^a.batchWork := by
  have hr : 1 ≤ a.base.inv := Nat.one_le_pow _ _ (by decide)
  have pos := inv_pos a.base
  rw [batchTerm,ratio_value]
  simp only [linear, ite_eq_left h, rate, mass]
  push_cast
  rw [Nat.cast_sub hr,Nat.cast_sub hc,Nat.cast_one,pow_add]
  field_simp

theorem ood_value (width : Nat) (r : Round) (hm : r.m ≠ 0) :
    (oodTerm width r).value =
      listSize r ^ 2 * (2^width * mass / 2) / 2^r.oodWork := by
  rw [oodTerm,ratio_value,list_size_eq r hm, div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  unfold mass
  push_cast
  rw [pow_add]
  field_simp

private theorem johnson_identity (m R z d scale : ℝ)
    (hm : 0 < m) (hz : 0 < z) (hz2 : z^2 = R) (hs : 0 < scale) :
    let u := 2*m+1
    let h := m+1/2
    let ρ := 1/R
    let pp := 1 - (1/z + (1/z)/(2*m))
    (729*(d*m*(u^5*R^2 + 24*u*R) + 96*m*u)*z - 729*(d*12*u^2*R)) /
      (48*m*(2^192*scale)) =
      (3*(h/(1/z))*mass + ((2*h^5+3*h*(pp*ρ))*(d/ρ)/(3*ρ*(1/z)) + h/(1/z))*mass) /
      scale := by
  subst R
  unfold mass
  dsimp only
  field_simp
  ring

theorem fold_value (dim : Nat) (r : Round) :
    (foldTerm dim r).value =
      (3 * listSize r * mass + linear r dim) / 2^r.foldWork := by
  have hr := inv_pos r
  by_cases hm : r.m = 0
  · have h1 : 1 ≤ r.inv := Nat.one_le_pow _ _ (by decide)
    simp only [foldTerm,linear,listSize,ite_eq_left hm,ratio_value,rate,mass]
    push_cast
    rw [Nat.cast_sub h1,Nat.cast_one,pow_add]
    field_simp
    ring
  · have mp : (0:ℝ) < r.m := by exact_mod_cast Nat.pos_of_ne_zero hm
    simp only [foldTerm,Term.value,linear,listSize,miss,ite_eq_right hm, rate,
      Nat.cast_zero,Real.sqrt_zero,add_zero]
    push_cast
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),
      Real.sqrt_div (by norm_num),Real.sqrt_one,pow_add]
    unfold Round.u
    push_cast
    exact johnson_identity _ _ _ _ _ mp (by positivity) (Real.sq_sqrt hr.le) (by positivity)

end

noncomputable section

def oodErrors (width : Nat) : List Round → List ℝ
  | [] => []
  | r :: rs => (listSize r ^ 2 * (2^width * mass / 2) / 2^r.oodWork) ::
      oodErrors (width-r.folds) rs

def shiftErrors (r : Round) : List Round → List ℝ
  | [] => []
  | s :: ss => ((miss r ^ r.queries + listSize s * (r.queries+1) * mass) / 2^r.queryWork) ::
      shiftErrors s ss

def foldErrors (width : Nat) : List Round → List ℝ
  | [] => []
  | r :: rs => (List.range r.folds).map (fun j =>
      (3 * listSize r * mass + linear r (2^(width-(j+1)))) / 2^r.foldWork) ++
      foldErrors (width-r.folds) rs

def errors (a : Schedule) : List ℝ :=
  let last := a.inner.getLastD a.base
  oodErrors (a.width-a.base.folds) a.inner ++ shiftErrors a.base a.inner ++
  [linear a.base (2^a.width) * (a.columns-1:ℝ) / 2^a.batchWork,
   miss last ^ last.queries / 2^last.queryWork] ++ foldErrors a.width (a.base :: a.inner)

theorem oods_eq (width : Nat) (rs : List Round) (hm : ∀ r ∈ rs, r.m ≠ 0) :
    (oods width rs).map Term.value = oodErrors width rs := by
  induction rs generalizing width with
  | nil => rfl
  | cons r rs ih =>
    rw [List.forall_mem_cons] at hm
    rw [oods,List.map_cons,ood_value _ _ hm.1,ih _ hm.2,oodErrors]

theorem shifts_eq (r : Round) (rs : List Round) (hm : ∀ s ∈ rs, s.m ≠ 0) :
    (shifts r rs).map Term.value = shiftErrors r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons s rs ih =>
    rw [List.forall_mem_cons] at hm
    rw [shifts,List.map_cons,shift_value _ _ hm.1,ih _ hm.2,shiftErrors]

theorem folds_eq (width : Nat) (rs : List Round) :
    (folds width rs).map Term.value = foldErrors width rs := by
  induction rs generalizing width with
  | nil => rfl
  | cons r rs ih =>
    rw [folds,List.map_append,List.map_map,ih,foldErrors]
    simp only [Function.comp_def,fold_value,Nat.cast_pow,Nat.cast_ofNat]

def valid (a : Schedule) : Bool :=
  decide (a.base.m = 0) && decide (1 ≤ a.columns) &&
    a.inner.all (fun r => decide (r.m ≠ 0))

theorem valid_config (l : Layout) : valid (config l) = true := by cases l <;> decide +kernel

theorem termwise (a : Schedule) (ha : valid a = true) :
    (terms a).map Term.value = errors a := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ha
  simp only [terms,errors,List.map_append,List.map_cons,List.map_nil,
    oods_eq _ _ ha.2,shifts_eq _ _ ha.2,batch_value a ha.1.1 ha.1.2,final_value,folds_eq]

def Floor (e : ℝ) (b : Nat) : Prop :=
  1 / (2:ℝ)^(b+1) < e ∧ e ≤ 1 / (2:ℝ)^b

theorem mapped {ts : List Term} {bs : List Nat} (h : List.Forall₂ Exact ts bs) :
    List.Forall₂ Floor (ts.map Term.value) bs := by
  induction h with
  | nil => exact .nil
  | cons hit _ ih => exact .cons hit ih

theorem layout_floors (l : Layout) : List.Forall₂ Floor (errors (config l)) (saved l) := by
  rw [← termwise _ (valid_config l)]
  exact mapped (all_exact l)

theorem component_floors (k : Kind) :
    List.Forall₂ Floor (errors (config (layout k))) (table .ff09 k).floors := by
  rw [← termwise _ (valid_config _)]
  exact mapped (table_exact k)

theorem sum_le {es : List ℝ} {bs : List Nat} (h : List.Forall₂ Floor es bs) :
    es.sum ≤ (Ledger.whir bs : ℝ) / 2^209 := by
  induction h with
  | nil => simp [Ledger.whir]
  | @cons e b es bs hit _ ih =>
    have dyadic : 1 / (2:ℝ)^b ≤ ((2^(209-b):Nat):ℝ) / 2^209 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      push_cast
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [List.sum_cons, show Ledger.whir (b::bs) = 2^(209-b) + Ledger.whir bs by rfl,
      Nat.cast_add,add_div]
    exact add_le_add (hit.2.trans dyadic) ih

theorem component_charge (k : Kind) :
    (errors (config (layout k))).sum ≤ (Ledger.whir (table .ff09 k).floors : ℝ) / 2^209 :=
  sum_le (component_floors k)

end

end Ledger.Whir

#print axioms Ledger.Whir.fits_iff
#print axioms Ledger.Whir.upper_iff
#print axioms Ledger.Whir.cert_sound
#print axioms Ledger.Whir.check_sound
#print axioms Ledger.Whir.sized
#print axioms Ledger.Whir.all_certified
#print axioms Ledger.Whir.all_exact
#print axioms Ledger.Whir.table_exact
#print axioms Ledger.Whir.query_value
#print axioms Ledger.Whir.final_value
#print axioms Ledger.Whir.batch_value
#print axioms Ledger.Whir.ood_value
#print axioms Ledger.Whir.shift_value
#print axioms Ledger.Whir.fold_value
#print axioms Ledger.Whir.valid_config
#print axioms Ledger.Whir.termwise
#print axioms Ledger.Whir.layout_floors
#print axioms Ledger.Whir.component_floors
#print axioms Ledger.Whir.component_charge
