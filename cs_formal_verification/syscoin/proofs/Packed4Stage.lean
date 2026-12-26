import Packed4
import NativeCircuit

/-!
Native BLAKE2 extended-control projection. Consume 769 committed columns
and one independently checked timestamp row. Two fresh raw draws are shared
by all 194 packed columns. The supplied suffix sees both draws. The count
charges the two reserved packing coordinates once.
-/
set_option autoImplicit false
noncomputable section
namespace NativeSampler.Layer.Pack4
open Finset
open scoped Classical
attribute [local irreducible] support

variable {K : Type} [Field K]

def little : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * little bs

def rangeRow : Nat → K → K → Table K
  | 0, a, _, bits => if bits.headD false then 0 else a
  | n+1, a, step, bits =>
      rangeRow n (if bits.headD false then a + step else a) (step+step) bits.tail

def rangeEval : Nat → K → K → List K → K
  | 0, a, _, ps => a * (1 - ps.headD 0)
  | n+1, a, step, ps => rangeEval n (a + ps.headD 0 * step) (step+step) ps.tail

theorem range_truth (low : List Bool) (high : Bool) (a step : K) :
    rangeRow low.length a step (low ++ [high]) =
      if high then 0 else a + (little low : K)*step := by
  induction low generalizing a step with
  | nil => simp [rangeRow,little]
  | cons b low ih =>
    change rangeRow low.length (if b then a + step else a) (step+step)
      (low ++ [high]) = _
    rw [ih,little]
    cases b <;> cases high <;> simp <;> ring

theorem range_affine (n : Nat) (p : List K) (a b step x : K) :
    (1-x) * rangeEval n a step p + x * rangeEval n b step p =
      rangeEval n ((1-x)*a + x*b) step p := by
  induction n generalizing p a b step with
  | zero => simp only [rangeEval]; ring
  | succ n ih =>
    simp only [rangeEval]
    rw [ih]
    congr 1
    ring

theorem range_interp (n : Nat) (p : List K) (a step : K) (length : p.length = n+1) :
    interp (rangeRow n a step) p = rangeEval n a step p := by
  induction n generalizing p a step with
  | zero =>
    match p with
    | [] => contradiction
    | [z] =>
      change (1-z)*a + z*0 = a*(1-z)
      ring
    | _ :: _ :: _ => simp at length
  | succ n ih =>
    cases p with
    | nil => contradiction
    | cons z ps =>
      have hp := Nat.succ.inj length
      change (1-z)*interp (rangeRow n a (step+step)) ps +
        z*interp (rangeRow n (a+step) (step+step)) ps =
        rangeEval n (a + z*step) (step+step) ps
      rw [ih ps _ _ hp,ih ps _ _ hp,range_affine]
      congr 1
      ring

def timestamp : Table K := rangeRow 19 0 1

def expected (ps : List K) := rangeEval 19 0 1 ps

theorem timestamp_truth (low : List Bool) (high : Bool) (n : low.length = 19) :
    (timestamp (K := K)) (low ++ [high]) =
      if high then 0 else (little low : K) := by
  have h := range_truth low high (0 : K) 1
  rw [n] at h
  simpa only [timestamp,mul_one,zero_add] using h

theorem timestamp_interp (ps : List K) (hp : ps.length = 20) :
    interp timestamp ps = expected ps :=
  range_interp 19 ps 0 1 hp

def bottom (ts : List (Table K)) := ts ++ [timestamp]

theorem bottom_length (ts : List (Table K)) (ht : ts.length = 769) :
    (bottom ts).length = 770 := by
  rw [bottom,List.length_append,ht]
  rfl

theorem bottom_prefix (ts : List (Table K)) (ht : ts.length = 769) :
    (bottom ts).take 769 = ts := by
  rw [bottom,← ht,List.take_left]

theorem bottom_timestamp (ts : List (Table K)) (ht : ts.length = 769)
    (ps : List K) (hp : ps.length = 20) :
    (valuesAt (bottom ts) ps)[769]? = some (expected ps) := by
  rw [valuesAt,bottom,List.getElem?_map,List.getElem?_append_right ht.le,ht,Nat.sub_self]
  exact congrArg some (timestamp_interp ps hp)

/-! Two-coordinate counting with adaptive suffix. The same downstream
ceiling applies on all histories. On a noncollision, the continuation
need only supply its false-vector bound on that specific history. -/

variable (D : Finset (List Nat)) (e : Encoding K)

omit [Field K] in
theorem adaptive_hits {α : Type} (f g : K → K → α) (b t c : Nat)
    (run : List Nat → List Nat → Nat)
    (few : hits D e f g * D.card ≤ b * D.card^2)
    (cap : ∀ u v, run u v ≤ t)
    (wrong : ∀ u v, f (e.point u) (e.point v) ≠ g (e.point u) (e.point v) →
      run u v * D.card ≤ c * t) :
    (∑ u ∈ D, ∑ v ∈ D, run u v) * D.card ≤ (b+c) * (D.card^2*t) := by
  calc
    _ ≤ ∑ u ∈ D, ∑ v ∈ D,
        ((if f (e.point u) (e.point v) = g (e.point u) (e.point v) then 1 else 0) *
          D.card * t + c*t) := by
      simp only [sum_mul]
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      by_cases eq : f (e.point u) (e.point v) = g (e.point u) (e.point v)
      · rw [ite_eq_left eq,one_mul,mul_comm D.card]
        exact (Nat.mul_le_mul_right _ (cap u v)).trans (Nat.le_add_right _ _)
      · rw [ite_eq_right eq,zero_mul,zero_mul,zero_add]
        exact wrong u v eq
    _ = hits D e f g * D.card * t + D.card^2 * (c*t) := by
      simp only [hits,sum_add_distrib,sum_const,smul_eq_mul,sum_mul]
      ring
    _ ≤ b * D.card^2 * t + D.card^2 * (c*t) :=
      Nat.add_le_add (Nat.mul_le_mul_right t few) le_rfl
    _ = _ := by ring

/-- The point is extended in draw order, while the history stores the
most recent raw draw first. No downstream run occurs on a failed check. -/
def run (next : Next K) : Next K :=
  fun h ps xs =>
    if ps.length = 20 ∧ xs.length = 770 ∧ xs[769]? = some (expected ps) then
      ∑ u ∈ D, ∑ v ∈ D, next (v :: u :: h) (ps ++ [e.point u,e.point v])
        (merge (xs.take 769) (e.point u) (e.point v))
    else 0

theorem refuse (next : Next K) (h : History) (ps xs : List K)
    (bad : ps.length ≠ 20 ∨ xs.length ≠ 770 ∨ xs[769]? ≠ some (expected ps)) :
    run D e next h ps xs = 0 := by
  unfold run
  rw [ite_eq_right]
  exact fun ⟨hp,hx,hv⟩ => bad.elim (· hp) (fun b => b.elim (· hx) (· hv))

theorem shape (ps xs : List K) (hp : ps.length = 20) (x y : K) :
    (ps ++ [x,y]).length = 22 ∧ (merge (xs.take 769) x y).length = 194 := by
  exact ⟨by rw [List.length_append,hp]; rfl, packed_length _ _ _⟩

theorem run_true (ts : List (Table K)) (ht : ts.length = 769)
    (next : Next K) (h : History) (ps : List K) (hp : ps.length = 20) :
    run D e next h ps (valuesAt (bottom ts) ps) =
    ∑ u ∈ D, ∑ v ∈ D, next (v :: u :: h) (ps ++ [e.point u,e.point v])
      (valuesAt (packRows 20 ts) (ps ++ [e.point u,e.point v])) := by
  have hw : (valuesAt (bottom ts) ps).length = 770 := by
    rw [valuesAt,List.length_map,bottom_length _ ht]
  rw [run,ite_eq_left ⟨hp,hw,bottom_timestamp ts ht ps hp⟩]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have eq := values_merge ts ps (e.point u) (e.point v)
  rw [hp] at eq
  rw [eq,valuesAt,← List.map_take,bottom_prefix _ ht,valuesAt]

theorem compose (hd : D ⊆ support limit) (ts : List (Table K)) (ht : ts.length = 769)
    (next : Next K) (t c : Nat) (rb : Budgeted D (packRows 20 ts) t c next) :
    Budgeted D (bottom ts) (D.card^2*t) (2*729+c) (run D e next) := by
  constructor
  · intro h ps xs
    unfold run
    split
    case isFalse => exact Nat.zero_le _
    case isTrue =>
      refine le_trans (b := ∑ _u ∈ D, ∑ _v ∈ D, t) ?_ ?_
      · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => rb.cap _ _ _
      · rw [sum_const,smul_eq_mul,sum_const,smul_eq_mul,pow_two,mul_assoc]
  · intro h ps xs diff
    unfold run
    split
    case isFalse => rw [zero_mul]; exact Nat.zero_le _
    case isTrue ok =>
      obtain ⟨hp,hx,hv⟩ := ok
      have checked := hv.trans (bottom_timestamp ts ht ps hp).symm
      have few := virtual_count_for D e hd (bottom ts) ps xs
        (bottom_length ts ht) hx checked diff
      rw [hp,bottom_prefix _ ht] at few
      exact adaptive_hits D e _ _ _ _ _ (fun u v =>
        next (v :: u :: h) (ps ++ [e.point u,e.point v])
          (merge (xs.take 769) (e.point u) (e.point v))) few
        (fun _ _ => rb.cap _ _ _) (fun _ _ ne => rb.wrong _ _ _ ne)

/-! The packed BLAKE family has 16 dimension reductions and 8 standard
layers. The two packing coordinates are already in the layer ledger. -/

abbrev kind : Ledger.Kind := .blake2_with_extended_control

theorem profile :
    familyWeight kind (mainShapes kind) = 2045 ∧
    reserves kind = (344,339,2) ∧ (Ledger.table .ff09 kind).layer = 2734 ∧
    4 + familyWeight kind (mainShapes kind) + 2 + (344+339) =
      (Ledger.table .ff09 kind).layer := by decide +kernel

omit [Field K] in
theorem draw_formula (n : Nat) (ls : Levels K) :
    2 * draws n ls = ls.length * (2*n+3+ls.length) := by
  induction ls generalizing n with
  | nil => simp [draws]
  | cons l ls ih =>
    rw [draws,List.length_cons,Nat.mul_add 2 _ (draws _ _),ih]
    ring

omit [Field K] in
theorem shape_draws (ls : Levels K) (ss : List (Standard K))
    (rs : ls.map Prod.fst = routing kind) (ms : ss.map Standard.shape = mainShapes kind) :
    ls.length = 16 ∧ ss.length = 8 ∧ familyDraws ls ss = 384 := by
  have rl : ls.length = 16 := by
    rw [← List.length_map Prod.fst,rs]
    rfl
  have sl : ss.length = 8 := by
    rw [← List.length_map Standard.shape,ms]
    rfl
  refine ⟨rl,sl,?_⟩
  have dr := draw_formula 4 ls
  rw [rl] at dr
  rw [familyDraws,rl,sl]
  omega

theorem packing_charge (c : Nat) :
    4*729 + (729 * familyWeight kind (mainShapes kind) + (2*729+c)) = 729*2051+c ∧
    729*2051+c ≤ 729*(Ledger.table .ff09 kind).layer + c := by
  rw [profile.1,profile.2.2.1]
  omega

theorem mass_shape (d t : Nat) :
    d^4 * (d^384 * (d^2*t)) = d^390 * t := by
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]

#print axioms range_truth
#print axioms range_affine
#print axioms range_interp
#print axioms timestamp_truth
#print axioms timestamp_interp
#print axioms bottom_length
#print axioms bottom_prefix
#print axioms bottom_timestamp
#print axioms adaptive_hits
#print axioms refuse
#print axioms shape
#print axioms run_true
#print axioms compose
#print axioms profile
#print axioms draw_formula
#print axioms shape_draws
#print axioms packing_charge
#print axioms mass_shape
end NativeSampler.Layer.Pack4

namespace Syscoin.BabyBear6.E39610A6.Native
attribute [local instance] pPrime quadFact cubicFact
open scoped Classical
open NativeSampler NativeSampler.Layer NativeSampler.Layer.Pack4
attribute [local irreducible] support

/-- This is a binding premise for native_layer. The sharper specialization
below consumes the existing packing allowance in that theorem's proof. -/
theorem blake_pack_binding (ts : List (Table L)) (ht : ts.length = 769)
    (next : Next L) (t cost : Nat)
    (binding : Budgeted (support limit) (packRows 20 ts) t cost next) :
    Budgeted (support limit) (bottom ts) ((2^192)^2*t) (2*729+cost)
      (Pack4.run (support limit) encoding next) := by
  have h := Pack4.compose (support limit) encoding (fun _ hx => hx) ts ht next t cost binding
  rw [size,ext6_scale] at h
  exact h

/-- The counted part of the native layer charge under this model is
4 + 2045 + 2. The ledger retains 344 + 339 other units of allowance. -/
theorem native_blake_packed (ts : List (Table L)) (ht : ts.length = 769)
    (next : Next L) (t cost : Nat)
    (binding : Budgeted (support limit) (packRows 20 ts) t cost next)
    (ls : Levels L) (ss : List (Standard L)) (rs : ls.map Prod.fst = routing kind)
    (ms : ss.map Standard.shape = mainShapes kind) (claimed : List (Table L)) (h : History)
    (i : Nat) (ha : i < (target (mainRows (bottom ts) ss) ls).length)
    (hc : i < claimed.length) (v : Fin 16)
    (diff : claimed[i] (MLE.bits v) ≠ (target (mainRows (bottom ts) ss) ls)[i] (MLE.bits v)) :
    MLE.joint (support limit) encoding claimed
      (nativeRun (support limit) encoding (bottom ts) (Pack4.run (support limit) encoding next)
        ls ss) h * 2^192 ≤ (729 * 2051 + cost) * ((2^192)^390*t) := by
  have rb := family (support limit) encoding (fun _ hx => hx) kind _ _ _ _
    (blake_pack_binding ts ht next t cost binding) ls ss rs
  have hh := mle_joint _ claimed _ _ _ rb h i ha hc v diff
  rw [ms,size,ext6_scale,(shape_draws ls ss rs ms).2.2,(packing_charge cost).1] at hh
  generalize (2^192 : Nat) = d at hh ⊢
  rw [mass_shape d t] at hh
  exact hh

theorem native_blake_ledger (ts : List (Table L)) (ht : ts.length = 769)
    (next : Next L) (t cost : Nat)
    (binding : Budgeted (support limit) (packRows 20 ts) t cost next)
    (ls : Levels L) (ss : List (Standard L)) (rs : ls.map Prod.fst = routing kind)
    (ms : ss.map Standard.shape = mainShapes kind) (claimed : List (Table L)) (h : History)
    (i : Nat) (ha : i < (target (mainRows (bottom ts) ss) ls).length)
    (hc : i < claimed.length) (v : Fin 16)
    (diff : claimed[i] (MLE.bits v) ≠ (target (mainRows (bottom ts) ss) ls)[i] (MLE.bits v)) :
    MLE.joint (support limit) encoding claimed
      (nativeRun (support limit) encoding (bottom ts) (Pack4.run (support limit) encoding next)
        ls ss) h * 2^192 ≤
    (729 * (Ledger.table .ff09 .blake2_with_extended_control).layer + cost) * ((2^192)^390*t) :=
  (native_blake_packed ts ht next t cost binding ls ss rs ms claimed h i ha hc v diff).trans
    (Nat.mul_le_mul_right _ (packing_charge cost).2)

#print axioms blake_pack_binding
#print axioms native_blake_packed
#print axioms native_blake_ledger
end Syscoin.BabyBear6.E39610A6.Native
end
