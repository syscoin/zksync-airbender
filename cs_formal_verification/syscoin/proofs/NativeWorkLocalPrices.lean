import NativeWorkBudgetProjection
import NativeCircuit

/-!
FF09. Pay residual incidences on the original stopped vector experiment.

A component may post a finite set of polynomials immediately before each
fresh read. It pays their total degree against a running limit. Repeated
uses of any factor share that first read. Unposted, late and over-limit
tests earn nothing. Separate certificates for the remainder and the three
outside events fix one raw word and a six-limb lane of a table cell.
No lookup pass, successful return or archive frequency enters the price.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.LocalPrices
open QueryOracle FreshTrials Finset WorkView WorkStops.CPU Bridge Bridge.Adaptive
open NativeMemoryTrials (space Draw)
open NativeSampler.Memory (Lane value)
open NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open RetainedEpilogue.Unified
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.Composition (VectorTable)
open ResidualBudget (Rate Marked Spending)
open MeasuredBudget (Positions residual)
open Syscoin.BabyBear6.E39610A6
open Polynomial
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] draws hits space NativeSampler.limit NativeSampler.support Fintype.card
  ReleaseReadback.model

variable {J K W S α : Type} {s : Scenario J K} {plan : Plan J}
  {f g : VectorTable J} {n q bits r₁ r₂ d : Nat} {v : Release} {h : Log J}

abbrev Offers (J : Type) := Log J → J → Finset L[X]

def degreeSum (ps : Finset L[X]) := ∑ P ∈ ps, P.natDegree

def zeros (ps : Finset L[X]) (x : Lane) : Prop :=
  ∃ P ∈ ps, P ≠ 0 ∧ P.eval (value Native.encoding x) = 0

theorem zero_count (ps : Finset L[X]) :
    (univ.filter (zeros ps)).card ≤ 729 * degreeSum ps := by
  let E := fun P : L[X] => univ.filter fun x : Lane =>
    P ≠ 0 ∧ P.eval (value Native.encoding x) = 0
  have sub : univ.filter (zeros ps) ⊆ ps.biUnion E := by
    intro x hx
    obtain ⟨mem,P,hp,yes⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨P,hp,mem_filter.mpr ⟨mem,yes⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [degreeSum,mul_sum]
  refine sum_le_sum fun P _ => ?_
  by_cases nz : P = 0
  · simp [E,nz]
  refine Nat.le_trans (card_le_card ?_) (NativeSampler.Memory.vanishing Native.encoding P nz)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩

/-- The older log is the tail. Only the first read of each key spends
degree. An overrun disables payment, even for a correct prediction. -/
def usedDegree (D : Offers J) : Log J → Nat
  | [] => 0
  | (j,_) :: old => usedDegree D old + if j ∈ keys old then 0 else degreeSum (D old j)

def trigger (D : Offers J) (q : Nat) (old : Log J) (j : J) (x : Reply Draw) :=
  usedDegree D old + degreeSum (D old j) ≤ q ∧ zeros (D old j) x.2.2.2

def balance (D : Offers J) (q : Nat) (old : Log J) := 729 * (q - usedDegree D old)

private theorem none_rate {E : Reply Draw → Prop} (no : ∀ x, ¬ E x) :
    Rate E (2^192) 0 := by
  have zero : ResidualBudget.count E = 0 := by
    unfold ResidualBudget.count
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ _ => no _)
  rw [Rate,zero,Nat.zero_mul,Nat.zero_mul]

private theorem credit {a b m : Nat} (h : a+b ≤ m) : 729*b ≤ 729*(m-a) :=
  Nat.mul_le_mul_left 729 (by omega)

theorem spending (D : Offers J) (q : Nat) :
    Spending s workers plan (trigger D q) (2^192) (balance D q) where
  reread := by
    intro g log cs j run read fuel old clear
    simp only [balance,usedDegree,ite_eq_left old,Nat.add_zero,le_refl]
  fresh := by
    intro g log cs j run read fuel new clear
    by_cases enough : usedDegree D log + degreeSum (D log j) ≤ q
    · refine ⟨729 * degreeSum (D log j),?_,credit enough,?_⟩
      · have eq : trigger D q log j = fun x => zeros (D log j) x.2.2.2 := by
          funext x
          exact propext (and_iff_right enough)
        rw [eq]
        exact ResidualPrices.lane_rate _ (zero_count _)
      · intro a _
        simp only [balance,usedDegree,ite_eq_right new,← Nat.mul_sub,Nat.sub_sub,le_refl]
    · refine ⟨0,?_,Nat.zero_le _,?_⟩
      · exact none_rate fun _ yes => enough yes.1
      · intro a _
        simp only [balance,usedDegree,ite_eq_right new,Nat.sub_zero]
        exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.le_add_right _ _) _)

def units (q : Nat) := 729 * q * 2^17

theorem price [Fintype J] (t : TreeReceipt.Full s plan f) (D : Offers J) (q : Nat) :
    TreeReceipt.fits t (Marked (trigger D q)) (units q) := by
  refine (spending (s := s) (plan := plan) D q).flow.fits (D := 2^192) ?_ (by decide) ?_ t
  · intro _ log _ _ _ _ yes
    exact (ite_eq_left (show Marked (trigger D q) log from yes)).ge
  · simp only [ResidualBudget.potential,Marked,↓reduceIte,balance,usedDegree,Nat.sub_zero,units,
      Nat.mul_assoc]
    exact le_rfl

/-- An incidence may cite an earlier polynomial multiple. This includes
a scalar multiple, a factor in a batch, or the very same polynomial. -/
def posted (D : Offers J) (q : Nat) (log : Log J) (j : J) (P : L[X]) : Prop :=
  ∃ later old x, log = later ++ (j,x) :: old ∧ j ∉ keys old ∧
    usedDegree D old + degreeSum (D old j) ≤ q ∧
    ∃ Q ∈ D old j, Q ≠ 0 ∧ P ∣ Q

private theorem keep {bad : Log J → J → Reply Draw → Prop} (later : Log J)
    (yes : Marked bad h) : Marked bad (later ++ h) := by
  induction later with
  | nil => exact yes
  | cons _ _ ih => exact Or.inl ih

theorem posted.mark {D : Offers J} {j : J} {P : L[X]}
    (early : posted D q (trace s g) j P)
    (root : P.eval (value Native.encoding (FirstVisit.lane (g j))) = 0) :
    Marked (trigger D q) (trace s g) := by
  obtain ⟨later,old,x,eq,fresh,cap,Q,inQ,nz,R,prod⟩ := early
  have records : Procedure.records (fun i => (g i).val) (trace s g) :=
    Procedure.recorded (ask s) (fun i => (g i).val) s.fuel [] (by simp [Procedure.records])
  have same : (g j).val = x := records (j,x) (eq.symm ▸ List.mem_append_right later List.mem_cons_self)
  rw [eq]
  refine keep later (.inr ⟨fresh,cap,Q,inQ,nz,?_⟩)
  rw [prod,eval_mul,← same]
  exact mul_eq_zero_of_left root _

/-- A per-key degree allocation gives a sufficient check for every
possible order, including arbitrary retries. The polynomials themselves
may depend on the entire older history. -/
theorem per_key [Fintype J] (D : Offers J) (a : J → Nat)
    (within : ∀ old j, degreeSum (D old j) ≤ a j)
    (total : ∑ j, a j ≤ q) {j : J} (read : j ∈ keys h)
    {P : L[X]} (chosen : ∀ old, j ∉ keys old → ∃ Q ∈ D old j, Q ≠ 0 ∧ P ∣ Q) :
    posted D q h j P := by
  have bound (log : Log J) : usedDegree D log ≤ ∑ k ∈ keys log, a k := by
    induction log with
    | nil => exact Nat.zero_le _
    | cons e old ih =>
      obtain ⟨k,x⟩ := e
      have eq : keys ((k,x) :: old) = insert k (keys old) := by
        rw [keys,List.map_cons,List.toFinset_cons]
        rfl
      rw [usedDegree,eq]
      by_cases has : k ∈ keys old
      · rwa [insert_eq_of_mem has,ite_eq_left has,Nat.add_zero]
      · rw [sum_insert has,ite_eq_right has,Nat.add_comm (a k)]
        exact Nat.add_le_add ih (within old k)
  induction h with
  | nil => simp [keys] at read
  | cons e old ih =>
    obtain ⟨k,x⟩ := e
    by_cases prior : j ∈ keys old
    · obtain ⟨later,tail,y,eq,ok⟩ := ih prior
      exact ⟨(k,x)::later,tail,y,congrArg (List.cons (k,x)) eq,ok⟩
    have eq : j = k := by
      simp only [keys,List.mem_toFinset,List.map_cons,List.mem_cons] at read prior
      exact read.resolve_right prior
    subst k
    refine ⟨[],old,x,rfl,prior,?_,chosen old prior⟩
    have b := bound ((j,x)::old)
    rw [usedDegree,ite_eq_right prior] at b
    exact b.trans ((sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans total)

section Stage
open Gkr.Local (Frame loss)
open ResidualPrices (repeatedLoss reset)

/-- A source row carries the raw lane of a real occurrence. -/
theorem row_incidence (u : GkrVisit.Source J) (log : Log J) (a : GkrVisit.Row J)
    (mem : a ∈ GkrVisit.rows u log) : ∃ x, (a.key,x) ∈ log ∧ a.raw = x.2.2.2 := by
  induction log with
  | nil => simp [GkrVisit.rows] at mem
  | cons e old ih =>
    obtain ⟨k,x⟩ := e
    rw [GkrVisit.rows] at mem
    cases mark : u.mark old k with
    | none =>
      rw [mark] at mem
      obtain ⟨y,prev,eq⟩ := ih mem
      exact ⟨y,List.mem_cons_of_mem _ prev,eq⟩
    | some pkt =>
      rw [mark] at mem
      rcases List.mem_append.mp mem with prev | last
      · obtain ⟨y,earlier,eq⟩ := ih prev
        exact ⟨y,List.mem_cons_of_mem _ earlier,eq⟩
      · rw [List.mem_singleton] at last
        subst a
        exact ⟨x,List.mem_cons_self,rfl⟩

/-- Only the difference polynomial is needed for an ordinary equality.
The coordinate is a separate factor and can use the R5 reset selector. -/
def reference (b : Frame) (P : L[X]) :=
  P ≠ 0 ∧ P.natDegree ≤ 3 ∧ ∀ x, loss b x ↔
    P.eval (value Native.encoding x) = 0 ∨ reset (Host.Tower.decode b.p) x

theorem find_reference (b : Frame) (ready : b.ready) : ∃ P, reference b P := by
  obtain ⟨_,z,_,coord,_,_,_,eq⟩ := Gkr.Local.discrepancy b ready
  refine ⟨z.proposed - z.actual,sub_ne_zero.mpr (fun same => z.different (by rw [same])),
    (natDegree_sub_le _ _).trans (max_le z.short₁ z.short₂),?_⟩
  intro x
  rw [eq,eval_sub,sub_eq_zero,NativeSampler.Discrepancy.zeroAt,coord]
  rfl

variable {t : TreeReceipt.Full s plan f} {p : Positions J n}
  {i : Fin n × Fin 4}

/-- For an actual remaining stage the index and repeated row are
extracted, not supplied. The only possible unpaid factors are exhibited
at that same key, including when a different row first read it. -/
theorem stage_cases (D : Offers J) (q : Nat)
    (left : residual p t v (trace s g))
    (stage : GkrVisit.Stage s v (StageBinding.sources p.readers) (trace s g) i) :
    Marked (trigger D q) (trace s g) ∨
    ∃ j : Fin 24, ∃ a b P,
      repeatedLoss (StageBinding.sources p.readers) (trace s g) (i,j) a b ∧
      a.key ∈ keys (trace s g) ∧ reference b P ∧
      ((P.eval (value Native.encoding a.raw) = 0 ∧ ¬ posted D q (trace s g) a.key P) ∨
       (reset (Host.Tower.decode b.p) a.raw ∧
        (∀ k, ¬ ResidualPrices.selected (p.book.coordinate k) (trace s g) a.key
          (Host.Tower.decode b.p)) ∧
        ¬ posted D q (trace s g) a.key (NativeSampler.eqLine (Host.Tower.decode b.p)))) := by
  obtain ⟨_,j,a,b,bad,_,miss⟩ := ResidualPrices.leftover_stage left stage
  obtain ⟨x,hx,raw⟩ := row_incidence _ _ a (List.mem_of_getElem? bad.1)
  have records : Procedure.records (fun k => (g k).val) (trace s g) :=
    Procedure.recorded (ask s) (fun k => (g k).val) s.fuel [] (by simp [Procedure.records])
  have same : (g a.key).val = x := records _ hx
  have lane : FirstVisit.lane (g a.key) = a.raw := by rw [FirstVisit.lane,same,← raw]
  have used : a.key ∈ keys (trace s g) :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hx,rfl⟩)
  obtain ⟨P,ref⟩ := find_reference b bad.2.2.2.1
  by_cases done : Marked (trigger D q) (trace s g)
  · exact .inl done
  refine .inr ⟨j,a,b,P,bad,used,ref,?_⟩
  rcases (ref.2.2 _).mp bad.2.2.2 with lost | zero
  · exact .inl ⟨lost,fun yes => done (yes.mark (by rwa [lane]))⟩
  · exact .inr ⟨zero,miss zero,fun yes =>
      done (yes.mark (by rw [lane,NativeSampler.eq_eval]; exact zero))⟩

end Stage

section Shift
open WhirLocal
open WhirLocal.Packing (Slots)
open ResidualPrices (Forecast vectors cancellation)
open RetainedEpilogue.Unified.Whir (cfg bitsAt queryWords)
open RetainedEpilogue.Unified.Blake (hashes)
attribute [local irreducible] hashes bitsAt Whir.drawWords Whir.Input.querySeed

/-- Keep the exponents of equal addresses. Deduplicate only after
forming the complete, ordered correction polynomials. -/
def corrections (a : Forecast) := (vectors a.1 a.2).image poly

theorem correction_degree (a : Forecast) : degreeSum (corrections a) ≤ 24 * 202 := by
  have size : (corrections a).card ≤ 24 :=
    card_image_le.trans (card_image_le.trans (ShiftLists.card_limit _))
  refine le_trans (b := ∑ _P ∈ corrections a, (202 : Nat)) ?_ ?_
  · refine sum_le_sum fun P hP => ?_
    obtain ⟨z,_,rfl⟩ := mem_image.mp hP
    change (poly z).natDegree ≤ cfg.count + 1
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hi))
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ size

private theorem nonzero {a : ShiftLists.Frame} {raw : Nat → Nat} {P : L[X]}
    (diff : ResidualPrices.differs a raw P) : poly (ShiftLists.vector a raw P) ≠ 0 := by
  have someCoeff : ∃ k < cfg.count + 2, ShiftLists.vector a raw P k ≠ 0 := by
    rcases diff with carried | ood | ⟨i,hi,miss⟩
    · exact ⟨0,by omega,sub_ne_zero.mpr carried⟩
    · exact ⟨1,by omega,sub_ne_zero.mpr ood⟩
    · exact ⟨i+2,Nat.add_lt_add_right hi 2,sub_ne_zero.mpr miss⟩
  obtain ⟨k,hk,ne⟩ := someCoeff
  have c : (poly (ShiftLists.vector a raw P)).coeff k = ShiftLists.vector a raw P k := by
    rw [poly,finsetSum_coeff]
    simp only [coeff_C_mul_X_pow,sum_ite_eq,ite_eq_left (mem_range.mpr hk)]
  exact fun zero => ne (by rw [← c,zero,coeff_zero])

/-- Only the polynomial of the actual close candidate has to be
predicted. Missing source binding or an unpredicted candidate is never
classified as a paid hit. -/
theorem shift_cases {sl : Slots J} {prior : Log J → Forecast → Prop} (D : Offers J) (q : Nat)
    (caseAt : cancellation sl prior (trace s g)) :
    Marked (trigger D q) (trace s g) ∨
    ∃ a : Forecast, ∃ P ∈ corrections a, P ≠ 0 ∧ sl.delta ∈ keys (trace s g) ∧
      P.eval (value Native.encoding (FirstVisit.lane (g sl.delta))) = 0 ∧
      ¬ posted D q (trace s g) sl.delta P ∧
      prior (trace s g) a ∧ cancellation sl (fun _ b => b = a) (trace s g) := by
  obtain ⟨t,u,o,es,r,x,xs,b,S,P,ev,seen,bind,close,ok,diff,pred⟩ := caseAt
  let a := ShiftLists.frame S o x
  let raw := bitsAt (queryWords hashes o x)
  let z := ShiftLists.vector a raw P
  have eq := ShiftLists.corrected ev bind
    (ok.trans (ShiftLists.accumulator_eq r o P (ShiftLists.close_degree close)))
  have dec := seen.emission.decoded (ShiftLists.lists (fun _ _ => a))
  rw [Packing.delta_coordinate] at dec
  have zero : correction z (Native.point (NativeSampler.words (FirstVisit.lane (g sl.delta)))) = 0 :=
    (congrArg (correction z) dec).trans eq
  have root : (poly z).eval (value Native.encoding (FirstVisit.lane (g sl.delta))) = 0 := by
    change (poly z).eval (Native.point (NativeSampler.words (FirstVisit.lane (g sl.delta)))) = 0
    simpa only [poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,correction] using zero
  by_cases prior : posted D q (trace s g) sl.delta (poly z)
  · exact .inl (prior.mark root)
  refine .inr ⟨(a,raw),poly z,?_,nonzero diff,(RoundCases.used_slots seen).2,root,prior,pred,?_⟩
  · exact mem_image_of_mem poly (mem_image_of_mem (ShiftLists.vector a raw)
      (ShiftLists.mem_list.mpr close))
  · exact ⟨t,u,o,es,r,x,xs,b,S,P,ev,seen,bind,close,ok,diff,rfl⟩

end Shift

/-- A fixed catalog at one physical request is useful even if it is
consumed by several slots. All other requests remain unrestricted. -/
def atKey (j : J) (ps : Finset L[X]) : Offers J :=
  fun _ k => if k = j then ps else ∅

theorem atKey_posted [Fintype J] {j : J} {ps : Finset L[X]} {P : L[X]}
    (read : j ∈ keys h) (size : degreeSum ps ≤ q) (mem : P ∈ ps) (nz : P ≠ 0) :
    posted (atKey j ps) q h j P := by
  refine per_key _ (fun k => if k = j then q else 0) ?_ ?_ read ?_
  · intro old k
    by_cases e : k = j
    · simpa only [atKey,ite_eq_left e] using size
    · simp [atKey,e,degreeSum]
  · simp
  · intro _ _
    exact ⟨P,by simpa only [atKey,ite_true] using mem,nz,dvd_refl _⟩

/-- A concrete family of WHIR exceptions with no sample-law premise.
The actual frame, leaf source and addresses may vary. Only the nonzero
polynomials must occur in the given catalog. The delta request may have
been used for other purposes. -/
theorem fixed_corrections [Fintype J] (t : TreeReceipt.Full s plan f)
    (key : J) (forecast : ResidualPrices.Forecast) :
    TreeReceipt.fits t (fun log => ∃ sl : WhirLocal.Packing.Slots J, sl.delta = key ∧
      ResidualPrices.cancellation sl
        (fun _ a => corrections a ⊆ corrections forecast) log) 463233613824 := by
  let D := atKey key (corrections forecast)
  have pay := price t D (24 * 202)
  rw [TreeReceipt.fits,← Tree.observed_count] at pay ⊢
  refine Nat.le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) pay
  intro r hr
  obtain ⟨mem,sl,loc,hit⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨mem,?_⟩
  rcases shift_cases D (24 * 202) hit with yes | ⟨a,P,hp,nz,used,_,miss,sub,_⟩
  · exact yes
  · subst key
    exact (miss (atKey_posted used (correction_degree forecast) (sub hp) nz)).elim

section Generated
open NativeSampler.Layer (familyWeight mainShapes slack)

/-- Reuse the generated degree partition as a *limit* for additional
incidences. It supplies no association to actual field draws. For the
Unified slots we additionally allow a full uncredited correction list.
Both costs come out of R6 remaining room. -/
def layerLimit (k : Kind) := 4 + familyWeight k (mainShapes k) + slack k

def unifiedLimit := layerLimit .unified_reduced_machine + 24 * 202

theorem generated (k : Kind) :
    layerLimit k = (table .ff09 k).layer ∧ layerLimit k ≤ 3272 := by
  refine ⟨NativeSampler.Layer.layer_cost k,?_⟩
  rw [layerLimit,NativeSampler.Layer.layer_cost]
  cases k <;> decide

/-- First n slots have the R6 Unified readers. Nothing about one of
these readers is used to justify a claim at another component. -/
abbrev Slot (n : Nat) := Fin n ⊕ Fin (54 - n)

structure Sheet (J : Type) (n : Nat) where
  other : Fin (54 - n) → Kind
  offers : Slot n → Offers J
  limit : Slot n → Nat

def Sheet.cap (a : Sheet J n) (i : Slot n) :=
  min (a.limit i) (Sum.elim (fun _ => unifiedLimit) (fun j => layerLimit (a.other j)) i)

def Sheet.cost (a : Sheet J n) := ∑ i, units (a.cap i)
def Sheet.paid (a : Sheet J n) (log : Log J) :=
  ∃ i, Marked (trigger (a.offers i) (a.cap i)) log

theorem slots_price [Fintype J] (t : TreeReceipt.Full s plan f) (a : Sheet J n) :
    TreeReceipt.fits t a.paid a.cost := by
  rw [TreeReceipt.fits,← Tree.observed_count]
  refine Composition.count_cover univ
    (fun i r => Marked (trigger (a.offers i) (a.cap i)) (trace s r))
    (fun i => units (a.cap i)) ?_ ?_
  · rintro _ _ ⟨i,hit⟩
    exact ⟨i,mem_univ _,hit⟩
  · intro i _
    have ok := price t (a.offers i) (a.cap i)
    rwa [TreeReceipt.fits,← Tree.observed_count] at ok

theorem cost_max (a : Sheet J n) :
    a.cost ≤ n * 657967546368 + (54 - n) * 312644468736 := by
  have u : units unifiedLimit = 657967546368 := by
    rw [unifiedLimit,(generated _).1]
    decide
  have mono {x y : Nat} (h : x ≤ y) : units x ≤ units y :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
  rw [Sheet.cost,Fintype.sum_sum_type]
  refine Nat.add_le_add ?_ ?_
  · refine le_trans (b := ∑ _i : Fin n, units unifiedLimit) ?_ ?_
    · exact sum_le_sum fun _ _ => mono (min_le_right _ _)
    · rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,u]
  · refine le_trans (b := ∑ _i : Fin (54-n), units 3272) ?_ ?_
    · exact sum_le_sum fun j _ => mono ((min_le_right _ (layerLimit (a.other j))).trans
        (generated _).2)
    · rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
      exact le_rfl

/-- The fixed first-read reset rule below and the optional sheet are
independent debits from the same remaining allowance. -/
def debit (a : Sheet J n) := a.cost + n * 220150628352

theorem cost_fits (a : Sheet J n) (slots : n ≤ 54) (p : Positions J n) :
    debit a ≤ MeasuredBudget.remaining n := by
  unfold debit
  have floor := (MeasuredBudget.scheduled p slots).2
  have bound := cost_max a
  omega

/-- A mixed terminal pair and 52 other components. The last 52
receive the largest generated layer price, even if some were unused. -/
theorem terminal_pair (a : Sheet J 1) (delegated : a.other 0 = .blake2_with_extended_control) :
    debit a ≤ 17396868317184 ∧ 4642919487761813186 ≤ MeasuredBudget.remaining 1 - debit a := by
  have mono {x y : Nat} (h : x ≤ y) : units x ≤ units y :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
  have bound : a.cost ≤ 17176717688832 := by
    rw [Sheet.cost,Fintype.sum_sum_type,Fin.sum_univ_one]
    change units (a.cap (.inl 0)) + (∑ i : Fin 53, units (a.cap (.inr i))) ≤ _
    rw [Fin.sum_univ_succ]
    have ux : units unifiedLimit = 657967546368 := by
      rw [unifiedLimit,(generated _).1]
      decide
    have dx : units (layerLimit (a.other 0)) = 261237768192 := by
      rw [delegated,(generated _).1]
      decide
    refine le_trans (b := units unifiedLimit +
      (units (layerLimit (a.other 0)) + ∑ _j : Fin 52, units 3272)) ?_ ?_
    · refine Nat.add_le_add (mono (min_le_right _ _)) (Nat.add_le_add
        (mono (min_le_right _ _)) (sum_le_sum fun j _ => ?_))
      exact mono ((min_le_right _ (layerLimit (a.other j.succ))).trans (generated _).2)
    · rw [ux,dx,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
      decide
  rw [MeasuredBudget.mixed.2.2.2.2.1]
  unfold debit
  omega

theorem tariffs :
    units 1 = 95551488 ∧ units 3 = 286654464 ∧ units 4 = 382205952 ∧
    units (24 * 202) = 463233613824 ∧
    270 * 4 + 574 + 96 * (3 + 1) = (table .ff09 .unified_reduced_machine).layer ∧
    units (2038 + 24 * 202) + units 2734 = 919205314560 ∧
    54 * units (2038 + 24 * 202) = 35530247503872 ∧
    4 * units (24*24) = 220150628352 ∧
    54 * (units (2038 + 24 * 202) + 4 * units (24*24)) = 47418381434880 ∧
    MeasuredBudget.remaining 54 - 47418381434880 = 2837887591797431532 := by
  decide +kernel

end Generated

section Cells
open WhirLocal.Packing (Rest Word cell)

abbrev LookupLane := ↥(NativeSampler.support NativeSampler.limit)
abbrev OtherFields := LookupLane × Fin NativeSampler.limit × Draw

/-- Separate the raw work word and first challenge of a lookup without
any test of whether the work succeeded. -/
def lookupCell : Answer space ≃ OtherFields × (Fin NativeSampler.limit × LookupLane) where
  toFun a :=
    let h := show (a.val.1.1 < NativeSampler.limit ∧
        a.val.1.2.1 ∈ NativeSampler.support NativeSampler.limit ∧
        a.val.1.2.2 ∈ NativeSampler.support NativeSampler.limit) ∧
        a.val.2.1 < NativeSampler.limit ∧ a.val.2.2 ∈ space by
      simpa only [draws,NativeSampler.LookupWork.all,NativeSampler.LookupWork.domain,
        mem_product,mem_range] using a.property
    ((⟨a.val.1.2.2,h.1.2.2⟩,⟨a.val.2.1,h.2.1⟩,a.val.2.2),
      ⟨a.val.1.1,h.1.1⟩,⟨a.val.1.2.1,h.1.2.1⟩)
  invFun a :=
    ⟨((a.2.1.val,a.2.2.val,a.1.1.val),a.1.2.1.val,a.1.2.2),by
      simp only [draws,NativeSampler.LookupWork.all,NativeSampler.LookupWork.domain,
        mem_product,mem_range]
      exact ⟨⟨a.2.1.isLt,a.2.2.property,a.1.1.property⟩,a.1.2.1.isLt,
        by simp only [space,mem_univ]⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- One named request, one raw 32-bit word, and six raw 32-bit limbs.
All other fields at this request, and the other requests, are free. -/
abbrev Tag (J : Type) := J × ((Word × Lane) ⊕ (Fin NativeSampler.limit × LookupLane))

def matchesTag (g : VectorTable J) (u : Tag J) :=
  match u.2 with
  | .inl pair => (cell (g u.1)).2 = pair
  | .inr pair => (lookupCell (g u.1)).2 = pair

def tagAt (s : Scenario J K) (g : VectorTable J) (j : J) : Tag J :=
  if mode s j then (j,.inl (cell (g j)).2) else (j,.inr (lookupCell (g j)).2)

def covered (z : Finset (Tag J)) (g : VectorTable J) := ∃ u ∈ z, matchesTag g u

/-- A logged incidence needs no assumption about replies at unseen
keys. An arbitrarily late repeat is a valid witness for the same tag. -/
theorem logged {z : Finset (Tag J)} {j : J} {x : Reply Draw} {w : Word}
    (row : (j,x) ∈ trace s g) (word : x.2.1 = w.val)
    (mem : (j,.inl (w,x.2.2.2)) ∈ z) : covered z g := by
  have records : Procedure.records (fun k => (g k).val) (trace s g) :=
    Procedure.recorded (ask s) (fun k => (g k).val) s.fuel [] (by simp [Procedure.records])
  have same : (g j).val = x := records _ row
  refine ⟨_,mem,Prod.ext (Fin.ext ?_) ?_⟩
  · exact (congrArg (fun y : Reply Draw => y.2.1) same).trans word
  · exact congrArg (fun y : Reply Draw => y.2.2.2) same

theorem logged_lookup {z : Finset (Tag J)} {j : J} {x : Reply Draw}
    {w : Fin NativeSampler.limit} {l : LookupLane}
    (row : (j,x) ∈ trace s g) (word : x.1.1 = w.val) (limbs : x.1.2.1 = l.val)
    (mem : (j,.inr (w,l)) ∈ z) : covered z g := by
  have records : Procedure.records (fun k => (g k).val) (trace s g) :=
    Procedure.recorded (ask s) (fun k => (g k).val) s.fuel [] (by simp [Procedure.records])
  have same : (g j).val = x := records _ row
  refine ⟨_,mem,Prod.ext (Fin.ext ?_) (Subtype.ext ?_)⟩
  · exact (congrArg (fun y : Reply Draw => y.1.1) same).trans word
  · exact (congrArg (fun y : Reply Draw => y.1.2.1) same).trans limbs

private theorem size224 {A B : Type} [Fintype A] [Fintype B]
    (wa : Fintype.card A = 2^32) (lb : Fintype.card B = 2^192) :
    Fintype.card (A × B) = 2^224 := by
  rw [Fintype.card_prod,wa,lb]
  decide

private theorem product_count {T A B C : Type} [Fintype T] [Fintype A] [Fintype B] [Fintype C]
    (e : T ≃ (A × B) × C) (E : T → Prop) (b : B)
    (iff : ∀ r, E r ↔ (e r).1.2 = b) (size : Fintype.card B = 2^224) :
    (univ.filter E).card * 2^224 = (univ : Finset T).card := by
  have eq : (univ.filter E).card =
      (((univ : Finset A) ×ˢ {b}) ×ˢ (univ : Finset C)).card := by
    apply card_equiv e
    intro r
    simpa only [mem_filter,mem_univ,mem_product,mem_singleton,true_and,and_true] using iff r
  rw [eq,card_product,card_product,card_singleton,Nat.mul_one,card_univ,card_univ,
    card_univ,Fintype.card_congr e,Fintype.card_prod (A × B) C,Fintype.card_prod A B,size]
  exact Nat.mul_right_comm _ _ _

variable [Fintype J]

/-- Exact unconditional cylinder count. This is a reindexing of the
ideal answer product. No independence property of a fixed hash is used. -/
theorem tag_count (u : Tag J) :
    ((tables J space).filter (fun r => matchesTag r u)).card * 2^224 =
      (tables J space).card := by
  obtain ⟨j,u⟩ := u
  let O := {k : J // k ≠ j} → Answer space
  let split := Equiv.funSplitAt j (Answer space)
  cases u with
  | inl pair =>
    let e : VectorTable J ≃ (Rest × Word × Lane) × O :=
      split.trans (Equiv.prodCongr cell (Equiv.refl _))
    exact product_count e (fun r => matchesTag r (j,.inl pair)) pair (fun _ => Iff.rfl)
      (size224 (Fintype.card_fin _) NativeSampler.Memory.lane_size)
  | inr pair =>
    let e : VectorTable J ≃ (OtherFields × Fin NativeSampler.limit × LookupLane) × O :=
      split.trans (Equiv.prodCongr lookupCell (Equiv.refl _))
    have word : Fintype.card (Fin NativeSampler.limit) = 2^32 := by
      rw [Fintype.card_fin,NativeSampler.limit]
    have lane : Fintype.card LookupLane = 2^192 :=
      (Fintype.card_coe _).trans ((NativeSampler.size _).trans NativeSampler.ext6_scale)
    exact product_count e (fun r => matchesTag r (j,.inr pair)) pair (fun _ => Iff.rfl)
      (size224 word lane)

/-- Union over distinct tags, regardless of slot multiplicities.
Sum before rounding. Different keys can overlap, so this is an upper
bound even though tag_count is an equality. -/
theorem tags_price (z : Finset (Tag J)) {E : VectorTable J → Prop}
    (sub : ∀ r, E r → covered z r) (room : z.card ≤ q * 32768) :
    Composition.Bound (tables J space) E q := by
  let bins := fun u => (tables J space).filter (fun r => matchesTag r u)
  have union : (tables J space).filter E ⊆ z.biUnion bins := by
    intro r hr
    obtain ⟨mem,yes⟩ := mem_filter.mp hr
    obtain ⟨u,hu,row⟩ := sub r yes
    exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem,row⟩⟩
  have le := (card_le_card union).trans card_biUnion_le
  have count : ((tables J space).filter E).card * 2^224 ≤ z.card * (tables J space).card := by
    refine (Nat.mul_le_mul_right _ le).trans ?_
    rw [sum_mul]
    simp only [bins,tag_count,sum_const,smul_eq_mul,le_refl]
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 32768)
  rw [Nat.mul_assoc,show (2:Nat)^209 * 32768 = 2^224 by decide,Nat.mul_right_comm q]
  exact count.trans (Nat.mul_le_mul_right _ room)

/-- Canonical all-table witness set for any unresolved predicate and
any rule choosing a projection key. A key outside the history is legal
but all its possible completions then have to be included. -/
def tags (s : Scenario J K) (pick : Log J → J) (E : Log J → Prop) : Finset (Tag J) :=
  ((tables J space).filter fun r => E (trace s r)).image fun r =>
    let j := pick (trace s r)
    tagAt s r j

theorem tags_cover (pick : Log J → J) {E : Log J → Prop} (yes : E (trace s g)) :
    covered (tags s pick E) g := by
  let j := pick (trace s g)
  refine ⟨tagAt s g j,mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,yes⟩,rfl⟩,?_⟩
  unfold tagAt
  split <;> rfl

def rounded (z : Finset (Tag J)) := (z.card + 32767) / 32768

omit [Fintype J] in
theorem rounded_iff (z : Finset (Tag J)) : rounded z ≤ q ↔ z.card ≤ q * 32768 := by
  unfold rounded
  omega

theorem log_price (t : TreeReceipt.Full s plan f) (z : Finset (Tag J)) {E : Log J → Prop}
    (sub : ∀ r, E (trace s r) → covered z r) (room : z.card ≤ q * 32768) :
    TreeReceipt.fits t E q := by
  rw [TreeReceipt.fits,← Tree.observed_count]
  exact tags_price z sub room

end Cells

section Resets
open GkrVisit (Source rows Packet)
open ResidualPrices (repeatedLoss reset)

/-- The marked source fixes its entire point before the first reply.
All subsequent marks use the initial packet, even on malformed streams.
A stage has only 24 opportunities. No coordinate selector is supplied. -/
def coordinates (rs : List (GkrVisit.Row J)) (pkt : Packet) :=
  match rs with
  | [] => pkt.start.point
  | r :: _ => r.packet.start.point

def lines (ps : List Ext.Elem) : Finset L[X] :=
  ((ps.take 24).map (fun p => NativeSampler.eqLine (Host.Tower.decode p))).toFinset

def resetOffers (u : Source J) : Offers J := fun old j =>
  if (rows u old).length < 24 then
    match u.mark old j with
    | none => ∅
    | some pkt => lines (coordinates (rows u old) pkt)
  else ∅

private theorem lines_bound (ps : List Ext.Elem) : degreeSum (lines ps) ≤ 24 := by
  have small : (lines ps).card ≤ 24 := by
    unfold lines
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map,List.length_take]
    exact min_le_left _ _
  refine le_trans (b := ∑ _P ∈ lines ps, (1:Nat)) (sum_le_sum fun P hp => ?_) ?_
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact NativeSampler.eq_degree _
  · rwa [sum_const,smul_eq_mul,Nat.mul_one]

/-- Deterministic exposure bound on every prefix, including malformed
ones. A reread can only reduce the number of charges. -/
theorem reset_used (u : Source J) (log : Log J) :
    usedDegree (resetOffers u) log ≤ min (rows u log).length 24 * 24 := by
  induction log with
  | nil => exact Nat.zero_le _
  | cons e old ih =>
    obtain ⟨j,x⟩ := e
    rw [usedDegree,rows]
    cases mark : u.mark old j with
    | none =>
      simp only [resetOffers,mark,ite_self,degreeSum,sum_empty,Nat.add_zero] at ih ⊢
      exact ih
    | some pkt =>
      simp only [List.length_append,List.length_singleton]
      have step : (if j ∈ keys old then 0 else degreeSum (resetOffers u old j)) ≤
          if (rows u old).length < 24 then 24 else 0 := by
        by_cases early : (rows u old).length < 24
        · rw [ite_eq_left early]
          split
          · exact Nat.zero_le _
          · simp only [resetOffers,ite_eq_left early,mark]
            exact lines_bound _
        · simp [resetOffers,early,degreeSum]
      by_cases early : (rows u old).length < 24
      · rw [ite_eq_left early] at step
        omega
      · rw [ite_eq_right early] at step
        omega

/-- The first physical read of this key is a mark of this very stage.
The occurrence can be located directly in the recorded rows. -/
def localKey (u : Source J) (log : Log J) (j : J) :=
  ∃ r ∈ rows u log, r.key = j ∧ ¬ r.seen

private theorem locate (u : Source J) {log : Log J} {j : J} (here : localKey u log j) :
    ∃ later old x pkt tail, log = later ++ (j,x) :: old ∧ j ∉ keys old ∧
      u.mark old j = some pkt ∧
      rows u log = rows u old ++ u.row old j pkt x :: tail := by
  induction log with
  | nil => simp [localKey,rows] at here
  | cons e log ih =>
    obtain ⟨k,x⟩ := e
    obtain ⟨r,hr,key,new⟩ := here
    rw [rows] at hr ⊢
    cases found : u.mark log k with
    | none =>
      rw [found] at hr
      obtain ⟨later,old,y,a,tail,eq,fresh,mark,all⟩ := ih ⟨r,hr,key,new⟩
      exact ⟨(k,x)::later,old,y,a,tail,congrArg (List.cons (k,x)) eq,fresh,mark,all⟩
    | some pkt =>
      rw [found] at hr
      rcases List.mem_append.mp hr with prev | now
      · obtain ⟨later,old,y,a,tail,eq,fresh,mark,all⟩ := ih ⟨r,prev,key,new⟩
        refine ⟨(k,x)::later,old,y,a,tail ++ [u.row log k pkt x],
          congrArg (List.cons (k,x)) eq,fresh,mark,?_⟩
        simp only [all,List.append_assoc,List.cons_append]
      · rw [List.mem_singleton] at now
        subst r
        change k = j at key
        subst j
        exact ⟨[],log,x,pkt,[],rfl,fun h => new (List.mem_toFinset.mp h),found,rfl⟩

private theorem retained_point (rs : List (GkrVisit.Row J)) (z : GkrVisit.State) (p : Packet)
    (b : Gkr.Local.Frame)
    (formed : GkrVisit.prepare (rs.foldl GkrVisit.advance (some z)) p = some b) :
    b.p ∈ z.point := by
  induction rs generalizing z with
  | nil =>
    simp only [List.foldl_nil,GkrVisit.prepare,Option.getD_some,GkrVisit.State.frame] at formed
    split at formed
    · contradiction
    · rename_i _ _ eq
      cases formed
      rw [eq]
      exact List.mem_cons_self
  | cons r _ ih =>
    have mem := ih (z.advance r) formed
    unfold GkrVisit.State.advance at mem
    split at mem
    · exact mem
    · rename_i x xs eq
      rw [eq]
      exact List.mem_cons_of_mem _ mem

/-- Automatic closure of every same-stage reset. Only the membership
of the fresh physical occurrence in this source is needed. In particular
the first frame need not be ready, and need not have the same coordinate. -/
theorem local_reset {p : Positions J n} {i : Fin n × Fin 4} {j : Fin 24}
    {r : GkrVisit.Row J} {b : Gkr.Local.Frame}
    (stage : GkrVisit.Stage s v (StageBinding.sources p.readers) (trace s g) i)
    (bad : repeatedLoss (StageBinding.sources p.readers) (trace s g) (i,j) r b)
    (here : localKey (StageBinding.sources p.readers i) (trace s g) r.key)
    (zero : reset (Host.Tower.decode b.p) r.raw) :
    Marked (trigger (resetOffers (StageBinding.sources p.readers i)) 576) (trace s g) := by
  let u := StageBinding.sources p.readers i
  obtain ⟨_,_,_,start,_,_,_,_,_,_,_,_,_,_,gate,_,_,obs⟩ := stage
  obtain ⟨length,align⟩ := GkrVisit.checked_occurrences gate obs
  obtain ⟨later,old,x,pkt,tail,eq,new,mark,all⟩ := locate u here
  have len : (rows u old).length < 24 := by
    change (rows u (trace s g)).length = 24 at length
    rw [all,List.length_append,List.length_cons] at length
    omega
  have head : ∃ a, (rows u (trace s g)).head? = some a ∧
      coordinates (rows u old) pkt = a.packet.start.point := by
    rw [all]
    cases rows u old with
    | nil => exact ⟨_,rfl,rfl⟩
    | cons a _ => exact ⟨a,rfl,rfl⟩
  obtain ⟨a,ha,coords⟩ := head
  have inPoint : b.p ∈ a.packet.start.point := by
    have formed : ResidualPrices.atFrame (rows u (trace s g)) j.val r = some b := bad.2.2.1
    rw [ResidualPrices.atFrame,ha,Option.map_some] at formed
    exact retained_point _ a.packet.start.initial _ b formed
  have size : a.packet.start.point.length = 24 := by
    rw [align.first a ha]
    exact gate.inputPoint
  have inside : NativeSampler.eqLine (Host.Tower.decode b.p) ∈ resetOffers u old r.key := by
    simp only [resetOffers,ite_eq_left len,mark,coords,lines,List.mem_toFinset]
    exact List.mem_map.mpr ⟨b.p,by rwa [List.take_of_length_le size.le],rfl⟩
  have prior : posted (resetOffers u) 576 (trace s g) r.key
      (NativeSampler.eqLine (Host.Tower.decode b.p)) := by
    refine ⟨later,old,x,eq,new,?_,_,inside,NativeSampler.eq_ne_zero _,dvd_refl _⟩
    have le := reset_used u ((r.key,x)::old)
    rw [usedDegree,ite_eq_right new] at le
    exact le.trans (Nat.mul_le_mul_right _ (min_le_right _ _))
  obtain ⟨y,hy,raw⟩ := row_incidence _ _ r (List.mem_of_getElem? bad.1)
  have records : Procedure.records (fun k => (g k).val) (trace s g) :=
    Procedure.recorded (ask s) (fun k => (g k).val) s.fuel [] (by simp [Procedure.records])
  have same : (g r.key).val = y := records _ hy
  apply prior.mark
  rw [NativeSampler.eq_eval,FirstVisit.lane,same,← raw]
  exact zero

def automatic (p : Positions J n) (log : Log J) :=
  ∃ i, Marked (trigger (resetOffers (StageBinding.sources p.readers i)) 576) log

theorem automatic_price [Fintype J] (t : TreeReceipt.Full s plan f) (p : Positions J n) :
    TreeReceipt.fits t (automatic p) (n * 220150628352) := by
  have size : (∑ _i : Fin n × Fin 4, units 576) = n * 220150628352 := by
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Nat.mul_assoc]
    rfl
  rw [TreeReceipt.fits,← Tree.observed_count,← size]
  refine Composition.count_cover univ
    (fun i r => Marked (trigger (resetOffers (StageBinding.sources p.readers i)) 576) (trace s r))
    (fun _ => units 576) ?_ ?_
  · rintro _ _ ⟨i,yes⟩
    exact ⟨i,mem_univ _,yes⟩
  · intro i _
    have yes := price t (resetOffers (StageBinding.sources p.readers i)) 576
    rwa [TreeReceipt.fits,← Tree.observed_count] at yes

end Resets

section Chain

private theorem earlier {c : Checks} {p : Projection K} {root x y : K} {e : Nat}
    (a : Below c p root d x) (b : Below c p root e y) (lt : d < e) : Opens c p x := by
  induction b with
  | top => omega
  | @step z _ _ _ _ _ _ k prior read link inner ih =>
    by_cases h : d < k
    · exact ih h
    have eq : d = k := by omega
    subst k
    have ex : x = z := Option.some.inj (a.current.symm.trans prior.current)
    rw [ex]
    exact .parent read link inner

/-- Repeated program identities do not collapse the depth of a failed
opening. Every strictly earlier node has a checked parent link. -/
def hole (v : Release) (u : Trial K) (i : Fin 10) (x : K) :=
  Below (checks v u) u.projected u.root i.val x ∧
  (u.projected.receipt u.root).statement = (u.projected.receipt x).statement ∧
  u.projected.admitted x ∧ ¬ Opens (checks v u) u.projected x

theorem unique_hole {u : Trial K} {i j : Fin 10} {x y : K}
    (a : hole v u i x) (b : hole v u j y) : i = j ∧ x = y := by
  have ij : i = j := Fin.ext (le_antisymm
    (le_of_not_gt fun lt => b.2.2.2 (earlier b.1 a.1 lt))
    (le_of_not_gt fun lt => a.2.2.2 (earlier a.1 b.1 lt)))
  subst j
  exact ⟨rfl,Option.some.inj (a.1.current.symm.trans b.1.current)⟩

/-- Give the first missing opening priority. The base case remains
only on a full path, even if it would also have held on a shorter one. -/
def source (v : Release) (u : Trial K) : Option (Fin 10) → Prop
  | some i => ∃ x, hole v u i x
  | none => ¬ Missing (checks v u) u.projected u.root ∧
      BaseChecked (checks v u) v.app u.claim ∧ ¬ v.valid u.claim

theorem split_fault (v : Release) (u : Trial K) :
    localFault v u ↔ ∃! i, source v u i := by
  have missing : Missing (checks v u) u.projected u.root ↔ ∃ i x, hole v u i x := by
    constructor
    · rintro ⟨k,x,path,lt,_,eq,adm,bad⟩
      exact ⟨⟨k,lt⟩,x,path,eq,adm,bad⟩
    · rintro ⟨i,x,path,eq,adm,bad⟩
      exact ⟨i.val,x,path,i.isLt,path.current,eq,adm,bad⟩
  constructor
  · intro bad
    by_cases miss : Missing (checks v u) u.projected u.root
    · obtain ⟨i,x,hx⟩ := missing.mp miss
      refine ⟨some i,⟨x,hx⟩,?_⟩
      rintro (_|j) hj
      · exact (hj.1 miss).elim
      · obtain ⟨y,hy⟩ := hj
        exact congrArg some (unique_hole hy hx).1
    · refine ⟨none,⟨miss,bad.resolve_left miss⟩,?_⟩
      rintro (_|j) hj
      · rfl
      · exact (miss (missing.mpr ⟨j,hj⟩)).elim
  · rintro ⟨(_|i),yes,_⟩
    · exact .inr yes.2
    · exact .inl (missing.mpr ⟨i,yes⟩)

def record (s : Scenario J K) (v : Release) (log : Log J) := trial v (s.finish (visible s log))

variable {p : Positions J n} {t : TreeReceipt.Full s plan f}

theorem residual_source (left : residual p t v h) :
    accepted v (record s v h) ∧ ∃! i, source v (record s v h) i := by
  obtain ⟨⟨r,_,eq,pending,_⟩,_⟩ := left
  subst h
  exact ⟨pending.2.2.1,(split_fault _ _).mp pending.2.2.2⟩

/-- Original R6 residual, removing only actually triggered tests. -/
def gap (p : Positions J n) (t : TreeReceipt.Full s plan f) (v : Release)
    (a : Sheet J n) (log : Log J) := residual p t v log ∧ ¬ (a.paid log ∨ automatic p log)

/-- A surviving reset forces the first physical read to be outside
this stage's marks. A surviving ordinary discrepancy has degree ≤ 3. -/
theorem gap_stage {a : Sheet J n} {i : Fin n × Fin 4}
    (left : gap p t v a (trace s g))
    (stage : GkrVisit.Stage s v (StageBinding.sources p.readers) (trace s g) i) :
    let slot : Slot n := .inl i.1
    let absent := fun k P => ¬ posted (a.offers slot) (a.cap slot) (trace s g) k P
    ∃ j : Fin 24, ∃ r b P,
      ResidualPrices.repeatedLoss (StageBinding.sources p.readers) (trace s g) (i,j) r b ∧
      r.key ∈ keys (trace s g) ∧ reference b P ∧
      ((P.eval (value Native.encoding r.raw) = 0 ∧ absent r.key P) ∨
       (ResidualPrices.reset (Host.Tower.decode b.p) r.raw ∧
        ¬ localKey (StageBinding.sources p.readers i) (trace s g) r.key ∧
        absent r.key (NativeSampler.eqLine (Host.Tower.decode b.p)))) := by
  intro slot absent
  rcases stage_cases (a.offers slot) (a.cap slot) left.1 stage with
    paid | ⟨j,r,b,P,bad,used,ref,miss⟩
  · exact (left.2 (.inl ⟨slot,paid⟩)).elim
  refine ⟨j,r,b,P,bad,used,ref,?_⟩
  rcases miss with cubic | ⟨zero,_,no⟩
  · exact .inl cubic
  · exact .inr ⟨zero,fun here => left.2 (.inr ⟨i,local_reset stage bad here zero⟩),no⟩

/-- A surviving cancellation has a specific unposted nonzero
correction at the recorded delta key. -/
theorem gap_shift {a : Sheet J n} {sl : WhirLocal.Packing.Slots J} (i : Slot n)
    (left : gap p t v a (trace s g))
    (caseAt : ResidualPrices.cancellation sl (fun _ _ => True) (trace s g)) :
    ∃ b : ResidualPrices.Forecast, ∃ P ∈ corrections b, P ≠ 0 ∧ sl.delta ∈ keys (trace s g) ∧
      P.eval (value Native.encoding (FirstVisit.lane (g sl.delta))) = 0 ∧
      ¬ posted (a.offers i) (a.cap i) (trace s g) sl.delta P ∧
      ResidualPrices.cancellation sl (fun _ c => c = b) (trace s g) := by
  rcases shift_cases (a.offers i) (a.cap i) caseAt with
    paid | ⟨b,P,hp,nz,used,zero,miss,_,yes⟩
  · exact (left.2 (.inl ⟨i,paid⟩)).elim
  · exact ⟨b,P,hp,nz,used,zero,miss,yes⟩

/-- Group by the physical missing node or the base case. A single
tag reused across groups appears only once in the union. -/
def groupedTags [Fintype J] (p : Positions J n) (t : TreeReceipt.Full s plan f) (v : Release)
    (a : Sheet J n) (pick : Option (Fin 10) → Log J → J) :=
  univ.biUnion fun i => tags s (pick i) fun log =>
    gap p t v a log ∧ source v (record s v log) i

theorem grouped_cover [Fintype J] {a : Sheet J n} (pick : Option (Fin 10) → Log J → J)
    (bad : gap p t v a (trace s g)) : covered (groupedTags p t v a pick) g := by
  obtain ⟨i,src,_⟩ := (residual_source bad.1).2
  obtain ⟨u,hu,yes⟩ := tags_cover (s := s) (g := g) (pick i)
    (E := fun log => gap p t v a log ∧ source v (record s v log) i) ⟨bad,src⟩
  exact ⟨u,mem_biUnion.mpr ⟨i,mem_univ _,hu⟩,yes⟩

/-- A smaller independently certified cover can replace groupedTags.
No per-label cap and no aggregate residual count is an input. -/
theorem rest [Fintype J] (p : Positions J n) (slots : n ≤ 54) (t : TreeReceipt.Full s plan f)
    (v : Release) (bucket : Log J → MeasuredBudget.Bucket) (a : Sheet J n)
    (z : Finset (Tag J)) (sub : ∀ r, gap p t v a (trace s r) → covered z r)
    (room : z.card ≤ (MeasuredBudget.remaining n - debit a) * 32768) :
    (MeasuredBudget.classify t (residual p t v) bucket).fits (tables J space).card n := by
  have user := slots_price t a
  have auto := automatic_price t p
  rw [TreeReceipt.fits,← Tree.observed_count] at user auto
  have paid : Composition.Bound (tables J space)
      (fun r => a.paid (trace s r) ∨ automatic p (trace s r)) (debit a) :=
    Composition.count_pair (fun _ _ yes => yes) user auto
  rw [MeasuredBudget.Counts.fits,MeasuredBudget.classified,
    Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209),← Tree.observed_count]
  have extra := tags_price z (E := fun r => gap p t v a (trace s r)) sub room
  have bill := Composition.count_pair (samples := tables J space)
    (bad := fun r => residual p t v (trace s r))
    (fun _ _ yes => or_iff_not_imp_left.mpr fun no => ⟨yes,no⟩) paid extra
  rwa [Nat.add_sub_of_le (cost_fits a slots p)] at bill

end Chain

section Caller
open FixedInputs (Selection Program Family)
open V33.Guest (key regs outputStatement receiptId queryBytes)
open V33.NativeRoute (prior)
open ReleaseReadback (model)
open RetainedEpilogue.Unified.Statement (iterations)
attribute [local irreducible] V33.Guest.keccak V33.Pinned.digest

variable (i : Selection W) (b : Program S K α) (valid : Digest → Prop)
  {fallback : Adapter.Reader} {initial : VectorTable Request}

/-- The public decision is fixed before the first call. -/
def indexed : Prop :=
  receiptId i.batch ≠ V33.NativeRoute.zero ∧ i.ctx.active = true ∧
    V33.NativeRoute.readAt i.db (prior i.ctx) (Boundary.typed (receiptId i.batch)) = some true

def chosenOutput (log : Log Request) :=
  (FixedInputs.stopped i b).finish (visible (FixedInputs.stopped i b) log)

theorem fixed_public (log : Log Request) :
    (hit (model valid) key (chosenOutput i b log) ↔ indexed i) ∧
    (chosenOutput i b log).batch = i.batch ∧
    (trial (model valid) (chosenOutput i b log)).claim = regs (outputStatement i.batch) := by
  change let x := FixedInputs.finish i b (visible (FixedInputs.stopped i b) log)
         (hit (model valid) key x ↔ indexed i) ∧ x.batch = i.batch ∧
           (trial (model valid) x).claim = regs (outputStatement i.batch)
  dsimp only
  rw [FixedInputs.finish_eq,model]
  refine ⟨?_,rfl,rfl⟩
  exact V33.NativeRoute.verify_iff V33.Guest.keccak i.db (prior i.ctx) i.ctx.active key
    (outputStatement i.batch)

/-- One guest fact for this selection, independent of the proof data.
If the registered decision is absent, this fact is unnecessary. -/
def guestLink := indexed i → valid (regs (outputStatement i.batch)) →
  V33.Guest.Boot.InputExecution i.guest.image i.guest.text i.guest.budget i.guest.raw i.batch

def wireOK (bits : Nat) (fallback : Adapter.Reader) (log : Log Request) :=
  V33.NativeRoute.Release.output bits fallback (chosenOutput i b log).wire = some (queryBytes i.batch)

/-- Finite binding on the particular image list. Direct equality of
the two payloads also works without running the guarded output check. -/
def anchored (bits : Nat) (fallback : Adapter.Reader) (log : Log Request) :=
  let v := model valid
  let u := trial v (chosenOutput i b log)
  let scope := v.image :: images u.projected 10 u.root
  u.projected.admitted u.root ∧ u.projected.receipt u.root = u.record.answer ∧
    (wireOK i b bits fallback log ∨
      Boundary.payload u.record.answer.digest u.record.answer.statement =
        Boundary.payload v.id u.claim) ∧
    (scope.length ≤ 20 → Binds (checks v u) scope)

theorem clean (width : 32 ≤ bits) (log : Log Request)
    (ok : anchored i b valid bits fallback log) :
    ¬ boundaryFault (model valid) (trial (model valid) (chosenOutput i b log)) := by
  obtain ⟨adm,eq,wire,bind⟩ := ok
  rintro (no | ne | diff | ⟨len,x,hx,y,hy,same,ne⟩)
  · exact no adm
  · exact ne eq
  · rcases wire with yes | same
    · have good := ReleaseReadback.checked_output valid (x := chosenOutput i b log) (fallback := fallback)
        width (by rw [(fixed_public i b valid log).2.1]; exact yes)
      exact good.2.2.2.2 diff
    · exact diff.1 same
  · exact ne (bind len x hx y hy same)

/-- Positive executable byte agreement on the same wire, plus the
single selected guest witness, discharges both transport disjuncts. -/
theorem transferred (width : 32 ≤ bits) (guest : guestLink i valid) (log : Log Request)
    (here : hit (model valid) key (chosenOutput i b log)) (ok : wireOK i b bits fallback log) :
    ReturnBridge.passes iterations (model valid) key bits fallback (chosenOutput i b log) ∧
    ((model valid).valid (trial (model valid) (chosenOutput i b log)).claim →
     (FixedInputs.stopped i b).executes (visible (FixedInputs.stopped i b) log)
       (trial (model valid) (chosenOutput i b log)).claim) := by
  have sel := fixed_public i b valid log
  refine ⟨(ReleaseReadback.checked_output valid (x := chosenOutput i b log) (fallback := fallback)
    width (by rw [sel.2.1]; exact ok)).1,?_⟩
  rw [sel.2.2]
  intro yes
  rw [model] at yes
  exact (GuestInput.input_iff i.guest i.batch).mpr (guest (sel.1.mp here) yes)

/-- A missing guest link cannot be treated as a rare proof-dependent
failure. Its execution disjunct alone then holds on every history. -/
theorem guest_gap (no : ¬ guestLink i valid) (log : Log Request) :
    hit (model valid) key (chosenOutput i b log) ∧
    (model valid).valid (trial (model valid) (chosenOutput i b log)).claim ∧
    ¬ (FixedInputs.stopped i b).executes (visible (FixedInputs.stopped i b) log)
        (trial (model valid) (chosenOutput i b log)).claim := by
  unfold guestLink at no
  obtain ⟨here,bad⟩ := not_imp.mp no
  obtain ⟨yes,miss⟩ := not_imp.mp bad
  have sel := fixed_public i b valid log
  rw [sel.2.2]
  exact ⟨sel.1.mpr here,by rw [model]; exact yes,fun run => miss ((GuestInput.input_iff i.guest i.batch).mp run)⟩

def boundaryCheck (bits : Nat) (fallback : Adapter.Reader) (log : Log Request) :=
  b.extra log = false ∧ indexed i ∧ carrier (model valid) key bits fallback (chosenOutput i b log) ∧
    ¬ anchored i b valid bits fallback log

def transportCheck (bits : Nat) (fallback : Adapter.Reader) (log : Log Request) :=
  indexed i ∧ ¬ wireOK i b bits fallback log

/-- These projections are taken over *all* stopped outcomes. In
particular the close function can return a wire on an abandoned job. -/
theorem estimates (width : 32 ≤ bits) (guest : guestLink i valid)
    (t : TreeReceipt.Full (FixedInputs.stopped i b) (FixedInputs.plan b) initial)
    (X Y Z : Finset (Tag Request))
    (ex : ∀ r, b.extra (trace (FixedInputs.stopped i b) r) = true → covered X r)
    (bd : ∀ r, boundaryCheck i b valid bits fallback (trace (FixedInputs.stopped i b) r) → covered Y r)
    (tr : ∀ r, transportCheck i b bits fallback (trace (FixedInputs.stopped i b) r) → covered Z r)
    (cx : X.card ≤ r₁ * 32768) (cy : Y.card ≤ r₂ * 32768) (cz : Z.card ≤ d * 32768) :
    TreeReceipt.Estimates iterations t (model valid) key bits fallback r₁ r₂ d := by
  refine ⟨log_price t X ex cx,log_price t Y ?_ cy,log_price t Z ?_ cz⟩
  · rintro r ⟨no,accept,bad⟩
    let log := trace (FixedInputs.stopped i b) r
    have ok := (Machine.selected fallback (ReturnBridge.profile (ReleaseReadback.deployment valid width))
      (chosenOutput i b log)).mp accept
    exact bd r ⟨no,(fixed_public i b valid log).1.mp ok.1,ok.2,
      fun yes => clean i b valid width log yes bad⟩
  · rintro r ⟨here,bad⟩
    let log := trace (FixedInputs.stopped i b) r
    refine tr r ⟨(fixed_public i b valid log).1.mp here,fun yes => ?_⟩
    have ok := transferred i b valid width guest log here yes
    exact bad.elim (fun no => no ok.1) (fun h => h.2 (ok.2 h.1))

private theorem all_mass [Fintype J] (t : TreeReceipt.Full s plan f)
    {P : Log J → Prop} (yes : ∀ log, P log) (le : TreeReceipt.fits t P d) : 2^209 ≤ d := by
  rw [TreeReceipt.fits,← Tree.observed_count,filter_true_of_mem (fun _ _ => yes _)] at le
  have pos : 0 < (tables J space).card := card_pos.mpr ⟨f,mem_univ _⟩
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_comm ..).le.trans le) pos

/-- Missing selected execution evidence cannot be hidden in any
subunit-probability transport budget. -/
theorem guest_necessary (t : TreeReceipt.Full (FixedInputs.stopped i b) (FixedInputs.plan b) initial)
    (est : TreeReceipt.Estimates iterations t (model valid) key bits fallback r₁ r₂ d)
    (small : d < 2^209) : guestLink i valid := by
  by_contra no
  refine (Nat.not_le_of_gt small) (all_mass t ?_ est.transfer)
  intro log
  have yes := guest_gap i b valid no log
  exact ⟨yes.1,.inr yes.2⟩

/-- Choices only. Each projection chooses a key, never an observed
population size or an event rate. The optional offers must be functions
of the older history. Projection keys can use the stopped history. -/
structure Assignment where
  n : Nat
  slots : n ≤ 54
  position : Positions Request n
  initial : VectorTable Request
  bucket : Log Request → MeasuredBudget.Bucket
  sheet : Sheet Request n
  localPick : Option (Fin 10) → Log Request → Request
  extraPick : Log Request → Request
  boundaryPick : Log Request → Request
  transferPick : Log Request → Request

variable (joined : Sequence.Joined (FixedInputs.policy b) b.count []) (a : Assignment)

def residualTags :=
  groupedTags a.position ((FixedInputs.invariant i b joined).tree a.initial) (model valid)
    a.sheet a.localPick

def extraTags := tags (FixedInputs.stopped i b) a.extraPick (fun h => b.extra h = true)

def boundaryTags (bits : Nat) (fallback : Adapter.Reader) :=
  tags (FixedInputs.stopped i b) a.boundaryPick (boundaryCheck i b valid bits fallback)

def transferTags (bits : Nat) (fallback : Adapter.Reader) :=
  tags (FixedInputs.stopped i b) a.transferPick (transportCheck i b bits fallback)

/-- Direct R6 constructor. No input tallies, percentages or conditional
sample sizes. The all-table image cardinalities may be bounded by subset
proofs. They do not have to be enumerated. -/
def evidence (width : 32 ≤ bits) (guest : guestLink i valid)
    (room : (residualTags i b valid joined a).card ≤
      (MeasuredBudget.remaining a.n - debit a.sheet) * 32768)
    (cx : rounded (extraTags i b a) ≤ r₁)
    (cy : rounded (boundaryTags i b valid a bits fallback) ≤ r₂)
    (cz : rounded (transferTags i b a bits fallback) ≤ d) :
    MeasuredBudget.LocalEvidence
      ⟨FixedInputs.template i b,b.book,b.select,b.count,joined⟩ i.guest valid bits fallback r₁ r₂ d where
  n := a.n
  slots := a.slots
  position := a.position
  initial := a.initial
  bucket := a.bucket
  rest := rest a.position a.slots ((FixedInputs.invariant i b joined).tree a.initial)
    (model valid) a.bucket a.sheet (residualTags i b valid joined a)
    (fun _ yes => grouped_cover a.localPick yes) room
  estimates := estimates i b valid width guest ((FixedInputs.invariant i b joined).tree a.initial)
    (extraTags i b a) (boundaryTags i b valid a bits fallback) (transferTags i b a bits fallback)
    (fun _ yes => tags_cover a.extraPick yes) (fun _ yes => tags_cover a.boundaryPick yes)
    (fun _ yes => tags_cover a.transferPick yes)
    ((rounded_iff _).mp cx) ((rounded_iff _).mp cy) ((rounded_iff _).mp cz)

end Caller

section Population
open FixedInputs (Family)
open BudgetProjection (Evidence Result errors)
open ReleaseCertificate (observation)
open ReleaseReadback (model)
variable {C T β : Type} (family : Family C T W S K α) (obs : C → Evidence β)
  (join : ∀ c, Sequence.Joined (FixedInputs.policy (family.program c)) (family.program c).count [])
  (valid : Digest → Prop) (cs : Finset C) (a : C → Assignment)

/-- Common ceilings across coins, with separate maxima for the three
fields required by the original receipt theorem. -/
def extraUnits := cs.sup fun c =>
  rounded (extraTags (family.selected c) (family.program c) (a c))

def boundaryUnits (bits : Nat) (fallback : Adapter.Reader) := cs.sup fun c =>
  rounded (boundaryTags (family.selected c) (family.program c) valid (a c) bits fallback)

def transferUnits (bits : Nat) (fallback : Adapter.Reader) := cs.sup fun c =>
  rounded (transferTags (family.selected c) (family.program c) (a c) bits fallback)

/-- The exact original wrong-return event. The R7 public comparison
is unchanged. All real delivery mismatches share the public allowance
with the three outside costs. -/
theorem receipt_140 [DecidableEq T] (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (live : cs.Nonempty) (result : C → Result) (e : Nat)
    (guest : ∀ c ∈ cs, guestLink (family.selected c) valid)
    (room : ∀ c ∈ cs,
      (residualTags (family.selected c) (family.program c) valid (join c) (a c)).card ≤
        (MeasuredBudget.remaining (a c).n - debit (a c).sheet) * 32768)
    (shared : extraUnits family cs a + boundaryUnits family valid cs a bits fallback +
      transferUnits family cs a bits fallback +
      ReleaseCertificate.cost (errors family obs cs result) cs.card ≤ MeasuredBudget.publicRoom) :
    0 < cs.card ∧ (cs.filter fun c => wrong (model valid)
      (observation (family.input (family.tag c)) (result c))).card * 2^140 ≤ cs.card := by
  refine BudgetProjection.receipt_140 family obs join valid width cs live result e
    (fallback := fallback) (r₁ := extraUnits family cs a)
    (r₂ := boundaryUnits family valid cs a bits fallback)
    (transport := transferUnits family cs a bits fallback) ?_ shared
  intro c hc
  exact evidence (family.selected c) (family.program c) valid (join c) (a c) width (guest c hc)
    (room c hc) (le_sup (f := fun k =>
      rounded (extraTags (family.selected k) (family.program k) (a k))) hc)
    (le_sup (f := fun k => rounded
      (boundaryTags (family.selected k) (family.program k) valid (a k) bits fallback)) hc)
    (le_sup (f := fun k => rounded
      (transferTags (family.selected k) (family.program k) (a k) bits fallback)) hc)

end Population

namespace Secondary
open FixedInputs (Selection)
open FixedInputs.Retry (first probes)
open Worker (encode)
open PublicMass.Serial (secondary)
open NativeSampler.DrawLayout (lookup)
attribute [local irreducible] Statement.hash Blake.hashes

/-- A concrete lookup cylinder on the R7 bounded retry caller. The
second challenge and all other answers are free. Its first two probes
and the subsequent full read refer to a single request. -/
def request : Request := (first,encode 0)

def lane : LookupLane :=
  ⟨(lookup (Statement.result secondary 0 0)).1,NativeSampler.DrawLayout.in_support _ 0⟩

def tag : Tag Request :=
  (request,.inr (⟨382661363,by unfold NativeSampler.limit; decide⟩,lane))

def window (h : Seen Request) : Prop :=
  ∃ later tail, h = later ++ (request,Visible.lookup (382661363,lane.val,tail)) :: probes

theorem physical (i : Selection W) :
    Chronology.seen BudgetProjection.secondary = fixed (FixedInputs.stopped i FixedInputs.Retry.program) ∧
    window (Chronology.seen BudgetProjection.secondary) := by
  refine ⟨BudgetProjection.secondary_stop i,?_⟩
  rw [BudgetProjection.secondary_stop i,FixedInputs.Retry.secondary_run]
  exact ⟨[],(lookup (Statement.result secondary 0 0)).2,rfl⟩

private def read (g : VectorTable Request) (j : Request) (k : Read) :=
  WorkView.reveal false k (g j).val

private theorem extends_log (g : VectorTable Request) (q : Nat) (h : Seen Request) :
    ∃ later, play FixedInputs.Retry.next (read g) q h = later ++ h := by
  induction q generalizing h with
  | zero => exact ⟨[],rfl⟩
  | succ q ih =>
    rw [play]
    cases step : FixedInputs.Retry.next h with
    | none => exact ⟨[],rfl⟩
    | some row =>
      obtain ⟨j,k⟩ := row
      obtain ⟨later,eq⟩ := ih ((j,read g j k)::h)
      exact ⟨later ++ [(j,read g j k)],by rw [List.append_assoc]; exact eq⟩

private theorem seen_lookup (g : VectorTable Request) (q : Nat) (h : Seen Request)
    (old : ∀ j a, (j,Visible.lookup a) ∈ h → (g j).val.1 = a) :
    ∀ j a, (j,Visible.lookup a) ∈ play FixedInputs.Retry.next (read g) q h → (g j).val.1 = a := by
  induction q generalizing h with
  | zero => exact old
  | succ q ih =>
    rw [play]
    cases step : FixedInputs.Retry.next h with
    | none => exact old
    | some row =>
      obtain ⟨k,d⟩ := row
      apply ih
      intro j a mem
      rcases List.mem_cons.mp mem with eq | prev
      · cases d <;> simp only [read,WorkView.reveal,Prod.mk.injEq,reduceCtorEq,
          and_false,Visible.lookup.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        rfl
      · exact old j a prev

theorem window_iff (i : Selection W) (g : VectorTable Request) :
    let s := FixedInputs.stopped i FixedInputs.Retry.program
    window (visible s (trace s g)) ↔ matchesTag g tag := by
  intro s
  have proj : visible s (trace s g) =
      play FixedInputs.Retry.next (read g) (2 * 2^64) [] :=
    WorkView.simulate (fun _ => false) FixedInputs.Retry.next (fun j => (g j).val)
      (read g) (fun _ _ => rfl) _ []
  rw [proj]
  constructor
  · rintro ⟨later,tail,eq⟩
    have mem : (request,Visible.lookup (382661363,lane.val,tail)) ∈
        play FixedInputs.Retry.next (read g) (2 * 2^64) [] :=
      eq.symm ▸ List.mem_append_right later List.mem_cons_self
    have same := seen_lookup g _ [] (by simp) _ _ mem
    exact Prod.ext (Fin.ext (congrArg Prod.fst same))
      (Subtype.ext (congrArg (fun x => x.2.1) same))
  · intro yes
    have pair : (lookupCell (g request)).2 =
        ((⟨382661363,by unfold NativeSampler.limit; decide⟩ : Fin NativeSampler.limit),lane) := yes
    have word : (g request).val.1.1 = 382661363 := congrArg Fin.val (congrArg Prod.fst pair)
    have raw : (g request).val.1.2.1 = lane.val := congrArg Subtype.val (congrArg Prod.snd pair)
    have start : FixedInputs.Retry.next [] = some (request,.probe) := by decide +kernel
    have verify : FixedInputs.Retry.next [(request,.word 382661363)] =
        some (request,.probe) := by decide +kernel
    have draw : FixedInputs.Retry.next probes = some (request,.full) := by decide +kernel
    have step {h : Seen Request} {m : Nat} {k : Read}
        (eq : FixedInputs.Retry.next h = some (request,k)) :
        play FixedInputs.Retry.next (read g) (m+1) h =
          play FixedInputs.Retry.next (read g) m ((request,read g request k)::h) := by
      rw [play,eq]
    have probe : read g request .probe = .word 382661363 := congrArg Visible.word word
    rw [show (2 * 2^64 : Nat) = (2 * 2^64 - 3) + 1 + 1 + 1 by decide,step start,probe,
      step verify,probe]
    change window (play FixedInputs.Retry.next (read g) _ probes)
    rw [step draw]
    obtain ⟨later,eq⟩ := extends_log g (2 * 2^64 - 3) ((request,read g request .full)::probes)
    refine ⟨later,(g request).val.1.2.2,?_⟩
    rw [eq,read,WorkView.reveal,← word,← raw]

private theorem exact_mass [Fintype J] (t : TreeReceipt.Full s plan f)
    (E : Log J → Prop) (u : Tag J) (eq : ∀ r, E (trace s r) ↔ matchesTag r u) :
    0 < t.tally E ∧ t.tally E * 2^224 = (tables J space).card ∧ TreeReceipt.fits t E 1 := by
  have mass : t.tally E * 2^224 = (tables J space).card := by
    rw [← Tree.observed_count]
    have same : ((tables J space).filter fun r => E (trace s r)) =
        (tables J space).filter (fun r => matchesTag r u) := filter_congr fun r _ => eq r
    rw [same]
    exact tag_count u
  have pos : 0 < (tables J space).card := card_pos.mpr ⟨f,mem_univ _⟩
  rw [← mass] at pos
  refine ⟨(Nat.pos_of_mul_pos_right pos),mass,?_⟩
  rw [TreeReceipt.fits,Nat.one_mul,← mass]
  exact Nat.mul_le_mul_left _ (by decide)

/-- Nonempty ideal control on the two-launch policy. This is the
price of a particular seven-word window. Release frequencies and
fixed-hash behavior require separate evidence. -/
theorem measured (i : Selection W) (g : VectorTable Request) :
    let s := FixedInputs.stopped i FixedInputs.Retry.program
    let t := (FixedInputs.Retry.ready i).tree g
    let E := fun log => window (visible s log)
    0 < t.tally E ∧ t.tally E * 2^224 = (tables Request space).card ∧ TreeReceipt.fits t E 1 :=
  exact_mass ((FixedInputs.Retry.ready i).tree g)
    (fun log => window (visible (FixedInputs.stopped i FixedInputs.Retry.program) log)) tag (window_iff i)

private theorem singleton_image [Fintype J] (t : TreeReceipt.Full s plan f)
    (E : Log J → Prop) (j : J) (u : Tag J) (pos : 0 < t.tally E)
    (eq : ∀ r, E (trace s r) → tagAt s r j = u) :
    tags s (fun _ => j) E = {u} := by
  rw [← Tree.observed_count] at pos
  obtain ⟨r,hr⟩ := card_pos.mp pos
  ext x
  rw [mem_singleton]
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact eq y (mem_filter.mp hy).2
  · rintro rfl
    exact mem_image.mpr ⟨r,hr,eq r (mem_filter.mp hr).2⟩

/-- The two probes and the full lookup yield exactly one tag under
the canonical projection. One unit is the smallest integer payment. -/
theorem projected (i : Selection W) (g : VectorTable Request) :
    let s := FixedInputs.stopped i FixedInputs.Retry.program
    let z := tags s (fun _ => request) (fun h => window (visible s h))
    z = {tag} ∧ rounded z = 1 := by
  intro s z
  have unique : z = {tag} := by
    refine singleton_image ((FixedInputs.Retry.ready i).tree g) (fun h => window (visible s h))
      request tag (measured i g).1 ?_
    intro r yes
    have eq := (window_iff i r).mp yes
    change (request,Sum.inr (lookupCell (r request)).2) = tag
    exact congrArg (fun a => (request,Sum.inr a)) eq
  refine ⟨unique,?_⟩
  rw [unique,rounded,card_singleton]

theorem recorded_limbs :
    lane.val = [359883470,779102628,4281266752,1799910185,3593984607,3256765839] := by
  decide +kernel

end Secondary

#print axioms Offers
#print axioms degreeSum
#print axioms zeros
#print axioms zero_count
#print axioms usedDegree
#print axioms trigger
#print axioms balance
#print axioms spending
#print axioms units
#print axioms price
#print axioms posted
#print axioms posted.mark
#print axioms per_key
#print axioms row_incidence
#print axioms reference
#print axioms find_reference
#print axioms stage_cases
#print axioms corrections
#print axioms correction_degree
#print axioms shift_cases
#print axioms atKey
#print axioms atKey_posted
#print axioms fixed_corrections
#print axioms layerLimit
#print axioms unifiedLimit
#print axioms generated
#print axioms Slot
#print axioms Sheet
#print axioms Sheet.cap
#print axioms Sheet.cost
#print axioms Sheet.paid
#print axioms slots_price
#print axioms cost_max
#print axioms debit
#print axioms cost_fits
#print axioms terminal_pair
#print axioms tariffs
#print axioms LookupLane
#print axioms OtherFields
#print axioms lookupCell
#print axioms Tag
#print axioms matchesTag
#print axioms tagAt
#print axioms covered
#print axioms logged
#print axioms logged_lookup
#print axioms tag_count
#print axioms tags_price
#print axioms tags
#print axioms tags_cover
#print axioms rounded
#print axioms rounded_iff
#print axioms log_price
#print axioms coordinates
#print axioms lines
#print axioms resetOffers
#print axioms reset_used
#print axioms localKey
#print axioms local_reset
#print axioms automatic
#print axioms automatic_price
#print axioms hole
#print axioms unique_hole
#print axioms source
#print axioms split_fault
#print axioms record
#print axioms residual_source
#print axioms gap
#print axioms gap_stage
#print axioms gap_shift
#print axioms groupedTags
#print axioms grouped_cover
#print axioms rest
#print axioms indexed
#print axioms chosenOutput
#print axioms fixed_public
#print axioms guestLink
#print axioms wireOK
#print axioms anchored
#print axioms clean
#print axioms transferred
#print axioms guest_gap
#print axioms boundaryCheck
#print axioms transportCheck
#print axioms estimates
#print axioms guest_necessary
#print axioms Assignment
#print axioms residualTags
#print axioms extraTags
#print axioms boundaryTags
#print axioms transferTags
#print axioms evidence
#print axioms extraUnits
#print axioms boundaryUnits
#print axioms transferUnits
#print axioms receipt_140
#print axioms Secondary.request
#print axioms Secondary.lane
#print axioms Secondary.tag
#print axioms Secondary.window
#print axioms Secondary.physical
#print axioms Secondary.window_iff
#print axioms Secondary.measured
#print axioms Secondary.projected
#print axioms Secondary.recorded_limbs

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.LocalPrices
end
