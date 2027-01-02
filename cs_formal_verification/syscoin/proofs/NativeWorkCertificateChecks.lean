import NativeWorkCertified

/-!
Independent client of c194d3881d6ac221a2fbd18af0337508defb591e.
Two keys, one fresh lookup reply, and an optional reread of that key.
The second key is never observed. The caller stops on a failed work
word. Its adapter is inactive on both branches, so it cannot publish.
This tests the actual ideal vector-table types, with no native hash law.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.CertificateChecks
open QueryOracle FreshTrials WorkStops.CPU Finset WorkView
open NativeMemoryTrials (space)
open NativeChain NativeReceiptBudget NativeReceiptBudget.Machine Adapter
open RetainedEpilogue
open scoped Classical
attribute [local irreducible] draws space NativeSampler.limit Fintype.card

namespace Example

local notation "A" => Answer space
local notation "T" => Bool → A

def inactive : Input Unit where
  db := ⟨0,0,fun _ => 0,fun _ => [],fun _ => 0,fun _ _ => none⟩
  ctx := ⟨0,0,0,false⟩
  batch := ⟨0,0,0,0,0,0,0,0,0,0,0⟩
  wire := []
  projected := ⟨fun _ => ⟨blank,blank,NC1.start⟩,fun _ => False,fun _ => .absent⟩
  root := ()
  localCheck := fun _ _ _ _ => False

def seed : Bridge.Seed := fun _ => ⟨0,by unfold NativeSampler.limit; decide⟩

def nextRead : Caller Bool
  | [] => some (false,.probe)
  | _ :: _ :: _ => none
  | [(false,.word w)] => if w < 2^27 then some (false,.full) else none
  | _ => none

def demo : Scenario Bool Unit where
  req := fun i => (seed,⟨i.toNat, by cases i <;> unfold NativeSampler.limit <;> decide⟩)
  test := fun _ => .lookup .unified_reduced_machine [] (Nat.zero_le _)
  trace := fun _ => ⟨0,0,Nat.zero_le _,Nat.zero_le _⟩
  next := nextRead
  fuel := 3
  finish := fun _ => inactive
  executes := fun _ _ => False
  extra := fun _ => false

def plan : Plan Bool
  | [] => [.lookup]
  | _ => []

def word (a : A) := a.val.1.1
def first (a : A) : Log Bool := [(false,a.val)]
def twice (a : A) : Log Bool := (false,a.val) :: first a

theorem lookup_threshold (w : Nat) :
    w ≤ (NativeSampler.limit - 1) / 2^(table .ff09 .unified_reduced_machine).work ↔
      w < 2^27 :=
  NativeSampler.LookupWork.threshold (w := 5) (by decide) w

theorem request_injective : Function.Injective demo.req := by
  intro x y eq
  have h : x.toNat = y.toNat := congrArg (fun q : Request => q.2.val) eq
  cases x <;> cases y <;> first | rfl | contradiction

private theorem ask_one (a : A) :
    ask demo (first a) = if word a < 2^27 then some false else none := by
  change (if word a < 2^27 then some (false,Read.full) else none).map Prod.fst = _
  split <;> rfl

private theorem ask_two (a : A) : ask demo (twice a) = none := by
  rfl

theorem terminal (f : T) :
    Bridge.trace demo f = if word (f false) < 2^27 then twice (f false) else first (f false) := by
  change Procedure.terminal (ask demo) (fun i => (f i).val) 2 (first (f false)) = _
  rw [Procedure.terminal,ask_one]
  by_cases pass : word (f false) < 2^27
  · rw [ite_eq_left pass,ite_eq_left pass]
    change Procedure.terminal (ask demo) (fun i => (f i).val) 1 (twice (f false)) = _
    rw [Procedure.terminal,ask_two]
  · rw [ite_eq_right pass,ite_eq_right pass]

def header : Bridge.Header Bool := ⟨.lookup .unified_reduced_machine,0,fun _ => false⟩
def cursor : Bridge.Cursor Bool := ⟨header,some seed,[1],[]⟩

private theorem start (f : T) :
    Bridge.Prefix demo workers f plan (first (f false)) [cursor] := by
  apply Bridge.Prefix.reply (j := false) (h := []) (xs := []) .nil rfl
  apply Bridge.Batch.openJob (d := header) (seed := seed) (p := 1) (ss := []) rfl
  apply Bridge.Batch.use (pre := []) (post := []) (c := Bridge.Cursor.fresh header seed 1)
    (c' := cursor)
  exact Bridge.Step.probe (d := header) (seed := seed) (a := []) (b := []) (checks := [])
    (n := 0) rfl rfl ⟨rfl,rfl⟩

/-- Fuel is strictly larger than both terminal lengths. A second call
uses the existing cursor and consumes no new lookup start. -/
theorem stopped (f : T) :
    ask demo (Bridge.trace demo f) = none ∧ (Bridge.trace demo f).length < demo.fuel ∧
    ∃ xs, Bridge.Prefix demo workers f plan (Bridge.trace demo f) xs := by
  rw [terminal]
  split
  · next pass =>
    refine ⟨ask_two _, by change 2 < 3; decide, [{ cursor with checks := [0] }], ?_⟩
    apply Bridge.Prefix.reply (j := false) (start f) ((ask_one _).trans (ite_eq_left pass))
    exact Bridge.Batch.use (pre := []) (post := [])
      (Bridge.Step.recheck (c := cursor) (i := 0) (by decide +kernel))
  · next fail =>
    exact ⟨(ask_one _).trans (ite_eq_right fail), by change 1 < 3; decide, [cursor], start f⟩

def sample (w : NativeSampler.DrawLayout.Word) : A :=
  reply false (fun _ _ => w,seed,seed)

def win := sample ⟨0,by unfold NativeSampler.limit; decide⟩
def miss := sample ⟨2^27,by unfold NativeSampler.limit; decide⟩
def constTable (a : A) : T := fun _ => a

theorem two_branches :
    Bridge.trace demo (constTable win) = twice win ∧
    Bridge.trace demo (constTable miss) = first miss ∧ win ≠ miss := by
  have good : word win = 0 := rfl
  have bad : word miss = 2^27 := rfl
  have neq : win ≠ miss := by
    intro e
    have h := congrArg word e
    rw [good,bad] at h
    exact (by decide : (0:Nat) ≠ 2^27) h
  rw [terminal,terminal]
  simp only [constTable,good,bad,show (0:Nat) < 2^27 by decide,
    ite_true,lt_self_iff_false,ite_false,neq,ne_eq,not_false_eq_true,and_self]

-- Keep the cardinal arithmetic symbolic throughout. The native reply
-- space is finite but too large to enumerate by reduction.
private theorem one_free (n k : Nat) (single : k = 1) :
    n ^ (Fintype.card Bool - k) = n := by
  rw [Fintype.card_bool, single]
  exact pow_one n

/-- Both terminal lengths fix one key. The other answer is free. -/
theorem one_key (f : T) :
    Bridge.used demo f = {false} ∧ Bridge.weight demo f = Fintype.card A := by
  have used : Bridge.used demo f = {false} := by
    rw [Bridge.used,terminal]
    split <;> simp [first,twice]
  have card : (Bridge.used demo f).card = 1 := (congrArg Finset.card used).trans (card_singleton _)
  exact ⟨used, one_free (Fintype.card A) _ card⟩

private theorem same_trace (f g : T) :
    Bridge.trace demo f = Bridge.trace demo g ↔ f false = g false := by
  rw [Bridge.trace_iff demo g f,(one_key g).1]
  exact ⟨fun h => h false (mem_singleton_self _),fun h i hi => (mem_singleton.mp hi) ▸ h⟩

def reps : Finset T := univ.image constTable

private theorem cmem (a : A) : constTable a ∈ reps :=
  mem_image.mpr ⟨a,mem_univ _,rfl⟩

theorem distinct : Set.InjOn (Bridge.trace demo) ↑reps := by
  intro f hf g hg eq
  obtain ⟨a,_,rfl⟩ := mem_image.mp hf
  obtain ⟨b,_,rfl⟩ := mem_image.mp hg
  exact congrArg constTable ((same_trace _ _).mp eq)

private theorem square {X : Type} [Fintype X] [DecidableEq (Bool → X)]
    (diag : X → Bool → X) (inj : Function.Injective diag)
    (w : (Bool → X) → Nat) (value : ∀ f, w f = Fintype.card X) :
    (univ.image diag).card = Fintype.card X ∧
    (∑ f ∈ univ.image diag, w f) = Fintype.card X * Fintype.card X := by
  have size := (card_image_of_injective univ inj).trans card_univ
  refine ⟨size,?_⟩
  simp only [value,sum_const,smul_eq_mul,size]

private theorem two_columns {I M : Type} [Fintype I] (s : Finset M)
    (two : Fintype.card I = 2) :
    Fintype.card (Answer s) * Fintype.card (Answer s) = (tables I s).card := by
  simp only [tables,card_univ,Fintype.card_fun,two,pow_two]

/-- Independent sum using the cardinality of the image. Coverage is
then deduced by the public theorem, without assuming any missing runs. -/
theorem exact_sum :
    reps.card = Fintype.card A ∧
    (∑ f ∈ reps, Bridge.weight demo f) = (tables Bool space).card := by
  unfold reps
  have counts := square constTable (fun _ _ h => congrFun h false) (Bridge.weight demo)
    (fun f => (one_key f).2)
  exact ⟨counts.1,counts.2.trans (two_columns space Fintype.card_bool)⟩

theorem all_traces (g : T) : ∃ f ∈ reps, Bridge.trace demo g = Bridge.trace demo f :=
  (Bridge.full_iff demo reps distinct).mp exact_sum.2 g

theorem cover : Bridge.Cover demo reps workers plan where
  distinct := distinct
  full := exact_sum.2
  runs := fun f _ => ⟨(stopped f).1,(stopped f).2.2⟩

/-- Count an exact full transcript on either branch, including the early
stop. This event uses the ideal transcript, which contains more information
than the projection shown to the caller on a probe. -/
theorem transcript_mass (g : T) :
    TraceEvents.tally demo reps (fun h => h = Bridge.trace demo g) = Fintype.card A := by
  have count := TraceEvents.observed_count cover (fun h => h = Bridge.trace demo g)
  refine count.symm.trans (Eq.trans (congrArg Finset.card ?_)
    ((Bridge.fiber_size demo g).trans (one_key g).2))
  ext u
  simp only [Bridge.fiber,mem_filter]

/-- Dropping the representative of the failed probe omits a positive
fiber, even though that execution made no second call. -/
def missing := reps.erase (constTable miss)

private theorem erased_sum {X : Type} [DecidableEq X] (s : Finset X) (w : X → Nat)
    (x : X) (left : Finset X) (removed : left = s.erase x)
    (a n : Nat) (mem : x ∈ s) (wt : w x = a) (total : ∑ z ∈ s, w z = n)
    (pos : 0 < a) :
    (∑ z ∈ left, w z) + a = n ∧ (∑ z ∈ left, w z) < n := by
  subst left
  have gap := sum_erase_add s w mem
  rw [wt,total] at gap
  exact ⟨gap,(Nat.lt_add_of_pos_right pos).trans_eq gap⟩

theorem omitted :
    (∑ f ∈ missing, Bridge.weight demo f) + Fintype.card A = (tables Bool space).card ∧
    (∑ f ∈ missing, Bridge.weight demo f) < (tables Bool space).card ∧
    (¬ ∃ f ∈ missing, Bridge.trace demo (constTable miss) = Bridge.trace demo f) ∧
    ¬ Bridge.Cover demo missing workers plan := by
  have loss := erased_sum reps (Bridge.weight demo) (constTable miss) missing rfl (Fintype.card A)
    (tables Bool space).card (cmem miss) (one_key _).2 exact_sum.2 (Fintype.card_pos_iff.mpr ⟨win⟩)
  refine ⟨loss.1,loss.2,?_,fun cert => loss.2.ne cert.full⟩
  rintro ⟨f,hf,same⟩
  obtain ⟨ne,mem⟩ := mem_erase.mp hf
  exact ne (distinct mem (cmem miss) same.symm)

/-- A different table with the winning trace. Finset removes identical
tables automatically. Here only the unused key differs. -/
def aliasTable : T := fun b => if b then miss else win
def duplicated := insert aliasTable missing

private theorem restored_sum {X : Type} [DecidableEq X] (s : Finset X) (w : X → Nat)
    (x : X) (result : Finset X) (added : result = insert x s)
    (a n : Nat) (fresh : x ∉ s) (wt : w x = a) (gap : (∑ z ∈ s, w z) + a = n) :
    (∑ z ∈ result, w z) = n := by
  rw [added,sum_insert fresh,wt,Nat.add_comm,gap]

/-- Substituting the duplicate restores the numerical sum, while the
failed trace remains missing. Both fields of Cover matter. -/
theorem duplicate :
    (∑ f ∈ duplicated, Bridge.weight demo f) = (tables Bool space).card ∧
    ¬ Set.InjOn (Bridge.trace demo) ↑duplicated ∧
    (¬ ∃ f ∈ duplicated, Bridge.trace demo (constTable miss) = Bridge.trace demo f) ∧
    ¬ Bridge.Cover demo duplicated workers plan := by
  have ne := two_branches.2.2
  have fresh : aliasTable ∉ missing := by
    intro h
    obtain ⟨a,_,eq⟩ := mem_image.mp (mem_erase.mp h).2
    exact ne ((congrFun eq false).symm.trans (congrFun eq true))
  have keep : constTable win ∈ missing :=
    mem_erase.mpr ⟨fun h => ne (congrFun h false),cmem win⟩
  have collision : ¬ Set.InjOn (Bridge.trace demo) ↑duplicated := by
    intro inj
    have eq : constTable win = aliasTable :=
      inj (mem_insert_of_mem keep) (mem_insert_self _ _) ((same_trace _ _).mpr rfl)
    exact ne (congrFun eq true)
  refine ⟨?_,collision,?_,fun cert => collision cert.distinct⟩
  · exact restored_sum missing (Bridge.weight demo) aliasTable duplicated rfl (Fintype.card A)
      (tables Bool space).card fresh (one_key _).2 omitted.1
  · rintro ⟨f,hf,eq⟩
    rcases mem_insert.mp hf with rfl | old
    · exact ne ((same_trace _ _).mp eq).symm
    · exact omitted.2.2.1 ⟨f,old,eq⟩

/-- The example has no accepted local event, even on completions whose
unread key differs from the representative. -/
theorem no_accept (v : Release) : ¬ accepted v (trial v inactive) := by
  intro a
  have key0 (q : Boundary.Hash) : Machine.index inactive q = V33.NativeRoute.zero := by
    unfold Machine.index
    exact ite_eq_right (fun h => Bool.false_ne_true h.1)
  exact a.1.1 (a.1.2.symm.trans
    (key0 (v.carrierHash (Boundary.payload v.id (trial v inactive).claim))))

theorem no_hit (v : Release) (key : Boundary.Hash) : ¬ hit v key inactive := by
  intro h
  obtain ⟨_,_,_,on,_,_⟩ := V33.NativeRoute.verify_shape h
  exact Bool.false_ne_true on

def emptySchedule : TraceEvents.Schedule Bool Empty 0 :=
  ⟨fun _ _ _ => none, ∅, Empty.elim, fun i => Empty.elim i⟩

private theorem empty_count {X : Type} (s : Finset X) (P : X → Prop) (h : ∀ x, ¬ P x) :
    (s.filter P).card ≤ 0 := by
  apply Nat.le_of_eq
  rw [card_eq_zero,filter_eq_empty_iff]
  exact fun {_} _ => h _

private theorem zero_fits {X : Type} (s : Finset X) (room n : Nat) :
    (∑ _x ∈ s, (0 : Nat)) * 2^209 ≤ room * n := by
  simp

private theorem rows_for (v : Release) (rs : Finset T) :
    TraceEvents.Rows demo v rs emptySchedule (fun _ => 0) where
  slots := by decide
  paired := by change (∅ : Finset Empty).card ≤ 0; simp
  sizes := fun i => Empty.elim i
  residual := fun f _ =>
    empty_count (Bridge.fiber demo f)
      (LocalComposition.residual demo v (TraceEvents.frames demo emptySchedule)
        emptySchedule.ids (TraceEvents.shifts emptySchedule))
      (fun _ h => no_accept v h.1.1.2.2.1)
  fits := zero_fits rs (TraceEvents.room emptySchedule) (tables Bool space).card

theorem zero_residual (v : Release) :
    TraceEvents.Rows demo v reps emptySchedule (fun _ => 0) :=
  rows_for v reps

private theorem cost_zero (n total : Nat) (empty : n = 0) : n * 2^209 ≤ 0 * total := by
  rw [empty,zero_mul,zero_mul]

private theorem price_zero (rs : Finset T) (P : Log Bool → Prop) (h : ∀ x, ¬ P x) :
    TraceEvents.Priced demo rs P 0 := by
  have none : TraceEvents.tally demo rs P = 0 :=
    sum_eq_zero (fun f _ => ite_eq_right (h _))
  exact cost_zero _ (tables Bool space).card none

variable {U B : Type} (it : Counted.Iterations U B) (v : Release)
  (key : Boundary.Hash) (bits : Nat) (fallback : Adapter.Reader)

theorem no_charges : TraceEvents.Charges it demo v key bits fallback reps 0 0 0 := by
  constructor
  · apply price_zero reps
    intro h
    exact Bool.false_ne_true
  · apply price_zero reps
    intro h bad
    exact no_accept v bad.2.1
  · apply price_zero reps
    intro h bad
    exact no_hit v key bad.1

theorem inactive_ideal : Integrated.Ideal it demo v key bits fallback 0 0 0 :=
  TraceEvents.ideal cover (zero_residual v) (no_charges it v key bits fallback)

theorem inactive_audited : Certificates.Audited it demo plan v key bits fallback 0 0 0 :=
  ⟨reps, Empty, 0, emptySchedule, fun _ => 0, cover, zero_residual v, no_charges it v key bits fallback⟩

#print axioms lookup_threshold
#print axioms request_injective
#print axioms terminal
#print axioms stopped
#print axioms two_branches
#print axioms one_key
#print axioms distinct
#print axioms exact_sum
#print axioms all_traces
#print axioms cover
#print axioms transcript_mass
#print axioms omitted
#print axioms duplicate
#print axioms no_accept
#print axioms no_hit
#print axioms zero_residual
#print axioms no_charges
#print axioms inactive_ideal
#print axioms inactive_audited
end Example

/-- E counts exceptional returns. Rejected samples stay in N. All charges
are in units of 2^-209 after applying the public comparison rounding. -/
def Fits (N E spent : Nat) : Prop :=
  E * 2^209 + spent * N ≤ 30084127145704030207 * N

/-- Keep the spending test even if the truncated allowance for E is zero. -/
theorem exception_limit (N E spent : Nat) (live : 0 < N) :
    Fits N E spent ↔ spent ≤ 30084127145704030207 ∧
      E ≤ (30084127145704030207 - spent) * N / 2^209 := by
  unfold Fits
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209),Nat.sub_mul]
  constructor
  · intro h
    exact ⟨Nat.le_of_mul_le_mul_right ((Nat.le_add_left _ _).trans h) live,
      Nat.le_sub_of_add_le h⟩
  · rintro ⟨le,b⟩
    exact (Nat.add_le_add_right b _).trans_eq (Nat.sub_add_cancel (Nat.mul_le_mul_right N le))

theorem first_exception (N : Nat) :
    Fits N 1 0 ↔ 27348384570901232049919173106260837228491852 ≤ N := by
  unfold Fits
  rw [one_mul,zero_mul,Nat.add_zero]
  constructor
  · intro fit
    by_contra small
    have below : N ≤ 27348384570901232049919173106260837228491851 :=
      Nat.le_of_lt_succ (Nat.lt_of_not_ge small)
    exact (by decide +kernel :
      ¬ (2:Nat)^209 ≤ 30084127145704030207 * 27348384570901232049919173106260837228491851)
      (fit.trans (Nat.mul_le_mul_left _ below))
  · intro enough
    exact (by decide +kernel :
      (2:Nat)^209 ≤ 30084127145704030207 * 27348384570901232049919173106260837228491852).trans
      (Nat.mul_le_mul_left _ enough)

theorem exception_edges :
    Fits (2^144) 0 30084127145704030207 ∧
    ¬ Fits (2^144) 0 30084127145704030208 ∧
    ¬ Fits (2^144) 1 0 ∧
    Fits (2^145) 1 11637383071994478591 ∧
    ¬ Fits (2^145) 1 11637383071994478592 ∧
    ¬ Fits (2^145) 2 0 := by
  unfold Fits
  decide +kernel

/-- On small ensembles the exception predicate may still hold on no-output
coins. Their mass stays in the denominator. -/
theorem small_returns {C : Type} (coins : Finset C) (impl : C → Outcome)
    (exception : C → Prop) (spent : Nat) (live : coins.Nonempty) (small : coins.card ≤ 2^144) :
    Fits coins.card (coins.filter fun c => (impl c).result ≠ none ∧ exception c).card spent ↔
      (∀ c ∈ coins, exception c → (impl c).result = none) ∧ spent ≤ 30084127145704030207 := by
  unfold Fits
  rw [Certificates.small_ensemble _ _ _ (card_pos.mpr live) small,card_eq_zero,filter_eq_empty_iff]
  apply and_congr_left'
  constructor
  · intro h c hc ex
    by_contra ret
    exact h hc ⟨ret,ex⟩
  · intro h c hc event
    exact event.1 (h c hc event.2)

open GuestInput
open Integrated (quota)
variable {J K C L U B : Type} [Fintype J] {it : Counted.Iterations U B}
  {v : Release} {key : Boundary.Hash} {bits r₁ r₂ d pub : Nat}
  {fallback : Adapter.Reader} [DecidableEq J]

/-- The only replaced premise is the single joint inequality, derived
from its exact integer allowance. The same external coins and public
classes are used for the audit, comparison, returns and conclusion. -/
theorem receipt_by_count (dep : ReturnBridge.Deployment v key bits it)
    (coins : Finset C) (live : coins.Nonempty) (game : C → Scenario J K)
    (plans : C → Plan J) (logs : C → List (Chronology.Record J)) (impl : C → Outcome)
    (exception : C → Prop) (e : Nat) (tag : C → L) (input : L → Data)
    (unique : ∀ c ∈ coins, Function.Injective (game c).req)
    (ideal : ∀ c ∈ coins, Certificates.Audited it (gatedGame game tag input quota plans c)
      (plans c) v key bits fallback r₁ r₂ d)
    (switch : Certificates.Switch coins e v key game plans tag pub)
    (returns : ∀ c ∈ coins, ¬ exception c → ∀ id claim, (impl c).result = some (id,claim) →
      Certificates.Returned it (game c) (plans c) v key bits fallback
        (input (tag c)) (logs c) (impl c) id claim)
    (spent : r₁ + r₂ + d + units pub ≤ 30084127145704030207)
    (count : (coins.filter fun c => (impl c).result ≠ none ∧ exception c).card ≤
      (30084127145704030207 - (r₁ + r₂ + d + units pub)) * coins.card / 2^209) :
    0 < coins.card ∧ (coins.filter fun c => wrong v (impl c)).card * 2^140 ≤ coins.card :=
  Certificates.receipt_140 dep coins live game plans logs impl exception e tag input
    unique ideal switch returns ((exception_limit _ _ _ (card_pos.mpr live)).mpr ⟨spent,count⟩)

#print axioms exception_limit
#print axioms first_exception
#print axioms exception_edges
#print axioms small_returns
#print axioms receipt_by_count
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.CertificateChecks
end
