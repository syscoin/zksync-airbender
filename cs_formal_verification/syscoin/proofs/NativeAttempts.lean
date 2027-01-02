import NativeChain
import FreshTrials
import LookupPoles

/-!
Native FF09 on an ideal fresh tape, with heterogeneous lookup layouts and
shared memory. Each native component funds one layout-specific lookup trial.
Each native program funds one memory trial. All additional fresh trials,
including failed work candidates, consume a separate counter on each history.
The counters are external resources. NC1 only bounds the initial schedule.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAttempts
open NativeSampler NativeChain FreshTrials
open Syscoin.BabyBear6.E39610A6 Syscoin.BabyBear6.E39610A6.Native
open scoped Classical
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] draws hits

inductive Slot where
  | lookup (k : Kind)
  | memory

def fee : Slot → Nat
  | .lookup k => LookupWork.charge k
  | .memory => program

def unpaid : Option Slot → Nat
  | none => 0
  | some s => fee s

variable {M : Type} {space : Finset M}

/-- The signed tuple list is fixed before the next draw. Its size is
checked against the layout. The memory event still needs a degree bound. -/
inductive Action (space : Finset M) where
  | idle
  | lookup (k : Kind) (xs : List (L × LookupWork.Tuple k))
      (size : xs.length ≤ (lookupLayout k).fractions)
  | memory (event : Finset M)
      (small : event.card * 2^192 ≤ 729 * SharedCharge.degree * space.card)

def Action.choice : Action space → Choice space
  | .idle => .idle
  | .lookup k xs size => .lookup k (LookupWork.exceptions xs) (LookupWork.layout_exceptions size)
  | .memory e h => .memory e h

def Action.slot : Action space → Option Slot
  | .idle => none
  | .lookup k _ _ => some (.lookup k)
  | .memory _ _ => some .memory

theorem Action.fee_eq (a : Action space) : price a.choice = unpaid a.slot := by
  cases a <;> rfl

def slots (ks : List Kind) (programs : Nat) :=
  ks.map Slot.lookup ++ List.replicate programs Slot.memory

def feeTotal (ss : List Slot) := (ss.map fee).sum

def other (k : Kind) :=
  whir (table .ff09 k).floors + 729 * (table .ff09 k).layer * 2^17

/-- Keep the WHIR and layer charge paired with the same layout. -/
theorem exact_split (ks : List Kind) (p : Nat) :
    (ks.map other).sum + feeTotal (slots ks p) = charge .ff09 ks p := by
  induction ks with
  | nil =>
    simp only [slots,List.map_nil,List.nil_append,feeTotal,charge,List.sum_nil,Nat.zero_add]
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [List.replicate_succ,List.map_cons,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]
      rfl
  | cons k ks ih =>
    change other k + (ks.map other).sum + (LookupWork.charge k + feeTotal (slots ks p)) =
      cost .ff09 k + (ks.map (cost .ff09)).sum + p * program
    have h : cost .ff09 k = other k + LookupWork.charge k := LookupWork.charged_once k
    unfold charge at ih
    omega

def extraCost (l m : Nat) := l * FreshTrials.peak + m * program
def credit (ss : List Slot) (l m : Nat) := feeTotal ss + extraCost l m

/-- Consume one matching occurrence in arbitrary order or debit an extra
attempt. Repeated occurrences stay distinct even when their kinds coincide. -/
inductive Debit : Option Slot → List Slot → Nat → Nat → List Slot → Nat → Nat → Prop where
  | idle (ss l m) : Debit none ss l m ss l m
  | use (a b s l m) : Debit (some s) (a ++ s :: b) l m (a ++ b) l m
  | retryLookup (ss k l m) : Debit (some (.lookup k)) ss (l+1) m ss l m
  | retryMemory (ss l m) : Debit (some .memory) ss l (m+1) ss l m

theorem debit_le {tag : Option Slot} {ss tt : List Slot} {l m j k : Nat}
    (h : Debit tag ss l m tt j k) :
    unpaid tag + credit tt j k ≤ credit ss l m := by
  cases h with
  | idle => simp [unpaid]
  | use =>
    simp only [unpaid,credit,feeTotal,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  | retryLookup ss kind l m =>
    have peak : LookupWork.charge kind ≤ FreshTrials.peak := by cases kind <;> decide +kernel
    simp only [unpaid,fee,credit,extraCost,Nat.succ_mul]
    omega
  | retryMemory =>
    simp only [unpaid,fee,credit,extraCost,Nat.succ_mul]
    omega

abbrev Plan (space : Finset M) := List (Reply M) → Action space

/-- A deposit is consumed before seeing the reply, including replies
failing the nonce check. Only suffixes after an exceptional draw are free.
Idle steps pad shorter executions. -/
def Covered (plan : Plan space) :
    Nat → List (Reply M) → List Slot → Nat → Nat → Prop
  | 0, _, _, _, _ => True
  | n+1, past, ss, l, m =>
      ∃ tt j k, Debit (plan past).slot ss l m tt j k ∧
        ∀ x ∈ draws space, x ∉ hits (plan past).choice →
          Covered plan n (x :: past) tt j k

theorem covered_fits (plan : Plan space) {q l m b : Nat} {past : List (Reply M)}
    {ss : List Slot} (covered : Covered plan q past ss l m) (room : credit ss l m ≤ b) :
    Fits (fun h => (plan h).choice) q past b := by
  induction q generalizing l m b past ss with
  | zero => trivial
  | succ n ih =>
    obtain ⟨tt,j,k,pay,next⟩ := covered
    have h := (debit_le pay).trans room
    rw [← Action.fee_eq] at h
    rw [FreshTrials.Fits]
    have budget : credit tt j k ≤ b - price (plan past).choice := by omega
    exact ⟨(Nat.le_add_right _ _).trans h,fun x hx missed => ih (next x hx missed) budget⟩

def exceptions (plan : Plan space) (q : Nat) :=
  affected (draws space) (fun h => hits (plan h).choice) q []

/-- The cap of 4,095 components and 10 programs comes from an actual
projected native trace. The extra-attempt counters do not come from that cap. -/
theorem schedule_price {c : Checks} {s : Stage} {ls : List Layer}
    {out : Receipt} {seen : List Image} (trace : Accepted c s ls out seen)
    (plan : Plan space) {q l m : Nat}
    (covered : Covered plan q [] (slots (components ls) ls.length) l m) :
    exceptions plan q * 2^209 + ((components ls).map other).sum * (draws space).card ^ q ≤
      (subtotal + extraCost l m) * (draws space).card ^ q := by
  have price := path_budget (fun h => (plan h).choice) q [] _
    (covered_fits plan covered (Nat.le_refl _))
  have base := metered_run trace.run (coverage ls)
  simp only [counts,List.length_map] at base
  apply (Nat.add_le_add_right price _).trans
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have eq := exact_split (components ls) ls.length
  unfold credit
  omega

/-- A finite sample covers a whole adaptive interaction. The projection of
false acceptance into these three classes is an input. GKR + WHIR are paid
separately. The last class must cover every remaining source of error. -/
theorem native_140 {c : Checks} {s : Stage} {ls : List Layer}
    {out : Receipt} {seen : List Image} (trace : Accepted c s ls out seen)
    (plan : Plan space) {q l m failed algebra residual r : Nat}
    (nonempty : (draws space).Nonempty)
    (covered : Covered plan q [] (slots (components ls) ls.length) l m)
    (split : failed ≤ exceptions plan q + algebra + residual)
    (whirAndGkr : algebra * 2^209 ≤ ((components ls).map other).sum * (draws space).card ^ q)
    (outside : residual * 2^209 ≤ r * (draws space).card ^ q)
    (room : extraCost l m + r ≤ remaining) :
    0 < (draws space).card ^ q ∧ failed * 2^140 ≤ (draws space).card ^ q := by
  have price := schedule_price trace plan covered
  have ht : subtotal + extraCost l m + r ≤ target := by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left room _) (Nat.le_of_eq comparison.2.2.2)
  have h := Nat.mul_le_mul_right (2^209) split
  rw [Nat.add_mul,Nat.add_mul] at h
  have h1 := h.trans (Nat.add_le_add
    ((Nat.add_le_add_left whirAndGkr _).trans price) outside)
  rw [← Nat.add_mul] at h1
  have h2 := h1.trans (Nat.mul_le_mul_right _ ht)
  change failed * 2^209 ≤ 2^69 * (draws space).card ^ q at h2
  rw [show 209 = 140 + 69 by rfl,Nat.pow_add,← Nat.mul_assoc,
    Nat.mul_comm (2^69)] at h2
  exact ⟨Nat.pow_pos (Finset.card_pos.mpr nonempty),Nat.le_of_mul_le_mul_right h2 (by decide)⟩

/-- Integer examples at the maximum native subtotal. These are allowance
calculations, with no claim about actual query frequencies. -/
theorem residual_examples :
    extraCost 4095 10 + 39857904150574835852 = remaining ∧
    extraCost 5662 0 ≤ remaining ∧ remaining < extraCost 5663 0 ∧
    extraCost 0 179497 ≤ remaining ∧ remaining < extraCost 0 179498 := by decide +kernel

/-- Enumerate the uniform finite tapes. The most recent reply is first. -/
def count (D : Finset (Reply M)) (event : List (Reply M) → Bool) :
    Nat → List (Reply M) → Nat
  | 0, h => if event h then 1 else 0
  | n+1, h => ∑ x ∈ D, count D event n (x :: h)

theorem count_le (D : Finset (Reply M)) (event : List (Reply M) → Bool)
    (n : Nat) (h : List (Reply M)) : count D event n h ≤ D.card ^ n := by
  induction n generalizing h with
  | zero => simp [count]; split <;> decide
  | succ n ih =>
    rw [count]
    apply (Finset.sum_le_sum (s := D) (fun x _ => ih (x :: h))).trans
    rw [Finset.sum_const,smul_eq_mul,pow_succ,Nat.mul_comm]

/-- Pointwise reduction on every clean prefix. The terminal predicates can
depend on the entire tape. In particular a clean tape cannot be accepted
falsely unless its algebra or residual predicate fires. -/
def Classified (plan : Plan space) (bad alg rest : List (Reply M) → Bool) :
    Nat → List (Reply M) → Prop
  | 0, h => bad h = true → alg h = true ∨ rest h = true
  | n+1, h => ∀ x ∈ draws space, x ∉ hits (plan h).choice →
      Classified plan bad alg rest n (x :: h)

theorem partition (plan : Plan space) (bad alg rest : List (Reply M) → Bool)
    (n : Nat) (h : List (Reply M)) (clean : Classified plan bad alg rest n h) :
    count (draws space) bad n h ≤
      affected (draws space) (fun z => hits (plan z).choice) n h +
      count (draws space) alg n h + count (draws space) rest n h := by
  induction n generalizing h with
  | zero =>
    simp only [Classified] at clean
    simp only [count,affected]
    cases h₁ : bad h <;> cases h₂ : alg h <;> cases h₃ : rest h <;> simp_all
  | succ n ih =>
    rw [count,affected,count,count,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    rw [Classified] at clean
    by_cases hit : x ∈ hits (plan h).choice
    · rw [ite_eq_left hit]
      exact (count_le _ _ n (x :: h)).trans (by omega)
    · rw [ite_eq_right hit]
      exact ih (x :: h) (clean x hx hit)

/-- Finite classical result. The same plan chooses from all sixteen families
and pays for every examined trial. A projected native trace only fixes the
initial slots. Proving the classification and bounding all uncovered events
for an actual transcript still requires a separate reduction. -/
theorem classified_140 {c : Checks} {s : Stage} {ls : List Layer}
    {out : Receipt} {seen : List Image} (trace : Accepted c s ls out seen)
    (plan : Plan space) (bad alg rest : List (Reply M) → Bool) {q l m r : Nat}
    (nonempty : (draws space).Nonempty)
    (covered : Covered plan q [] (slots (components ls) ls.length) l m)
    (clean : Classified plan bad alg rest q [])
    (whirAndGkr : count (draws space) alg q [] * 2^209 ≤
      ((components ls).map other).sum * (draws space).card ^ q)
    (outside : count (draws space) rest q [] * 2^209 ≤ r * (draws space).card ^ q)
    (room : extraCost l m + r ≤ remaining) :
    0 < (draws space).card ^ q ∧
    count (draws space) bad q [] * 2^140 ≤ (draws space).card ^ q :=
  native_140 trace plan nonempty covered (partition plan bad alg rest q [] clean)
    whirAndGkr outside room

end Ledger.NativeAttempts
end

#print axioms Ledger.NativeAttempts.Action.fee_eq
#print axioms Ledger.NativeAttempts.exact_split
#print axioms Ledger.NativeAttempts.debit_le
#print axioms Ledger.NativeAttempts.covered_fits
#print axioms Ledger.NativeAttempts.schedule_price
#print axioms Ledger.NativeAttempts.native_140
#print axioms Ledger.NativeAttempts.residual_examples
#print axioms Ledger.NativeAttempts.count_le
#print axioms Ledger.NativeAttempts.partition
#print axioms Ledger.NativeAttempts.classified_140
