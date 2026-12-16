import JointPrice

/-!
SYSCOIN. Make the tagged calls and their answers explicit. The history
passed to the strategy is newest first. The issued list below records the
calls in order, retaining repetitions and any early stop.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Ledger.QueryOracle.Joint
open History
variable {K A : Type} (ask : Strategy K A) (f : K → A)

def issued : Nat → Past K A → List (K × A)
  | 0, _ => []
  | n+1, h => match ask h with
    | none => []
    | some i => (i,f i) :: issued n ((i,f i)::h)

theorem issuance_bound (q : Nat) (h : Past K A) : (issued ask f q h).length ≤ q := by
  induction q generalizing h with
  | zero => simp [issued]
  | succ n ih =>
    rw [issued]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

variable [DecidableEq K]
theorem issued_pair (q : Nat) (h : Past K A) (k : K) (a : A) :
    (k,a) ∈ issued ask f q h ↔ k ∈ seen ask f q h ∧ f k = a := by
  induction q generalizing h with
  | zero => simp [issued,seen]
  | succ n ih =>
    cases step : ask h with
    | none => simp [issued,seen,step]
    | some i =>
      by_cases same : k = i
      · subst k
        simp [issued,seen,step,ih,eq_comm]
      · simp [issued,seen,step,ih,same]

/-- A history ending just before a specified input can be used directly.
A key that is never queried picks the entire available transcript. -/
theorem earlier_pairs (k : K) (q : Nat) (h : Past K A) :
    before ask f k q h ⊆ h ++ issued ask f q h := by
  induction q generalizing h with
  | zero => simp [before,issued]
  | succ n ih =>
    cases step : ask h with
    | none => simp [before,issued,step]
    | some i =>
      by_cases same : i = k
      · simp [before,issued,step,same]
      · simp only [before,issued,step,same,↓reduceIte]
        intro e he
        have old := ih _ he
        simp only [List.mem_append,List.mem_cons] at old ⊢
        tauto

def Recorded (q : Nat) (past : Past K A) := past ⊆ issued ask f q []

theorem prefix_recorded (k : K) (q : Nat) :
    Recorded ask f q (before ask f k q []) := by
  simpa only [Recorded,List.nil_append] using earlier_pairs ask f k q []

theorem agrees {q : Nat} {past : Past K A} (ok : Recorded ask f q past) {k : K} {a : A}
    (read : (k,a) ∈ past) : k ∈ seen ask f q [] ∧ f k = a :=
  (issued_pair ask f q [] k a).mp (ok read)

#print axioms issuance_bound
#print axioms issued_pair
#print axioms earlier_pairs
#print axioms prefix_recorded
#print axioms agrees
end Ledger.QueryOracle.Joint
end
