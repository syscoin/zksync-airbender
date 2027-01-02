import NativeReceiptBudget

/-!
An exact count of the local obligation at the selected NC4 receipt.
Each of the first ten checks concerns the occurrence reached at that
depth, if any. Check ten concerns application validity. A certificate
may use private finite coins, but receives credit only on the original
tape and after all earlier checks. No change of tape distribution.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeReceiptBudget.OpeningMass
open NativeChain NativeAttempts FreshTrials
open scoped Classical

variable {K M : Type} {space : Finset M}

theorem pathFacts {c : Checks} {p : Projection K} {root node : K} {d : Nat}
    (walk : Below c p root d node) :
    (p.receipt root).statement = (p.receipt node).statement ∧ p.admitted node := by
  induction walk with
  | top a => exact ⟨rfl, a⟩
  | step _ _ link inner ih => exact ⟨ih.1.trans link.carried, inner⟩

/-- After the application opens, later opening checks are vacuous.
The application decision itself is checked separately. -/
def obligation (v : Release) (t : Trial K) (d : Nat) : Prop :=
  if d < 10 then
    ∀ x, Below (checks v t) t.projected t.root d x →
      Opens (checks v t) t.projected x
  else v.valid t.claim

theorem ten (v : Release) (t : Trial K) :
    (∀ d, d < 10 → obligation v t d) ↔
      ¬ Missing (checks v t) t.projected t.root := by
  constructor
  · intro allOpen
    rintro ⟨d, x, path, lt, _, _, _, no⟩
    have atD := allOpen d lt
    rw [obligation, ite_eq_left lt] at atD
    exact no (atD x path)
  · intro no d lt
    rw [obligation, ite_eq_left lt]
    intro x path
    obtain ⟨same, adm⟩ := pathFacts path
    exact Classical.byContradiction fun missing =>
      no ⟨d, x, path, lt, path.current, same, adm, missing⟩

theorem eleven (v : Release) (t : Trial K)
    (ok : accepted v t) (bound : ¬ boundaryFault v t) :
    (∀ d, d < 11 → obligation v t d) ↔ ¬ localFault v t := by
  constructor
  · intro allOk fault
    have valid := allOk 10 (by decide)
    rw [obligation, ite_eq_right (Nat.lt_irrefl 10)] at valid
    rcases fault with miss | ⟨_, wrong⟩
    · exact (ten v t).mp (fun d h => allOk d (by omega)) miss
    · exact wrong valid
  · intro no d _
    have opened : ¬ Missing (checks v t) t.projected t.root := fun m => no (.inl m)
    by_cases before : d < 10
    · exact (ten v t).mpr opened d before
    rw [obligation, ite_eq_right before]
    have base := (recover v t ok bound opened).2.2.1
    exact Classical.byContradiction fun wrong => no (.inr ⟨base, wrong⟩)

abbrev History (M : Type) := List (Reply M)

variable (v : Release) (o : Observe K M) (extra : History M → Bool) (plan : Plan space)

/-- The guard in the original algebra event is kept even on a short path. -/
def through (d : Nat) (h : History M) : Prop :=
  clean plan h ∧ residual v o extra h = false ∧ accepted v (o h) ∧
    ∀ j, j < d → obligation v (o h) j

theorem endpoints (h : History M) :
    (through v o extra plan 11 h → through v o extra plan 0 h) ∧
    (algebra v o extra plan h = true ↔
      through v o extra plan 0 h ∧ ¬ through v o extra plan 11 h) := by
  have zero : ∀ j : Nat, j < 0 → obligation v (o h) j :=
    fun j lt => (Nat.not_lt_zero j lt).elim
  refine ⟨fun a => ⟨a.1, a.2.1, a.2.2.1, zero⟩, ?_⟩
  have gate : residual v o extra h = false → accepted v (o h) →
      ¬ boundaryFault v (o h) := by
    intro clear ok fault
    have pos : residual v o extra h = true :=
      decide_eq_true (Or.inr ⟨ok, fault⟩ : extra h = true ∨
        (accepted v (o h) ∧ boundaryFault v (o h)))
    rw [clear] at pos
    contradiction
  constructor
  · intro fired
    obtain ⟨good, clear, ok, fault⟩ := of_decide_eq_true fired
    refine ⟨⟨good, clear, ok, zero⟩, fun last => ?_⟩
    exact (eleven v (o h) ok (gate clear ok)).mp last.2.2.2 fault
  · rintro ⟨⟨good, clear, ok, _⟩, failed⟩
    apply decide_eq_true
    refine ⟨good, clear, ok, ?_⟩
    exact Classical.byContradiction fun no => failed
      ⟨good, clear, ok, (eleven v (o h) ok (gate clear ok)).mpr no⟩

/-- This identity holds even for a fixed suffix of the reverse history. -/
theorem partitionCount (D : Finset (Reply M)) (q : Nat) (h : History M) :
    count D (fun t => decide (through v o extra plan 0 t)) q h =
      count D (algebra v o extra plan) q h +
      count D (fun t => decide (through v o extra plan 11 t)) q h := by
  induction q generalizing h with
  | zero =>
    obtain ⟨incl, eq⟩ := endpoints v o extra plan h
    rw [count, count, count]
    by_cases a : through v o extra plan 11 h
    · have no : algebra v o extra plan h ≠ true := fun fired => (eq.mp fired).2 a
      rw [ite_eq_left (decide_eq_true (incl a)), ite_eq_right no, ite_eq_left (decide_eq_true a)]
    · have na : decide (through v o extra plan 11 h) ≠ true :=
        fun ok => a (of_decide_eq_true ok)
      rw [ite_eq_right na]
      by_cases b : through v o extra plan 0 h
      · rw [ite_eq_left (decide_eq_true b), ite_eq_left (eq.mpr ⟨b, a⟩)]
      · have nb : decide (through v o extra plan 0 h) ≠ true :=
          fun ok => b (of_decide_eq_true ok)
        have no : algebra v o extra plan h ≠ true := fun fired => b (eq.mp fired).1
        rw [ite_eq_right nb, ite_eq_right no]
  | succ q ih =>
    rw [count, count, count, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => ih (x :: h)

def volume (q d : Nat) :=
  count (draws space) (fun h => decide (through v o extra plan d h)) q []

theorem telescope (f : Nat → Nat) (k : Nat) :
    (∑ i ∈ Finset.range k, f i) + f k =
      (∑ i ∈ Finset.range k, f (i+1)) + f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    rw [ih, Nat.add_assoc, Nat.add_comm (f 0), ← Nat.add_assoc]

/-- The ten openings and the validity decision spend one total local
allowance. Every local fault in the guard contributes exactly once. -/
theorem exactMass (q : Nat) :
    (∑ i ∈ Finset.range 11, volume v o extra plan q i) =
      (∑ i ∈ Finset.range 11, volume v o extra plan q (i+1)) +
        count (draws space) (algebra v o extra plan) q [] := by
  have eq := telescope (volume v o extra plan q) 11
  have ends : volume v o extra plan q 0 =
      count (draws space) (algebra v o extra plan) q [] +
        volume v o extra plan q 11 :=
    partitionCount v o extra plan (draws space) q []
  rw [ends, ← Nat.add_assoc] at eq
  exact Nat.add_right_cancel eq

theorem countMono (D : Finset (Reply M)) (p r : History M → Bool)
    (sub : ∀ h, p h = true → r h = true) (q : Nat) (past : History M) :
    count D p q past ≤ count D r q past := by
  induction q generalizing past with
  | zero =>
    by_cases hp : p past = true
    · simp [count, hp, sub past hp]
    · rw [count, count, ite_eq_right hp]
      exact Nat.zero_le _
  | succ q ih =>
    rw [count, count]
    exact Finset.sum_le_sum fun x _ => ih (x :: past)

variable {n : Nat}

/-- A certificate success is scored on a tape only if it reached this
check. The certificate coins never replace any part of that tape. -/
def earned (q : Nat) (cert : Nat → Fin n → History M → Prop) :=
  ∑ i ∈ Finset.range 11, ∑ z : Fin n,
    count (draws space) (fun h => decide (through v o extra plan i h ∧ cert i z h)) q []

def sound (cert : Nat → Fin n → History M → Prop) : Prop :=
  ∀ i, i < 11 → ∀ z h, through v o extra plan i h → cert i z h →
    obligation v (o h) i

theorem earned_le (q : Nat) (cert : Nat → Fin n → History M → Prop)
    (check : sound v o extra plan cert) :
    earned v o extra plan q cert ≤
      (∑ i ∈ Finset.range 11, volume v o extra plan q (i+1)) * n := by
  unfold earned
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have lt := Finset.mem_range.mp hi
  calc
    _ ≤ ∑ _z : Fin n, volume v o extra plan q (i+1) := by
      apply Finset.sum_le_sum
      intro z _
      refine countMono (draws space)
        (fun h => decide (through v o extra plan i h ∧ cert i z h))
        (fun h => decide (through v o extra plan (i+1) h)) ?_ q []
      intro h hit
      obtain ⟨a, pass⟩ := of_decide_eq_true hit
      apply decide_eq_true
      refine ⟨a.1, a.2.1, a.2.2.1, ?_⟩
      intro j hj
      by_cases prev : j < i
      · exact a.2.2.2 j prev
      have same : j = i := by omega
      subst j
      exact check i lt z h a pass
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm n]

/-- A single unconditioned deficit bound suffices for exactly the
localBound argument of NativeReceiptBudget.receipt_140. The numerical
deficit and the certificate soundness proof are external inputs. -/
theorem localBound (ls : List Layer) (q : Nat)
    (cert : Nat → Fin n → History M → Prop) (pos : 0 < n)
    (check : sound v o extra plan cert)
    (margin : ((∑ i ∈ Finset.range 11, volume v o extra plan q i) * n) * 2^209 ≤
      earned v o extra plan q cert * 2^209 +
        (((components ls).map other).sum * (draws space).card ^ q) * n) :
    count (draws space) (algebra v o extra plan) q [] * 2^209 ≤
      ((components ls).map other).sum * (draws space).card ^ q := by
  have upper := Nat.mul_le_mul_right (2^209) (earned_le v o extra plan q cert check)
  have h := margin.trans (Nat.add_le_add upper (Nat.le_refl _))
  rw [exactMass v o extra plan q, Nat.add_mul, Nat.add_mul] at h
  have reduced := Nat.le_of_add_le_add_left h
  rw [Nat.mul_right_comm _ n (2^209)] at reduced
  exact Nat.le_of_mul_le_mul_right reduced pos

#print axioms pathFacts
#print axioms ten
#print axioms eleven
#print axioms endpoints
#print axioms partitionCount
#print axioms telescope
#print axioms exactMass
#print axioms countMono
#print axioms earned_le
#print axioms localBound
end Ledger.NativeReceiptBudget.OpeningMass
end
