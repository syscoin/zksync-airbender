import JointExperiment

/-!
SYSCOIN. A query-scaled envelope for the *priced part* of the joint
finite-table experiment. The sum uses the number of earlier distinct
addresses at the first visit, instead of charging the final transcript
length on each visit. This form needs no upper bound on the query budget.
The number of choices available at a visit is a separate parameter.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
namespace NativeSampler.Joint.Curve
open Finset DrawLayout Ledger Ledger.QueryOracle Ledger.QueryOracle.History
open scoped Classical
attribute [local irreducible] limit Fintype.card

/-- Maximum units of a single lookup in the sixteen FF09 families. -/
def peak := LookupWork.charge .sha256_group4

theorem maximum (k : Kind) : LookupWork.charge k ≤ peak := by
  cases k <;> decide +kernel

theorem exact_peak : peak = 25433366102802432 := by decide +kernel

/-- The first term prices the alternatives before seeing the answer.
Duplicated queries do not increase the number of first visits. -/
def menuPrice (l m : Nat) := l * peak * 2^47 + m * (program * 2^46)

def envelope (q l m : Nat) :=
  q * (menuPrice l m + 10) + 6 * q.choose 2

theorem one (menu : Menu) {l m : Nat} (a : menu.lookups.card ≤ l)
    (b : menu.memories.card ≤ m) : base menu ≤ menuPrice l m := by
  have w : amount menu ≤ l * peak := by
    have cost := sum_le_card_nsmul menu.lookups (fun x => LookupWork.charge x.kind)
      peak (fun x _ => maximum x.kind)
    exact cost.trans (Nat.mul_le_mul_right peak a)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ w) (Nat.mul_le_mul_right _ b)

variable {extra : Nat} {B : Type} [DecidableEq B] [Fintype B]

omit [Fintype B] in
private theorem count_children (s : Finset (Address extra B)) :
    (Block.children (branch extra B) s).card ≤ s.card := by
  exact card_le_card_of_injOn (branch extra B) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ e => branch_injective e)

private theorem duplicate_price (h : Past (Address extra B) Digest) (k : Address extra B) :
    localCost h k ≤ (QueryOracle.Joint.prior h).card := by
  cases k <;> simp [localCost,QueryOracle.Joint.countPairs,firstDomain,secondDomain] <;>
    exact card_le_card inter_subset_left

variable (p : Schedule extra B) (ask : Strategy256 extra B) (q : Nat) (f : Table extra B)

def Bounded (l m : Nat) :=
  ∀ k ∈ roots ask q f, let choices := p (before ask f k q []) k
    choices.lookups.card ≤ l ∧ choices.memories.card ≤ m

private theorem lookup_only {a c d x r : Nat}
    (cost : a ≤ x) (localBound : d ≤ r) (links : c ≤ r) :
    a + c + d ≤ x + 10 + 6 * r := by omega

theorem price_at {l m : Nat} (bounded : Bounded p ask q f l m)
    (k : Address extra B) (seenK : k ∈ seen ask f q []) :
    let h := before ask f k q []
    debitAt p h k + localCost h k ≤
      menuPrice l m + 10 + 6 * QueryOracle.Joint.countPairs univ h k := by
  intro h
  have actual := duplicate_price h k
  have link := count_children (QueryOracle.Joint.prior h)
  simp only [QueryOracle.Joint.countPairs,mem_univ,↓reduceIte,inter_univ]
  rw [debitAt]
  split
  · rename_i root
    obtain ⟨a,b⟩ := bounded k (mem_filter.mpr ⟨seenK,root⟩)
    have allowed := one (p h k) a b
    rw [debit]
    split
    · split
      · omega
      · exact lookup_only (le_trans (Nat.le_add_right _ _) allowed) actual link
    omega
  omega

theorem price {l m : Nat} (bounded : Bounded p ask q f l m) :
    QueryOracle.Joint.bill ask q (debitAt p) f +
      QueryOracle.Joint.bill ask q localCost f ≤ envelope q l m := by
  have each := sum_le_sum (s:=seen ask f q []) (fun k hk => price_at p ask q f bounded k hk)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at each
  have pairs := QueryOracle.Joint.pair_bill ask q f univ
  rw [inter_univ] at pairs
  unfold QueryOracle.Joint.bill at pairs
  rw [pairs, ← Nat.mul_add] at each
  have size := QueryOracle.count ask f q []
  exact each.trans (Nat.add_le_add (Nat.mul_le_mul_right _ size)
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 size)))

theorem priced {l m : Nat} (bounded : ∀ t, Bounded p ask q t l m) :
    (combined p ask q localDup).card * 2^256 ≤
      Fintype.card (Table extra B) * envelope q l m := by
  exact pointwise p ask q same_primitive _ (fun t => price p ask q t (bounded t))

/-- A pre-answer choice set need not be a singleton. Take maxima over
all possible histories, including histories absent from a finished proof. -/
def width (w : Menu → Nat) :=
  univ.sup fun t : Table extra B =>
    (roots ask q t).sup fun k => w (p (before ask t k q []) k)

theorem width_at (w : Menu → Nat) {k : Address extra B} (h : k ∈ roots ask q f) :
    w (p (before ask f k q []) k) ≤ width p ask q w := by
  refine le_trans ?_ (le_sup (f := fun t : Table extra B =>
    (roots ask q t).sup fun i => w (p (before ask t i q []) i)) (mem_univ f))
  exact le_sup (f := fun i => w (p (before ask f i q []) i)) h

def lookups := width p ask q (fun x => x.lookups.card)
def memories := width p ask q (fun x => x.memories.card)

theorem actual :
    Bounded p ask q f (lookups p ask q) (memories p ask q) := by
  intro k hk
  exact ⟨width_at p ask q f (fun x => x.lookups.card) hk,
    width_at p ask q f (fun x => x.memories.card) hk⟩

/-- An integer bracket for the priced term only. For a uniform table,
the envelope divided by 2^256 lies in (2^(-b-1), 2^(-b)]. -/
def bracket (e n b : Nat) : Prop :=
  let numerator := envelope (2^e) n n
  numerator * 2^b ≤ 2^256 ∧ 2^256 < numerator * 2^(b+1)

attribute [local irreducible] peak

private theorem closed (q n m : Nat) :
    envelope q n m =
    q * (n * 25433366102802432 * 2^47 + m * (729 * (2^40 + 2^30 + 33) * 2^46) + 10) +
      6 * (q * (q - 1) / 2) := by
  exact congrArg₂ (fun peak pairs : Nat =>
    q * (n * peak * 2^47 + m * (program * 2^46) + 10) + 6 * pairs)
    exact_peak (Nat.choose_two_right q)

attribute [local irreducible] bracket envelope

/-- Two example *pre-answer* widths for both types of tests. No such
limit on the alternatives of a real transcript is asserted here. -/
theorem examples :
    bracket 0 1 154 ∧ bracket 0 64 148 ∧
    bracket 32 1 122 ∧ bracket 32 64 116 ∧
    bracket 64 1 90 ∧ bracket 64 64 84 ∧
    bracket 80 1 74 ∧ bracket 80 64 68 ∧
    bracket 96 1 58 ∧ bracket 96 64 52 ∧
    bracket 112 1 30 ∧ bracket 112 64 30 ∧
    bracket 120 1 14 ∧ bracket 120 64 14 ∧
    bracket 124 1 6 ∧ bracket 124 64 6 ∧
    bracket 126 1 2 ∧ bracket 126 64 2 ∧
    bracket 127 1 0 ∧ bracket 127 64 0 ∧
    2^256 < envelope (2^128) 0 0 := by
  simp only [bracket, closed]
  decide +kernel

#print axioms examples

#print axioms width_at
#print axioms actual

#print axioms maximum
#print axioms exact_peak
#print axioms one
#print axioms price_at
#print axioms price
#print axioms priced
end NativeSampler.Joint.Curve
end
