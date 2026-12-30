import NativeWorkGuestCoverage
import NativeWorkResidualPrices

/-!
Release-candidate accounting on the original external population.

The three outside prices use separate uniform bounds on raw tag
cardinalities. Exceptional deliveries are covered by two finite sets
of external coins. Their union retains overlaps exactly once.

The arithmetic uses the existing publicRoom and the existing integer
rounding conventions. No successful-return denominator is introduced.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

noncomputable section

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReceiptCoverage

open Finset
open Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge
open Ledger.NativeReceiptBudget (wrong)
open scoped Classical

attribute [local irreducible] NativeMemoryTrials.space NativeSampler.limit
  Fintype.card ReleaseReadback.model

variable {C T W S K α β J : Type}

/-! ## Raw tag counts and their separate integer ceilings -/

/-- One tag costs 2⁻²²⁴. The public ledger uses units of 2⁻²⁰⁹. -/
def tagUnits (n : Nat) : Nat :=
  (n + 32767) / 32768

theorem tagUnits_iff (n u : Nat) :
    tagUnits n ≤ u ↔ n ≤ u * 32768 := by
  unfold tagUnits
  omega

theorem tagUnits_mono {m n : Nat} (h : m ≤ n) :
    tagUnits m ≤ tagUnits n := by
  exact (tagUnits_iff m (tagUnits n)).mpr
    (h.trans ((tagUnits_iff n (tagUnits n)).mp le_rfl))

/-- Preserve the separate rounding required by LocalPrices. -/
def outside (x y z : Nat) : Nat :=
  tagUnits x + tagUnits y + tagUnits z

def tagPeak (cs : Finset C) (f : C → Finset (LocalPrices.Tag J)) : Nat :=
  cs.sup fun c => (f c).card

/-- Taking the maximum before rounding gives exactly the original
maximum of rounded cardinalities, including on an empty population. -/
theorem rounded_peak (cs : Finset C) (f : C → Finset (LocalPrices.Tag J)) :
    (cs.sup fun c => LocalPrices.rounded (f c)) =
      tagUnits (tagPeak cs f) := by
  apply le_antisymm
  · refine Finset.sup_le fun c hc => ?_
    apply (LocalPrices.rounded_iff (f c)).mpr
    have h : (f c).card ≤ tagPeak cs f :=
      Finset.le_sup (f := fun k => (f k).card) hc
    exact h.trans ((tagUnits_iff (tagPeak cs f)
      (tagUnits (tagPeak cs f))).mp le_rfl)
  · apply (tagUnits_iff _ _).mpr
    unfold tagPeak
    refine Finset.sup_le fun c hc => ?_
    exact (LocalPrices.rounded_iff (f c)).mp
      (Finset.le_sup (f := fun k => LocalPrices.rounded (f k)) hc)

theorem peak_le (cs : Finset C) (f : C → Finset (LocalPrices.Tag J))
    (n : Nat) (h : ∀ c ∈ cs, (f c).card ≤ n) :
    tagPeak cs f ≤ n := by
  unfold tagPeak
  exact Finset.sup_le h

/-! ## Exact integer budget test -/

/-- Raw number of exceptional coins affordable after the outside debit.
The separate guard on spent is essential because Nat subtraction truncates. -/
def allowedErrors (N spent : Nat) : Nat :=
  ResidualPrices.ceiling N MeasuredBudget.publicRoom spent

/-- Cross-multiplied test on the original population of size N.
E is a number of external coins, and spent is in units of 2⁻²⁰⁹. -/
def countsFit (N E spent : Nat) : Prop :=
  spent * N + E * 2^209 ≤ MeasuredBudget.publicRoom * N

theorem countsFit_iff (N E spent : Nat) (live : 0 < N) :
    countsFit N E spent ↔
      spent ≤ MeasuredBudget.publicRoom ∧ E ≤ allowedErrors N spent := by
  exact ResidualPrices.ceiling_iff N MeasuredBudget.publicRoom spent E live

/-- Exact equivalence with the rounding used by the release certificate. -/
theorem charged_iff (N E spent : Nat) (live : 0 < N) :
    spent + ReleaseCertificate.cost E N ≤ MeasuredBudget.publicRoom ↔
      countsFit N E spent := by
  rw [countsFit_iff N E spent live]
  unfold allowedErrors ResidualPrices.ceiling
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (2 : Nat)^209)]
  rw [← ReleaseCertificate.cost_iff E N
    (MeasuredBudget.publicRoom - spent) live]
  omega

theorem countsFit_mono {N E E' spent spent' : Nat}
    (hE : E ≤ E') (hs : spent ≤ spent')
    (h : countsFit N E' spent') :
    countsFit N E spent := by
  unfold countsFit at h ⊢
  exact (Nat.add_le_add (Nat.mul_le_mul_right N hs)
    (Nat.mul_le_mul_right (2^209) hE)).trans h

/-- The integer ceiling is attained and the next coin is unaffordable. -/
theorem last_and_next (N spent : Nat) (live : 0 < N)
    (small : spent ≤ MeasuredBudget.publicRoom) :
    countsFit N (allowedErrors N spent) spent ∧
      ¬ countsFit N (allowedErrors N spent + 1) spent := by
  constructor
  · exact (countsFit_iff N _ spent live).mpr ⟨small, le_rfl⟩
  · intro h
    have bad := ((countsFit_iff N _ spent live).mp h).2
    omega

/-- One actual exception in 2^144 coins already exceeds publicRoom
even before charging any outside tags. -/
theorem one_in_144 (spent : Nat) :
    ¬ countsFit (2^144) 1 spent := by
  intro h
  have paid :=
    (charged_iff (2^144) 1 spent (by decide)).mpr h
  have unit : ReleaseCertificate.cost 1 (2^144) = 2^65 := by
    decide +kernel
  rw [unit, MeasuredBudget.publicRoom] at paid
  omega

theorem positive_in_144 {E spent : Nat} (positive : 0 < E) :
    ¬ countsFit (2^144) E spent := by
  intro h
  exact one_in_144 spent
    (countsFit_mono (show 1 ≤ E from positive) le_rfl h)

/-- At 2^145 coins the single-exception debit is exactly 2^64. -/
theorem one_in_145 (spent : Nat) :
    countsFit (2^145) 1 spent ↔ spent ≤ 11637383071994478591 := by
  rw [← charged_iff (2^145) 1 spent (by decide)]
  have unit : ReleaseCertificate.cost 1 (2^145) = 2^64 := by
    decide +kernel
  rw [unit, MeasuredBudget.publicRoom]
  omega

/-- Sufficient raw-count test when the union covers at most one coin. -/
theorem at_most_one_in_145 {E x y z : Nat} (few : E ≤ 1)
    (small : outside x y z ≤ 11637383071994478591) :
    countsFit (2^145) E (outside x y z) := by
  exact countsFit_mono few le_rfl ((one_in_145 _).mpr small)

/-! ## External exceptional deliveries -/

/-- Clip an exception set to the actual external population and to coins
on which a result was reported. Failed and abandoned coins remain in cs. -/
def candidateCoins (cs : Finset C)
    (result : C → BudgetProjection.Result) (s : Finset C) : Finset C :=
  cs.filter fun c => result c ≠ none ∧ c ∈ s

/-- The two covers may overlap. The counting unit is a coin, even when
several coins report identical bytes. -/
def exceptionUnion (cs : Finset C)
    (result : C → BudgetProjection.Result) (u v : Finset C) : Finset C :=
  candidateCoins cs result u ∪ candidateCoins cs result v

theorem mem_exceptionUnion (cs : Finset C)
    (result : C → BudgetProjection.Result) (u v : Finset C) (c : C) :
    c ∈ exceptionUnion cs result u v ↔
      c ∈ cs ∧ result c ≠ none ∧ (c ∈ u ∨ c ∈ v) := by
  unfold exceptionUnion candidateCoins
  rw [mem_union, mem_filter, mem_filter]
  constructor
  · rintro (⟨hc, hr, hu⟩ | ⟨hc, hr, hv⟩)
    · exact ⟨hc, hr, Or.inl hu⟩
    · exact ⟨hc, hr, Or.inr hv⟩
  · rintro ⟨hc, hr, h⟩
    rcases h with hu | hv
    · exact Or.inl ⟨hc, hr, hu⟩
    · exact Or.inr ⟨hc, hr, hv⟩

theorem exceptionUnion_subset (cs : Finset C)
    (result : C → BudgetProjection.Result) (u v : Finset C) :
    exceptionUnion cs result u v ⊆ cs := by
  intro c hc
  exact ((mem_exceptionUnion cs result u v c).mp hc).1

/-- Exact inclusion-exclusion after clipping. No disjointness required. -/
theorem exceptionUnion_card (cs : Finset C)
    (result : C → BudgetProjection.Result) (u v : Finset C) :
    (exceptionUnion cs result u v).card +
      (candidateCoins cs result u ∩ candidateCoins cs result v).card =
      (candidateCoins cs result u).card +
      (candidateCoins cs result v).card := by
  unfold exceptionUnion
  exact Finset.card_union_add_card_inter _ _

/-- Equivalent cardinality test using the two clipped sizes and their
actual intersection. This form avoids truncated subtraction. -/
theorem exceptionUnion_le_iff (cs : Finset C)
    (result : C → BudgetProjection.Result) (u v : Finset C) (m : Nat) :
    (exceptionUnion cs result u v).card ≤ m ↔
      (candidateCoins cs result u).card +
        (candidateCoins cs result v).card ≤
      m + (candidateCoins cs result u ∩ candidateCoins cs result v).card := by
  have h := exceptionUnion_card cs result u v
  omega

/-- Outside u, every reported result has a successful replay.
Outside v, every reported result with a successful replay agrees with it.
Neither statement supplies a numerical bound on either set. -/
structure DeliveryCover (cs : Finset C)
    (result replay : C → BudgetProjection.Result) (u v : Finset C) : Prop where
  present : ∀ c ∈ cs, result c ≠ none → c ∉ u → replay c ≠ none
  agree : ∀ c ∈ cs, result c ≠ none → replay c ≠ none →
    c ∉ v → result c = replay c

section Population

variable {family : FixedInputs.Family C T W S K α}
  {obs : C → BudgetProjection.Evidence β}
  {valid : NativeChain.Digest → Prop}
  {cs : Finset C} {a : C → LocalPrices.Assignment}
  {bits : Nat} {fallback : Adapter.Reader}
  {result : C → BudgetProjection.Result}
  {u v : Finset C} {x y z : Nat}

/-- Exact error count even for covers that contain false positives.
The final filter removes those false positives without altering cs. -/
theorem errors_exact
    (cover : DeliveryCover cs result (BudgetProjection.replay family obs) u v) :
    BudgetProjection.errors family obs cs result =
      ((exceptionUnion cs result u v).filter fun c =>
        result c ≠ BudgetProjection.replay family obs c).card := by
  rw [BudgetProjection.errors_eq]
  congr 1
  ext c
  rw [mem_filter, mem_filter, mem_exceptionUnion]
  constructor
  · rintro ⟨hc, hr, bad⟩
    refine ⟨⟨hc, hr, ?_⟩, bad⟩
    by_cases hu : c ∈ u
    · exact Or.inl hu
    · right
      by_contra hv
      exact bad (cover.agree c hc hr (cover.present c hc hr hu) hv)
  · rintro ⟨⟨hc, hr, _⟩, bad⟩
    exact ⟨hc, hr, bad⟩

theorem errors_le
    (cover : DeliveryCover cs result (BudgetProjection.replay family obs) u v) :
    BudgetProjection.errors family obs cs result ≤
      (exceptionUnion cs result u v).card := by
  rw [errors_exact cover]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Raw uniform cardinality certificates on the same external population. -/
structure TagCaps (family : FixedInputs.Family C T W S K α)
    (valid : NativeChain.Digest → Prop) (cs : Finset C)
    (a : C → LocalPrices.Assignment) (bits : Nat) (fallback : Adapter.Reader)
    (x y z : Nat) : Prop where
  extra : ∀ c ∈ cs,
    (LocalPrices.extraTags (family.selected c) (family.program c) (a c)).card ≤ x
  boundary : ∀ c ∈ cs,
    (LocalPrices.boundaryTags (family.selected c) (family.program c)
      valid (a c) bits fallback).card ≤ y
  transfer : ∀ c ∈ cs,
    (LocalPrices.transferTags (family.selected c) (family.program c)
      (a c) bits fallback).card ≤ z

/-- The actual three maxima, expressed entirely in raw cardinalities. -/
def actualDebit (family : FixedInputs.Family C T W S K α)
    (valid : NativeChain.Digest → Prop) (cs : Finset C)
    (a : C → LocalPrices.Assignment) (bits : Nat)
    (fallback : Adapter.Reader) : Nat :=
  outside
    (tagPeak cs fun c =>
      LocalPrices.extraTags (family.selected c) (family.program c) (a c))
    (tagPeak cs fun c =>
      LocalPrices.boundaryTags (family.selected c) (family.program c)
        valid (a c) bits fallback)
    (tagPeak cs fun c =>
      LocalPrices.transferTags (family.selected c) (family.program c)
        (a c) bits fallback)

theorem units_eq (family : FixedInputs.Family C T W S K α)
    (valid : NativeChain.Digest → Prop) (cs : Finset C)
    (a : C → LocalPrices.Assignment) (bits : Nat) (fallback : Adapter.Reader) :
    LocalPrices.extraUnits family cs a +
      LocalPrices.boundaryUnits family valid cs a bits fallback +
      LocalPrices.transferUnits family cs a bits fallback =
      actualDebit family valid cs a bits fallback := by
  unfold LocalPrices.extraUnits LocalPrices.boundaryUnits
    LocalPrices.transferUnits actualDebit outside
  rw [rounded_peak, rounded_peak, rounded_peak]

theorem actualDebit_le
    (bounds : TagCaps family valid cs a bits fallback x y z) :
    actualDebit family valid cs a bits fallback ≤ outside x y z := by
  unfold actualDebit outside
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · apply tagUnits_mono
    unfold tagPeak
    exact Finset.sup_le bounds.extra
  · apply tagUnits_mono
    unfold tagPeak
    exact Finset.sup_le bounds.boundary
  · apply tagUnits_mono
    unfold tagPeak
    exact Finset.sup_le bounds.transfer

/-- Necessary and sufficient raw-count test for the original shared
predicate. It uses actual maxima and the exact mismatches inside the
union, so it does not require tightness of the supplied covers. -/
theorem shared_iff (live : cs.Nonempty)
    (cover : DeliveryCover cs result (BudgetProjection.replay family obs) u v) :
    LocalPrices.extraUnits family cs a +
      LocalPrices.boundaryUnits family valid cs a bits fallback +
      LocalPrices.transferUnits family cs a bits fallback +
      ReleaseCertificate.cost (BudgetProjection.errors family obs cs result)
        cs.card ≤ MeasuredBudget.publicRoom ↔
    countsFit cs.card
      ((exceptionUnion cs result u v).filter fun c =>
        result c ≠ BudgetProjection.replay family obs c).card
      (actualDebit family valid cs a bits fallback) := by
  rw [units_eq family valid cs a bits fallback, errors_exact cover]
  exact charged_iff _ _ _ (Finset.card_pos.mpr live)

/-- A sufficient guard and one raw exception ceiling using certified
upper bounds. There is no additional allowance for overlapping sets. -/
theorem shared_of_counts (live : cs.Nonempty)
    (bounds : TagCaps family valid cs a bits fallback x y z)
    (cover : DeliveryCover cs result (BudgetProjection.replay family obs) u v)
    (spend : outside x y z ≤ MeasuredBudget.publicRoom)
    (few : (exceptionUnion cs result u v).card ≤
      allowedErrors cs.card (outside x y z)) :
    LocalPrices.extraUnits family cs a +
      LocalPrices.boundaryUnits family valid cs a bits fallback +
      LocalPrices.transferUnits family cs a bits fallback +
      ReleaseCertificate.cost (BudgetProjection.errors family obs cs result)
        cs.card ≤ MeasuredBudget.publicRoom := by
  have hn : 0 < cs.card := Finset.card_pos.mpr live
  have raw :
      countsFit cs.card (exceptionUnion cs result u v).card (outside x y z) :=
    (countsFit_iff _ _ _ hn).mpr ⟨spend, few⟩
  have actual :
      countsFit cs.card (BudgetProjection.errors family obs cs result)
        (actualDebit family valid cs a bits fallback) :=
    countsFit_mono (errors_le cover) (actualDebit_le bounds) raw
  rw [units_eq family valid cs a bits fallback]
  exact (charged_iff _ _ _ hn).mpr actual

/-- Convenient version when the two clipped cardinalities and a lower
bound on their intersection have been independently established. -/
theorem union_of_sizes (cs : Finset C)
    (result : C → BudgetProjection.Result) (u v : Finset C)
    (p q overlap m : Nat)
    (left : (candidateCoins cs result u).card ≤ p)
    (right : (candidateCoins cs result v).card ≤ q)
    (common : overlap ≤
      (candidateCoins cs result u ∩ candidateCoins cs result v).card)
    (sizes : p + q ≤ m + overlap) :
    (exceptionUnion cs result u v).card ≤ m := by
  apply (exceptionUnion_le_iff cs result u v m).mpr
  exact (Nat.add_le_add left right).trans
    (sizes.trans (Nat.add_le_add_left common m))

/-- Combine the certified guest inputs and the two exception sets.
Every assignment must still justify its residuals on the stopped execution. -/
theorem receipt_140 [DecidableEq T]
    (join : ∀ c, Sequence.Joined (FixedInputs.policy (family.program c))
      (family.program c).count [])
    (width : 32 ≤ bits) (live : cs.Nonempty) (e : Nat)
    {n : Nat} (book : Fin n → GuestCoverage.Certified)
    (covered : GuestCoverage.Covered family valid cs book)
    (room : ∀ c ∈ cs,
      (LocalPrices.residualTags (family.selected c) (family.program c)
        valid (join c) (a c)).card ≤
        (MeasuredBudget.remaining (a c).n -
          LocalPrices.debit (a c).sheet) * 32768)
    (bounds : TagCaps family valid cs a bits fallback x y z)
    (cover : DeliveryCover cs result (BudgetProjection.replay family obs) u v)
    (spend : outside x y z ≤ MeasuredBudget.publicRoom)
    (few : (exceptionUnion cs result u v).card ≤
      allowedErrors cs.card (outside x y z)) :
    0 < cs.card ∧
      (cs.filter fun c => wrong (ReleaseReadback.model valid)
        (ReleaseCertificate.observation
          (family.input (family.tag c)) (result c))).card * 2^140 ≤ cs.card := by
  exact GuestCoverage.receipt_140 family obs join valid cs a width fallback live result e
    book covered room (shared_of_counts live bounds cover spend few)

/-- Conditional single-exception test at the 2^145 boundary.
The union may have zero or one member. -/
theorem receipt_140_one_in_145 [DecidableEq T]
    (join : ∀ c, Sequence.Joined (FixedInputs.policy (family.program c))
      (family.program c).count [])
    (width : 32 ≤ bits) (population : cs.card = 2^145) (e : Nat)
    {n : Nat} (book : Fin n → GuestCoverage.Certified)
    (covered : GuestCoverage.Covered family valid cs book)
    (room : ∀ c ∈ cs,
      (LocalPrices.residualTags (family.selected c) (family.program c)
        valid (join c) (a c)).card ≤
        (MeasuredBudget.remaining (a c).n -
          LocalPrices.debit (a c).sheet) * 32768)
    (bounds : TagCaps family valid cs a bits fallback x y z)
    (cover : DeliveryCover cs result (BudgetProjection.replay family obs) u v)
    (few : (exceptionUnion cs result u v).card ≤ 1)
    (small : outside x y z ≤ 11637383071994478591) :
    0 < cs.card ∧
      (cs.filter fun c => wrong (ReleaseReadback.model valid)
        (ReleaseCertificate.observation
          (family.input (family.tag c)) (result c))).card * 2^140 ≤ cs.card := by
  have hn : 0 < cs.card := by
    rw [population]
    decide
  have raw :
      countsFit cs.card (exceptionUnion cs result u v).card (outside x y z) := by
    rw [population]
    exact at_most_one_in_145 few small
  obtain ⟨spend, affordable⟩ := (countsFit_iff _ _ _ hn).mp raw
  exact receipt_140 join width (Finset.card_pos.mp hn) e
    book covered room bounds cover spend affordable

end Population

#print axioms tagUnits
#print axioms tagUnits_iff
#print axioms tagUnits_mono
#print axioms outside
#print axioms tagPeak
#print axioms rounded_peak
#print axioms peak_le
#print axioms allowedErrors
#print axioms countsFit
#print axioms countsFit_iff
#print axioms charged_iff
#print axioms countsFit_mono
#print axioms last_and_next
#print axioms one_in_144
#print axioms positive_in_144
#print axioms one_in_145
#print axioms at_most_one_in_145
#print axioms candidateCoins
#print axioms exceptionUnion
#print axioms mem_exceptionUnion
#print axioms exceptionUnion_subset
#print axioms exceptionUnion_card
#print axioms exceptionUnion_le_iff
#print axioms DeliveryCover
#print axioms errors_exact
#print axioms errors_le
#print axioms TagCaps
#print axioms actualDebit
#print axioms units_eq
#print axioms actualDebit_le
#print axioms shared_iff
#print axioms shared_of_counts
#print axioms union_of_sizes
#print axioms receipt_140
#print axioms receipt_140_one_in_145

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReceiptCoverage

end
