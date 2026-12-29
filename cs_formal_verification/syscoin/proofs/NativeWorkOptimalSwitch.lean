import NativeWorkJointBound

/-!
SYSCOIN. Match the full row populations by public ticket. With no
eligibility filtering the directed mismatch is exactly the shortfall.
The one-copy walk attains the least charge over all weighted walks.

The executable test accepts compressed histograms with different
multiplicities. Only their normalized frequencies need agree with the
plays. Rejected rows contribute to both denominators. Authenticating
the two distributions for the actual caller is a separate obligation.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.OptimalSwitch
open Finset DecisionTransfer SwitchCoupling
open JointBound (limit)
open ReleaseCertificate (cost_iff)
open CertificateChecks (Fits)

variable {Ω A : Type}

noncomputable section
open scoped Classical
variable [Fintype Ω] (x y : Ω → Option A)

/-- Mark a returned ticket that is changed or rejected by the other
play. The permutation still acts on every rejected source row. -/
def marked (σ : Equiv.Perm Ω) :=
  univ.filter fun u => x u ≠ none ∧ y (σ u) ≠ x u

theorem exists_permutation :
    ∃ σ : Equiv.Perm Ω, (marked x y σ).card = shortfall x y := by
  obtain ⟨σ,h⟩ := match_returns x y (fun _ => True) (fun _ => True)
  rw [GuestInput.no_erosion x y _ _ (fun _ _ => trivial) (fun _ _ => trivial),
    Nat.add_zero] at h
  refine ⟨σ,Eq.trans ?_ h⟩
  congr 1
  ext u
  simp only [marked,lost,mem_filter,DecisionTransfer.keep,ite_true,true_and,ne_eq]

def permutation := Classical.choose (exists_permutation x y)

theorem marked_exact :
    (marked x y (permutation x y)).card = shortfall x y :=
  Classical.choose_spec (exists_permutation x y)

theorem coupled (σ : Equiv.Perm Ω) : Coupled x y 1 (marked x y σ).card := by
  apply permuted σ
  intro u free yes
  by_contra ne
  exact free (mem_filter.mpr ⟨mem_univ _,yes,ne⟩)

/-- The billed numerator is the cardinality of the actual marked set. -/
def walk : Walk x y where
  steps := 1
  play i := if i = 0 then x else y
  copies _ := 1
  missed _ := (marked x y (permutation x y)).card
  start := rfl
  finish := rfl
  links i hi := by
    have eq : i = 0 := by omega
    subst i
    exact coupled x y (permutation x y)

theorem attained :
    (walk x y).steps = 1 ∧ (walk x y).common = 1 ∧ (walk x y).total = shortfall x y := by
  simp [walk,Walk.common,Walk.total,marked_exact]

/-- The optimum is the exact threshold for all public events at any
scale, including tests that depend on the two distributions. -/
theorem tests_iff (scale allowance : Nat) :
    (walk x y).total * scale ≤ allowance ↔
      ∀ s : Finset (Option A), none ∉ s →
        PublicTest.mass x s * scale ≤ PublicTest.mass y s * scale + allowance := by
  rw [(attained x y).2.2,PublicTest.test_iff]

variable {x y}

/-- Covers arbitrary intermediate plays and denominators, including
the empty walk. Compare numerators before any rounding. -/
theorem lower (w : Walk x y) : shortfall x y * w.common ≤ w.total :=
  w.bound (scale := w.common) (allowance := w.total) le_rfl

theorem least_cost (w : Walk x y) {D : Nat} (pos : 0 < D) :
    ReleaseCertificate.cost (shortfall x y) D ≤ ReleaseCertificate.cost w.total (D * w.common) := by
  have h := (cost_iff w.total _ (ReleaseCertificate.cost w.total (D * w.common))
    (Nat.mul_pos pos w.positive)).mp le_rfl
  apply (cost_iff _ _ _ pos).mpr
  apply Nat.le_of_mul_le_mul_right _ w.positive
  rw [Nat.mul_right_comm,Nat.mul_assoc _ D]
  exact (Nat.mul_le_mul_right _ (lower w)).trans h

theorem limit_iff (x y : Ω → Option A) (N E base D : Nat) :
    (∃ w : Walk x y, w.total ≤ limit N E base (D * w.common)) ↔
      shortfall x y ≤ limit N E base D := by
  constructor
  · rintro ⟨w,h⟩
    unfold limit at h ⊢
    rw [Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209)] at h ⊢
    apply Nat.le_of_mul_le_mul_right _ w.positive
    rw [Nat.mul_right_comm,Nat.mul_assoc _ D]
    exact (Nat.mul_le_mul_right _ (lower w)).trans h
  · intro h
    exact ⟨walk x y,by rw [(attained x y).2.2,(attained x y).2.1,mul_one]; exact h⟩

theorem fits_iff (x y : Ω → Option A) (N E base D : Nat) (live : 0 < N) (pos : 0 < D) :
    (∃ w : Walk x y, Fits N E (base + ReleaseCertificate.cost w.total (D * w.common))) ↔
      base + ReleaseCertificate.cost E N ≤ 30084127145704030207 ∧ shortfall x y ≤ limit N E base D := by
  rw [← limit_iff]
  constructor
  · rintro ⟨w,h⟩
    have fit := (JointBound.fits_iff _ _ _ _ _ live (Nat.mul_pos pos w.positive)).mp h
    exact ⟨fit.1,w,fit.2⟩
  · rintro ⟨ok,w,h⟩
    exact ⟨w,(JointBound.fits_iff _ _ _ _ _ live (Nat.mul_pos pos w.positive)).mpr ⟨ok,h⟩⟩

end

/-- Repeated entries are additive. Include the rejected bin in total
weight, even though it is excluded from the directed difference. -/
abbrev Histogram (A : Type) := List (Option A × Nat)

def population (h : Histogram A) := (h.map Prod.snd).sum

def tally (rows : List Ω) (x : Ω → Option A) : Histogram A :=
  rows.map fun u => (x u,1)

section Compute
variable [DecidableEq A] (h k : Histogram A)

def weight (a : Option A) :=
  (h.map fun p => if p.1 = a then p.2 else 0).sum

def support := (h.map Prod.fst).toFinset.erase none

/-- Integer numerator over the product of the two histogram populations.
Take the positive part only after combining repeated entries. -/
def deficit :=
  ∑ a ∈ support h, (weight h a * population k - weight k a * population h)

/-- Decide both parts of the joint test, including the independent base
guard when the directed difference is zero. No table enumeration occurs. -/
def check (N E base : Nat) : Bool :=
  decide (0 < N ∧ 0 < population h ∧ 0 < population k ∧
    base + ReleaseCertificate.cost E N ≤ 30084127145704030207 ∧
    deficit h k ≤ limit N E base (population h * population k))

end Compute

/-- Synthetic exact-arithmetic checks. The single returned unit is
paid in only one direction. The base guard still applies with no gap. -/
theorem histogram_edges :
    let h : Histogram Nat := [(some 4,1),(none,2^209 - 1)]
    let k : Histogram Nat := [(none,1)]
    check h k 1 0 30084127145704030206 = true ∧
    check h k 1 0 30084127145704030207 = false ∧
    check k h 1 0 30084127145704030207 = true ∧
    check k k 1 0 30084127145704030208 = false ∧
    check k [] 1 0 0 = false ∧
    check k k (2^144) 1 0 = false ∧
    deficit (A := Nat) [(some 1,1),(some 1,1),(none,2),(some 3,0)]
      [(some 1,1),(none,3),(some 2,2)] = 8 := by
  decide +kernel

noncomputable section
open scoped Classical
variable [Fintype Ω] {x y : Ω → Option A}

/-- Exact normalized histogram. The equality includes a = none and
allows a common multiplicity to have been divided out. -/
structure Represents [DecidableEq A] (h : Histogram A) (x : Ω → Option A) : Prop where
  live : 0 < population h
  count : ∀ a, weight h a * Fintype.card Ω = countAt x a * population h

private theorem occurrence (x : Ω → Option A) (u : Ω) : 0 < countAt x (x u) :=
  card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

private theorem extend_support (x y : Ω → Option A) (s : Finset (Option A))
    (no : none ∉ s) (yes : ∀ u, x u ≠ none → x u ∈ s) :
    shortfall x y = ∑ a ∈ s, (countAt x a - countAt y a) := by
  have sub : (univ.image x).erase none ⊆ s := by
    intro a ha
    obtain ⟨ne,mem⟩ := mem_erase.mp ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp mem
    exact yes u ne
  unfold shortfall
  apply sum_subset sub
  intro a ha miss
  have zero : countAt x a = 0 := by
    rw [countAt,card_eq_zero,filter_eq_empty_iff]
    exact fun u hu eq => miss (mem_erase.mpr
      ⟨fun e => no (e ▸ ha),mem_image.mpr ⟨u,hu,eq⟩⟩)
  rw [zero,Nat.zero_sub]

section HistogramProof
variable [DecidableEq A] {h k : Histogram A}

/-- Full enumeration in any order produces valid histograms when the
population is nonempty. Rows are counted once even if tickets coincide. -/
theorem tally_correct (x : Ω → Option A) (rows : List Ω)
    (full : rows.Perm (univ : Finset Ω).toList) (pos : 0 < Fintype.card Ω) :
    Represents (tally rows x) x := by
  have all (f : Ω → Nat) : (rows.map f).sum = ∑ u, f u := by
    rw [(full.map f).sum_eq,← List.sum_toFinset f (nodup_toList _),toList_toFinset]
  have size : population (tally rows x) = Fintype.card Ω := by
    rw [population,tally,List.map_map,all]
    simp
  refine ⟨size.symm ▸ pos,fun a => ?_⟩
  rw [size]
  apply congrArg (fun n => n * Fintype.card Ω)
  rw [weight,tally,List.map_map,all,countAt,card_filter]
  apply sum_congr rfl
  intro u _
  by_cases h : x u = a <;> simp [h]

omit [Fintype Ω] in
private theorem absent {a : Option A} (ha : a ∉ (h.map Prod.fst).toFinset) :
    weight h a = 0 := by
  unfold weight
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hn
  have ne : p.1 ≠ a := fun eq => ha (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,eq⟩))
  exact ite_eq_right ne

private theorem included (hx : Represents h x) :
    ∀ u, x u ≠ none → x u ∈ support h := by
  intro u ne
  apply mem_erase.mpr
  refine ⟨ne,?_⟩
  by_contra miss
  have pos := occurrence x u
  have bad := hx.count (x u)
  rw [absent miss,zero_mul] at bad
  exact (Nat.ne_of_gt (Nat.mul_pos pos hx.live)) bad.symm

theorem deficit_exact (hx : Represents h x) (hy : Represents k y) :
    deficit h k * Fintype.card Ω = shortfall x y * (population h * population k) := by
  have extend := extend_support x y (support h) (notMem_erase _ _) (included hx)
  rw [deficit,extend,sum_mul,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_right_comm (weight h a),
    Nat.mul_right_comm (weight k a),hx.count,hy.count,
    Nat.mul_right_comm (countAt y a),Nat.mul_assoc,Nat.mul_assoc]

private theorem rescale {u v p q : Nat} (hp : 0 < p) (hq : 0 < q) (eq : u * q = v * p)
    (N E base : Nat) : u ≤ limit N E base p ↔ v ≤ limit N E base q := by
  unfold limit
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209),
      Nat.le_div_iff_mul_le (by decide : 0 < (2:Nat)^209)]
  constructor
  · intro h
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.mul_right_comm v,← eq,Nat.mul_right_comm u,Nat.mul_right_comm _ q]
    exact Nat.mul_le_mul_right q h
  · intro h
    apply Nat.le_of_mul_le_mul_right _ hq
    rw [Nat.mul_right_comm u,eq,Nat.mul_right_comm v,Nat.mul_right_comm _ p]
    exact Nat.mul_le_mul_right p h

/-- Compute at the histogram denominator, then return to the exact
row denominator before applying the pinned budget theorem. -/
theorem check_iff (N E base : Nat) (live : 0 < N) (pos : 0 < Fintype.card Ω)
    (hx : Represents h x) (hy : Represents k y) :
    check h k N E base = true ↔
      base + ReleaseCertificate.cost E N ≤ 30084127145704030207 ∧
      shortfall x y ≤ limit N E base (Fintype.card Ω) := by
  have same := rescale (Nat.mul_pos hx.live hy.live) pos (deficit_exact hx hy) N E base
  simp only [check,decide_eq_true_eq,live,hx.live,hy.live,true_and,same]

/-- The checker is complete for all weighted walks. Failure excludes
every walk from this accounting inequality for these same endpoints. -/
theorem feasible_iff (N E base : Nat) (live : 0 < N) (pos : 0 < Fintype.card Ω)
    (hx : Represents h x) (hy : Represents k y) :
    check h k N E base = true ↔
      ∃ w : Walk x y, Fits N E
        (base + ReleaseCertificate.cost w.total (Fintype.card Ω * w.common)) := by
  rw [check_iff N E base live pos hx hy,fits_iff x y _ _ _ _ live pos]

end HistogramProof
end

noncomputable section
open scoped Classical
open NativeChain NativeReceiptBudget
open Integrated (quota)
open GuestInput (Data gatedGame)
open ReleaseCertificate (Prepared Capture observation)
open V33.Guest (key)
attribute [local irreducible] Fintype.card NativeSampler.limit NativeMemoryTrials.space
  ReleaseReadback.model

section Binding
variable {C J K L : Type} (coins : Finset C) (e : Nat) (v : Release) (addr : Boundary.Hash)
    (game : C → Scenario J K) (plans : C → Plan J) (tag : C → L)

/-- Public output at a given stopped transcript, including its external
class. The fixed side needs no enumeration of dummy table coordinates. -/
def publicAt (c : C) (log : WorkView.Seen J) :=
  let t := gated quota (plans c) (game c)
  (DecisionTransfer.model v addr t log).result.map (fun r => (tag c,r))

def fixedAt (c : C) :=
  publicAt v addr game plans tag c (fixed (gated quota (plans c) (game c)))

def idealAt (c : C) (f : Table e) :=
  publicAt v addr game plans tag c (tablePlay e (gated quota (plans c) (game c)) f)

theorem fixed_count (a : Option (L × Digest × Digest)) :
    countAt (fixedTicket coins e v addr game plans tag) a =
      (coins.filter fun c => fixedAt v addr game plans tag c = a).card * Fintype.card (Table e) := by
  have h := left_marginal coins e (fun c => fixedAt v addr game plans tag c = a)
  unfold countAt
  convert h using 1 <;> congr 3

theorem table_count (a : Option (L × Digest × Digest)) :
    countAt (tableTicket coins e v addr game plans tag) a =
      ∑ c ∈ coins, (univ.filter fun f => idealAt e v addr game plans tag c f = a).card := by
  have h := right_marginal coins e (Equiv.refl _) (fun c f => idealAt e v addr game plans tag c f = a)
  unfold countAt
  convert h using 1 <;> congr 2
  funext c
  congr 2

end Binding

section Receipt
variable {J K C L : Type} [Fintype J] [DecidableEq J] [DecidableEq L]
    {bits r₁ r₂ d : Nat} {fallback : Adapter.Reader}

/-- Replace the walk, base and marked-count hypotheses by authenticated
histograms and the executable joint test. Keep the same exceptional
returns and all other production obligations. -/
theorem receipt_140 (valid : Digest → Prop) (width : 32 ≤ bits)
    (coins : Finset C) (live : coins.Nonempty) (game : C → Scenario J K)
    (plans : C → Plan J) (logs : C → List (Chronology.Record J))
    (result : C → Option (Digest × Digest)) (exception : C → Prop)
    (e : Nat) (tag : C → L) (input : L → Data)
    (unique : ∀ c ∈ coins, Function.Injective (game c).req)
    (ideal : ∀ c ∈ coins, Prepared (gatedGame game tag input quota plans c)
      (plans c) valid bits fallback r₁ r₂ d)
    (covered : ∀ c ∈ coins, ¬ exception c → result c ≠ none →
      Capture (game c) (plans c) bits fallback (logs c) (result c))
    (h k : Histogram (L × Digest × Digest))
    (hx : Represents h (fixedTicket coins e (ReleaseReadback.model valid) key game plans tag))
    (hy : Represents k (tableTicket coins e (ReleaseReadback.model valid) key game plans tag))
    (fit : check h k coins.card (coins.filter fun c => result c ≠ none ∧ exception c).card
      (r₁ + r₂ + d) = true) :
    0 < coins.card ∧ (coins.filter fun c => wrong (ReleaseReadback.model valid)
      (observation (input (tag c)) (result c))).card * 2^140 ≤ coins.card := by
  have : Nonempty NativeSampler.DrawLayout.Word := ⟨⟨0,by unfold NativeSampler.limit; decide⟩⟩
  have pos : 0 < Fintype.card (DecisionTransfer.Row coins e) := by
    rw [row_card]
    exact Nat.mul_pos (card_pos.mpr live) Fintype.card_pos
  obtain ⟨base,count⟩ := (check_iff _ _ _ (card_pos.mpr live) pos hx hy).mp fit
  rw [row_card] at count
  refine JointBound.receipt_140 valid width coins live game plans logs result exception e tag input
    unique ideal (walk _ _) covered base ?_
  rw [(attained _ _).2.2,(attained _ _).2.1,Nat.mul_one]
  exact count

end Receipt
end

#print axioms exists_permutation
#print axioms permutation
#print axioms marked_exact
#print axioms coupled
#print axioms walk
#print axioms attained
#print axioms tests_iff
#print axioms lower
#print axioms least_cost
#print axioms limit_iff
#print axioms fits_iff
#print axioms check
#print axioms histogram_edges
#print axioms tally_correct
#print axioms deficit_exact
#print axioms check_iff
#print axioms feasible_iff
#print axioms fixed_count
#print axioms table_count
#print axioms receipt_140
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.OptimalSwitch
