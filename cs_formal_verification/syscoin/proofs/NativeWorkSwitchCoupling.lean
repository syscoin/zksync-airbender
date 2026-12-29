import NativeWorkCertified

/-!
SYSCOIN. Compare full public tickets on the uniform row population.
A coupling counts copies of ordered pairs. A marked set pays for edges
that need not preserve a non-rejected ticket. Both marginals cover all
rows, including rejections. No execution judgment enters the matching.

A flow between two partitions can have different cell sizes on each
side. Lift it to a row coupling by clearing all cell denominators. The
extra multiplicity cancels exactly. Compose links with possibly different
multiplicities before applying the single budget in Certificates.Switch.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.SwitchCoupling
open Finset DecisionTransfer PublicTest NativeChain NativeReceiptBudget
open scoped Classical
attribute [local irreducible] Fintype.card NativeSampler.limit

variable {Ω A I R : Type} [Fintype Ω] {x y : Ω → Option A}

/-- Count the marked pairs with multiplicity, once per pair. -/
def bill [Fintype I] [Fintype R] (w : I → R → Nat) (bad : Finset (I × R)) :=
  ∑ i, ∑ j, if (i,j) ∈ bad then w i j else 0

theorem bill_eq [Fintype I] [Fintype R] (w : I → R → Nat) (bad : Finset (I × R)) :
    bill w bad = ∑ p ∈ bad, w p.1 p.2 := by
  have h := sum_ite_mem (univ : Finset (I × R)) bad (fun p => w p.1 p.2)
  rw [univ_inter,Fintype.sum_prod_type] at h
  exact h

/-- The joint population has copies * card Ω units of mass. A left
success paired with a right rejection must be marked. A left rejection
has no obligation to preserve a ticket. -/
structure Joint (x y : Ω → Option A) where
  copies : Nat
  positive : 0 < copies
  weight : Ω → Ω → Nat
  rows : ∀ u, ∑ v, weight u v = copies
  cols : ∀ v, ∑ u, weight u v = copies
  bad : Finset (Ω × Ω)
  preserves : ∀ u v, 0 < weight u v → (u,v) ∉ bad → x u ≠ none → y v = x u

private theorem marginal (z : Ω → Option A) (s : Finset (Option A))
    (w : Ω → Ω → Nat) (d : Nat) (h : ∀ u, ∑ v, w u v = d) :
    mass z s * d = ∑ u, ∑ v, if z u ∈ s then w u v else 0 := by
  rw [mass,card_filter,sum_mul]
  apply sum_congr rfl
  intro u _
  by_cases yes : z u ∈ s <;> simp [yes,h]

theorem Joint.step (j : Joint x y) (s : Finset (Option A)) (no : none ∉ s) :
    mass x s * j.copies ≤ mass y s * j.copies + bill j.weight j.bad := by
  rw [marginal x s _ _ j.rows,marginal y s (fun v u => j.weight u v) _ j.cols]
  rw [sum_comm (f := fun v u => if y v ∈ s then j.weight u v else 0),bill,← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases yes : x u ∈ s
  · rw [ite_eq_left yes]
    by_cases mark : (u,v) ∈ j.bad
    · rw [ite_eq_left mark]
      exact Nat.le_add_left _ _
    by_cases pos : 0 < j.weight u v
    · have eq := j.preserves u v pos mark (fun e => no (e ▸ yes))
      rw [eq,ite_eq_left yes]
      exact Nat.le_add_right _ _
    exact (Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _)
  rw [ite_eq_right yes]
  exact Nat.zero_le _

/-- A rate certificate in units of 1 / (d * card Ω). The witness may
use more copies to realize rational block weights. -/
def Coupled (x y : Ω → Option A) (d b : Nat) : Prop :=
  0 < d ∧ ∃ j : Joint x y, bill j.weight j.bad * d ≤ b * j.copies

theorem Joint.coupled (j : Joint x y) :
    Coupled x y j.copies (bill j.weight j.bad) :=
  ⟨j.positive,j,le_rfl⟩

theorem Coupled.bound {d b : Nat} (h : Coupled x y d b) : shortfall x y * d ≤ b := by
  obtain ⟨_,j,le⟩ := h
  have deficit := (test_iff x y _ _).mpr j.step
  apply Nat.le_of_mul_le_mul_right _ j.positive
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right d deficit).trans le

/-- A directly usable step at the scale of a public test chain. -/
theorem Coupled.step {d b scale cost : Nat} (h : Coupled x y d b)
    (fit : b * scale ≤ cost * d) :
    ∀ s : Finset (Option A), none ∉ s → mass x s * scale ≤ mass y s * scale + cost := by
  apply (test_iff x y scale cost).mp
  apply Nat.le_of_mul_le_mul_right _ h.1
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right scale h.bound).trans fit

/-- A permutation with an independently marked set of source rows is
the one-copy case. A marked row is charged even if its tickets agree. -/
theorem permuted (σ : Equiv.Perm Ω) (marked : Finset Ω)
    (ok : ∀ u, u ∉ marked → x u ≠ none → y (σ u) = x u) :
    Coupled x y 1 marked.card := by
  let w := fun u v => if σ u = v then 1 else 0
  let bad := univ.filter fun p : Ω × Ω => p.1 ∈ marked
  have rows : ∀ u, ∑ v, w u v = 1 := by
    intro u
    simp [w]
  have cols : ∀ v, ∑ u, w u v = 1 := by
    intro v
    rw [show (∑ u, w u v) = ∑ u, if u = v then 1 else 0 from
      Equiv.sum_comp σ (fun u => if u = v then 1 else 0)]
    simp
  have same : ∀ u v, 0 < w u v → (u,v) ∉ bad → x u ≠ none → y v = x u := by
    intro u v pos free
    have eq : σ u = v := by
      by_contra ne
      simp [w,ne] at pos
    rw [← eq]
    exact ok u (fun h => free (mem_filter.mpr ⟨mem_univ _,h⟩))
  have cost : bill w bad = marked.card := by
    have mass : marked.card = ∑ u, if u ∈ marked then 1 else 0 := by simp
    rw [bill,mass]
    simp only [bad,mem_filter,mem_univ,true_and]
    apply sum_congr rfl
    intro u _
    by_cases yes : u ∈ marked <;> simp [yes,rows]
  rw [← cost]
  exact Joint.coupled ⟨1,by decide,w,rows,cols,bad,same⟩

section Cells
variable [Fintype I] [Fintype R] {l : Ω → I} {r : Ω → R}

def size (k : Ω → I) (i : I) := (univ.filter fun u => k u = i).card

omit [Fintype I] in
private theorem positive_size (k : Ω → I) (u : Ω) : 0 < size k (k u) :=
  card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

private theorem group (k : Ω → I) (f : I → Nat) :
    ∑ u, f (k u) = ∑ i, size k i * f i := by
  rw [← sum_fiberwise univ k]
  apply sum_congr rfl
  intro i _
  exact sum_const_nat (fun u hu => congrArg f (mem_filter.mp hu).2)

/-- l and r may use different transcript partitions. Each edge is
aggregate mass. Only edges outside the marked set require a proof
about the public outputs of the rows in their two cells. -/
structure Transport (x y : Ω → Option A) (l : Ω → I) (r : Ω → R) where
  copies : Nat
  positive : 0 < copies
  flow : I → R → Nat
  rows : ∀ i, ∑ j, flow i j = size l i * copies
  cols : ∀ j, ∑ i, flow i j = size r j * copies
  bad : Finset (I × R)
  preserves : ∀ u v, 0 < flow (l u) (r v) → (l u,r v) ∉ bad → x u ≠ none → y v = x u

namespace Transport
variable (t : Transport x y l r)

private def span (l : Ω → I) (r : Ω → R) (p : I × R) :=
  max 1 (size l p.1 * size r p.2)

private def factor (l : Ω → I) (r : Ω → R) := ∏ p, span l r p

private theorem factor_pos : 0 < factor l r :=
  prod_pos fun _ _ => Nat.lt_of_lt_of_le (by decide) (le_max_left _ _)

/-- Each ordered pair inside this rectangle receives the same weight.
Omitting its own factor clears the denominator without division. -/
private def perPair (i : I) (j : R) :=
  t.flow i j * ∏ p ∈ univ.erase (i,j), span l r p

private theorem rectangle (i : I) (j : R) :
    size l i * size r j * t.perPair i j = t.flow i j * factor l r := by
  by_cases empty : size l i * size r j = 0
  · have zero : t.flow i j = 0 := by
      rcases Nat.mul_eq_zero.mp empty with h | h
      · have le := single_le_sum (f := t.flow i) (fun _ _ => Nat.zero_le _) (mem_univ j)
        rw [t.rows,h,zero_mul] at le
        exact Nat.eq_zero_of_le_zero le
      · have le := single_le_sum (f := fun k => t.flow k j) (fun _ _ => Nat.zero_le _) (mem_univ i)
        rw [t.cols,h,zero_mul] at le
        exact Nat.eq_zero_of_le_zero le
    rw [empty,zero_mul,zero,zero_mul]
  have full : span l r (i,j) = size l i * size r j := max_eq_right (Nat.pos_of_ne_zero empty)
  rw [perPair,Nat.mul_left_comm,← full,mul_prod_erase univ _ (mem_univ _)]
  rfl

private theorem row (u : Ω) :
    ∑ v, t.perPair (l u) (r v) = t.copies * factor l r := by
  rw [group r (t.perPair (l u))]
  apply Nat.eq_of_mul_eq_mul_left (positive_size l u)
  rw [mul_sum,← Nat.mul_assoc,← t.rows,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [← Nat.mul_assoc,t.rectangle]

private theorem col (v : Ω) :
    ∑ u, t.perPair (l u) (r v) = t.copies * factor l r := by
  rw [group l (fun i => t.perPair i (r v))]
  apply Nat.eq_of_mul_eq_mul_left (positive_size r v)
  rw [mul_sum,← Nat.mul_assoc,← t.cols,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_left_comm,← Nat.mul_assoc,t.rectangle]

/-- Realize the coarse transport on individual rows, including rows in
cells of different sizes. Empty cells have zero incident mass. -/
def lift : Joint x y where
  copies := t.copies * factor l r
  positive := Nat.mul_pos t.positive factor_pos
  weight u v := t.perPair (l u) (r v)
  rows := t.row
  cols := t.col
  bad := univ.filter fun p : Ω × Ω => (l p.1,r p.2) ∈ t.bad
  preserves u v pos free := by
    have hit : 0 < t.flow (l u) (r v) := by
      by_contra no
      simp only [perPair,Nat.eq_zero_of_not_pos no,zero_mul,lt_self_iff_false] at pos
    exact t.preserves u v hit (fun h => free (mem_filter.mpr ⟨mem_univ _,h⟩))

private theorem cost :
    bill t.lift.weight t.lift.bad = bill t.flow t.bad * factor l r := by
  let g := fun i j => if (i,j) ∈ t.bad then t.perPair i j else 0
  simp only [bill,lift,mem_filter,mem_univ,true_and]
  rw [group l (fun i => ∑ v, g i (r v)),sum_mul]
  apply sum_congr rfl
  intro i _
  rw [group r (g i),mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  unfold g
  by_cases h : (i,j) ∈ t.bad
  · rw [ite_eq_left h,ite_eq_left h,← Nat.mul_assoc,t.rectangle]
  · rw [ite_eq_right h,ite_eq_right h,mul_zero,mul_zero,zero_mul]

/-- The lift changes the denominator and the marked mass by exactly
the same factor. The caller pays only the original cell flow. -/
theorem lift_exact :
    bill t.lift.weight t.lift.bad * t.copies = bill t.flow t.bad * t.lift.copies := by
  rw [t.cost,Nat.mul_right_comm,Nat.mul_assoc]
  rfl

theorem coupled : Coupled x y t.copies (bill t.flow t.bad) :=
  ⟨t.positive,t.lift,t.lift_exact.le⟩

end Transport

/-- If the transcript partitions determine the public tickets, check
agreement just once per positive unmarked edge, without enumerating
pairs of individual plays. No injectivity of either readout is needed. -/
theorem from_cells (a : I → Option A) (b : R → Option A)
    (source : ∀ u, x u = a (l u)) (target : ∀ v, y v = b (r v))
    (d : Nat) (positive : 0 < d) (flow : I → R → Nat) (bad : Finset (I × R))
    (rows : ∀ i, ∑ j, flow i j = size l i * d)
    (cols : ∀ j, ∑ i, flow i j = size r j * d)
    (ok : ∀ i j, 0 < flow i j → (i,j) ∉ bad → a i ≠ none → b j = a i) :
    Coupled x y d (bill flow bad) := by
  have good (u v : Ω) (pos : 0 < flow (l u) (r v)) (free : (l u,r v) ∉ bad) :
      x u ≠ none → y v = x u := by
    rw [source,target]
    exact ok _ _ pos free
  exact (show Transport x y l r from ⟨d,positive,flow,rows,cols,bad,good⟩).coupled

end Cells

/-- All plays have the same row population. Each link can use its own
integer replication count and unrelated transcript partitions. -/
structure Walk (x y : Ω → Option A) where
  steps : Nat
  play : Nat → Ω → Option A
  copies : Nat → Nat
  missed : Nat → Nat
  start : play 0 = x
  finish : play steps = y
  links : ∀ i < steps, Coupled (play i) (play (i+1)) (copies i) (missed i)

namespace Walk
variable (w : Walk x y)

/-- The denominator for probabilities is card Ω times this product. -/
def common := ∏ i ∈ range w.steps, w.copies i

def total := ∑ i ∈ range w.steps,
  w.missed i * ∏ j ∈ (range w.steps).erase i, w.copies j

theorem positive : 0 < w.common :=
  prod_pos fun i hi => (w.links i (mem_range.mp hi)).1

private theorem sum_bound :
    (∑ i ∈ range w.steps, shortfall (w.play i) (w.play (i+1))) * w.common ≤ w.total := by
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [common,← mul_prod_erase _ w.copies hi,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (w.links i (mem_range.mp hi)).bound

/-- Use each link's exact directed count as the chain cost. The joint
budget controls their sum after clearing denominators. There is no
division, ceiling or normalization to a per-step rate. -/
def chain (scale allowance : Nat) (fit : w.total * scale ≤ allowance * w.common) :
    Chain x y scale allowance where
  steps := w.steps
  play := w.play
  cost i := shortfall (w.play i) (w.play (i+1)) * scale
  start := w.start
  finish := w.finish
  step i _ := (test_iff _ _ _ _).mp le_rfl
  total := by
    apply Nat.le_of_mul_le_mul_right _ w.positive
    rw [← sum_mul,Nat.mul_right_comm]
    exact (Nat.mul_le_mul_right scale w.sum_bound).trans fit

theorem bound {scale allowance : Nat} (fit : w.total * scale ≤ allowance * w.common) :
    shortfall x y * scale ≤ allowance :=
  telescope x y (w.chain scale allowance fit)

end Walk

/-- Direct application with a single coupling and its original denominator. -/
def Coupled.chain {d b : Nat} (h : Coupled x y d b) (scale allowance : Nat)
    (fit : b * scale ≤ allowance * d) : Chain x y scale allowance := by
  let w : Walk x y := {
    steps := 1
    play := fun n => if n = 0 then x else y
    copies := fun _ => d
    missed := fun _ => b
    start := rfl
    finish := rfl
    links := by
      intro i hi
      have : i = 0 := by omega
      subst i
      exact h }
  exact w.chain scale allowance (by simpa [w,Walk.total,Walk.common] using fit)

section Receipt
open Integrated (quota)
variable {C J K L : Type} (coins : Finset C) (e : Nat) (v : Release) (key : Boundary.Hash)
  (game : C → Scenario J K) (plans : C → Plan J) (tag : C → L) {pub : Nat}

theorem row_card : Fintype.card (DecisionTransfer.Row coins e) = coins.card * Fintype.card (Table e) := by
  change Fintype.card (↥coins × Table e) = _
  rw [Fintype.card_prod,Fintype.card_coe]

/-- Exact endpoints of Certificates.Switch, including the complete
external class, release identity and claim on every return. -/
abbrev fixedTicket :=
  ticket (classOf coins e tag)
    (left coins e v key (fun c => gated quota (plans c) (game c)))

abbrev tableTicket :=
  ticket (classOf coins e tag)
    (right coins e v key (fun c => gated quota (plans c) (game c)))

def singleSwitch {d b : Nat}
    (h : Coupled (fixedTicket coins e v key game plans tag)
      (tableTicket coins e v key game plans tag) d b)
    (fit : b * 2^256 ≤ pub * (coins.card * Fintype.card (Table e)) * d) :
    Certificates.Switch coins e v key game plans tag pub :=
  h.chain _ _ fit

variable (walk : Walk (fixedTicket coins e v key game plans tag)
  (tableTicket coins e v key game plans tag))

def toSwitch
    (fit : walk.total * 2^256 ≤ pub * (coins.card * Fintype.card (Table e)) * walk.common) :
    Certificates.Switch coins e v key game plans tag pub :=
  walk.chain _ _ fit

/-- Pass the switch through the pinned fixed-input comparison. This
leaves the public rate and the joint receipt budget as external data. -/
theorem comparison (input : L → GuestInput.Data)
    (fit : walk.total * 2^256 ≤ pub * (coins.card * Fintype.card (Table e)) * walk.common) :
    Comparison coins e v key (GuestInput.gatedGame game tag input quota plans)
      tag (GuestInput.runs ∘ input) pub 0 :=
  Certificates.compare coins e v key game plans tag input
    (toSwitch coins e v key game plans tag walk fit)

end Receipt

#print axioms bill_eq
#print axioms Joint.step
#print axioms Joint.coupled
#print axioms Coupled.bound
#print axioms Coupled.step
#print axioms permuted
#print axioms Transport.lift
#print axioms Transport.lift_exact
#print axioms Transport.coupled
#print axioms from_cells
#print axioms Walk.positive
#print axioms Walk.chain
#print axioms Walk.bound
#print axioms Coupled.chain
#print axioms row_card
#print axioms singleSwitch
#print axioms toSwitch
#print axioms comparison
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.SwitchCoupling
end
