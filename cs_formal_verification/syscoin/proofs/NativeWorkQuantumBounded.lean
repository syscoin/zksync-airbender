import NativeWorkQuantum

/-!
FF09. Replace only the outside-address part of the ideal single-block
simulation. A coherent XOR call permutes the row and column of a
density matrix. Each coefficient in this step reads at most two
outside coordinates. Arbitrary intervening linear maps may mix all
matrix entries. No path or input is measured in this argument.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.Bounded
open Finset NativeSampler.DrawLayout
open scoped Classical
attribute [local irreducible] Fintype.card

abbrev Outside := {a : Address // decode a = none}
local instance outsideFinite : Fintype Outside := Fintype.ofFinite _
local instance resultFinite : Fintype (BitVec 32) := responseFinite

variable {R : Type} [Field R]

/-- Individual summands are local. A whole state need not be. -/
def Local (k : Nat) (f : Spare → R) : Prop :=
  ∃ s : Finset Outside, s.card ≤ k ∧ ∀ x y : Spare, (∀ a ∈ s, x a = y a) → f x = f y

inductive Span (k : Nat) : (Spare → R) → Prop where
  | term {f} : Local k f → Span k f
  | plus {f g} : Span k f → Span k g → Span k (fun x => f x + g x)

theorem constant (k : Nat) (v : R) : Span k (fun _ => v) :=
  .term ⟨∅,by simp,fun _ _ _ => rfl⟩

theorem over_sum {I : Type} [Fintype I] {k : Nat} (f : I → Spare → R)
    (h : ∀ i, Span k (f i)) : Span k (fun x => ∑ i, f i x) := by
  suffices ∀ s : Finset I, Span k (fun x => ∑ i ∈ s, f i x) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using constant k (0 : R)
  | @insert i s ne ih =>
    simp only [sum_insert ne]
    exact .plus (h i) ih

theorem times {k l : Nat} {f g : Spare → R} (small : Local k f) (h : Span l g) :
    Span (k+l) (fun x => f x * g x) := by
  obtain ⟨s,hs,fs⟩ := small
  induction h with
  | term hg =>
    obtain ⟨t,ht,gt⟩ := hg
    refine .term ⟨s ∪ t,(card_union_le _ _).trans (Nat.add_le_add hs ht),?_⟩
    intro x y same
    dsimp only
    rw [fs x y (fun a ha => same a (mem_union_left _ ha)),
      gt x y (fun a ha => same a (mem_union_right _ ha))]
  | plus _ _ ih jh =>
    simp only [mul_add]
    exact .plus ih jh

def touched : Port → Finset Outside
  | .inl _ => ∅
  | .inr a => if h : decode a = none then {⟨a,h⟩} else ∅

theorem at_most_one (p : Port) : (touched p).card ≤ 1 := by
  cases p with
  | inl => simp [touched]
  | inr a =>
    simp only [touched]
    split
    · exact le_of_eq (card_singleton _)
    · exact Nat.zero_le _

theorem reply (t : Table 0) (p : Port) (x y : Spare)
    (h : ∀ a ∈ touched p, x a = y a) : ideal (t,x) p = ideal (t,y) p := by
  cases p with
  | inl => rfl
  | inr a =>
    change simulate (t,x) a = simulate (t,y) a
    unfold simulate
    split
    · rename_i he
      exact h ⟨a,he⟩ (by simp [touched,he])
    · rfl

variable {W : Type}
abbrev Cell (W : Type) := Basis W × Basis W

def permute (u : Port → Digest) (b : Cell W) : Cell W :=
  (toggle u b.1,toggle u b.2)

theorem permute_eq (t : Table 0) (b : Basis W) (x y : Spare)
    (h : ∀ a ∈ touched b.1, x a = y a) :
    toggle (ideal (t,x)) b = toggle (ideal (t,y)) b := by
  unfold toggle
  rw [reply t b.1 x y h]

omit [Field R] in
/-- The inverse basis permutation moves an input matrix unit at i
to the same index as the forward permutation, by reversibility. -/
theorem coefficient (t : Table 0) (L : Cell W → R) (i : Cell W) :
    Local 2 (fun x => L (permute (ideal (t,x)) i)) := by
  refine ⟨touched i.1.1 ∪ touched i.2.1,(card_union_le _ _).trans
    (Nat.add_le_add (at_most_one _) (at_most_one _)),?_⟩
  intro x y same
  dsimp only [permute]
  rw [permute_eq t i.1 x y (fun a ha => same a (mem_union_left _ ha)),
      permute_eq t i.2 x y (fun a ha => same a (mem_union_right _ ha))]

variable [Fintype W]

/-- Each matrix represents an arbitrary linear map after one call.
The first operation in the list acts last. A measurement (including
a decision flag) can be included in the last linear map. -/
def run (u : Port → Digest) (init : Cell W → R) :
    List (Cell W → Cell W → R) → Cell W → R
  | [], i => init i
  | L :: rest, i => ∑ j, L i (permute u j) * run u init rest j

theorem dependence (t : Table 0) (init : Cell W → R)
    (ops : List (Cell W → Cell W → R)) (i : Cell W) :
    Span (2 * ops.length) (fun x => run (ideal (t,x)) init ops i) := by
  induction ops generalizing i with
  | nil => exact constant _ _
  | cons L rest ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    simp only [run]
    exact over_sum (fun j x => L i (permute (ideal (t,x)) j) *
      run (ideal (t,x)) init rest j)
      (fun j => times (coefficient t (L i) j) (ih j))

variable {I : Type} [Fintype I]

/-- Exact equality of marginals on at most k outside slots, with
multiplicity in the seed space. The work oracle is still uniform. -/
def Matches (R : Type) [Field R] (k : Nat) (gen : I → Spare) : Prop :=
  ∀ f : Spare → R, Local k f →
    (∑ i, f (gen i)) * (Fintype.card Spare : R) =
      (∑ x : Spare, f x) * (Fintype.card I : R)

theorem extend {k : Nat} {gen : I → Spare} (h : Matches R k gen)
    {f : Spare → R} (p : Span k f) :
    (∑ i, f (gen i)) * (Fintype.card Spare : R) =
      (∑ x : Spare, f x) * (Fintype.card I : R) := by
  induction p with
  | term localTerm => exact h _ localTerm
  | plus _ _ ih jh => rw [sum_add_distrib,sum_add_distrib,add_mul,add_mul,ih,jh]

theorem bounded (t : Table 0) (init : Cell W → R)
    (ops : List (Cell W → Cell W → R)) (i : Cell W) (gen : I → Spare)
    (h : Matches R (2 * ops.length) gen) :
    (∑ s, run (ideal (t,gen s)) init ops i) * (Fintype.card Spare : R) =
      (∑ x : Spare, run (ideal (t,x)) init ops i) * (Fintype.card I : R) :=
  extend h (dependence t init ops i)

theorem joint (init : Cell W → R) (ops : List (Cell W → Cell W → R)) (i : Cell W)
    (gen : I → Spare) (h : Matches R (2 * ops.length) gen) :
    (∑ t : Table 0, ∑ s : I, run (ideal (t,gen s)) init ops i) * (Fintype.card Spare : R) =
      (∑ f : Primitive, run (real f) init ops i) * (Fintype.card I : R) := by
  have changeTable : (∑ f : Primitive, run (real f) init ops i) =
      ∑ w : World, run (ideal w) init ops i := by
    apply Fintype.sum_equiv splitOracle
    intro f
    rw [coherent]
  rw [changeTable,Fintype.sum_prod_type,sum_mul,sum_mul]
  exact sum_congr rfl (fun t _ => bounded t init ops i gen h)

theorem normalized [Nonempty I] [CharZero R] (init : Cell W → R)
    (ops : List (Cell W → Cell W → R)) (i : Cell W)
    (gen : I → Spare) (h : Matches R (2 * ops.length) gen) :
    (∑ t : Table 0, ∑ s : I, run (ideal (t,gen s)) init ops i) /
      ((Fintype.card (Table 0) : R) * Fintype.card I) =
      (∑ f : Primitive, run (real f) init ops i) / (Fintype.card Primitive : R) := by
  have nz : ∀ (A : Type) [Fintype A] [Nonempty A], (Fintype.card A : R) ≠ 0 := by
    intro A _ _
    exact Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  let _ : Nonempty Word := ⟨⟨0,by decide⟩⟩
  have eq := joint init ops i gen h
  apply (div_eq_div_iff (mul_ne_zero (nz (Table 0)) (nz I)) (nz Primitive)).mpr
  rw [Fintype.card_congr splitOracle, Fintype.card_prod, Nat.cast_mul]
  rw [← mul_assoc, mul_right_comm, eq, mul_assoc, mul_comm (Fintype.card I : R)]

#print axioms constant
#print axioms over_sum
#print axioms times
#print axioms at_most_one
#print axioms reply
#print axioms permute_eq
#print axioms coefficient
#print axioms dependence
#print axioms extend
#print axioms bounded
#print axioms joint
#print axioms normalized

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.Bounded
end
