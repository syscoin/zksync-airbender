import PinnedPairs
import NativeReadRoot

/-!
SYSCOIN. Charge a collision on the actual retained outer step, selected
child occurrence and its earlier images when the two concrete pairs are
recorded. Otherwise retain a specific unmatched colliding pair.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
noncomputable section
namespace V33.Pinned.Calls
open RetainedEpilogue RetainedEpilogue.Root
open NativeChain (Image Projection Checks)
open NativeSampler.DrawLayout NativeSampler.Joint
open Ledger.QueryOracle Ledger.QueryOracle.History
open scoped Classical
attribute [local irreducible] NativeSampler.limit Fintype.card V33.Pinned.digest

variable {extra : Nat} {D A B K : Type} (space : 54 ≤ extra)

def imagesOf (p : Projection K) (node : K) (s : Slice A B) (r : Nat) :=
  scope p node V33.Pinned.digest s approved r

def pathPairs (D : Type) (p : Projection K) (node : K) (s : Slice A B) (r : Nat) :=
  required space D (imagesOf p node s r)

theorem order (p : Projection K) (node : K) (s : Slice A B) (r : Nat) :
    pathPairs space D p node s r =
      pair D space approved ::
      pair D space (NativeChain.record (prev (r-1)) (image s.xs)
        (RetainedEpilogue.program V33.Pinned.digest s.h)) ::
      pair D space (image s.xs) ::
      required space D (NativeChain.images p 10 node) := rfl

theorem length (p : Projection K) (node : K) (s : Slice A B) (r : Nat) :
    (pathPairs space D p node s r).length = (NativeChain.images p 10 node).length + 3 := by
  rw [order,List.length_cons,List.length_cons,List.length_cons,pair_count]

variable [DecidableEq D] [Fintype D]
variable (ask : Strategy (Address extra D) Digest) (q : Nat) (f : Table extra D)
    (past : Past (Address extra D) Digest)

def PricedOrMissing (xs : List Image) : Prop :=
  (required space D xs).length ≤ 20 ∧
  ∃ x ∈ xs, ∃ y ∈ xs, imageHash x = imageHash y ∧ x ≠ y ∧
    (f ∈ Ledger.QueryOracle.Joint.firstHits ask q localDup ∨
      pair D space x ∉ past ∨ pair D space y ∉ past)

theorem lift_collision (known : Ledger.QueryOracle.Joint.Recorded ask f q past)
    (c : Checks) {xs : List Image}
    (evidence : xs.length ≤ 20 ∧ ∃ x ∈ xs, ∃ y ∈ xs, imageHash x = imageHash y ∧ x ≠ y) :
    PricedOrMissing space ask q f past xs := by
  obtain ⟨cap,x,xs',y,ys',same,ne⟩ := evidence
  refine ⟨(pair_count space (D := D) xs).le.trans cap,x,xs',y,ys',same,ne,?_⟩
  by_cases a : pair D space x ∈ past
  · by_cases b : pair D space y ∈ past
    · exact Or.inl (two space ask q f known c a b same ne)
    · exact Or.inr (Or.inr b)
  · exact Or.inr (Or.inl a)

theorem covered {xs : List Image}
    (checked : PricedOrMissing space ask q f past xs)
    (all : required space D xs ⊆ past) :
    f ∈ Ledger.QueryOracle.Joint.firstHits ask q localDup := by
  obtain ⟨_,x,hx,y,hy,_,_,ok|left|right⟩ := checked
  · exact ok
  · exact (left ((inside space past xs).mp all x hx)).elim
  · exact (right ((inside space past xs).mp all y hy)).elim

def Different (i : Image) : Prop :=
  imageInput D space i ∉ seen ask f q [] ∨
  f (imageInput D space i) ≠ toWords (imageHash i)

/-- With the complete transcript, the only unpaid possibility here is
an unqueried input or an answer inconsistent with the pinned hash. -/
theorem exact_gap {xs : List Image}
    (checked : PricedOrMissing space ask q f (Ledger.QueryOracle.Joint.issued ask f q []) xs)
    (unpaid : f ∉ Ledger.QueryOracle.Joint.firstHits ask q localDup) :
    ∃ x ∈ xs, ∃ y ∈ xs, imageHash x = imageHash y ∧ x ≠ y ∧
      (Different space ask q f x ∨ Different space ask q f y) := by
  obtain ⟨_,x,hx,y,hy,e,ne,cases⟩ := checked
  refine ⟨x,hx,y,hy,e,ne,?_⟩
  exact Or.imp (absent space ask q f x).mp (absent space ask q f y).mp
    (cases.resolve_left unpaid)

theorem slice_event (known : Ledger.QueryOracle.Joint.Recorded ask f q past)
    (c : Checks) (p : Projection K) (node : K) (s : Slice A B) (r : Nat)
    (matched : pathPairs space D p node s r ⊆ past)
    (collision : let xs := scope p node V33.Pinned.digest s approved r
                 ∃ x ∈ xs, ∃ y ∈ xs, imageHash x = imageHash y ∧ x ≠ y) :
    f ∈ Ledger.QueryOracle.Joint.firstHits ask q localDup :=
  pay space ask q f known c matched collision

#print axioms order
#print axioms length
#print axioms lift_collision
#print axioms covered
#print axioms exact_gap
#print axioms slice_event
end V33.Pinned.Calls
end
