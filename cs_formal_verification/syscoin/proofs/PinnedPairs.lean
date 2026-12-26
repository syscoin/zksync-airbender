import RecordedCalls
import JointImage
import NativeProgram

/-!
SYSCOIN. Relate the 64 pinned words and eight pinned result words to
the actual tagged table coordinates charged in JointImage. A list of
concrete hash results by itself gives no agreement with a sampled table.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section
namespace V33.Pinned.Calls
open NativeSampler.DrawLayout NativeSampler.Joint
open Ledger Ledger.QueryOracle Ledger.QueryOracle.History
open NativeChain (Image Checks)
open scoped Classical
attribute [local irreducible] NativeSampler.limit Fintype.card V33.Pinned.digest

variable {extra : Nat} {D : Type}

def pinned (c : Checks) : Checks := { c with hash := imageHash }

def pair (D : Type) (space : 54 ≤ extra) (i : Image) : Address extra D × Digest :=
  (imageInput D space i, toWords (imageHash i))

variable (space : 54 ≤ extra)

def required (D : Type) (xs : List Image) := xs.map (pair D space)

theorem flatten_same (i : Image) : NativeSampler.Joint.flatten i = V33.Pinned.flatten i := rfl

theorem input_output (i : Image) :
    pair D space i =
      ((Sum.inl (Paired.key extra ((V33.Pinned.flatten i).map word)
        (by rw [List.length_map,image_length]; omega)) : Address extra D),
       fun j => word (V33.Pinned.digest (V33.Pinned.flatten i) j)) := rfl

theorem pair_count (xs : List Image) :
    (required space D xs).length = xs.length := List.length_map _

theorem inside (past : Past (Address extra D) Digest) (xs : List Image) :
    required space D xs ⊆ past ↔ ∀ i ∈ xs, pair D space i ∈ past := by
  constructor
  · exact fun sub i mem => sub (List.mem_map.mpr ⟨i,mem,rfl⟩)
  · intro ok x hx
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hx
    exact ok i h

variable [DecidableEq D]
variable (ask : Strategy (Address extra D) Digest) (q : Nat) (f : Table extra D)

theorem absent (i : Image) :
    pair D space i ∉ QueryOracle.Joint.issued ask f q [] ↔
      imageInput D space i ∉ seen ask f q [] ∨
      f (imageInput D space i) ≠ toWords (imageHash i) := by
  rw [pair,QueryOracle.Joint.issued_pair,not_and_or]

theorem charged_pairs {past : Past (Address extra D) Digest}
    (recorded : QueryOracle.Joint.Recorded ask f q past) {c : Checks}
    {xs : List Image} (included : required space D xs ⊆ past) :
    Realized space ask q f (pinned c) xs := by
  intro i hi
  exact QueryOracle.Joint.agrees ask f recorded ((inside space past xs).mp included i hi)

theorem agreed_iff (c : Checks) (xs : List Image) :
    Realized space ask q f (pinned c) xs ↔
      required space D xs ⊆ QueryOracle.Joint.issued ask f q [] := by
  constructor
  · intro all
    apply (inside space _ _).mpr
    intro i hi
    exact (QueryOracle.Joint.issued_pair ask f q [] _ _).mpr (all i hi)
  · exact charged_pairs space ask q f (List.Subset.refl _)

variable [Fintype D]

theorem pay {past : Past (Address extra D) Digest}
    (recorded : QueryOracle.Joint.Recorded ask f q past) (c : Checks)
    {xs : List Image} (included : required space D xs ⊆ past)
    (collision : ∃ x ∈ xs, ∃ y ∈ xs, imageHash x = imageHash y ∧ x ≠ y) :
    f ∈ QueryOracle.Joint.firstHits ask q localDup :=
  image_event space ask q f (c := pinned c)
    (charged_pairs space ask q f recorded included) collision

/-- Only the two colliding records are needed. A missing pair on an
unrelated image does not cancel a charge for an actual matched pair. -/
theorem two {past : Past (Address extra D) Digest}
    (recorded : QueryOracle.Joint.Recorded ask f q past) (c : Checks) {x y : Image}
    (left : pair D space x ∈ past) (right : pair D space y ∈ past)
    (same : imageHash x = imageHash y) (ne : x ≠ y) :
    f ∈ QueryOracle.Joint.firstHits ask q localDup := by
  refine pay space ask q f recorded c (xs := [x,y]) ?_
    ⟨x,by simp,y,by simp,same,ne⟩
  apply (inside space _ _).mpr
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact left
  · exact right

#print axioms flatten_same
#print axioms input_output
#print axioms pair_count
#print axioms inside
#print axioms absent
#print axioms charged_pairs
#print axioms agreed_iff
#print axioms pay
#print axioms two
end V33.Pinned.Calls
end
