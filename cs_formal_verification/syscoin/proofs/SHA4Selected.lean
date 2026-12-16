import SHA4
import Sha256Group4

/-!
Composition for syscoin/zksync-airbender e39610a689442d72f86576f8684bf3753fe11019.
The active row supplies its own Boolean selector and limbs.
The caller supplies consecutive group IDs and carries the state and schedule.
-/
namespace SHA4.Selected

open Syscoin.SHA256Group4.E39610A6

/-- Exact integer agreement between the selector source and the independent
    32-bit compression table, including the indexing convention. -/
theorem sameTable : ∀ g : Fin 16, ∀ j : Fin 4,
    word g.val j.val = (constants (index g.val j.val)).toNat := by
  decide +kernel

def joinLimbs (lo hi : Nat) : W := BitVec.ofNat 16 hi ++ BitVec.ofNat 16 lo

theorem join_exact {lo hi : Nat} (l : lo < 65536) (h : hi < 65536) :
    (joinLimbs lo hi).toNat = lo + 65536 * hi := by
  change lo < 2^16 at l
  change hi < 2^16 at h
  rw [joinLimbs, BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt l, ← Nat.shiftLeft_add_eq_or_of_lt l,
    Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm]

def rowWord (s : Nat → Bool) (j : Fin 4) : W :=
  joinLimbs (rowLimb s j.val 0) (rowLimb s j.val 1)

/-- This follows for any satisfying selector, including ones not constructed
    by the witness generator. Neither the group range nor high-zero is assumed. -/
theorem selectedWords {s : Nat → Bool} {lo hi : Nat} (h : Row s lo hi) :
    hi = 0 ∧ lo < 16 ∧ ∀ j : Fin 4, rowWord s j = constants (index lo j.val) := by
  obtain ⟨hz, hg, sel⟩ := indexedConstant h
  refine ⟨hz, hg, ?_⟩
  intro j
  obtain ⟨low, high, packed, _⟩ := sel j
  obtain ⟨lowRange, highRange, _⟩ := Syscoin.SHA256Group4.E39610A6.table ⟨lo, hg⟩ j
  apply BitVec.eq_of_toNat_eq
  unfold rowWord
  rw [join_exact (low ▸ lowRange) (high ▸ highRange), packed]
  exact sameTable ⟨lo, hg⟩ j

/-- The row uses local positions 0 to 3. It has no argument for a global
    round number or a constant table beyond the weighted selector expressions. -/
def rowStep (s : Nat → Bool) (input : State × Window) : State × Window :=
  let (v,w) := input
  let v1 := step v  (rowWord s 0) (w 0)
  let v2 := step v1 (rowWord s 1) (w 1)
  let v3 := step v2 (rowWord s 2) (w 2)
  let v4 := step v3 (rowWord s 3) (w 3)
  (v4, appendFour w)

theorem rowStep_eq {s : Nat → Bool} {lo hi : Nat} (h : Row s lo hi)
    (input : State × Window) :
    rowStep s input = group4 constants lo input := by
  have eq := (selectedWords h).2.2
  cases input
  simp only [rowStep, group4, eq]
  rfl

/-- The caller provides the group ID as a 32-bit word, with no assumption
    on the individual decoded limb values beyond the row predicate. -/
def Advances (g : Nat) (input output : State × Window) : Prop :=
  ∃ s lo hi, Row s lo hi ∧ lo + 65536 * hi = g ∧ output = rowStep s input

theorem advances_iff (g : Nat) (input output : State × Window) :
    Advances g input output ↔ g < 16 ∧ output = group4 constants g input := by
  constructor
  · rintro ⟨s, lo, hi, h, id, out⟩
    obtain ⟨zero, bound, _⟩ := selectedWords h
    rw [zero, Nat.mul_zero, Nat.add_zero] at id
    subst g
    exact ⟨bound, out.trans (rowStep_eq h input)⟩
  · rintro ⟨bound, out⟩
    have h := attainable ⟨g, bound⟩
    exact ⟨_, _, _, h, by simp, out.trans (rowStep_eq h input).symm⟩

abbrev Path := Fin 17 → State × Window

structure Legal (m : Window) (iv : State) (t : Path) : Prop where
  start : t 0 = (iv, m)
  next : ∀ g : Fin 16, Advances g.val (t g.castSucc) (t g.succ)

def expected (m : Window) (iv : State) : Path := fun i => groupRun constants m iv i.val

theorem paths_iff (m : Window) (iv : State) (t : Path) :
    Legal m iv t ↔ t = expected m iv := by
  constructor
  · intro h
    funext i
    induction i using Fin.induction with
    | zero => exact h.start
    | succ i ih =>
      rw [((advances_iff _ _ _).mp (h.next i)).2, ih]
      rfl
  · rintro rfl
    refine ⟨rfl, ?_⟩
    intro g
    exact (advances_iff _ _ _).mpr ⟨g.isLt, rfl⟩

theorem legal_exists (m : Window) (iv : State) : Legal m iv (expected m iv) :=
  (paths_iff m iv _).mpr rfl

theorem everyPrefix {m : Window} {iv : State} {t : Path} (h : Legal m iv t) (i : Fin 17) :
    t i = (reference constants m iv (i.val*4), window m (i.val*4)) := by
  rw [(paths_iff m iv t).mp h]
  exact invariant constants m iv i.val

theorem read_word {m : Window} {iv : State} {t : Path} (h : Legal m iv t)
    (g : Fin 16) (j : Fin 4) :
    (t g.castSucc).2 (j.castLE (by decide : 4 ≤ 16)) = expanded m (index g.val j.val) := by
  rw [everyPrefix h]
  rfl

/-- For any allowed row at the requested position, both its input words
    use the same absolute round. The decoded constant also inherits the
    exact integer cube-root certificate for the supplied seed-table entry. -/
theorem round_inputs {m : Window} {iv : State} {t : Path} (h : Legal m iv t)
    (g : Fin 16) (j : Fin 4) {s : Nat → Bool} {lo hi : Nat} (r : Row s lo hi)
    (id : lo + 65536 * hi = g.val) :
    let n := index g.val j.val
    n < 64 ∧ (rowWord s j, (t g.castSucc).2 (j.castLE (by decide : 4 ≤ 16))) =
      (constants n, expanded m n) ∧
    cubeSpec (primeTable[n]?.getD 0) (rowWord s j).toNat := by
  obtain ⟨hz, _, eq⟩ := selectedWords r
  rw [hz, Nat.mul_zero, Nat.add_zero] at id
  subst lo
  dsimp only
  rw [eq, read_word h, ← sameTable g j]
  exact ⟨(within_table _ _ g.isLt j.isLt).1, rfl,
    (Syscoin.SHA256Group4.E39610A6.table g j).2.2.2⟩

theorem selected_compression {m : Window} {iv : State} {t : Path} (h : Legal m iv t) :
    (feed iv (t 16).1, (t 16).2) =
      (compress constants m iv, fun i => expanded m (64+i.val)) := by
  rw [everyPrefix h]
  rfl

#print axioms sameTable
#print axioms join_exact
#print axioms selectedWords
#print axioms advances_iff
#print axioms paths_iff
#print axioms legal_exists
#print axioms everyPrefix
#print axioms read_word
#print axioms round_inputs
#print axioms selected_compression

end SHA4.Selected
