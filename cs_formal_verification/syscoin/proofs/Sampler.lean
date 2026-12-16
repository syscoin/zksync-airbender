import Std
set_option autoImplicit false

/-!
SYSCOIN: The native transcript consumes one u32 per BabyBear coefficient.
Model the two conditional subtractions in field/src/baby_bear/base.rs and
the six independent word slots of transcript/src/blake2s.rs. These are counts
of possible inputs. Interpreting them as probabilities requires a uniform
distribution on the entire input block, conditional on the prior transcript.
-/
namespace NativeSampler

def p : Nat := 2013265921
def limit : Nat := 2^32
def subtract (x : Nat) := if x ≥ p then x - p else x
def reduce (x : Nat) := subtract (subtract x)

theorem reduction (x : Nat) (h : x < limit) :
    reduce x = x % p ∧ reduce x < p ∧
      (x = reduce x ∨ x = reduce x + p ∨ x = reduce x + 2*p) := by
  have hlim : limit = 4294967296 := by decide +kernel
  unfold reduce subtract
  unfold p
  split
  · split <;> omega
  · omega

/-- The list may overcount near the top of the u32 range. -/
def candidates : List Nat → List (List Nat)
  | [] => [[]]
  | y :: ys =>
    let tail := candidates ys
    tail.map (y :: ·) ++ tail.map ((y+p) :: ·) ++ tail.map ((y+2*p) :: ·)

theorem candidates_count (ys : List Nat) : (candidates ys).length = 3 ^ ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [candidates, List.length_append, List.length_map, ih, List.length_cons, Nat.pow_succ]
    omega

theorem covers (xs : List Nat) (h : ∀ x ∈ xs, x < limit) :
    xs ∈ candidates (xs.map reduce) := by
  induction xs with
  | nil => simp [candidates]
  | cons x xs ih =>
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hx := (reduction x (h x (List.mem_cons_self ..))).2.2
    simp only [List.map_cons, candidates, List.mem_append, List.mem_map]
    rcases hx with eq | eq | eq
    · exact Or.inl (Or.inl ⟨_, ht, congrArg (· :: xs) eq.symm⟩)
    · exact Or.inl (Or.inr ⟨_, ht, congrArg (· :: xs) eq.symm⟩)
    · exact Or.inr ⟨_, ht, congrArg (· :: xs) eq.symm⟩

def coversTargets (roots : List (List Nat)) := roots.flatMap candidates

theorem six_word_mass (roots inputs : List (List Nat))
    (size : ∀ r ∈ roots, r.length = 6)
    (unique : inputs.Nodup)
    (domain : ∀ xs ∈ inputs, ∀ x ∈ xs, x < limit)
    (hit : ∀ xs ∈ inputs, xs.map reduce ∈ roots) :
    inputs.length ≤ 729 * roots.length := by
  have sub : inputs ⊆ coversTargets roots := fun xs hi =>
    List.mem_flatMap.mpr ⟨_, hit xs hi, covers xs (domain xs hi)⟩
  refine Nat.le_trans (unique.length_le_of_subset sub) ?_
  clear sub hit
  induction roots with
  | nil => simp [coversTargets]
  | cons r rs ih =>
    have hs := size r (List.mem_cons_self ..)
    have tail := ih (fun t ht => size t (List.mem_cons_of_mem _ ht))
    have hn : 3 ^ 6 = 729 := by decide +kernel
    unfold coversTargets at *
    rw [List.flatMap_cons, List.length_append, candidates_count, hs, hn, List.length_cons]
    omega

theorem ext6_scale : limit ^ 6 = 2 ^ 192 := by decide +kernel

#print axioms reduction
#print axioms candidates_count
#print axioms covers
#print axioms six_word_mass
#print axioms ext6_scale

end NativeSampler
