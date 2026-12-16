import NC4Tail
import NC4Coeff

/-!
SYSCOIN. Connect the executable six-word add/subtract path to BabyBear6.
The nonunit normalization is an operation on the proved mathematical field.
This does not model the Rust multiplication/inversion implementation.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace NC4.Sidecar.Coef
open NC4.Raw NC4.Replay Syscoin.BabyBear6.E39610A6 Syscoin.BabyBear6.E39610A6.Native
open scoped Classical
noncomputable section
attribute [local instance] pPrime quadFact cubicFact

def coord (x : L) (i : Fin 6) : F :=
  coeff x ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩

theorem inferred_at (x : L) (i : Fin 6) : inferred x i = store (coord x i) := by
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem store_val (x : F) : (store x).toNat = raw x := by
  rw [store, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_trans (raw_bound _) (by decide : NativeSampler.p < 2 ^ 32)

theorem store_bound (x : F) : (store x).toNat < p := by
  rw [store_val]
  exact raw_bound x

theorem valid_inferred (x : L) : valid (inferred x) := by
  intro i
  rw [inferred_at]
  exact store_bound _

theorem store_add (x y : F) : addWord (store x) (store y) = store (x + y) := by
  apply BitVec.eq_of_toNat_eq
  rw [add_word (store_bound x) (store_bound y), store_val, store_val, store_val]
  unfold raw
  rw [add_mul, ZMod.val_add]
  rfl

theorem inferred_add (x y : L) : add (inferred x) (inferred y) = inferred (x + y) := by
  funext i
  simp only [add, inferred_at, store_add, coord, coeff, map_add, Pi.add_apply]

theorem inferred_sub (x y : L) : sub (inferred x) (inferred y) = inferred (x - y) := by
  apply (sub_eq (valid_inferred x) (valid_inferred y) (valid_inferred (x - y))).mpr
  rw [inferred_add, add_comm, sub_add_cancel]

theorem raw2 (q a b : L) :
    tail2 (inferred q) (inferred a) (inferred b) = inferred (tail₂ q a b) := by
  simp only [tail2, inferred_sub, tail₂]

theorem raw3 (q w a b c : L) :
    tail3 (inferred (if w = 1 then q else q * w⁻¹)) (inferred a) (inferred b) (inferred c)
    = inferred (tail₃ q w a b c) := by
  simp only [tail3, raw2, inferred_sub, tail₃]

theorem explicit2 (q a b : L) (ws extra : Words) :
    skip (List.ofFn (tail2 (inferred q) (inferred a) (inferred b))) (ws ++ extra) = some extra ↔
      canonical ws ∧ a + (a + b + value ws) = q := by
  rw [raw2, quadratic_raw]

theorem explicit3 (q w a b c : L) (nz : w ≠ 0) (ws extra : Words) :
    skip (List.ofFn (tail3 (inferred (if w = 1 then q else q * w⁻¹))
        (inferred a) (inferred b) (inferred c))) (ws ++ extra) = some extra ↔
      canonical ws ∧ (a + (a + b + c + value ws)) * w = q := by
  rw [raw3, cubic_raw _ _ _ _ _ nz]

def zeroWords : Tail := fun _ => 0
def oneWords : Tail := fun i => if i.val = 0 then 268435454 else 0

theorem inferred_zero : inferred 0 = zeroWords := by
  have E : triple (pair 0 0) (pair 0 0) (pair 0 0) = 0 := by
    simp [triple_eq, pair_eq]
  have V : raw 0 = 0 := by simp [raw]
  apply List.ofFn_injective
  rw [inferred_words, packet, ← E, six_coeffs, V]
  rfl

theorem inferred_one : inferred 1 = oneWords := by
  have E : triple (pair 1 0) (pair 0 0) (pair 0 0) = 1 := by
    simp [triple_eq, pair_eq]
  have Z : raw 0 = 0 := by simp [raw]
  have V : raw 1 = 268435454 := by
    have h := raw_standard 1
    rw [Nat.cast_one] at h
    exact h.trans (by decide)
  apply List.ofFn_injective
  rw [inferred_words, packet, ← E, six_coeffs, V, Z]
  rfl

theorem inferred_eq {x y : L} : inferred x = inferred y ↔ x = y := by
  constructor
  · intro h
    apply packet_injective.mp
    rw [← inferred_words, ← inferred_words, h]
  · exact congrArg inferred

theorem eq_zero (x : L) : List.ofFn (inferred x) == List.ofFn zeroWords ↔ x = 0 := by
  rw [beq_iff_eq, ← inferred_zero, inferred_words, inferred_words, packet_injective]

theorem eq_one (x : L) : List.ofFn (inferred x) == List.ofFn oneWords ↔ x = 1 := by
  rw [beq_iff_eq, ← inferred_one, inferred_words, inferred_words, packet_injective]

abbrev Normalize := Tail → Tail → Option Tail

/-- A nonunit normalizer must supply the unique canonical quotient.
    No premise is needed at zero or one. -/
def divisionOK (f : Normalize) : Prop :=
  ∀ q w : L, w ≠ 0 → w ≠ 1 → ∃ x : L,
    f (inferred q) (inferred w) = some (inferred x) ∧ x * w = q

def mathematical : Normalize := fun q w =>
  some (inferred (value (List.ofFn q) * (value (List.ofFn w))⁻¹))

theorem mathematical_ok : divisionOK mathematical := by
  intro q w nz ne
  refine ⟨q * w⁻¹, ?_, ?_⟩
  · rw [mathematical, inferred_words, inferred_words, decode_packet, decode_packet]
  · rw [mul_assoc, inv_mul_cancel₀ nz, mul_one]

/-- At zero, or when inverse returns None, the generated caller explicitly reads
    all four coefficients. At one the inversion is never called. -/
def normalizeGkr (f : Normalize) (q w : Tail) : Option Tail :=
  if List.ofFn w == List.ofFn zeroWords then none
  else if List.ofFn w == List.ofFn oneWords then some q
  else f q w

theorem at_zero (f : Normalize) (q : Tail) : normalizeGkr f q zeroWords = none := by
  simp [normalizeGkr]

theorem at_one (f : Normalize) (q : Tail) : normalizeGkr f q oneWords = some q := by
  have e : ¬(List.ofFn oneWords == List.ofFn zeroWords) := by decide
  rw [normalizeGkr, ite_eq_right e, ite_eq_left (by decide)]

theorem normalizes (f : Normalize) (ok : divisionOK f) (q w : L) :
    normalizeGkr f (inferred q) (inferred w) =
      if w = 0 then none else some (inferred (if w = 1 then q else q * w⁻¹)) := by
  simp only [normalizeGkr, eq_zero, eq_one]
  by_cases nz : w = 0
  · simp only [nz, ite_true]
  by_cases ne : w = 1
  · simp only [ne, one_ne_zero, ite_false, ite_true]
  obtain ⟨x, e, h⟩ := ok q w nz ne
  rw [ite_eq_right nz, ite_eq_right nz, ite_eq_right ne, e,
      (NC4.normalize q w x nz).mpr h]

variable {T : Type}

def normalizedBlock (q w : L) (k : Block L → Plan T) (answer : Option Tail) : Plan T :=
  match answer with
      | none =>
          read6 fun a => read6 fun b => read6 fun c => read6 fun d =>
            checkedBlock (.gkr q w) k (.gkr a b c d)
      | some n =>
          read6 fun a => read6 fun b => read6 fun c =>
            let t := tail3 n (inferred a) (inferred b) (inferred c)
            .infer t (checkedBlock (.gkr q w) k (.gkr a b c (value (List.ofFn t))))

def wordBlock (f : Normalize) (req : Request L) (k : Block L → Plan T) : Plan T :=
  match req with
  | .whir q =>
      read6 fun a => read6 fun b =>
        let t := tail2 (inferred q) (inferred a) (inferred b)
        .infer t (checkedBlock req k (.whir a b (value (List.ofFn t))))
  | .gkr q w => normalizedBlock q w k (normalizeGkr f (inferred q) (inferred w))

theorem whirBlock_eq (f : Normalize) (q : L) (k : Block L → Plan T) :
    wordBlock f (.whir q) k = oneBlock (.whir q) k := by
  unfold wordBlock oneBlock
  apply congrArg read6
  funext a
  apply congrArg read6
  funext b
  simp only [raw2, inferred_words, decode_packet]

theorem wordBlock_eq (f : Normalize) (ok : divisionOK f)
    (req : Request L) (k : Block L → Plan T) :
    wordBlock f req k = oneBlock req k := by
  cases req with
  | whir q => exact whirBlock_eq _ _ _
  | gkr q w =>
    simp only [wordBlock, oneBlock]
    have norm := normalizes f ok q w
    by_cases zero : w = 0
    · rw [ite_eq_left zero] at norm
      rw [norm, ite_eq_left zero]
      rfl
    · rw [ite_eq_right zero] at norm
      rw [norm, ite_eq_right zero]
      simp only [normalizedBlock]
      apply congrArg read6
      funext a
      apply congrArg read6
      funext b
      apply congrArg read6
      funext c
      simp only [raw3, inferred_words, decode_packet]

#print axioms inferred_at
#print axioms inferred_sub
#print axioms explicit2
#print axioms explicit3
#print axioms mathematical_ok
#print axioms at_zero
#print axioms at_one
#print axioms normalizes
#print axioms whirBlock_eq
#print axioms wordBlock_eq

end
end NC4.Sidecar.Coef
