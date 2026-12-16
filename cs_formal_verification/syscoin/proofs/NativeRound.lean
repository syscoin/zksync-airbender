import NC4Replay
import BabyBear6Encoding
import Adaptive
import Budget

/-!
SYSCOIN: Relate arbitrary accepted NC4 coefficient streams to the sumcheck
round used by the native verifier. The stream is a list of canonical Ext6
values after word decoding. Fresh draws in the counting theorem are ideal
six-word samples. No transcript or work-factor assumption is derived here.
-/
set_option autoImplicit false
namespace NC4

variable {K : Type} [Lean.Grind.Field K] [DecidableEq K]

omit [DecidableEq K] in
theorem whir_stream {q a b c : K} {wire rest : List K}
    (h : readWhir q wire = some ((a,b,c),rest)) :
    wire = a :: b :: rest ∧ a + (a + b + c) = q := by
  rcases wire with _ | ⟨u, _ | ⟨v, xs⟩⟩
  · contradiction
  · contradiction
  simp only [readWhir, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  exact ⟨rfl, (quadratic _ _ _ _).mp rfl⟩

theorem gkr_stream {q w a b c d : K} {wire rest : List K}
    (h : checkedGkr q w wire = some ((a,b,c,d),rest)) :
    wire = retained w a b c d rest ∧ (a + (a + b + c + d)) * w = q := by
  have read : readGkr q w wire = some ((a,b,c,d),rest) := by
    unfold checkedGkr at h
    cases e : readGkr q w wire with
    | none => simp [e] at h
    | some v =>
      obtain ⟨⟨i,j,k,l⟩, tail⟩ := v
      simp only [e, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · exact h
      · contradiction
  have back : wire = retained w a b c d rest := by
    rcases wire with _ | ⟨u, _ | ⟨v, _ | ⟨t, xs⟩⟩⟩
    · simp [readGkr] at read
    · simp [readGkr] at read
    · simp [readGkr] at read
    by_cases z : w = 0
    · cases xs <;> simp [readGkr, z] at read
      rcases read with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩
      simp [retained, z]
    · simp [readGkr, z] at read
      rcases read with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩
      simp [retained, z]
  exact ⟨back, (gkr_exact _ _ _ _ _ _ _).mp (back ▸ h)⟩

#print axioms whir_stream
#print axioms gkr_stream
end NC4


namespace Syscoin.BabyBear6.E39610A6.Native
noncomputable section

attribute [local instance] pPrime quadFact cubicFact
open Polynomial NativeSampler
open scoped Classical

/-- Inputs fixed by the transcript before the next draw. The true polynomial is
a parameter. A proof that the circuit layer induces it is a separate obligation. -/
structure RoundData where
  claim : L
  weight : L
  coord : L
  a : L
  b : L
  c : L
  d : L
  wire : List L
  rest : List L
  actual : L[X]
  decoded : NC4.checkedGkr claim weight wire = some ((a,b,c,d),rest)
  short : actual.natDegree ≤ 3
  mismatch : claim ≠ (actual.eval 0 + actual.eval 1) * weight

namespace RoundData

theorem endpoints (s : RoundData) :
    ((NativeSampler.cubic s.a s.b s.c s.d).eval 0 +
     (NativeSampler.cubic s.a s.b s.c s.d).eval 1) * s.weight = s.claim := by
  rw [cubic_eval, cubic_eval]
  exact Eq.trans (by ring) (NC4.gkr_stream s.decoded).2

theorem active (s : RoundData) : s.weight ≠ 0 := by
  intro h
  apply s.mismatch
  rw [← s.endpoints, h, mul_zero, mul_zero]

def term (s : RoundData) : Discrepancy L where
  proposed := NativeSampler.cubic s.a s.b s.c s.d
  actual := s.actual
  weight := s.weight
  coordinate := s.coord
  short₁ := cubic_degree _ _ _ _
  short₂ := s.short
  different := by rw [s.endpoints]; exact s.mismatch

/-- The equality-factor update has the same order as the verifier's
Horner evaluation. Nonzero weights follow from the accepted mismatch. -/
theorem collision (s : RoundData) (r : L) :
    (s.a + (s.b + (s.c + s.d * r) * r) * r) *
      (s.weight * (r * s.coord + r * s.coord - r - s.coord + 1)) =
    s.actual.eval r * (s.weight * (r * s.coord + r * s.coord - r - s.coord + 1)) ↔
    s.term.zeroAt r := by
  rw [← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero, mul_eq_zero]
  simp only [Discrepancy.zeroAt, term, cubic_eval, s.active, false_or]

end RoundData

def affectedRuns (next : List (List Nat) → Option RoundData) (n : Nat) : Nat :=
  affected (NativeSampler.support limit)
    (fun past => exceptional encoding ((next past).map RoundData.term)) n []

theorem adaptive_component (next : List (List Nat) → Option RoundData)
    (k : Ledger.Kind) {n : Nat} (charged : 4 * n ≤ (Ledger.table .ff09 k).layer) :
    affectedRuns next n * 2 ^ 209 ≤ Ledger.cost .ff09 k * (2 ^ 192) ^ n := by
  let t := Ledger.table .ff09 k
  have h : affectedRuns next n * 2 ^ 192 ≤ n * (729 * 4) * (2 ^ 192) ^ n :=
    gkr_count encoding (fun past => (next past).map RoundData.term) n
  have cap : n * (729 * 4) * 2^17 ≤ Ledger.cost .ff09 k := by
    calc
      _ = 729 * (4 * n * 2^17) := by ring
      _ ≤ 729 * (t.layer * 2^17) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ charged)
      _ ≤ Ledger.cost .ff09 k := by
          unfold t Ledger.cost
          simp only [Nat.mul_add]
          omega
  calc
    _ = (affectedRuns next n * 2 ^ 192) * 2 ^ 17 := by rw [Nat.mul_assoc]; rfl
    _ ≤ (n * (729 * 4) * (2 ^ 192) ^ n) * 2 ^ 17 := Nat.mul_le_mul_right _ h
    _ = n * (729 * 4) * 2 ^ 17 * (2 ^ 192) ^ n := Nat.mul_right_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ cap

#print axioms RoundData.endpoints
#print axioms RoundData.active
#print axioms RoundData.collision
#print axioms adaptive_component

end
end Syscoin.BabyBear6.E39610A6.Native
