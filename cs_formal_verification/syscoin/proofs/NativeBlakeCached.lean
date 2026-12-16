import NativeBlakeLookup
import NativeGatePermutation

/-! SYSCOIN. The generated terminal layer verifies a contiguous set of
88 permutation cache relations and the timestamp polynomial on the first
20 coordinates. Real input widths are required before indexing. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace RetainedEpilogue.Unified.Delegation.Gate
open NC4.Sidecar (Words)
open Ext

def rawPermutation : String := include_str "gate_permutation.rs"
def rawTimestamp : String := include_str "gate_timestamp.rs"

elab "permutationRows" : term => do
  let some cs := Gkr.Permutation.parse rawPermutation | throwError "Blake permutation cache"
  return Lean.toExpr cs

def permutations : List Gkr.Permutation.Check := permutationRows

elab "timestampSchedule" : term => do
  return Lean.toExpr (Gkr.Simple.numerals (rawTimestamp.replace "Ext6" ""))

theorem cache_shape :
    (timestampSchedule : List Nat) = [20,0,19,1,20,1,769,769] ∧
    permutations.length = 88 ∧ permutations.map Gkr.Permutation.Check.target = List.range' 770 88 ∧
    permutations.all (Gkr.Permutation.fits 1139) = true := by decide +kernel

def stepClock (a : Elem × Elem) (x : Elem) : Elem × Elem :=
  (add a.1 (mul x a.2),add a.2 a.2)

def timeValue (p : List Elem) (hi : Elem) :=
  let low := (p.take 19).foldl stepClock (zero,one)
  mul low.1 (sub one hi)

def timestamp (point claims : List Elem) : Bool :=
  match point[19]?,claims[769]? with
  | some hi,some v => equal (timeValue point hi) v
  | _,_ => false

def allCached (external : Words) (alpha : Elem) (state : Gkr.Layer) : Bool :=
  state.point.length == 20 && state.claims.length == 1139 && external.length == 42 &&
  Gkr.Lookup.verify checks alpha state.claims &&
  Gkr.Permutation.verify permutations external state.claims &&
  timestamp state.point state.claims

structure Verified (external : Words) (alpha : Elem) (s : Gkr.Layer) : Prop where
  point : s.point.length = 20
  columns : s.claims.length = 1139
  challenges : external.length = 42
  looked : ∀ c ∈ checks, ∃ x, s.claims[c.target]? = some x ∧
    equal (Gkr.Lookup.expected c.columns alpha s.claims) x = true
  permuted : ∀ c ∈ permutations, ∃ x, s.claims[c.target]? = some x ∧
    equal (Gkr.Permutation.expected external s.claims c) x = true
  clock : ∃ hi x, s.point[19]? = some hi ∧ s.claims[769]? = some x ∧
    equal (timeValue s.point hi) x = true

theorem cached_ok {ext : Words} {alpha : Elem} {s : Gkr.Layer}
    (ok : allCached ext alpha s = true) : Verified ext alpha s := by
  simp only [allCached,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨pt,wd⟩,extLen⟩,lookup⟩,perms⟩,time⟩ := ok
  refine ⟨pt,wd,extLen,claim_read wd lookup,?_,?_⟩
  · apply Gkr.Permutation.satisfied _ perms
    rw [wd]
    exact cache_shape.2.2.2
  · unfold timestamp at time
    split at time
    · exact ⟨_,_,by assumption,by assumption,time⟩
    · contradiction

#print axioms cache_shape
#print axioms cached_ok
end RetainedEpilogue.Unified.Delegation.Gate
