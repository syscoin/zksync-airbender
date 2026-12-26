import NativeGateLookup

/-! SYSCOIN. A Blake vector lookup is a final-step operand. Its terms are
(index, coefficient). The 281 cached relations are distinct and use the
opposite order. Both are checked against their own layer width. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 7400000
namespace RetainedEpilogue.Unified.Delegation.Gate
open Gkr.Lookup
open Ext

def rawCols : String := include_str "gate_vector_columns.rs"
def rawTerms : String := include_str "gate_vector_terms.rs"
def rawSingle : String := include_str "gate_scalar.rs"
def rawSingleTerms : String := include_str "gate_scalar_terms.rs"
def rawVectors : String := include_str "gate_multi.rs"
def rawVectorCols : String := include_str "gate_multi_columns.rs"
def rawVectorTerms : String := include_str "gate_multi_terms.rs"
def rawSpecial : String := include_str "gate_special.rs"
def rawSpecialDeps : String := include_str "gate_special_terms.rs"

elab "directVector" : term => do
  let some cols := parseVector rawCols rawTerms | throwError "Blake vector lookup"
  return Lean.toExpr cols

elab "singleCache" : term => do
  let some cs := parseSC rawSingle rawSingleTerms | throwError "Blake single lookup"
  return Lean.toExpr cs

elab "vectorCache" : term => do
  let some cs := parseVL rawVectors rawVectorCols rawVectorTerms | throwError "Blake vector cache"
  return Lean.toExpr cs

elab "specialCache" : term => do
  let some cs := parseVS rawSpecial rawSpecialDeps | throwError "Blake setup cache"
  return Lean.toExpr cs

def vector : List Col := directVector
def single : List Check := singleCache
def vectors : List Check := vectorCache
def special : List Check := specialCache
def checks := single ++ vectors ++ special

theorem lookup_shape :
    vector.length = 6 ∧ vector.all (fitsCol 707) = true ∧
    single.length = 89 ∧ vectors.length = 191 ∧ special.length = 1 ∧
    (single.map Check.target = List.range' 858 89) ∧
    (vectors.map Check.target = 947 :: List.range' 949 190) ∧
    (special.map Check.target = [948]) ∧
    checks.all (fits 1139) = true := by decide +kernel

theorem claim_read {alpha : Elem} {claims : List Elem}
    (wd : claims.length = 1139) (ok : verify checks alpha claims)
    (c : Check) (mem : c ∈ checks) :
    ∃ x, claims[c.target]? = some x ∧ equal (expected c.columns alpha claims) x = true := by
  apply satisfied _ ok c mem
  rw [wd]
  exact lookup_shape.2.2.2.2.2.2.2.2

#print axioms lookup_shape
#print axioms claim_read
end RetainedEpilogue.Unified.Delegation.Gate
