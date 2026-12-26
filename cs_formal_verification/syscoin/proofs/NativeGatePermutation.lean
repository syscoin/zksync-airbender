import NativeGateLookup

/-! SYSCOIN. Generated previous-claim checks against the header's six
linearization challenges and final additive extension field element.
Address indices can be immediate, direct or shifted indirect. Some
rows omit the value and timestamp terms. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace RetainedEpilogue.Unified.Gkr.Permutation
open NC4.Sidecar (Words)
open RetainedEpilogue.Unified.Ext

structure Check where
  target : Nat
  space : Lookup.Col
  parts : List (Nat × Lookup.Col)
  deriving Lean.ToExpr, DecidableEq, Repr

def source (i : Nat) := "*state.prev_claims.get_unchecked(" ++ toString i ++ "usize)"
def col (i : Nat) (offset : Nat := 0) : Lookup.Col := ⟨offset,[(R,i)]⟩
def literal (n : Nat) : Lookup.Col := ⟨n,[]⟩
def start := "letmutexpected:BabyBearExt6=external_challenges.permutation_argument_additive_part;"
def pre := "letmutt_"

def readSpace (s : String) : Option Lookup.Col := do
  let [v] := Simple.numerals (s.replace "u32" "") | none
  if s == "letc_addr_space=" ++ Poly.renderField v ++
      ";field_ops::add_assign_base(&mutexpected,&c_addr_space);" then
    return literal v
  guard (s == "letas_claim=" ++ source v ++ ";field_ops::add_assign(&mutexpected,&as_claim);")
  return col v

def render (t : String) (index : Nat) (body : String) :=
  t ++ ":BabyBearExt6=external_challenges.permutation_argument_linearization_challenges[" ++
  toString index ++ "usize];" ++ body ++ "field_ops::add_assign(&mutexpected,&t_" ++ t ++ ");"

def direct (t name : String) (i p : Nat) := render t i
  ("let" ++ name ++ "=" ++ source p ++ ";field_ops::mul_assign(&mutt_" ++ t ++ ",&" ++ name ++ ");")

def shifted (t name : String) (i p k : Nat) := render t i
  ("letmut" ++ name ++ "=" ++ source p ++ ";field_ops::add_assign_base(&mut" ++ name ++
   ",&" ++ Poly.renderField k ++ ",);field_ops::mul_assign(&mutt_" ++ t ++ ",&" ++ name ++ ");")

def readPart (s : String) : Option (Nat × Lookup.Col) := do
  let nums := Simple.numerals (s.replace "u32" "")
  match nums with
  | [6,i,p] =>
    if s == render "addr" i ("field_ops::mul_assign_by_base(&mutt_addr,&" ++
        Poly.renderField p ++ ",);") then return (i,literal p)
    guard ([direct "ts" "ts_high" i p, direct "addr" "addr_claim" i p,
            direct "val" "val_claim" i p, direct "high" "high" i p].contains s)
    return (i,col p)
  | [6,i,p,k] =>
    guard (s == shifted "ts" "ts_low" i p k || s == shifted "low" "low" i p k)
    return (i,col p k)
  | _ => none

def readCheck (s : String) : Option Check := do
  let [before,after] := s.splitOn "letcached=" | none
  let [v,0,n] := Simple.numerals after | none
  guard (after == source v ++ ";ifexpected!=cachedreturnErr(E::gkr_permutation_cache_relation_failed(0usize," ++
      toString n ++ "usize));")
  let hd::parts := before.splitOn pre | none
  guard (!parts.isEmpty)
  return ⟨v,← readSpace hd,← parts.mapM readPart⟩

def parse (span : String) : Option (List Check) := do
  let ""::rows := (Poly.clean span).splitOn start | none
  guard (!rows.isEmpty)
  rows.mapM readCheck

def fits (n : Nat) (c : Check) :=
  decide (c.target < n) && Lookup.fitsCol n c.space &&
    c.parts.all (fun t => decide (t.1 < 6) && Lookup.fitsCol n t.2)

def expected (external : Words) (claims : List Elem) (c : Check) :=
  c.parts.foldl (fun a t => add a (mul (get external t.1) (Lookup.evalCol t.2 claims)))
    (add (get external 6) (Lookup.evalCol c.space claims))

def checkOK (external : Words) (claims : List Elem) (c : Check) :=
  equal (expected external claims c) (claims[c.target]?.getD zero)

def verify (cs : List Check) (external : Words) (claims : List Elem) :=
  cs.all (checkOK external claims)

theorem satisfied {cs : List Check} {ext : Words} {claims : List Elem}
    (fit : cs.all (fits claims.length)) (ok : verify cs ext claims) (c : Check) (mem : c ∈ cs) :
    ∃ x, claims[c.target]? = some x ∧ equal (expected ext claims c) x = true := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fit c mem)).1).1
  have rel := List.all_eq_true.mp ok c mem
  unfold checkOK at rel
  rw [List.getElem?_eq_getElem h] at rel
  exact ⟨_,List.getElem?_eq_getElem h,rel⟩

theorem term_indices {n : Nat} {c : Check} (fit : fits n c) (t : Nat × Lookup.Col)
    (mem : t ∈ c.parts) : t.1 < 6 ∧ Lookup.fitsCol n t.2 = true := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp fit).2 t mem

#print axioms satisfied
#print axioms term_indices
end RetainedEpilogue.Unified.Gkr.Permutation
