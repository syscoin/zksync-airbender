import NativeGatePoly

/-! SYSCOIN. Read the generated cached-column descriptors and the
separate vector lookup gate. The two layouts use opposite coefficient /
index order and evaluate their column lists in opposite directions. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace RetainedEpilogue.Unified.Gkr.Lookup
open NC4.Sidecar (Words)
open RetainedEpilogue.Unified.Ext

structure Col where
  constant : Nat
  terms : List (Nat × Nat)
  deriving Lean.ToExpr, DecidableEq, Repr

structure Check where
  target : Nat
  columns : List Col
  deriving Lean.ToExpr, DecidableEq, Repr

def rows (width : Nat) (txt : String) : Option (List (List Nat)) := do
  let [header,body] := txt.splitOn "=" | none
  let some n := (Simple.numerals header).getLast? | none
  let values := (Simple.numerals (body.replace "u32" "")).toArray
  guard (values.size == n*width)
  return (List.range n).map fun i => (values.extract (width*i) (width*(i+1))).toList

def pair (row : List Nat) : Option (Nat × Nat) := do
  let [a,b] := row | none
  return (a,b)

def slice {A : Type} (xs : List A) (start count : Nat) : Option (List A) := do
  guard (start+count ≤ xs.length)
  return (xs.drop start).take count

def parseSC (desc terms : String) : Option (List Check) := do
  let ts ← (← rows 2 terms).mapM pair
  (← rows 4 desc).mapM fun row => do
    let [target,c,start,count] := row | none
    return ⟨target,[⟨c,← slice ts start count⟩]⟩

def parseTargets (cols : List Col) (desc : String) : Option (List Check) := do
  (← rows 3 desc).mapM fun row => do
    let [target,start,count] := row | none
    return ⟨target,← slice cols start count⟩

def parseVL (desc columns terms : String) : Option (List Check) := do
  let ts ← (← rows 2 terms).mapM pair
  let cs ← (← rows 3 columns).mapM fun row => do
    let [c,start,count] := row | none
    return Col.mk c (← slice ts start count)
  parseTargets cs desc

def parseVS (desc deps : String) : Option (List Check) := do
  let cs ← (← rows 1 deps).mapM fun row => do
    let [i] := row | none
    return Col.mk 0 [(R,i)]
  parseTargets cs desc

def parseVector (cols terms : String) : Option (List Col) := do
  let ts := ((← rows 2 terms).mapM pair)
  let ts := (← ts).map Prod.swap
  let mut offset := 0
  let mut cs := #[]
  for row in ← rows 2 cols do
    let [c,n] := row | none
    cs := cs.push (Col.mk c (← slice ts offset n))
    offset := offset+n
  guard (offset == ts.length)
  return cs.toList

def fitsCol (n : Nat) (c : Col) :=
  decide (c.constant < prime) && c.terms.all (fun t => decide (t.1 < prime ∧ t.2 < n))

def fits (n : Nat) (check : Check) :=
  decide (check.target < n) && check.columns.all (fitsCol n)

def linear (c : Col) (value : Nat → Elem) : Elem :=
  c.terms.foldl (fun a t => add a (mul (value t.2) (Poly.raw t.1))) (Poly.raw c.constant)

def evalCol (c : Col) (claims : List Elem) : Elem :=
  linear c (fun i => claims[i]?.getD zero)

def evalVector (cols : List Col) (alpha : Elem) (xs : Words) : Elem :=
  cols.foldl (fun a c => add (mul a alpha) (linear c (get xs))) zero

def expected (cs : List Col) (alpha : Elem) (claims : List Elem) : Elem :=
  (cs.foldl (fun a c => (add a.1 (mul (evalCol c claims) a.2),mul a.2 alpha)) (zero,one)).1

def checkOK (alpha : Elem) (claims : List Elem) (c : Check) :=
  equal (expected c.columns alpha claims) (claims[c.target]?.getD zero)

def verify (cs : List Check) (alpha : Elem) (claims : List Elem) :=
  cs.all (checkOK alpha claims)

theorem valid (c : Col) (read : Nat → Elem) : NC4.Sidecar.Coef.valid (linear c read) := by
  suffices ∀ (ts : List (Nat × Nat)) (x : Elem), NC4.Sidecar.Coef.valid x →
      NC4.Sidecar.Coef.valid (ts.foldl (α := Elem) (fun (a : Elem) t => add a (mul (read t.2) (Poly.raw t.1))) x)
    from this _ _ (Poly.raw_valid _)
  intro ts
  induction ts with
  | nil => exact fun _ h => h
  | cons t ts ih =>
    intro x _
    rw [List.foldl_cons]
    exact ih _ (add_valid _ _)

theorem bounded {n : Nat} {ch : Check} (h : fits n ch) :
    ch.target < n ∧ ∀ c ∈ ch.columns, c.constant < prime ∧
      ∀ x ∈ c.terms, x.1 < prime ∧ x.2 < n := by
  simpa only [fits,fitsCol,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] using h

theorem satisfied {cs : List Check} {alpha : Elem} {claims : List Elem}
    (fit : cs.all (fits claims.length)) (ok : verify cs alpha claims) (c : Check) (mem : c ∈ cs) :
    ∃ x, claims[c.target]? = some x ∧ equal (expected c.columns alpha claims) x = true := by
  have h := (bounded (List.all_eq_true.mp fit c mem)).1
  have rel := List.all_eq_true.mp ok c mem
  unfold checkOK at rel
  rw [List.getElem?_eq_getElem h] at rel
  exact ⟨_,List.getElem?_eq_getElem h,rel⟩

#print axioms valid
#print axioms bounded
#print axioms satisfied
end RetainedEpilogue.Unified.Gkr.Lookup
