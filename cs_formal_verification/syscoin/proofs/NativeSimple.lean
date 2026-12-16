import NativeUnifiedMain

/-! SYSCOIN. Common single-lane simple gates emitted in the native140
GKR final-step accumulators. A pair contributes the numerator and
denominator in low-to-high coefficient order. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace RetainedEpilogue.Unified.Gkr.Simple
open NC4.Sidecar (Words)
open RetainedEpilogue.Unified.Ext

inductive Op where
  | copy | product | mask | unbalanced | initial | setup | mixed | aggregate | cached
  deriving Lean.ToExpr, DecidableEq, Repr

structure Gate where
  op : Op
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Lean.ToExpr, DecidableEq, Repr

def parseOp : String → Option Op
  | "Copy" => some .copy
  | "Product" => some .product
  | "MaskToIdentity" => some .mask
  | "UnbalancedProduct" => some .unbalanced
  | "LookupInitialPair" => some .initial
  | "LookupWithSetup" => some .setup
  | "LookupUnbalanced" => some .mixed
  | "LookupAggregatePair" => some .aggregate
  | "LookupInitialWithCachedDenominators" => some .cached
  | _ => none

def numerals (s : String) := (s.splitToList (fun c => !c.isDigit)).filterMap String.toNat?

def parseGate (line : String) : Option Gate := do
  let name::_ := line.splitOn "," | none
  let op ← parseOp name
  let [a,b,c,d] := numerals line | none
  pure ⟨op,a,b,c,d⟩

def parse (block : String) : Option (List Gate) := do
  let [header,body] := block.splitOn " = [" | none
  let [4,n] := numerals header | none
  let _::rows := body.splitOn "SimpleGateType::" | none
  guard (rows.length == n)
  rows.mapM parseGate

def arity (g : Gate) := match g.op with
  | .copy | .product | .mask | .unbalanced => 1
  | _ => 2

def fits (n : Nat) (g : Gate) :=
  decide (g.a < n ∧ g.b < n ∧ g.c < n ∧ g.d < n)

def eval (g : Gate) (lookup : Elem) (xs : Words) : List Elem :=
  let a := get xs g.a
  let b := get xs g.b
  let c := get xs g.c
  let d := get xs g.d
  match g.op with
  | .copy => [a]
  | .product | .unbalanced => [mul a b]
  | .mask => [add (mul (sub a one) b) one]
  | .initial =>
    let x := add a lookup
    let y := add b lookup
    [add x y,mul x y]
  | .setup =>
    let x := add a lookup
    let y := add c lookup
    [sub y (mul b x),mul x y]
  | .mixed =>
    let y := add c lookup
    [add (mul a y) b,mul b y]
  | .aggregate => [add (mul a d) (mul c b),mul b d]
  | .cached =>
    let x := add b lookup
    let y := add d lookup
    [sub (mul a y) (mul c x),mul x y]

def values (gs : List Gate) (lookup : Elem) (xs : Words) :=
  gs.flatMap fun g => eval g lookup xs

def hornerFrom (coeffs : List Elem) (base acc : Elem) :=
  coeffs.foldr (fun v r => add v (mul r base)) acc

def accumulate (gs : List Gate) (lookup base acc : Elem) (xs : Words) :=
  hornerFrom (values gs lookup xs) base acc

theorem emitted (g : Gate) (lookup : Elem) (xs : Words) :
    (eval g lookup xs).length = arity g := by
  cases g with | mk op a b c d => cases op <;> rfl

theorem count (gs : List Gate) (lookup : Elem) (xs : Words) :
    (values gs lookup xs).length = (gs.map arity).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold values at ih ⊢
    rw [List.flatMap_cons,List.length_append,emitted,ih,List.map_cons,List.sum_cons]

theorem initialized (gs : List Gate) (lookup base : Elem) (xs : Words) :
    accumulate gs lookup base zero xs = horner (values gs lookup xs) base := rfl

theorem reverse_order (gs : List Gate) (lookup base acc : Elem) (xs : Words) :
    accumulate gs lookup base acc xs =
    gs.reverse.foldl (fun r g => hornerFrom (eval g lookup xs) base r) acc := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,←ih]
    unfold accumulate hornerFrom values
    rw [List.flatMap_cons,List.foldr_append]

theorem lanes {n : Nat} {g : Gate} {xs : Words} (ok : fits n g)
    (width : xs.length = 6*n) (lane : Fin 6) :
    6*g.a + lane.val < xs.length ∧ 6*g.b + lane.val < xs.length ∧
    6*g.c + lane.val < xs.length ∧ 6*g.d + lane.val < xs.length := by
  simp only [fits,decide_eq_true_eq] at ok
  omega

#print axioms count
#print axioms initialized
#print axioms reverse_order
#print axioms lanes
end RetainedEpilogue.Unified.Gkr.Simple
