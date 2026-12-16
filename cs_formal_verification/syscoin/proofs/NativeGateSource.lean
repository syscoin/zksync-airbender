import NativeGatePermutation

/-! SYSCOIN. Extract complete programs for the four main GKR layers.
The generated file is materialized by native_spans.py at build time.
The extracted data is checked separately in the kernel. The Rust
language and the extraction process are outside that formal claim. -/
set_option autoImplicit false
set_option maxHeartbeats 7600000
set_option maxRecDepth 16384
namespace RetainedEpilogue.Unified.Gkr.Generated

inductive Block where
  | poly (p : Poly.Polynomial)
  | simple (gs : List Simple.Gate)
  | ram (long : Bool)
  deriving Lean.ToExpr, DecidableEq, Repr

def longRam := [0,1,268435454,0,93,1,94,0,0,2,85,3,86,4,83,5,84,
               268435454,0,93,1,94,1,0,2,89,3,90,4,87,5,88]
def shortRam := [0,1,268435454,0,93,1,94,0,0,268435454,0,93,1,94,1,0]

def parseBlock (s : String) : Option Block := do
  if s.contains "const SIMPLE_GATES:" then
    let [desc,loop] := s.splitOn "];\n        let mut _sg = " | none
    let gs ← Simple.parse desc
    guard (loop.startsWith (toString gs.length ++ "usize;\n        while _sg > 0"))
    return .simple gs
  if s.contains "let mut lhs = {" then
    let nums := Simple.numerals (s.replace "u32" "")
    guard (nums == longRam || nums == shortRam)
    return .ram (nums == longRam)
  return .poly (← Poly.parse s)

def tables (s name : String) : List String :=
  ((s.splitOn ("const " ++ name ++ ":")).drop 1).map (fun p => (p.splitOn "];").headD "")

def readLayers (s : String) : Option (List (List Block)) := do
  let source := (s.splitOn "    let mut acc = [BabyBearExt6::ZERO; 2];\n").drop 1
  (source.take 4).mapM fun layer => do
    let some body := (layer.splitOn "\n    acc\n}").head? | none
    let ""::blocks := ("\n" ++ body).splitOn "\n    {\n" | none
    blocks.mapM parseBlock

def readClaims (s : String) : Option (List (List Nat)) := do
  (tables s "DESCS").mapM fun ds => do
    let parts ← (← Lookup.rows 3 ds).mapM fun row => do
      match row with
      | [1,x,0] => return [x]
      | [2,x,y] => return [x,y]
      | _ => none
    return parts.flatten

structure Relations where
  l1 : List Lookup.Check
  l0 : List Lookup.Check
  perm : List Permutation.Check
  deriving Lean.ToExpr, DecidableEq, Repr

def readRelations (src : String) : Option Relations := do
  let [d1,d0] := tables src "VL_DESCS" | none
  let [c1,c0] := tables src "VL_COLS" | none
  let [t1,t0] := tables src "VL_TERMS" | none
  let [sd] := tables src "SC_DESCS" | none
  let [st] := tables src "SC_TERMS" | none
  let [vd] := tables src "VS_DESCS" | none
  let [vt] := tables src "VS_DEPS" | none
  let l1 ← Lookup.parseVL d1 c1 t1
  let sc ← Lookup.parseSC sd st
  let vl ← Lookup.parseVL d0 c0 t0
  let vs ← Lookup.parseVS vd vt
  let span := String.intercalate "\n" (((src.splitOn "\n").drop 8974).take 416)
  return ⟨l1,sc ++ vl ++ vs,← Permutation.parse span⟩

def rust : String := include_str "gate_unified.rs"

elab "parseUnifiedGateBlocks" : term => do
  let some [b0,b1,b2,b3] := readLayers rust | throwError "unrecognized unified layer programs"
  return Lean.toExpr [b0,b1,b2,b3]

elab "parseUnifiedClaims" : term => do
  let some [c0,c1,c2,c3] := readClaims rust | throwError "unrecognized unified claim order"
  return Lean.toExpr [c0,c1,c2,c3]

elab "parseUnifiedRelations" : term => do
  let some checks := readRelations rust | throwError "unrecognized unified cached columns"
  return Lean.toExpr checks

def layers : List (List Block) := parseUnifiedGateBlocks
def claims : List (List Nat) := parseUnifiedClaims
def relations : Relations := parseUnifiedRelations
def blocks (i : Nat) := layers[i]?.getD []

theorem parsed : layers.length = 4 ∧ claims.length = 4 := by decide +kernel
#print axioms parsed
end RetainedEpilogue.Unified.Gkr.Generated
