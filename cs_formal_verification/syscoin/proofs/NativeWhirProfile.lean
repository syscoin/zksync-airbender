import NativeUnifiedBound

/-! SYSCOIN. Source projection for the first standard native140 WHIR
round. The extractor pins the Rust lines in the verifier and review
commits. Only that initial round is specialized here. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Whir

structure Profile where
  steps : Nat
  count : Nat
  queryBits : Nat
  foldBits : Nat
  samples : Nat
  oodBits : Nat
  memory : Nat
  witness : Nat
  setup : Nat
  depth : Nat
  cols : Nat
  capSize : Nat
  capWords : Nat
  width : Nat
  drawWords : Nat
  domainLog : Nat
  cosets : Nat
  cosetLog : Nat
  subtree : Nat
  coeffs : Nat
  generator : Nat
  deriving Lean.ToExpr

def profileText : String := include_str "whir_profile.rs"
def leafText : String := include_str "whir_openings.rs"

def fields (line : String) := (((line.splitOn " = ").drop 1).headD ""
  |>.replace "u32" "" |>.splitToList (fun c => !c.isDigit)).filterMap String.toNat?

def profileFrom (s : String) : Option Profile := do
  let [a::_,b::_,c::_,d::_,e::_,f::_,[mem,wit,st],[dep,dep',dep''],[cols],[cap],[words],
       [bits],[cnt],[powBits],[draws],[domain],[cosets],[lg],[size],[sc],[],[gen],[]] :=
    (s.splitOn "\n").map fields | none
  guard (dep == dep' && dep == dep'' && b == cnt && c == powBits &&
    s.contains "nd_source.sumcheck_coefficients(claim, None)")
  pure ⟨a,b,c,d,e,f,mem,wit,st,dep,cols,cap,words,bits,draws,domain,cosets,lg,size,sc,gen⟩

elab "initialWhirProfile" : term => do
  let some v := profileFrom profileText | throwError "unsupported WHIR schedule"
  return Lean.toExpr v

def cfg : Profile := initialWhirProfile

def leafCall (role : String) (id cols offset : Nat) : String :=
  "                process_oracle_query_multiproof::<I, E, WHIR_HASH_BUF_SIZE, " ++
  toString (2*cols) ++ "usize, " ++ toString cfg.depth ++ "usize>(\n" ++
  "                    " ++ toString cols ++ "usize,\n" ++
  "                    &mut multiproof_stack_" ++ toString id ++ ",\n" ++
  "                    " ++ toString cfg.depth ++ "usize,\n" ++
  "                    initial_transcript." ++ role ++ "_caps_slice(),\n" ++
  "                    " ++ toString offset ++ "usize,\n"

def calls :=
  leafCall "memory" 0 cfg.memory 0 ++ leafCall "witness" 1 cfg.witness cfg.memory ++
  leafCall "setup" 2 cfg.setup (cfg.memory + cfg.witness)

#guard calls == leafText

def expanded := cfg.coeffs * dims.degree * cfg.steps + 2 * cfg.steps +
  cfg.capWords + 2 + cfg.samples * dims.degree + 2
def kept := expanded - cfg.steps * dims.degree
def leafWords := cfg.count * 2 * (cfg.memory + cfg.witness + cfg.setup)

theorem shape :
    cfg.steps = 1 ∧ cfg.coeffs = 3 ∧ cfg.foldBits = 6 ∧ cfg.samples = 1 ∧ cfg.oodBits = 10 ∧
    cfg.queryBits = 19 ∧ cfg.width = 25 ∧ cfg.drawWords = 160 ∧ cfg.count = 201 ∧
    cfg.depth = 21 ∧ cfg.domainLog = 26 ∧ cfg.generator = 440564289 := by decide +kernel

theorem layout :
    cfg.cosets = 2^cfg.cosetLog ∧ cfg.subtree * cfg.cosets = 2^cfg.width ∧
    cfg.count ≥ 2*cfg.capSize ∧ cfg.capSize * dims.digest = cfg.capWords ∧
    cfg.cols = cfg.memory + cfg.witness + cfg.setup ∧ cfg.cols = 106 ∧
    expanded = 158 ∧ kept = 152 ∧ cfg.count * 3 = 603 ∧ leafWords = 42612 ∧
    cfg.count * cfg.width ≤ (cfg.drawWords-1)*32 := by decide +kernel

#print axioms shape
#print axioms layout
end RetainedEpilogue.Unified.Whir
