import NativeUnifiedBound

/-! SYSCOIN. Elaboration checks the exact generated invocation spelling.
The kernel compares all extracted numeric literals with the plan.
native_spans.py copies their lines without normalization and checks the
other layer bodies and permutations outside the kernel. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
namespace RetainedEpilogue.Unified.Gkr.Source

def rounds (i n : Nat) : String :=
  "                verify_sumcheck_rounds::<I, E, " ++ toString n ++ "usize, GKR_COMMIT_BUF>(\n" ++
  "                    " ++ toString i ++ "usize,\n"

def dimension (step : Nat × Nat) : String :=
  rounds step.1 step.2 ++
  "            let data_words = 10usize * 2 * EXT_DEGREE;\n"

def mainLayer (cfg : Config) : String :=
  "            let initial_claim = layer_" ++ toString cfg.idx ++ "_compute_claim(\n" ++
  "                state.prev_claims.as_array::<" ++ toString cfg.inputs ++ "usize>(),\n" ++
  rounds cfg.idx dims.traceLog ++
  "            const NUM_AT_POINT_EVALS: usize = " ++ toString cfg.regular ++ "usize;\n" ++
  (if cfg.extra == 0 then "" else
    "            const NUM_EXTRA_EVALS: usize = " ++ toString cfg.extra ++ "usize;\n")

def close : String :=
  "        read_and_verify_pow::<I>(ts, BATCHED_PROXIMITY_POW_BITS, nd_source);\n" ++
  "        state.batching_challenge = draw_single_field_el_after_pow(ts);\n"

def dimensionText : String := include_str "dimension_calls.rs"
def mainText : String := include_str "main_calls.rs"

#guard String.join (schedule.map dimension) == dimensionText
#guard (String.join (stages.map mainLayer) ++ close) == mainText

def numbers (s : String) := (s.splitToList fun c => !c.isDigit).filterMap String.toNat?

elab "dimensionLiterals" : term => return Lean.toExpr (numbers dimensionText)
elab "stageLiterals" : term => return Lean.toExpr (numbers mainText)

theorem dimensions_match :
    schedule.flatMap (fun p => [p.2,p.1,10,2]) = dimensionLiterals := by decide +kernel

theorem main_match :
    stages.flatMap (fun c => [c.idx,c.inputs,dims.traceLog,c.idx,c.regular] ++
      (if c.extra == 0 then [] else [c.extra])) = stageLiterals := by decide +kernel

def requests := width schedule + dims.traceLog * stages.length
def explicitWords :=
  inputWords + schedule.length * 10 * 2 * dims.degree + totalEvals stages + 2
def allWords := explicitWords + requests * dims.coeffs * dims.degree
def fewest := allWords - requests * dims.degree
def most := allWords - (schedule.length + stages.length) * dims.degree

theorem accounting :
    dims.batchingBits = 10 ∧ requests = 366 ∧ explicitWords = 5214 ∧
    allWords = 13998 ∧ fewest = 11802 ∧ most = 13854 := by decide +kernel

#print axioms dimensions_match
#print axioms main_match
#print axioms accounting
end RetainedEpilogue.Unified.Gkr.Source
