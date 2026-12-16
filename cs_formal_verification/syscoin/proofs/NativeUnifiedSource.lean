import Lean.Elab.Term

/-! SYSCOIN. These fragments describe the native140 standard callback, not
the separate 2^22 compression one. The kernel compares the supported grammar
with the exact source spans selected in native_spans.py from the pinned sources. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace RetainedEpilogue.Unified

structure Widths where
  traceLog : Nat
  addresses : Nat
  evals : Nat
  tops : Nat
  linear : Nat
  cap : Nat
  memories : Nat
  witnesses : Nat
  setups : Nat
  lookupBits : Nat
  batchingBits : Nat
  chunk : Nat
  digest : Nat
  degree : Nat
  coeffs : Nat
  deriving Lean.ToExpr

def renderSizes (s : Widths) : String :=
  "pub const TRACE_LEN_LOG2: u32 = " ++ toString s.traceLog ++ "u32;\n" ++
  "pub const GKR_ADDRS: usize = " ++ toString s.addresses ++ "usize;\n" ++
  "#[allow(dead_code)]\n" ++
  "pub const GKR_EVALS: usize = " ++ toString s.evals ++ "usize;\n" ++
  "pub const INIT_AND_TEARDOWN_SETS: usize = " ++ toString s.tops ++ "usize;\n" ++
  "pub const EXTERNAL_CHALLENGES_FLATTENED_SIZE: usize = EXT_DEGREE * (" ++
    toString s.linear ++ "usize + 1);\n" ++
  "pub const CAP_SIZE: usize = " ++ toString s.cap ++ "usize;\n" ++
  "pub const NUM_MEMORY_COMMITS: usize = " ++ toString s.memories ++ "usize;\n" ++
  "pub const NUM_WITNESS_COMMITS: usize = " ++ toString s.witnesses ++ "usize;\n" ++
  "pub const NUM_SETUP_COMMITS: usize = " ++ toString s.setups ++ "usize;\n" ++
  "pub const LOOKUP_CHALLENGES_POW_BITS: u32 = " ++ toString s.lookupBits ++ "u32;\n" ++
  "pub const BATCHED_PROXIMITY_POW_BITS: u32 = " ++ toString s.batchingBits ++ "u32;\n" ++
  "pub const BLAKE2S_BLOCK_SIZE_U32_WORDS: usize = " ++ toString s.chunk ++ ";\n" ++
  "pub const BLAKE2S_DIGEST_SIZE_U32_WORDS: usize = " ++ toString s.digest ++ ";\n" ++
  "impl FieldExtension<BabyBearField> for BabyBearExt6 {\n" ++
  "    const DEGREE: usize = " ++ toString s.degree ++ ";\n" ++
  "pub const SUMCHECK_POLY_COEFFS: usize = " ++ toString s.coeffs ++ ";\n"

def capRead (label : String) : String :=
  "            " ++ label ++ "_caps: core::array::from_fn(|_| {\n" ++
  "                core::array::from_fn(|_| core::array::from_fn(|_| nd_source.read_word()))\n" ++
  "            }),\n"

def renderEntry : String :=
  "        let initial_transcript_state = InitialGKRTranscript {\n" ++
  "            inits_and_teardowns_top_bits: core::array::from_fn(|_| nd_source.read_word()),\n" ++
  "            external_challenges_flattened: external_challenges.flatten_into_fixed_size_buffer(),\n" ++
  capRead "setup" ++ capRead "memory" ++ capRead "witness" ++
  "            padding: [0u32; PADDING_WORDS],\n" ++
  "            _marker: core::marker::PhantomData,\n" ++
  "        };\n"

def renderLookup (s : Widths) : String :=
  "    let lo = nd_source.read_word();\n" ++
  "    let hi = nd_source.read_word();\n" ++
  "    let nonce = (lo as u64) | ((hi as u64) << 32);\n" ++
  "    Blake2sTranscript::verify_pow_using_hasher(&mut ts.hasher, &mut ts.seed, nonce, pow_bits);\n" ++
  "        let mut init_challenges = [BabyBearExt6::ZERO; 2];\n" ++
  "        read_and_verify_pow::<I>(ts, LOOKUP_CHALLENGES_POW_BITS, nd_source);\n" ++
  "        draw_field_els_into_after_pow::<DRAW_BUF_CAPACITY>(ts, &mut init_challenges);\n" ++
  "        let [lookup_alpha, lookup_additive_challenge] = init_challenges;\n" ++
  "        let address_high_bits_shift: u32 = " ++ toString (s.traceLog - 14) ++ "u32;\n" ++
  "        let mut evals_commit_buf = CommitBuf::<GKR_EVALS_COMMIT_BUF>::new();\n" ++
  "        let evals_data_words = " ++ toString s.evals ++ "usize * EXT_DEGREE;\n" ++
  "        {\n" ++
  "            let mut i = 0;\n" ++
  "            while i < evals_data_words {\n" ++
  "                evals_commit_buf\n" ++
  "                    .data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());\n" ++
  "                i += 1;\n" ++
  "            }\n" ++
  "        }\n" ++
  "        ts.commit(&mut evals_commit_buf, evals_data_words);\n" ++
  "        let evals_slice: &[BabyBearExt6] = unsafe { evals_commit_buf.data_as(" ++
  toString s.evals ++ "usize) };\n"

def widthsRust : String := include_str "widths.rs"
def initRust : String := include_str "initial.rs"
def lookupRust : String := include_str "lookup.rs"

def parse (s : String) : Option Widths := do
  let nums := (s.splitToList fun c => !c.isDigit).filterMap String.toNat?
  let [2,32,tr,32,addr,ev,t,lin,1,c,m,w,s,32,l,32,32,b,32,2,32,chunk,2,32,digest,6,deg,coeff] :=
    nums | none
  let p := Widths.mk tr addr ev t lin c m w s l b chunk digest deg coeff
  guard (renderSizes p == widthsRust && renderEntry == initRust && renderLookup p == lookupRust)
  pure p

elab "unifiedWidths" : term => do
  let some w := parse widthsRust | throwError "unsupported native140 unified reader syntax"
  return Lean.toExpr w

def dims : Widths := unifiedWidths
theorem source_sizes : renderSizes dims = widthsRust := by decide +kernel
theorem source_entry : renderEntry = initRust := by decide +kernel
theorem source_lookup : renderLookup dims = lookupRust := by decide +kernel

def capWords := dims.cap * dims.digest
def setupWords := dims.setups * capWords
def memoryWords := dims.memories * capWords
def witnessWords := dims.witnesses * capWords
def externWords := dims.degree * (dims.linear + 1)
def evalWords := dims.evals * dims.degree
def committed := dims.tops + externWords + setupWords + memoryWords + witnessWords
def padding := (dims.chunk - committed % dims.chunk) % dims.chunk
def inputWords := dims.tops + setupWords + memoryWords + witnessWords + 2 + evalWords
def topLimit := 2^(32 - 16 - (dims.traceLog - 13))
def windowBytes := 2^(16 + (dims.traceLog - 14))

theorem layout :
    dims.tops = 2 ∧ externWords = 42 ∧ setupWords = 128 ∧ memoryWords = 128 ∧
    witnessWords = 128 ∧ committed = 428 ∧ padding = 4 ∧ dims.lookupBits = 5 ∧
    evalWords = 960 ∧ inputWords = 1348 ∧ topLimit = 32 ∧
    windowBytes = 2^26 ∧ topLimit * windowBytes = 2^31 := by decide +kernel

#print axioms source_sizes
#print axioms source_entry
#print axioms source_lookup
#print axioms layout
end RetainedEpilogue.Unified
