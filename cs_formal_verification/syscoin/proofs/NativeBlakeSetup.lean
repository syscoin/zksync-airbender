import NativeBlakeSource
import NC4Setup

/-! SYSCOIN. Re-render the official first delegation setup entry together
with the source definitions for its protocol selector. The Merkle table
is a separate runtime input. No table constructor is trusted to select
the cap checked here. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace RetainedEpilogue.Unified.Delegation
open NC4.Sidecar (Word Words)

def rawSetup : String := include_str "blake_setup.rs"
def kind := 0x7c0 + 7
def permutationTerms := 46137344

elab "capLiterals" : term => do
  let ns := ((rawSetup.splitOn "\n").filterMap fun s =>
    ((s.trimAscii.toString).replace "u32," "").toNat?)
  unless ns.length = 128 do throwError "expected sixteen full digests"
  return Lean.toExpr ns

def setupWords : List Nat := capLiterals
def releaseSetup : Words := setupWords.map (BitVec.ofNat 32)

def renderSetup (ns : List Nat) : String :=
  let digest := fun i =>
    let ws := (ns.drop (i*8)).take 8
    "                [\n" ++ String.join (ws.map fun w => "                    " ++ toString w ++ "u32,\n")
       ++ "                ],\n"
  "pub const NON_DETERMINISM_CSR: u32 = 0x7c0;\n" ++
    "pub const BLAKE2S_DELEGATION_CSR_REGISTER: u32 = super::super::NON_DETERMINISM_CSR + 7;\n" ++
    "    DelegationCircuitSetupData {\n" ++
    "        delegation_type: " ++ toString kind ++ "u32,\n" ++
    "        num_permutation_terms_per_circuit: " ++ toString permutationTerms ++ "u32,\n" ++
    "        setup_cap: MerkleTreeCap::<16usize> {\n            cap: [\n" ++
    String.join ((List.range 16).map digest) ++ "            ],\n        },\n    },\n"

-- Check the supported Rust declaration grammar at elaboration.
#guard renderSetup setupWords == rawSetup

theorem setup_source : kind = 1991 ∧ permutationTerms = 44*2^20 ∧
    releaseSetup.length = 128 ∧ releaseSetup.map BitVec.toNat = setupWords := by decide +kernel

#print axioms setup_source
end RetainedEpilogue.Unified.Delegation
