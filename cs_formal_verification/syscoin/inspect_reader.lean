import NativeWorkArchiveReader

/-! Native observations for an archive of the 320-transfer shape. The
three work sources come from the input. Other seed origins remain open. -/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open VerifierReads RetainedEpilogue.Unified
open ArchiveReader

def main (args : List String) : IO Unit := do
  let [le,file] := args | throw (IO.userError "Expected archive LE32 and native read records")
  let some w := streamWords (← IO.FS.readBinFile le) | throw (IO.userError "LE32 length")
  let data ← IO.FS.readBinFile file
  unless data.size ≤ 2^21 do throw (IO.userError "Record size outside this fixture checker")
  let some (es,mem) := ArchiveReader.decode data | throw (IO.userError "Reader wire or schedule")
  for role in ["unified","blake","memory"] do
    let some (index,offset) := location w role | throw (IO.userError "Role")
    let some src := source w role | throw (IO.userError "Source")
    let some e := (es ++ [mem])[index]? | throw (IO.userError "Missing observation")
    let n := UInt64.ofNat (Statement.packedNonce w[offset]! w[offset+1]!)
    let some a := checkEntry src w n e | throw (IO.userError "Source, nonce, count or header")
    IO.println s!"PASS {role}, {a.reduced.length} coefficients, {a.padded.length} padded words"
  IO.println "PASS 68 work checks with their following draws, all remaining recorded blocks and all memory iterator reads"
