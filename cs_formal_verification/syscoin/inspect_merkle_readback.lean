import NativeWorkMerkleReadback

open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum

namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ActionReadback
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Sequence
open DenseWorkers (Job)

/-! Read-only driver for the pinned standalone fixture. A completion marker
is a recording convention. It supplies no chain or command authentication. -/

private def fileBytes (file : System.FilePath) (n : Nat) : IO Bytes := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do
    throw (IO.userError s!"wrong byte count in {file.fileName.getD ""}")
  return ArchiveReader.bytes raw

private def loadFiles (app products dir : System.FilePath) : IO Raw := do
  unless (← (dir/"complete").pathExists) && (← (app/"complete").pathExists) do
    throw (IO.userError "missing completion marker")
  let owner ← fileBytes (app/"owner.le32") 1589
  let ms ← fileBytes (app/"starts.le32") 13
  let me ← fileBytes (app/"events.le32") 47
  let ch ← fileBytes (app/"challenges.le32") 42
  let xs ← fileBytes products 2112
  let tape ← fileBytes (dir/"proof.le32") 141692
  let req ← fileBytes (dir/"requests.le32") 5110
  let reads ← fileBytes (dir/"reads.le32") 2227
  let actions ← fileBytes (dir/"actions.le32") 18509
  let starts ← fileBytes (dir/"starts.le32") 468
  let events ← fileBytes (dir/"events.le32") 1220
  let advances ← fileBytes (dir/"advances.le32") (77*17)
  return ⟨owner,ms,me,ch,xs,tape,req,reads,actions,starts,events,advances⟩

def runFiles (app products dir : System.FilePath) : IO Unit := do
  let some x := unpack (← loadFiles app products dir)
    | throw (IO.userError "unaligned LE32 file")
  let some p := prepare x
    | throw (IO.userError "registration, component EOF, actions, job or advance mismatch")
  let some vs := MerkleReadback.check x p
    | throw (IO.userError "WHIR authentication readback")
  IO.println (MerkleReadback.summary vs)
  let expected := MerkleReadback.ports 0 (MerkleReadback.inputs vs)
  unless MerkleReadback.compare vs expected do
    throw (IO.userError "boundary encoding")
  if MerkleReadback.compare vs (expected.drop 1) ||
      MerkleReadback.compare vs (expected ++ expected.take 1) ||
      MerkleReadback.consistent (vs.drop 1) then
    throw (IO.userError "boundary or opening count accepted a changed length")
  IO.println "PASS reconstructed paths and boundary length tests"
  IO.println "Worker execution and physical compression calls require separate evidence."

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ActionReadback

def main (args : List String) : IO Unit := do
  let [app,products,dir] := args
    | throw (IO.userError "expected APP_DIR PRODUCTS_FILE COMPONENT_DIR")
  Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ActionReadback.runFiles app products dir
