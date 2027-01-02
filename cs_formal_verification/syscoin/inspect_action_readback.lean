import NativeWorkActionReadback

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

private def streamFile (path : System.FilePath) (js : List Job) : IO Cursor := do
  let size := (← path.metadata).byteSize.toNat
  IO.FS.withFile path .read fun handle => do
    let mut c := boot js
    let mut pos := 0
    for _ in [:size+1] do
      let data ← handle.read 32749
      if data.isEmpty then
        unless pos == size && closed c do
          throw (IO.userError "worker EOF, carry or unfinished job")
        return c
      pos := pos + data.size
      if pos > size then throw (IO.userError "worker file grew")
      let some d := push c (ArchiveReader.bytes data)
        | throw (IO.userError s!"worker decode or replay after {c.wire.count} observations")
      c := d
    throw (IO.userError "worker EOF not reached")

def runFiles (app products dir : System.FilePath) : IO Unit := do
  let some x := unpack (← loadFiles app products dir)
    | throw (IO.userError "unaligned LE32 file")
  let some p := prepare x
    | throw (IO.userError "registration, component EOF, actions, job or advance mismatch")
  IO.println "Prepared registered replay. Checking worker stream and final clock."
  (← IO.getStdout).flush
  let c ← streamFile (dir/"observations.le32") p.jobs
  IO.println s!"PASS {p.frames.length} frames, 851 reconstructed action compressions (846 seeded + 5 fresh)"
  IO.println s!"PASS {p.jobs.length} jobs, {p.draws.length} timed advances including the 5 fresh replies"
  IO.println s!"PASS {c.wire.count} observations, {c.worker.issued} issues, {c.worker.passed} passing, {c.worker.issued-c.worker.sid} discarded"
  IO.println "No independent physical compression log was supplied."

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ActionReadback

def main (args : List String) : IO Unit := do
  let [app,products,dir] := args
    | throw (IO.userError "expected APP_DIR PRODUCTS_FILE COMPONENT_DIR")
  Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ActionReadback.runFiles app products dir
