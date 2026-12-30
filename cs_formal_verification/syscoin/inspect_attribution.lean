import NativeWorkMemoryAttribution
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryAttribution
def main (args : List String) : IO Unit := do
  let [dir,ws] := args | throw (IO.userError "application directory and full caps")
  let root : System.FilePath := dir
  unless ← (root/"complete").pathExists do throw (IO.userError "incomplete capture")
  let readFile : System.FilePath → IO (List NC4.Sparse.Byte) := fun p => do
    return ArchiveReader.bytes (← IO.FS.readBinFile p)
  let z : Raw := ⟨(← readFile (root/"owner.le32")), (← readFile ws),
    (← readFile (root/"delivery.le32")), (← readFile (root/"challenges.le32")),
    (← readFile (root/"starts.le32")), (← readFile (root/"events.le32")),
    (← readFile (root/"observations.le32"))⟩
  let some t := saved z | throw (IO.userError "saved comparison rejected")
  IO.println s!"isolated app only, issues {t.count}, lanes {t.report.lengths}"
