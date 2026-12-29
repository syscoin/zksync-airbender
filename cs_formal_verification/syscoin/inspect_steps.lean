import NativeWorkTranscriptSteps
open Ledger.NativeAdaptiveOracle.Blocks.Concrete

def main (args : List String) : IO Unit := do
  let [le,reader,steps] := args | throw (IO.userError "Expected full LE32 and both transcript files")
  let some w := ArchiveReader.streamWords (← IO.FS.readBinFile le) | throw (IO.userError "LE32 length")
  let rs ← IO.FS.readBinFile reader
  let ss ← IO.FS.readBinFile steps
  unless rs.size == 17676 && ss.size == 214792 do throw (IO.userError "Unexpected two-slot file sizes")
  let some (actions,_) := TranscriptSteps.check w rs ss | throw (IO.userError "Transcript replay failed")
  IO.println s!"PASS {actions.length} ordered actions, {TranscriptSteps.reads actions} reads including 68 work assertions"
