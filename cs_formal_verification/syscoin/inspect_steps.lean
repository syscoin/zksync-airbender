import NativeWorkChallengeReads
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open RetainedEpilogue.Unified

/-! The historical two-slot fixture has two distinct kinds of raw draw.
Recompute the initial stream from the work preimage. Restart each later
draw at its recorded seed. Compare each block at its reader ordinal. -/
def inspect (actions : List TranscriptSteps.Action) (es : List VerifierReads.Entry)
    (mem : VerifierReads.Entry) : IO Unit := do
  let reads := actions.filterMap SuffixWire.retain
  let mut off : Nat := 0
  let mut first := 0
  let mut later := 0
  for e in es do
    off := off + 1
    for k in [:e.first] do
      let some (TranscriptSteps.Action.raw i n ws) := reads[off]? | throw (IO.userError "Missing work draw")
      unless i.toNat == k && n.toNat == e.first && ws == List.ofFn (ChallengeReads.recompute e k) do
        throw (IO.userError s!"Work draw mismatch at {off}")
      first := first+1
      off := off+1
    for x in e.rest do
      for k in [:x.count] do
        let some (TranscriptSteps.Action.raw i n ws) := reads[off]? | throw (IO.userError "Missing later draw")
        let b := Statement.advance (VerifierReads.seedOf x.start) k
        unless i.toNat == k && n.toNat == x.count && ws == List.ofFn b.get do
          throw (IO.userError s!"Later draw mismatch at {off}")
        later := later+1
        off := off+1
  off := off+1
  for i in [:43] do
    let some (TranscriptSteps.Action.iter j ws) := reads[off]? | throw (IO.userError "Missing iterator")
    unless j.toNat == i%8 && ws == List.ofFn (ChallengeReads.recompute mem (i/8)) do
      throw (IO.userError s!"Memory draw mismatch at {off}")
    off := off+1
  unless off == reads.length && first+later == 239 do throw (IO.userError "Read count")
  IO.println s!"PASS {first} work blocks, {later} later blocks and 43 memory reads"

def main (args : List String) : IO Unit := do
  let [le,reader,steps] := args | throw (IO.userError "Expected full LE32 and both transcript files")
  let some w := ArchiveReader.streamWords (← IO.FS.readBinFile le) | throw (IO.userError "LE32 length")
  let rs ← IO.FS.readBinFile reader
  let ss ← IO.FS.readBinFile steps
  unless rs.size == 17676 && ss.size == 214792 do throw (IO.userError "Unexpected two-slot file sizes")
  let some (actions,_) := TranscriptSteps.check w rs ss | throw (IO.userError "Transcript replay failed")
  let some (es,mem) := ArchiveReader.decode rs | throw (IO.userError "Reader replay failed")
  inspect actions es mem
  IO.println s!"PASS {actions.length} ordered actions, {TranscriptSteps.reads actions} reads including 68 work assertions"
