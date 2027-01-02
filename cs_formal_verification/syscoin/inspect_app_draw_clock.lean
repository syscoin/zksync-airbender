import NativeWorkAppDenseDrawClock

/-! Read all observations, retaining only event positions. Run alongside
the worker-value and draw-input checks on the same immutable capture. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook.App.DenseDrawClock
open CPU.Bridge.Sequence
open NC4.Sidecar (Words)

private def offsets (rows : Words) : List Nat :=
  ((List.range 77).map fun i => (rows[17*i]?.getD 0).toNat)

def main (args : List String) : IO Unit := do
  let [arg] := args | throw (IO.userError "expected a standalone CPU capture")
  let dir : System.FilePath := arg
  unless (← (dir/"complete").pathExists) do throw (IO.userError "missing completion")
  let raw ← IO.FS.readBinFile (dir/"advances.le32")
  unless raw.size == 4*17*77 do throw (IO.userError "advance length")
  let some rows := NC4.Sparse.wordsOf (raw.data.toList.map UInt8.toBitVec)
    | throw (IO.userError "advance alignment")
  let some (c,n) ← ObservationWire.foldFile (dir/"observations.le32") 32749
      ({} : Clock) chunk
    | throw (IO.userError "worker observation stream")
  let some ts := checked c n | throw (IO.userError "worker event IDs or length")
  let expected := expand ts
  unless offsets rows == expected do throw (IO.userError "draw at wrong worker position")
  IO.println s!"PASS {n} observations, {ts.length} events, {(stops ts).length} reports, {expected.length} advances"
  for i in [:77] do
    let edited := rows.set (17*i) ((rows[17*i]?.getD 0) ^^^ 1)
    if offsets edited == expected then throw (IO.userError "unchanged offset control")
  if (checked c (n+1)).isSome || (checked {c with rev := c.rev.drop 1} n).isSome then
    throw (IO.userError "worker count or last event")
  IO.println "PASS 77 offset edits, changed record count and missing final event rejected"
