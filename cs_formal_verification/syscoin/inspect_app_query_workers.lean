import NativeWorkAppDenseRace

/-! Recompute the base query worker interval using the seed generated from
physical rows. Read neither a supplied nonce nor a digest to drive it.
Keep original global ticket numbers and stop precisely at its report. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open App.DenseRace
open CPU.Bridge.Sequence
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError s!"wrong word count in {file.fileName.getD ""}")
  let some ws := NC4.Sparse.wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  return ws
private def replay (path : System.FilePath) (seed : Seed) : IO (Nat × Scan) := do
  let size := (← path.metadata).byteSize.toNat
  IO.FS.withFile path .read fun handle => do
    let mut state := ObservationWire.initial
    let mut start := none
    let mut acc := initial 0
    let mut sid := 0
    for _ in [:size+1] do
      let data ← handle.read 32749
      if data.isEmpty then break
      let some (batch,next) := ObservationWire.feed state (data.data.toList.map UInt8.toBitVec)
        | throw (IO.userError "bad frame")
      let mut tick := state.count
      for o in batch do
        if let .start i := o then
          unless i == sid do throw (IO.userError "start order")
          if i == 4 then
            start := some tick
            acc := initial tick
          sid := sid+1
        if let some pos := start then
          unless acc.cursor.tick == tick do throw (IO.userError "ticket discontinuity")
          let some out := step seed acc o | throw (IO.userError s!"worker mismatch at {tick}")
          acc := out
          if o == .event 9 then return (pos,acc)
        tick := tick+1
      state := next
    throw (IO.userError "missing first query report")

def main (args : List String) : IO Unit := do
  let [t,g] := args | throw (IO.userError "expected component and generated prefix")
  let dir : System.FilePath := t
  let gen : System.FilePath := g
  unless (← (dir/"complete").pathExists) && (← (gen/"complete").pathExists) do
    throw (IO.userError "incomplete")
  let pre ← readWords (gen/"outside-seed.le32") 8
  let seed := Seed.mk pre.toArray
  let (tick,z) ← replay (dir/"observations.le32") seed
  let ⟨last,5,.idle⟩ := z.cursor | throw (IO.userError "bad exit")
  let .done n ds report := z.phase | throw (IO.userError "no report")
  let lo := App.DenseDispatch.low n
  let hi := App.DenseDispatch.high n
  let q ← readWords (gen/"query.le32") 9454
  let raw ← readWords (gen/"query-raw.le32") 248
  let st := NC4.Sparse.bytesOf (← readWords (dir/"starts.le32") 468)
  let ev := NC4.Sparse.bytesOf (← readWords (dir/"events.le32") 1220)
  let some (rows,events) := EventWire.checkPair st ev | throw (IO.userError "event wire")
  let some row := rows[4]? | throw (IO.userError "start")
  let some v := events[8]? | throw (IO.userError "verification")
  let some (Observed.Event.search key bits counts hits winner) := events[9]? | throw (IO.userError "search")
  unless App.DenseWhir.recordOK (⟨pre,lo,hi,21⟩,row,v,Observed.Event.search key bits counts hits winner) 4 &&
      List.ofFn report.cfg.seed == pre && report.cfg.bits == 21 && n == report.best &&
      n == winner.toNat && q.drop 9452 == [lo,hi] && raw.take 8 == ds &&
      report.counts == counts && z.probes == counts.sum && report.hits == hits &&
      z.hits == (hits.filterMap id).length && z.full == 1 do
    throw (IO.userError "worker result differs from the two receipts")
  IO.println s!"PASS base query interval [{tick}, {last}), winner {n}, lanes {counts}, hits {hits}"
  IO.println s!"PASS {z.probes} probes, {z.probes-1} nonwinning, {z.hits} passing, {z.full} full reads"
