import NativeWorkAppDenseControl

/-! Recompute a complete standalone worker capture from erased commands, rehashing every issue. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open App.DenseWorkers
open CPU.Bridge.Sequence
open RetainedEpilogue.Unified
open NC4.Sidecar (Words)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError s!"wrong word count in {file.fileName.getD ""}")
  let some ws := NC4.Sparse.wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  return ws

open App.DenseDriver (Cursor Spec)
open Observed (Observation)

private structure Scan where
  cursor : Cursor := ⟨0,0,.idle⟩
  probes : Nat := 0
  successes : Nat := 0
  digests : Nat := 0

private def checkRun (jobs : List Job) (cfg : List Spec) (s : Scan)
    (o : Observation) : Option Scan := do
  let cmd ← App.DenseControl.erase cfg o
  let node ← App.DenseDriver.next s.cursor cmd
  let f := node.run App.DenseDispatch.concrete
  guard (f.recorded == o)
  let q := {s with cursor := f.state}
  match f.notice with
  | .worker (.issue _ _) => return {q with probes := q.probes + 1}
  | .worker (.complete _ _ passed) => return {q with successes := q.successes + passed.toNat}
  | .join n =>
    let j ← jobs[s.cursor.sid]?
    guard (n == App.DenseWinners.winner j)
    return q
  | .digest ws =>
    let j ← jobs[s.cursor.sid]?
    guard (ws == j.digest)
    return {q with digests := q.digests + 1}
  | .report r =>
    let j ← jobs[s.cursor.sid]?
    guard (r.best == App.DenseWinners.winner j && r.hits == j.passing && r.counts == j.lengths)
    return q
  | _ => return q

private def scan (jobs : List Job) (cfg : List Spec) (s : Scan) (pos : Nat)
    (os : List Observation) : Option Scan :=
  if s.cursor.tick = pos then os.foldlM (checkRun jobs cfg) s else none

def main (args : List String) : IO Unit := do
  let [a,b,t] := args | throw (IO.userError "expected application, reduced products and component")
  let app : System.FilePath := a
  let dir : System.FilePath := t
  unless (← (dir/"complete").pathExists) && (← (app/"complete").pathExists) do
    throw (IO.userError "missing completion")
  let owner ← readWords (app/"owner.le32") 1589
  let some v := App.decode owner
    | throw (IO.userError "owner")
  let st := NC4.Sparse.bytesOf (← readWords (app/"starts.le32") 13)
  let ev := NC4.Sparse.bytesOf (← readWords (app/"events.le32") 47)
  let some r := App.readRun st ev | throw (IO.userError "memory report")
  let e ← readWords (app/"challenges.le32") 42
  unless App.checkedDraw (App.seed v) r st ev e do throw (IO.userError "external challenges")
  let xs := ((← readWords b 2112).drop (192*6)).take 192
  let tape ← readWords (dir/"proof.le32") 141692
  let calls ← readWords (dir/"requests.le32") 5110
  let reads ← readWords (dir/"reads.le32") 2227
  let actions ← readWords (dir/"actions.le32") 18509
  unless App.Masks.TopOK v.tops do throw (IO.userError "top word")
  let some f := App.DenseWhir.replay v e xs tape calls reads actions
    | throw (IO.userError "component")
  let starts := NC4.Sparse.bytesOf (← readWords (dir/"starts.le32") 468)
  let events := NC4.Sparse.bytesOf (← readWords (dir/"events.le32") 1220)
  let some expected := inputs f.s starts events | throw (IO.userError "work trace")
  let cfg := expected.map App.DenseDispatch.input
  IO.println s!"PASS {cfg.length} worker inputs from standalone verification"
  (← IO.getStdout).flush
  let some (result,n) ← ObservationWire.foldFile (dir/"observations.le32") 32749
        ({} : Scan) (scan expected cfg)
    | throw (IO.userError "driver mismatch")
  let ⟨tick,count,.idle⟩ := result.cursor | throw (IO.userError "unfinished search")
  unless tick == n && count == 36 && result.digests == count && cfg.length == count do
    throw (IO.userError "wrong endpoint")
  IO.println s!"PASS regenerated {n} observations from erased controls with {count} matching reports"
  IO.println s!"PASS {result.probes} probes, {result.successes} passing, {result.digests} full reads"
