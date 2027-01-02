import NativeWorkAppDenseDrawBoot

/-! Drive the first six worker steps and 24 ordinary draws directly
from the application seed and proof tape. Worker records, read frames
and draw rows are used for comparison only. -/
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

private def observe (xs : App.DensePrior.Log) : List (Words × Words) :=
  xs.map fun x => match x with
    | .partialWord k w => (k,[w])
    | .full k d => (k,List.ofFn d)


def main (args : List String) : IO Unit := do
  let [a,t] := args | throw (IO.userError "expected application and component")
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
  let tape ← readWords (dir/"proof.le32") 141692
  let seed := App.DenseGkr.incoming v e
  let p := App.DenseDrawBoot.caller 0 seed tape (fun _ => none)
  let H := App.DenseDispatch.concrete
  let y := App.DenseMix.run p 30 App.DenseMix.boot H
  let log := observe y.log
  unless y.value.records.length == 6 && y.value.cursor.tick == 6 && y.value.cursor.sid == 1 &&
      y.value.live && y.value.history.length == 30 && log.length == 26 do
    throw (IO.userError "clock or phase")
  let .stop := p y.value.history | throw (IO.userError "failed to return to worker controller")
  let some expected := ObservationWire.encode y.value.records | throw (IO.userError "invalid worker frames")
  let raw ← IO.FS.withFile (dir/"observations.le32") .read fun file => file.read expected.length.toUSize
  let some os := ObservationWire.decode (ArchiveReader.bytes raw)
    | throw (IO.userError "worker record framing")
  unless os == y.value.records && ArchiveReader.bytes raw == expected do throw (IO.userError "first six worker observations")
  let reads ← readWords (dir/"reads.le32") 2227
  let root := App.DenseLookup.root seed
  let d := List.ofFn (H root)
  unless reads.take 20 == [0] ++ root ++ [0] ++ d &&
      log.take 2 == [(root,d.take 1),(root,d)] do throw (IO.userError "lookup exposures")
  let rows ← readWords (dir/"advances.le32") (77*17)
  let captured := rows.take (24*17)
  let produced := (log.drop 2).flatMap fun (k,z) => [6] ++ k ++ z
  unless produced == captured && produced.length == 408 do
    throw (IO.userError "policy and draw rows disagree")
  IO.println "PASS from boot, six worker records, two lookup exposures and 24 draw frames"
  let q := App.DenseDrawTree.beginDraws tape d
  let ks := (log.drop 2).map Prod.fst
  let ds := App.DenseDrawPolicy.replies y.value.history
  for i in [:25] do
    unless App.DenseDrawTree.offer q (ds.take i) == ks[i]? do
      throw (IO.userError "next draw input")
  let single := fun (_ : Words) (_ : Fin 8) => (0 : BitVec 32)
  let z := App.DenseMix.run p 30 App.DenseMix.boot single
  let zs := (observe z.log).drop 2
  unless zs.length == 24 && zs.map Prod.fst == App.DenseDrawBoot.keys seed tape single &&
      (zs.map Prod.fst).eraseDups.length < 24 && z.value.cursor.tick == 6 do
    throw (IO.userError "repeated ordinary inputs")
  IO.println "PASS all 25 prefix choices including handoff, repeated keys on a constant table"
