import NativeWorkAppDenseDrawWire

/-! Check the full draw rows against the checked component, then reconstruct the first query independently from its read frames. -/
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

private def chains (tape : Words) : Option (List App.DenseDriver.Exposure × Words) := do
  let mut rest := tape
  let mut hits := []
  let mut last := []
  let plan := [(true,2),(false,4)] ++ List.replicate 20 (false,2) ++
    List.replicate 3 (false,1) ++ List.replicate 3 (true,1) ++ [(true,31)]
  for (paid,n) in plan do
    if paid then
      guard (rest.take 1 == [0] && rest.length ≥ 20)
      last := (rest.drop 12).take 8
      rest := rest.drop 20
    for i in [:n] do
      guard (rest.take 3 == [1,BitVec.ofNat 32 i,BitVec.ofNat 32 n])
      let digest := (rest.drop 3).take 8
      guard (digest.length == 8)
      if i > 0 then
        let d := App.DenseDispatch.concrete last
        guard (digest == List.ofFn d)
        hits := App.DenseDriver.Exposure.full last d :: hits
      else if paid then
        guard (last == digest)
      last := digest
      rest := rest.drop 11
  guard rest.isEmpty
  return (hits.reverse,last)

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
  unless expected.length == 36 do throw (IO.userError "search count")
  let rows ← readWords (dir/"advances.le32") (77*17)
  let some ds := App.DenseDrawWire.demand f tape rows | throw (IO.userError "input order or digest")
  unless ds.length == 77 && ds.flatMap App.DenseDrawWire.frame == rows do
    throw (IO.userError "frame roundtrip")
  let some (hits,last) := chains (reads.take 1013) | throw (IO.userError "prior chains")
  let keys := App.DenseEightKeys.keys hits
  unless keys.length == 54 && (ds.map Prod.snd).take 55 == keys ++ [last] &&
      (rows.drop (17*54+9)).take 8 == List.ofFn (App.DenseDispatch.concrete last) do
    throw (IO.userError "prior keys or correction")
  IO.println "PASS 36 search inputs, 77 ordered inputs and full replies, 54 prefix keys and first correction"
  (← IO.getStdout).flush
  let swap := (rows.drop 17).take 17 ++ rows.take 17 ++ rows.drop 34
  for bad in [rows.drop 17, rows ++ [0], swap, rows.set 1 ((rows[1]?.getD 0) ^^^ 1),
      rows.set 9 ((rows[9]?.getD 0) ^^^ 1)] do
    if (App.DenseDrawWire.demand f tape bad).isSome then throw (IO.userError "bad stream accepted")
  for i in [:77] do
    let r := (rows.drop (17*i)).take 17
    for j in [1 + i%8,9 + i%8] do
      if (App.DenseDrawWire.read 1 (r.set j ((r[j]?.getD 0) ^^^ 1))).isSome then
        throw (IO.userError "bad draw row accepted")
  IO.println "PASS missing row, surplus word, reordered frames, two word edits and 154 individual row edits rejected"
