import NativeWorkAppDenseWhir

/-! Independent standalone WHIR replay from the verified component prefix. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open App.DenseWhir
open RetainedEpilogue.Unified
open NC4.Sidecar (Words)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError s!"wrong word count in {file.fileName.getD ""}")
  let some ws := NC4.Sparse.wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  return ws

private def alterWord (ws : Words) (j : Nat) : Words :=
  ws.set j ((ws[j]?.getD 0) ^^^ 1)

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
  let some g := App.DenseWhir.front v e xs tape calls reads actions
    | throw (IO.userError "GKR prefix")
  let some f := App.DenseWhir.begin? v e (tape[136]?.getD 0) (tape[137]?.getD 0) g
    | throw (IO.userError "proximity work")
  let last := (tape.drop 9090).take 204
  unless virtual g.layer.point last do throw (IO.userError "virtual setup")
  for j in [192,197,198,203] do
    if virtual g.layer.point (alterWord last j) then throw (IO.userError "virtual limb")
  IO.println "PASS three standard equations and two virtual setup values"
  let mut cur := f
  for k in App.DenseWhir.schedule do
    let some next := App.DenseWhir.round cur k
      | throw (IO.userError s!"round at {cur.s.c.pos}")
    let wrong := {cur with s := {cur.s with c := {cur.s.c with calls := alterWord cur.s.c.calls 7}}}
    if (App.DenseWhir.round wrong k).isSome then throw (IO.userError "incorrect quadratic request")
    let opened := 20*k.folds + if k.oodBits == 0 then 14 else 138
    let leaf := if k.folds == 1 then 64 else 6*2^k.folds
    for pos in [opened,opened+leaf] do
      let c := {cur.s.c with tape := alterWord cur.s.c.tape pos}
      if (App.DenseWhir.round {cur with s := {cur.s with c}} k).isSome then
        throw (IO.userError "opening control")
    IO.println s!"PASS {k.folds} folds, {k.queries} queries, cursor {next.s.c.pos}, {next.s.c.prior} reads"
    (← IO.getStdout).flush
    cur := next
  unless finished cur.s do throw (IO.userError "trailing data")
  let starts := NC4.Sparse.bytesOf (← readWords (dir/"starts.le32") 468)
  let events := NC4.Sparse.bytesOf (← readWords (dir/"events.le32") 1220)
  unless matchEvents cur.s starts events do throw (IO.userError "prover work events")
  if matchEvents cur.s (NC4.Sparse.bytesOf (alterWord (← readWords (dir/"starts.le32") 468) 1)) events ||
      matchEvents cur.s starts (events.drop 4) || matchEvents cur.s starts (events ++ events) then
    throw (IO.userError "changed start or unbalanced events")
  let complete := fun p q a b => registered owner e xs p q a b st ev starts events
  unless complete tape calls reads actions do throw (IO.userError "full replay")
  if complete (tape ++ [0]) calls reads actions || complete (tape.take 141691) calls reads actions ||
      complete tape calls (alterWord reads 2226) actions ||
      complete tape calls reads (alterWord actions 18508) then
    throw (IO.userError "last proof, action or draw word")
  IO.println "PASS virtual limbs, requests, opening words, final word and framing controls"
  IO.println "PASS all 36 prover work records matched in order"
  IO.println "PASS consumed full component, weighted and unweighted requests, reads and actions"
