import NativeWorkAppDenseGkr

/-! Replay the GKR portion of a native140 standalone component on the
registered CPU application. The complete proof and transcripts stay
private. Check framing before decoding and compare prefixes in order. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open App.DenseGkr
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
  let some v := App.decode (← readWords (app/"owner.le32") 1589)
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
  let some initial := begin? v e xs ⟨0,tape,calls,0,reads,actions⟩
    | throw (IO.userError "initial commitments, work or frame")
  IO.println "PASS registered owner, memory draw, lookup work, 192 evaluation words and four full blocks"
  let mut state := initial
  for k in plan do
    let some next := runLayer Blake.hashes state k
      | throw (IO.userError s!"layer beginning at {state.rest.pos}")
    state := next
  let c := state.rest
  unless c.pos == 9294 && c.prior == 50 && c.tape == tape.drop 9294 &&
      c.calls == calls.drop 4788 && c.reads == reads.drop 559 && c.actions == actions.drop 16944 do
    throw (IO.userError "GKR boundary")
  IO.println "PASS 342 exact weighted requests, 20 product checks, 708 transcript actions and 50 reads"
  IO.println "PASS GKR prefix ends at 9294 before batched proximity work"
  let accepts := fun p cs rs log => (replay v e xs p cs rs log).isSome
  for i in [0,8,135,136,137,138,329,330,425,426,449,7289,7290,9066,9293] do
    if accepts (alterWord tape i) calls reads actions then throw (IO.userError s!"changed proof {i}")
  for i in [0,1,2,7,8,13,3780,4787] do
    if accepts tape (alterWord calls i) reads actions then throw (IO.userError s!"changed request {i}")
  for i in [0,11,19,41,85,558] do
    if accepts tape calls (alterWord reads i) actions then throw (IO.userError s!"changed read {i}")
  for i in [0,1,2,3,202,203,248,16943] do
    if accepts tape calls reads (alterWord actions i) then throw (IO.userError s!"changed action {i}")
  if accepts (tape.take 9293) calls reads actions || accepts tape (calls.take 4787) reads actions ||
      accepts tape calls (reads.take 558) actions || accepts tape calls reads (actions.take 16943) then
    throw (IO.userError "truncated prefix")
  let shift := calls.take 14 ++ calls
  if accepts tape shift reads actions || accepts tape (calls.drop 14) reads actions then
    throw (IO.userError "duplicated or omitted request")
  unless accepts (tape.take 9294) (calls.take 4788) (reads.take 559) (actions.take 16944) &&
      accepts (alterWord tape 9294) (alterWord calls 4788) (alterWord reads 559)
        (alterWord actions 16944) do
    throw (IO.userError "prefix depends on suffix")
  IO.println "PASS exact prefix alone and unchanged result on altered unread suffix"
  let moved := xs.drop 6 ++ xs.take 6
  let exchange := moved.take 90 ++ xs.take 6 ++ xs.drop 96
  unless exchange != xs && Ext.equal (Gkr.rangeProduct exchange 0) (Gkr.rangeProduct xs 0) do
    throw (IO.userError "control must preserve the read product")
  if (replay v e exchange (tape.take 138 ++ exchange ++ tape.drop 330) calls reads actions).isSome then
    throw (IO.userError "permuted read bank")
  let swapped := xs.drop 96 ++ xs.take 96
  unless swapped != xs && Ext.equal (Gkr.rangeProduct swapped 0) (Gkr.rangeProduct xs 16) do
    throw (IO.userError "unexpected frame control")
  if (replay v e swapped (tape.take 138 ++ swapped ++ tape.drop 330) calls reads actions).isSome then
    throw (IO.userError "swapped read and write")
  IO.println "PASS changed inputs, reads, requests, actions and truncated prefixes rejected"
