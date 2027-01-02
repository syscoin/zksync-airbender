import NativeWorkAppWitness

/-! Compare an independent full-witness pass with the retained owner
and the separate, offline family 1991 replay. Keep the inputs private. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open App.Witness
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open NC4.Sidecar (Words)
open NC4.Sparse (wordsOf bytesOf)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError "wrong word count")
  let some ws := wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  return ws

def main (args : List String) : IO Unit := do
  let [path,old,file] := args | throw (IO.userError "expected application directory, 1991 cap and full replay")
  let dir : System.FilePath := path
  unless ← (dir/"complete").pathExists do throw (IO.userError "incomplete original capture")
  let recWords ← readWords (dir/"owner.le32") 1589
  let some v := App.decode recWords | throw (IO.userError "original owner")
  let ws ← readWords file 3085
  unless App.Witness.check recWords ws do throw (IO.userError "witness file")
  let c := flat ws
  unless c 7 == (← readWords old 128) do throw (IO.userError "offline 1991 commitment")
  let msg := fresh c v.tops
  unless msg.length == 1712 && msg == App.message v do throw (IO.userError "memory message")
  let st := bytesOf (← readWords (dir/"starts.le32") 13)
  let ev := bytesOf (← readWords (dir/"events.le32") 47)
  let some r := App.readRun st ev | throw (IO.userError "search record")
  let s := RetainedEpilogue.Unified.Blake.hashes.hash msg
  unless App.checkedDraw s r st ev (← readWords (dir/"challenges.le32") 42) do
    throw (IO.userError "original draw")
  IO.println "PASS 11 full-witness caps, 1589 fresh owner words, offline 1991 cap, 1712-word message, original draw"
  (← IO.getStdout).flush
  for i in [:3085] do
    let edit := ws.set i ((ws[i]?.getD 0) ^^^ 1)
    if App.Witness.check recWords edit then throw (IO.userError s!"undetected change at {i}")
  if App.Witness.check recWords (ws.take 3084) || App.Witness.check recWords (ws ++ [0]) then
    throw (IO.userError "wrong length accepted")
  -- Families one and two have the same width, domain and number of access sets.
  let a := ws.take 136
  let b := (ws.drop 136).take 136
  let tail := ws.drop 272
  let crosses := [b ++ a, a ++ a, b ++ b,
    a.take 8 ++ b.drop 8 ++ b.take 8 ++ a.drop 8,
    b.take 8 ++ a.drop 8 ++ a.take 8 ++ b.drop 8]
  unless a.drop 8 != b.drop 8 do throw (IO.userError "indistinguishable control payloads")
  for swap in crosses do
    if App.Witness.check recWords (swap ++ tail) then throw (IO.userError "crossed family accepted")
  IO.println "PASS 3085 changed words, two lengths and five swaps or duplicates rejected"
