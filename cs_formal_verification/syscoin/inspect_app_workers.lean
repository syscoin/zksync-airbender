import NativeWorkAppWorkers

/-! One two-worker application memory search. The companion Python
replay recomputes every probe, including losing and discarded work. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open CPU.Bridge.Sequence
open Observed (Observation)
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open NC4.Sparse (wordsOf)
open NC4.Sidecar (Words)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError "wrong word count")
  let some ws := wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  return ws

private def collect (acc : List Observation) (_ : Nat) (xs : List Observation) :=
  some (xs.foldl (fun a x => x :: a) acc)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected registered application output directory")
  let dir : System.FilePath := path
  unless ← (dir/"complete").pathExists do throw (IO.userError "incomplete capture")
  let some x := App.decode (← readWords (dir/"owner.le32") 1589)
    | throw (IO.userError "owner")
  let st := NC4.Sparse.bytesOf (← readWords (dir/"starts.le32") 13)
  let ev := NC4.Sparse.bytesOf (← readWords (dir/"events.le32") 47)
  let some r := App.readRun st ev | throw (IO.userError "missing report")
  let seed := App.seed x
  unless App.checkedDraw seed r st ev (← readWords (dir/"challenges.le32") 42) do
    throw (IO.userError "draw")
  let some (rev,n) ← ObservationWire.foldFile (dir/"observations.le32") 32749 [] collect
    | throw (IO.userError "observation framing")
  let os := rev.reverse
  IO.println s!"PASS {n} decoded observations"
  (← IO.getStdout).flush
  unless App.audit seed r os do throw (IO.userError "inconsistent worker schedule")
  IO.println s!"PASS checked {r.lengths} worker counts, absolute tickets, polls, publications and final reads"
  (← IO.getStdout).flush
  let first := os.findIdx fun o => match o with
    | .work (.complete _) => true
    | _ => false
  if first == os.length then throw (IO.userError "no completion")
  if App.audit seed r (os.set first (.work (.complete 0))) ||
      App.audit seed r (os.set 0 (.start 1)) ||
      App.audit seed r (os.set (n-1) (.digest 2 [])) then
    throw (IO.userError "bad ticket, start index or host digest accepted")
  IO.println "PASS changed completion ticket, start and final digest rejected"
