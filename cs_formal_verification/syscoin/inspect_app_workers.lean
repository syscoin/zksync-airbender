import NativeWorkAppReplay

/-! One two-worker application memory search. Check the stored
hash words against the same seed and nonces used by the scheduler. -/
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
  let out ← readWords (dir/"challenges.le32") 42
  let some (rev,n) ← ObservationWire.foldFile (dir/"observations.le32") 32749 [] collect
    | throw (IO.userError "observation framing")
  let os := rev.reverse
  IO.println s!"PASS {n} decoded observations"
  (← IO.getStdout).flush
  unless App.replay seed r st ev out os do throw (IO.userError "inconsistent draw, schedule or probe")
  let ps := Observed.packets (Observed.body (os.drop 1))
  IO.println s!"PASS all {ps.length} candidate hash words and pass flags"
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

  let idx := os.findIdx fun o => match o with
    | .work (.probe _ p) => !p.passed
    | _ => false
  let some (.work (.probe sid p)) := os[idx]? | throw (IO.userError "no failed candidate")
  let changed := {p with raw := p.raw ^^^ 1}
  unless HashRead.passes changed.raw 19 == p.passed do
    throw (IO.userError "control changed the work decision")
  let altered := os.set idx (.work (.probe sid changed))
  unless App.audit seed r altered do throw (IO.userError "control changed the schedule")
  if App.replay seed r st ev out altered then throw (IO.userError "changed losing word accepted")
  IO.println "PASS schedule unchanged and replay rejected an altered losing word"
  if App.hashed seed changed || App.hashed seed {p with passed := true} ||
      App.hashed seed {p with lo := p.lo ^^^ 1} ||
      App.hashed seed {p with hi := p.hi ^^^ 1} then
    throw (IO.userError "changed losing candidate accepted")
  IO.println "PASS altered losing word with same gate decision, flag and nonce limb controls"
