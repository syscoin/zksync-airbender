import NativeWorkFirstExternal

/-!
Derive the 5757 application draw using only the owner and worker records.
The terminal join reads the finished machine. This does not select earlier
polls, or certify that the recorded interleaving is the deployed scheduler.
-/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open CPU.Bridge.Sequence
open CPU.Bridge.Worker.Events
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open NC4.Sparse (wordsOf)
open NC4.Sidecar (Words)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError "wrong word count")
  let some ws := wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  return ws

private def collect (acc : List Observed.Observation) (_ : Nat) (xs : List Observed.Observation) :=
  some (xs.foldl (fun a x => x :: a) acc)

private def reconstruct (dir : System.FilePath) : IO Words := do
  let some v := App.decode (← readWords (dir/"owner.le32") 1589)
    | throw (IO.userError "owner")
  let some (rev,count) ← ObservationWire.foldFile (dir/"observations.le32") 32749 [] collect
    | throw (IO.userError "observation framing")
  let .start 0 :: rest := rev.reverse | throw (IO.userError "start")
  let os := Observed.body rest
  let some xs := Observed.scan 0 0 1 [] os | throw (IO.userError "worker scan")
  let cfg := App.config (App.seed v)
  let some q := CPU.Bridge.Worker.RecordedRun.run cfg 1 (initial cfg) xs
    | throw (IO.userError "worker transitions")
  let .check i := demand cfg (fun _ => .join) q | throw (IO.userError "no joined nonce")
  unless i < 2^64 do throw (IO.userError "nonce width")
  let derived := App.DenseFirstExternal.produce (App.message v) (UInt64.ofNat i)
  IO.println s!"{count} observations, {xs.length} worker inputs, joined nonce {i}, {derived.length} words"
  (← IO.getStdout).flush
  unless App.allProbes (App.seed v) os do throw (IO.userError "worker hash")
  return derived

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected application capture directory")
  let dir : System.FilePath := path
  unless ← (dir/"complete").pathExists do throw (IO.userError "incomplete capture")
  let derived ← reconstruct dir
  unless derived == (← readWords (dir/"challenges.le32") 42) do
    throw (IO.userError "challenge mismatch")
  IO.println "PASS worker hashes and 42 application challenge words"
