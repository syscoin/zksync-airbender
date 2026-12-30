import NativeWorkAppDenseWorkGate

/-! Compare the registered standalone gates with the full-state evaluator. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open App.DenseWorkers
open App.DenseWorkGate
open App.DenseDispatch (low high)
open CPU.Bridge.Sequence
open RetainedEpilogue.Unified
open NC4.Sidecar (Words)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError s!"wrong word count in {file.fileName.getD ""}")
  let some ws := NC4.Sparse.wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  return ws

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
  IO.println s!"PASS {expected.length} expected searches from full standalone replay"
  (← IO.getStdout).flush
  unless expected.length == 36 do throw (IO.userError "unexpected work count")
  let mut probes := 0
  for j in expected do
    let key := candidate j.seed j.key.lo j.key.hi
    unless replyWords (actual key) == j.digest do throw (IO.userError "winning digest")
    let w : Seed := ⟨j.digest.toArray⟩
    let link := Blake.hashes.hash (List.ofFn w)
    unless replyWords (actual (digestLink w)) == List.ofFn link do
      throw (IO.userError "eight-word digest")
    for (lane, i) in j.lengths.zipIdx do
      if lane > 0 then
        for pos in [0,lane-1] do
          let k := Ledger.NativeWorkSchedule.nonce j.size i pos
          let q := candidate j.seed (low k) (high k)
          unless replyWords (actual q) == List.ofFn (Statement.workSeed j.seed (low k) (high k)) do
            throw (IO.userError "boundary digest")
          probes := probes+1
  IO.println s!"PASS {expected.length} winners, {expected.length} links and {probes} lane boundary evaluations"
  let raw ← IO.FS.withFile (dir / "observations.le32") .read fun h => h.read 8192
  let some (obs,_) := ObservationWire.feed ObservationWire.initial (ArchiveReader.bytes raw)
    | throw (IO.userError "wire prefix")
  let mut misses := 0
  for o in obs do
    match o with
    | .work (.probe k p) =>
      let some j := expected[k]? | throw (IO.userError "probe job")
      let x := Statement.asWord (actual (candidate j.seed p.lo p.hi) 0)
      unless x == p.raw && HashRead.passes x j.key.bits == p.passed do
        throw (IO.userError "raw probe")
      if !p.passed then misses := misses+1
    | _ => pure ()
  unless misses > 0 do throw (IO.userError "missing negative outcomes")
  IO.println s!"PASS {misses} recorded misses from first 8192 bytes"
