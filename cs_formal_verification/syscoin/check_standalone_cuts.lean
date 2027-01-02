import NativeWorkAppDenseWorkers

/-! In-memory controls on prefixes of the registered two-core component capture. -/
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


open Observed (Observation)
open App.DenseWorkers (State)
deriving instance DecidableEq for Lane, Pool, Status

private def same (u v : State) : Bool :=
  u.sid == v.sid && u.tick == v.tick && u.issued == v.issued && u.passed == v.passed &&
    decide (u.status = v.status) && u.rest.map Job.key == v.rest.map Job.key

private def check (ok : Bool) (scope : String) : IO Unit :=
  unless ok do throw (IO.userError scope)

private def runPrefix (s : State) (xs : List Observation) : IO State := do
  let some q := chunk s s.tick xs | throw (IO.userError "invalid good prefix")
  return q

private def reject (s : State) (xs : List Observation) (scope : String) : IO Unit :=
  check (chunk s s.tick xs).isNone scope

private def controls (dir : System.FilePath) (expected : List Job) : IO Unit := do
  let raw ← IO.FS.withFile (dir/"observations.le32") .read fun h => h.read 327491
  let some (os,_) := ObservationWire.feed ObservationWire.initial
    (raw.data.toList.map UInt8.toBitVec) | throw (IO.userError "prefix")
  let init : State := {rest := expected}
  let head := os.take 6
  let [.start 0,.work (.probe 0 p),.work (.complete 1),.event 0,.digest 0 ds,.event 1] := head
    | throw (IO.userError "serial prefix shape")
  let some j := expected.head? | throw (IO.userError "empty")
  check (p.passed && j.key.bits == 0) "serial width"
  let first ← runPrefix init head
  check (first.sid == 1 && first.passed == 1 && first.issued == 1 && !done first 6)
    "local success is a prefix"
  let cut ← runPrefix init (head.take 2)
  check ((live cut).length == 1 && !done cut 2) "missing completion"
  check (same first (← runPrefix cut (head.drop 2))) "rejoin"
  check (chunk cut 0 (head.drop 2)).isNone "reset absolute count"
  reject cut [.work (.complete 0)] "unknown ticket"
  reject cut [.work (.complete 2)] "future ticket"
  reject cut [.work (.complete 1),.work (.complete 1)] "duplicate completion"
  reject cut [.event 0] "pending at finalization"
  reject cut [.work (.probe 0 p)] "occupied lane"
  reject cut [.start 1] "overlapping launch"
  reject init [.start 1] "wrong launch"
  reject init [.start 0,.work (.probe 0 {p with raw := p.raw ^^^ 1})] "same decision word"
  reject init [.start 0,.work (.probe 0 {p with passed := false})] "wrong flag"
  reject init [.start 0,.work (.probe 0 {p with lo := 1})] "wrong nonce"
  reject init [.start 0,.work (.probe 1 p)] "wrong search"
  reject init [.start 0,.work (.probe 0 {p with worker := 1})] "unexpected worker"
  let post ← runPrefix cut [.work (.complete 1),.event 0]
  reject post [.digest 1 ds] "wrong event index"
  reject post [.digest 0 ds.tail] "short digest"
  reject post [.digest 0 (ds.set 7 ((ds[7]?.getD 0) ^^^ 1))] "last digest word"
  reject post [.digest 0 ds,.event 0] "verification repeated as report"
  let bytes := ObservationWire.wire head
  for i in [:bytes.length+1] do
    let some (a,d) := ObservationWire.feed ObservationWire.initial (bytes.take i)
      | throw (IO.userError "serial feed")
    let some (b,e) := ObservationWire.feed d (bytes.drop i)
      | throw (IO.userError "serial continuation")
    let partialState ← runPrefix init a
    check (d.count == partialState.tick && !done partialState d.count) "early EOF"
    check (e.count == 6 && ObservationWire.finish e && same first (← runPrefix partialState b)) "byte cut"
    if i == bytes.length - 1 then check (!ObservationWire.finish d) "truncated record"
  IO.println s!"PASS {bytes.length+1} serial byte cuts, prefix, truncation and 17 rejection controls"
  let ix := os.findIdx (· == .start 4)
  let start ← runPrefix init (os.take ix)
  let .start 4 :: .work (.poll 4 w base old) :: .work (.probe 4 q) :: _ := os.drop ix
    | throw (IO.userError "parallel prefix shape")
  check (start.sid == 4 && start.tick == ix && !done start ix) "serial end"
  let launch ← runPrefix start [.start 4]
  reject launch [.work (.poll 4 w base 0)] "poll old"
  reject launch [.work (.poll 4 w (base+1) old)] "poll base"
  reject launch [.work (.probe 4 q)] "poll missing"
  let started ← runPrefix launch [.work (.poll 4 w base old)]
  reject started [.work (.poll 4 w base old)] "duplicate poll"
  reject started [.work (.publish 4 w base old)] "early publication"
  let issued ← runPrefix started [.work (.probe 4 q)]
  reject issued [.work (.complete 2)] "relative ticket"
  let mut now := start
  let mut overlap := false
  let mut steps := 0
  for o in (os.drop ix).take 2048 do
    now ← runPrefix now [o]
    steps := steps+1
    if (live now).length == 2 then
      overlap := true
      break
  check overlap "control requires two concurrent issues within the selected prefix"
  let suffix := (os.drop ix).take (steps+12)
  let whole ← runPrefix start suffix
  for i in [:suffix.length+1] do
    let partialState ← runPrefix start (suffix.take i)
    check (same whole (← runPrefix partialState (suffix.drop i))) "parallel rejoin"
  IO.println s!"PASS {suffix.length+1} parallel cuts including two live issues and 6 rejection controls"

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
  controls dir expected
