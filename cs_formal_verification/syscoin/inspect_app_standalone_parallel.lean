import NativeWorkAppDensePump

/-! Regenerate standalone parallel work with a fixed alternating policy. -/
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

private def launch (w : App.DenseWhir.Work) (sid : Nat) : IO Unit := do
  unless w.pre.length == 8 && w.bits > 16 && w.bits ≤ 32 do
    throw (IO.userError "unsupported parallel launch")
  let c : App.DenseDispatch.Input := ⟨⟨w.pre.toArray⟩,w.bits⟩
  let H := App.DenseDispatch.concrete
  let some (t,s) := App.DensePump.pump H c 0 sid (fun tick _ => tick % 2)
    | throw (IO.userError "parallel controller failed")
  let z := App.DenseCaller.terminal H c sid t s
  let [.join n,.digest ds,.report r] := z.signals | throw (IO.userError "rejected digest")
  let expected := Statement.packedNonce w.lo w.hi
  let digest := List.ofFn (Statement.workSeed c.seed w.lo w.hi)
  unless App.DenseDriver.close c s && z.reason == .stopped && z.state.sid == sid+1 &&
    n == expected && r.best == n && r.hits.contains (some n) && r.counts.length == 2 &&
    ds == digest && z.reads.length == 1 do throw (IO.userError "wrong terminal output")
  IO.println s!"PASS job {sid} width {c.bits} best {n} counts {r.counts} hits {r.hits} joined {t}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let a::b::t::ids := args | throw (IO.userError "expected application, reduced products and component")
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
  let jobs := f.s.history.reverse
  unless App.DenseWhir.finished f.s && jobs.length == 36 do throw (IO.userError "gate count")
  let allowed := (List.range jobs.length).filter fun i =>
    (jobs[i]?.map fun j => decide (16 < j.bits)).getD false
  let selection ← ids.mapM fun x => do
    let some n := x.toNat? | throw (IO.userError "expected a job index")
    unless allowed.contains n do throw (IO.userError "unknown parallel job")
    return n
  let chosen := if selection.isEmpty then allowed else selection
  unless allowed.length == 28 && chosen.eraseDups == chosen do throw (IO.userError "job list")
  for sid in chosen do
    let some w := jobs[sid]? | throw (IO.userError "missing work")
    launch w sid
  IO.println s!"PASS {chosen.length} parallel searches without worker records"
