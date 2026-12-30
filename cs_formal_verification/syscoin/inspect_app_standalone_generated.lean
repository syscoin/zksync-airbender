import NativeWorkAppDenseLaunch

/-! Check the generated standalone GKR body against the verifier and the
recorded requests, then recover the batch work and challenge. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open App.DenseLookup
open App.DenseDispatch (Oracle concrete)
open App.DenseCharges (shortKey longKey)
open App.DenseDriver (Result Exposure)
open CPU.Bridge.Sequence
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError s!"wrong word count in {file.fileName.getD ""}")
  let some ws := NC4.Sparse.wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  return ws


private def winner (r : Result) : IO (Nat × Words) := do
  let .report report :: .digest ds :: .join n :: _ := r.signals.reverse
    | throw (IO.userError "missing serial return")
  unless r.reason == .stopped && report.best == n && report.counts == [n+1] &&
    report.hits == [some n] && ds.length == 8 && r.reads.length == n+2 do
    throw (IO.userError "inconsistent worker report")
  return (n,ds)

def main (args : List String) : IO Unit := do
  let [a,b,t,g] := args | throw (IO.userError "expected application, reduced products, component and generated prefix")
  let app : System.FilePath := a
  let generated : System.FilePath := g
  let dir : System.FilePath := t
  unless (← (generated/"complete").pathExists) && (← (dir/"complete").pathExists) && (← (app/"complete").pathExists) do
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
  let bodyWords ← readWords (generated/"gkr.le32") 9294
  let pre ← readWords (generated/"batch-input.le32") 8
  let ds ← readWords (generated/"batch-digest.le32") 8
  let gamma ← readWords (generated/"gamma.le32") 6
  let sent ← readWords (generated/"batched.le32") 9296
  let calls ← readWords (dir/"requests.le32") 5110
  let reads ← readWords (dir/"reads.le32") 2227
  let actions ← readWords (dir/"actions.le32") 18509
  unless App.Masks.TopOK v.tops && (header v e).length == 178 do throw (IO.userError "header")
  let entry := App.DenseGates.lookupRead v e 0 0
  let verify := fun (t : Words) => App.DenseWhir.front v e xs t (calls.take 4788)
    (reads.take (entry.length+517)) (actions.take 16944)
  let some u := verify bodyWords | throw (IO.userError "verifier rejected generated body")
  let s := u.layer
  unless u.rest.pos == 9294 && u.rest.prior == 50 && u.rest.tape.isEmpty &&
    u.rest.calls.isEmpty && u.rest.actions.isEmpty && u.rest.reads.isEmpty &&
    s.point.length == 24 && s.claims.length == 34 && List.ofFn s.seed == pre do
    throw (IO.userError "unexpected terminal state")
  let r := fromHeader v e bodyWords concrete
  let .launched _ g job := r.value | throw (IO.userError "no batch")
  let (n,digest) ← winner job
  unless digest == ds && pre == List.ofFn g.result.seed && r.log.length == n+29 &&
      gamma == Ext.toList (App.DenseWhir.field ds) &&
      sent == bodyWords ++ [App.DenseDispatch.low n,App.DenseDispatch.high n] do
    throw (IO.userError "batch derivation")
  let gate := fun n => App.DenseWhir.begin? v e 0 0
    {u with rest := {u.rest with tape := sent.drop 9294, reads := (reads.drop (entry.length+517)).take n}}
  if (gate 30).isSome then throw (IO.userError "short batch read accepted")
  let some w := gate 31
    | throw (IO.userError "batch gate")
  unless w.s.c.reads.isEmpty && w.s.c.tape.isEmpty && w.s.c.pos == 9296 &&
    List.ofFn w.s.seed == digest && Ext.equal w.claim (Ext.dot (s.claims.take 32) (Whir.powers (Ext.get gamma 0) 32)) do
    throw (IO.userError "batch value")
  IO.println s!"PASS generated GKR body, {n+1} batch probes and 32 physical claims"
  let saved ← readWords (dir/"proof.le32") 141692
  unless saved.take 9296 == sent do throw (IO.userError "capture differs")
  for i in [7290,7866,7890,8466,8514,9090,9282,9288,9293] do
    if (verify (bodyWords.set i ((bodyWords[i]?.getD 0) ^^^ 1))).isSome then
      throw (IO.userError s!"accepted altered transcript at {i}")
  IO.println "PASS nine altered packets rejected under the fixed recorded requests and actions"
