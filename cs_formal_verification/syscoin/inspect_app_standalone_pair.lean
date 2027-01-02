import NativeWorkAppDenseHeader

/-! Run lookup through batching from a bounded input before reading the claimed nonce words at the batch gate. -/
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

private def bounded (file : System.FilePath) : IO Words := do
  let h ← IO.FS.Handle.mk file .read
  let raw ← h.read (4*9294)
  let some xs := NC4.Sparse.wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  unless xs.length == 9294 do throw (IO.userError "missing GKR prefix")
  return xs

private def sameLog (xs ys : List Exposure) : Bool :=
  let pack := fun (x : Exposure) => match x with
    | .partialWord k w => (k,[w])
    | .full k d => (k,List.ofFn d)
  xs.map pack == ys.map pack

private def controls (s : Seed) (xs : Words) : IO Unit := do
  let stopped := couple s (xs.take 137) concrete
  let .missing := stopped.value | throw (IO.userError "missing nonce")
  let .mismatch := (couple s (xs.set 136 1) concrete).value | throw (IO.userError "nonce low")
  let bad := couple s (xs.set 137 1) concrete
  let .mismatch := bad.value | throw (IO.userError "nonce high")
  let short := couple s (xs.take 9293) concrete
  let .shortBody := short.value | throw (IO.userError "missing payload")
  unless stopped.log.length == 2 && sameLog stopped.log bad.log && sameLog bad.log short.log do
    throw (IO.userError "lost work on early exit")
  IO.println "PASS lookup transcript retained on absent nonce, mismatch and short body"
  for delay in [false,true] do
    let H : Oracle := fun k _ =>
      if delay && k.length == 10 && k[8]? == some 0 then 0xffffffff else 0
    let same := (front H s xs).result.seed
    let r := couple same xs H
    let .launched _ g job := r.value | throw (IO.userError "synthetic launch")
    let (n,_) ← winner job
    let probes := r.log.filterMap shortKey
    let digests := r.log.filterMap longKey
    let allKeys := digests.filter fun k => k.length == 10
    let continuations := digests.filter fun k => k.length == 8
    unless n == (if delay then 1 else 0) && List.ofFn g.result.seed == List.ofFn same &&
      probes.length == n+2 && probes.eraseDups.length == n+1 && allKeys.length == 2 &&
      allKeys.eraseDups.length == n+1 && continuations.length == 24 &&
      continuations.eraseDups.length < 24 && r.log.length == n+28 do
      throw (IO.userError "repeated raw keys")
    IO.println s!"PASS repeated root with winner {n}, {continuations.eraseDups.length} distinct continuation keys of 24"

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
  let bodyWords ← bounded (dir/"proof.le32")
  unless (header v e).length == 178 && bodyWords.take 136 == v.tops ++ v.init &&
    (bodyWords.drop 138).take 192 == xs do throw (IO.userError "header or claims")
  let r := fromHeader v e bodyWords concrete
  let .launched raw g job := r.value | throw (IO.userError "fixed prefix failed")
  let (n,ds) ← winner job
  unless g.result.prior == 50 && g.result.tape == [] && raw.length == 16 &&
    r.log.length == n+29 && (r.log.filterMap shortKey).length == n+2 &&
    (r.log.filterMap longKey).length == 27 do throw (IO.userError "wrong footprint")
  IO.println s!"DERIVED batch winner {n} seed {List.ofFn g.result.seed} digest {ds}"
  (← IO.getStdout).flush
  let tape ← readWords (dir/"proof.le32") 141692
  let calls ← readWords (dir/"requests.le32") 5110
  let reads ← readWords (dir/"reads.le32") 2227
  let actions ← readWords (dir/"actions.le32") 18509
  unless App.Masks.TopOK v.tops do throw (IO.userError "top word")
  let some f := App.DenseWhir.replay v e xs tape calls reads actions
    | throw (IO.userError "component")
  let jobs := f.s.history.reverse
  unless App.DenseWhir.finished f.s && jobs.length == 36 do throw (IO.userError "gate count")
  let first :: batchJob :: _ := jobs | throw (IO.userError "missing jobs")
  let d := App.DenseGates.lookup v e 0 0
  let ent := App.DenseGates.lookupRead v e 0 0
  unless tape.take 9294 == bodyWords && first.bits == 0 && first.lo == 0 && first.hi == 0 &&
    batchJob.bits == 11 && batchJob.pre == List.ofFn g.result.seed &&
    n == Statement.packedNonce batchJob.lo batchJob.hi &&
    ds == List.ofFn (Statement.workSeed g.result.seed batchJob.lo batchJob.hi) &&
    raw == (Gkr.draw Blake.hashes d 2).1 &&
    reads.take (ent.length + g.reads.length) == ent ++ g.reads &&
    actions.take g.actions.length == g.actions do throw (IO.userError "prefix mismatch")
  IO.println s!"PASS {n+1} batch probes, {r.log.length} ordinary hash observations with header"
  IO.println s!"PASS {g.reads.length} GKR read words and {g.actions.length} action words"
  controls (App.DenseGkr.incoming v e) bodyWords
