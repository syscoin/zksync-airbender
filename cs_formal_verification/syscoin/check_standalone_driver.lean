import NativeWorkAppDenseControl
import NativeWorkAppDenseSerialRun
import NativeWorkAppDenseSerialWire
import NativeWorkAppDenseBill

/-! Check real worker prefixes and vary answers with the same scheduling decisions. -/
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

open App.DenseDriver (Spec Choice Signal Result Controller)
open App.DenseDispatch (Oracle Public)
open NC4.Sidecar (Word)

deriving instance DecidableEq for Lane

private def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

private def programmed (c : Spec) (left right tail : Word) : Oracle := fun k i =>
  if i.val = 0 then (if k = App.DenseDispatch.key c 0 then left else right) else tail

private def simulateJobs (H : Oracle) (cmds : List Choice) : Result :=
  App.DenseDriver.drive H (fun h => cmds[h.length]?) (cmds.length+1)

private def events (xs : List Signal) : List Public :=
  xs.filterMap fun e => match e with
    | .worker a => some a
    | _ => none

private def publicEq (x y : Result) : Bool :=
  match x.state.mode, y.state.mode with
  | .live _ p,.live _ q =>
    x.state.tick == y.state.tick && x.state.sid == y.state.sid &&
      events x.signals == events y.signals && App.DenseDispatch.visible p == App.DenseDispatch.visible q
  | _,_ => false

private def outcomes (c : Spec) : IO Unit := do
  check (c.bits == 21) "expected first parallel job"
  let issue : List Choice := [.launch c,.worker (.poll 0),.worker (.poll 1),
    .worker (.issue 0),.worker (.issue 1)]
  let a := programmed c 0 4294967295 4
  let b := programmed c 4294967295 0 4
  let both := programmed c 0 0 4
  let miss := programmed c 4294967295 4294967295 4
  let one := issue ++ [.worker (.complete 3)]
  let two := one ++ [.worker (.complete 4)]
  let x := simulateJobs a issue
  let y := simulateJobs b issue
  check (x.reason == .stopped && x.reads.length == 2 && y.reads.length == 2 && publicEq x y)
    "hidden answers at two outstanding issues"
  check (publicEq (simulateJobs a one) (simulateJobs both one)) "second answer disclosed early"
  check (!publicEq (simulateJobs a one) (simulateJobs b one)) "first completion did not disclose answer"
  check ((simulateJobs miss (two ++ [.join])).reason == .invalid) "inherited winner"
  check ((simulateJobs b (two ++ [.worker (.publish 0)])).reason == .invalid) "stale hit"
  check ((simulateJobs a (two ++ [.worker (.publish 1)])).reason == .invalid) "swapped hit"
  check ((simulateJobs both (two ++ [.worker (.complete 3)])).reason == .invalid) "double delivery"
  check ((simulateJobs both (issue ++ [.worker (.complete 5)])).reason == .invalid) "future ticket"
  let finish := two ++ [.worker (.publish 1),.worker (.publish 0),.join,.digest,.report]
  let z := simulateJobs both finish
  check (z.reason == .stopped && z.state.sid == 1 && z.reads.length == 3) "lost charge"
  let some (.report r) := z.signals.getLast? | throw (IO.userError "no report")
  check (r.best == 0 && r.hits == [some 0,some 65536] && r.counts == [1,1]) "best or losing hit"
  let alt := programmed c 0 0 3
  check ((simulateJobs both two).records == (simulateJobs alt two).records &&
    z.records != (simulateJobs alt finish).records) "full verification depth"
  let later : List Choice := [.launch c,.worker (.poll 0),.worker (.issue 0),
    .worker (.complete 2),.worker (.publish 0),.worker (.poll 1),.join,.digest,.report]
  let some (.report r') := (simulateJobs both later).signals.getLast?
    | throw (IO.userError "missing early stop")
  check (r'.hits == [some 0,none] && r'.counts == [1,0]) "poll after publication"
  let bad := App.DenseDriver.run miss (fun _ => some .digest) 2 ⟨0,0,.verify r⟩ []
  check (bad.reason == .rejected && bad.reads.length == 1 && bad.state.sid == 0 &&
    bad.records.length == 1) "bad verification must read before rejection"
  IO.println "PASS hidden pending answers, divergent completions, tickets, both hits, poll, finalization and forced rejection"

private def autonomous (dir : System.FilePath) (jobs : List Job) : IO Unit := do
  let mut start := 0
  let mut seq := []
  let mut serial := 0
  let mut probes := 0
  let mut initial := true
  for j in jobs, sid in [:jobs.length] do
    let c := App.DenseDispatch.input j
    if c.bits > 16 then
      initial := false
      continue
    let z := App.DenseDriver.run App.DenseDispatch.concrete (App.DenseSerial.pick c start)
      App.DenseSerial.Run.fuelBound ⟨start,sid,.idle⟩ []
    let .report r :: .digest d :: .join n :: _ := z.signals.reverse
      | throw (IO.userError "serial terminal signals")
    check (z.reason == .stopped && z.state.sid == sid+1 && z.state.tick == start+z.records.length &&
      z.records.length == 2*n+6 && z.reads.length == n+2) "serial counts"
    check (d == j.digest && n == App.DenseWinners.winner j && r.best == n &&
      j.lengths == [n+1] && j.passing == [some n] && r.hits == j.passing &&
      r.counts == j.lengths) "autonomous serial report"
    if initial then seq := seq ++ z.records
    start := z.state.tick
    serial := serial+1
    probes := probes+n+1
  let raw ← IO.FS.withFile (dir/"observations.le32") .read fun h => h.read 327491
  let some (os,_) := ObservationWire.feed ObservationWire.initial
    (raw.data.toList.map UInt8.toBitVec) | throw (IO.userError "serial prefix")
  check (serial > 0 && seq.length > 0 && seq == os.take seq.length &&
    os[seq.length]? == some (.start 4)) "whole autonomous serial prefix"
  IO.println s!"PASS {serial} autonomous serial reports, {probes} probes, {seq.length} initial records match"

private def alternateTables (input : Spec) : IO Unit := do
  let c : Spec := {input with bits := 16}
  let attempt := fun (a b : Word) (fuel : Nat) =>
    App.DenseDriver.run (programmed c a b 0) (App.DenseSerial.pick c 97)
      fuel ⟨97,8,.idle⟩ []
  let one := attempt 0 4294967295 App.DenseSerial.Run.fuelBound
  let two := attempt 4294967295 0 App.DenseSerial.Run.fuelBound
  let miss := attempt 4294967295 4294967295 17
  check (one.reason == .stopped && one.state.sid == 9 && one.reads.length == 2 &&
    one.records.length == 6 && two.reason == .stopped && two.state.sid == 9 &&
    two.reads.length == 3 && two.records.length == 8) "table-dependent stopping"
  check (miss.reason == .fuel && miss.state.sid == 8 && miss.reads.length == 8 &&
    miss.records.length == 17) "truncated prefix"
  let last := Ledger.NativeWorkSchedule.limit - 1
  let t := App.DenseSerial.ticket 97 last
  let finalStep := fun (a : Word) =>
    App.DenseDriver.run (programmed c a a 0) (App.DenseSerial.pick c 97) 6
      ⟨t,8,.live c (App.DenseSerial.waiting c last)⟩
      [.worker (.complete (t-2) 4294967295 false)]
  let ok := finalStep 0
  let exhausted := finalStep 4294967295
  check (ok.state.sid == 9 && ok.reason == .stopped && ok.reads.length == 2 &&
    ok.records.length == 5 && exhausted.state.sid == 8 && exhausted.reason == .stopped &&
    exhausted.reads.length == 1 && exhausted.records.length == 2) "last trial"
  IO.println "PASS nonzero tickets, changed tables, truncation, last-candidate success and exhaustion"

private def skipFragment (h : IO.FS.Handle) (bytes : Nat) : IO Unit := do
  let mut left := bytes
  while left > 0 do
    let block ← h.read (min left 1048576).toUSize
    if block.size == 0 then throw (IO.userError "short parallel fragment")
    left := left - block.size

/-- Locate the serial segments using the parallel job reports. Only
the full streaming inspector checks the skipped parallel byte ranges. -/
private def serialSegments (dir : System.FilePath) (jobs : List Job) : IO Unit := do
  let h ← IO.FS.Handle.mk (dir/"observations.le32") .read
  let mut tick := 0
  let mut total := 0
  let mut matched := 0
  let mut serial := 0
  for j in jobs, sid in [:jobs.length] do
    let c := App.DenseDispatch.input j
    if c.bits > 16 then
      check (j.lengths.length == 2 && j.passing.length == 2) "lane count"
      let mut atomics := 0
      for n in j.lengths, hit in j.passing do
        check (n ≤ c.cap) "lane cap"
        if hit.isSome then
          check (n > 0) "empty hit"
          atomics := atomics + (n-1)/65536 + 2
        else
          check (n % 65536 == 0) "unfinished block"
          atomics := atomics + n/65536 + (if n < c.cap then 1 else 0)
      let span := 64 + 40*j.lengths.sum + 28*atomics
      skipFragment h span
      tick := tick + 4 + 2*j.lengths.sum + atomics
      total := total + span
    else
      let z := App.DenseDriver.run App.DenseDispatch.concrete (App.DenseSerial.pick c tick)
        App.DenseSerial.Run.fuelBound ⟨tick,sid,.idle⟩ []
      let some bs := ObservationWire.encode z.records | throw (IO.userError "ticket narrowing")
      let raw ← h.read bs.length.toUSize
      let some os := ObservationWire.decode (ArchiveReader.bytes raw)
        | throw (IO.userError "serial decode")
      check (z.reason == .stopped && z.state.sid == sid+1 && z.state.tick == tick+z.records.length &&
        bs.length == 64 + 40*j.lengths.sum && os == z.records && bs == ArchiveReader.bytes raw)
        "serial wire bytes or absolute tickets"
      tick := z.state.tick
      matched := matched + z.records.length
      serial := serial + 1
      total := total + bs.length
  check ((← h.read 1).size == 0 && serial == 8) "trailing capture or serial count"
  IO.println s!"PASS {serial} serial segments, {matched} matching records at original ticks, {tick} total positions, {total} bytes"

private def ticketEdges : IO Unit := do
  let t := App.DenseSerial.ticket 0 (2^63-1)
  let os := [Observed.Observation.work (.complete t)]
  let some bs := ObservationWire.encode os | throw (IO.userError "max ticket rejected")
  check (ObservationWire.decode bs == some os &&
    (ObservationWire.encode [.work (.complete (t+1))]).isNone &&
    (ObservationWire.encode [.work (.complete (App.DenseSerial.ticket 0 (2^63)))]).isNone)
    "checked ticket boundaries"
  IO.println "PASS maximum ticket round trip and both oversized ticket rejections"

private def parallelSchedules (c : Spec) : IO Unit := do
  let mut both := 0
  let mut stopped := 0
  for pattern in [:256] do
    let policy : App.DensePump.Selector := fun t _ => (pattern >>> (t-98)) % 2
    let H := programmed c 0 0 11
    let run := App.DenseCaller.execute H c 97 42 (fun _ => policy)
    let some (t,s) := App.DensePump.pump H c 97 42 policy
      | throw (IO.userError "streaming controller")
    let .report r :: .digest ws :: .join n :: _ := run.signals.reverse
      | throw (IO.userError "parallel finalization")
    check (n == 0 && s.best == n && r.best == n && r.counts == s.lanes.map Lane.count &&
      r.hits == s.lanes.map Lane.hit && run.reason == .stopped && run.state.tick == t+3 &&
      run.state.sid == 43 && run.reads.length == r.counts.sum + 1 &&
      ws == List.ofFn (H (App.DenseDispatch.key c n))) "policy disagreement"
    if r.counts == [1,1] then
      both := both + 1
      check (r.hits == [some 0,some 65536]) "omitted losing publication"
    else
      stopped := stopped + 1
      check (r.counts == [1,0] && r.hits == [some 0,none]) "invalid poll stop"
  check (both > 0 && stopped > 0 && both+stopped == 256) "policy coverage"
  IO.println s!"PASS 256 policies with common winner, {both} two-hit runs and {stopped} early stops"
  let H : Oracle := fun k _ =>
    if k == App.DenseDispatch.key c 2 || k == App.DenseDispatch.key c 65536 then 0 else 4294967295
  let run := App.DenseCaller.execute H c 0 0 (fun _ t _ => t%2)
  let .report r :: _ := run.signals.reverse | throw (IO.userError "delayed hit")
  check (r.best == 2 && r.counts == [3,1] && r.hits == [some 2,some 65536] &&
    run.reads.length == 5) "later smaller hit or discarded probes"
  let short := App.DenseDriver.run H (App.DenseCaller.control c 0 (fun _ t _ => t%2))
    5 App.DenseDriver.boot []
  let .live _ pool := short.state.mode | throw (IO.userError "missing busy workers")
  let some (tick,view) := App.DenseNotices.recover c 0 short.signals.reverse
    | throw (IO.userError "public reconstruction")
  check (tick == 5 && pool.pending.length == 2 && view.pending.length == 2 &&
    view.pending.all (fun p => p.2.raw == 0 && !p.2.passed) &&
    pool.pending.any (fun p => p.2.passed) && pool.pending.any (fun p => p.2.raw != 0) &&
    App.DenseEnabled.choices view.lanes == [.complete 4,.complete 3]) "hidden answers"
  IO.println "PASS public choices for two outstanding probes and later lower publication"

private def finalParallelBlock (c : Spec) : IO Unit := do
  let lane : Lane := ⟨.ready,c.cap-1,none⟩
  let s : Pool := ⟨[lane,lane],App.DenseMinimum.sentinel,[]⟩
  let run := fun (H : Oracle) (fuel : Nat) =>
    App.DensePump.loop H c 3 (fun t _ => t%2) fuel 88 s
  let pass : Oracle := fun _ _ => 0
  let some (t,u) := run pass 7 | throw (IO.userError "last block pass")
  let lo := App.DenseMinimum.endIndex - 65537
  let hi := App.DenseMinimum.endIndex - 1
  check ((run pass 6).isNone && u.best == lo && t == 94 &&
    u.lanes.map Lane.hit == [some lo,some hi] && App.DenseDriver.close c u)
    "final block both hits and fuel"
  for yes in [false,true] do
    let H : Oracle := fun k _ =>
      if yes && k == App.DenseDispatch.key c App.DenseMinimum.sentinel then 0 else 4294967295
    let some (last,q) := run H 5 | throw (IO.userError "last block miss")
    let z := App.DenseCaller.terminal H c 3 last q
    check ((run H 4).isNone && q.best == App.DenseMinimum.sentinel && last == 92 &&
      q.lanes.map Lane.hit == [none,none] && z.reads.length == 1 &&
      App.DenseDriver.close c q && z.reason == (if yes then .stopped else .rejected) &&
      z.state.sid == (if yes then 4 else 3)) "sentinel verification branch"
  IO.println "PASS last two physical candidates, terminal fuel, no-hit sentinel rejection and acceptance"

private def controls (dir : System.FilePath) (jobs : List Job) : IO Unit := do
  let raw ← IO.FS.withFile (dir/"observations.le32") .read fun h => h.read 327491
  let some (os,_) := ObservationWire.feed ObservationWire.initial
    (raw.data.toList.map UInt8.toBitVec) | throw (IO.userError "prefix")
  let ix := os.findIdx (· == .start 4)
  let some s := chunk {rest := jobs} 0 (os.take ix) | throw (IO.userError "serial part")
  check (s.sid == 4) "serial searches"
  let mut q := s
  for o in (os.drop ix).take 2048 do
    let some v := advance q o | throw (IO.userError "parallel part")
    q := v
    if (live q).length == 2 then break
  check ((live q).length == 2) "two live probes"
  let xs := (os.drop ix).take (q.tick-ix+12)
  let ctl := App.DenseControl.controls (jobs.map App.DenseDispatch.input) xs
  let init := App.DenseControl.view s
  let z := App.DenseDriver.run App.DenseDispatch.concrete ctl xs.length init []
  check (z.reason == .fuel && z.records == xs) "regenerated parallel prefix"
  let head := os.take 6
  let start := App.DenseControl.expose jobs head App.DenseDispatch.concrete
  check (start.records == head && start.reads.length == 2 && start.state.sid == 1) "serial replay"
  IO.println s!"PASS first serial job and {xs.length} parallel events including two live issues"
  let some j := jobs[4]? | throw (IO.userError "missing parallel input")
  outcomes (App.DenseDispatch.input j)
  parallelSchedules (App.DenseDispatch.input j)
  finalParallelBlock (App.DenseDispatch.input j)
  alternateTables (App.DenseDispatch.input j)
  autonomous dir jobs
  ticketEdges
  serialSegments dir jobs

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
