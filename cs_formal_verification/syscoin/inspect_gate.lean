import NativeWorkConcreteActions
import NativeWorkAppDenseWorkGate
import NativeWorkAppDenseJobClock
import NativeWorkConcreteBlocks
import NativeWorkAppDenseSixthBinding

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
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum.ConcreteBlocks (ordinary seeded count)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError s!"wrong word count in {file.fileName.getD ""}")
  let some ws := NC4.Sparse.wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  return ws

open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum

private def scheduleOK (ws : Words) : Bool :=
  match ConcreteActions.parse 747 ws with
  | some (fs, []) => fs.map ConcreteActions.Frame.mark == ConcreteActions.marks &&
      ConcreteActions.wire fs == ws
  | _ => false

private def actionRows (ws : Words) : IO Unit := do
  unless scheduleOK ws do throw (IO.userError "action schedule or exhaustion")
  let some (rs, []) := ConcreteActions.decode 747 ws | throw (IO.userError "action rows")
  unless rs.length == 851 do throw (IO.userError "row count")
  for row in rs do
    let y := ConcreteBlocks.execute row.address
    unless y.cv == row.states.cv && y.input == row.states.input &&
        y.mixed == row.states.mixed && y.output == row.states.output do
      throw (IO.userError "compression replay")
  if scheduleOK (ws.dropLast) || scheduleOK (ws ++ [0]) || scheduleOK (ws.set 0 3) then
    throw (IO.userError "action framing control")
  IO.println "PASS 747 action frames, 851 compression rows, truncation, trailing word and invalid tag rejected"

private def blocks (actions : Words) (fifth sixth : Job) : IO Unit := do
  let mut rest := actions
  let mut pending : Option (Nat × Words) := none
  let mut commits := 0
  let mut pairs := 0
  let mut fresh := 0
  let mut rows := 0
  let mut transition := false
  let mut correction : Option Words := none
  -- Derive the link sequence from the winning digest without using
  -- the recorded correction or the following work challenge.
  let mut current := fifth.digest
  let mut hs : List App.DenseMix.Notice := []
  for _ in [:31] do
    let d := ordinary current
    hs := .regular current d :: hs
    current := List.ofFn d
  let some ks := App.DenseSixthBinding.keys 31 hs | throw (IO.userError "draw history")
  let raw := (Gkr.draw Blake.hashes ⟨fifth.digest.toArray⟩ 31).1
  unless ks.flatten == raw && raw.length == 248 do throw (IO.userError "draw order")
  let seed := App.DenseFifthDelivery.latest hs
  for _ in [:actions.length] do
    if rest.isEmpty then break
    let kind :: prior :: width :: tail := rest | throw (IO.userError "short action header")
    let n := width.toNat
    let k := tail.take 8
    let xs := (tail.drop 8).take n
    unless k.length == 8 && xs.length == n do throw (IO.userError "short action body")
    rest := tail.drop (8+n)
    match kind.toNat with
    | 0 =>
      let s : Seed := ⟨k.toArray⟩
      let out := List.ofFn (seeded s xs)
      unless out == List.ofFn (Blake.hashes.chain s xs) do throw (IO.userError "seeded absorb")
      pending := some (prior.toNat,out)
      rows := rows + count xs
      commits := commits+1
      if prior.toNat == 89 then
        unless n == 18 && correction == some k && k == seed && sixth.key.bits == 19 &&
            out == List.ofFn sixth.seed && !transition do throw (IO.userError "sixth launch")
        transition := true
    | 1 =>
      unless n == 0 && pending == some (prior.toNat,k) do throw (IO.userError "GKR digest")
      pairs := pairs+1
      pending := none
    | 2 =>
      unless n == 8 && List.ofFn (ordinary k) == xs do throw (IO.userError "fresh digest")
      fresh := fresh+1
      rows := rows+1
      if prior.toNat == 88 then
        unless k == raw.drop 240 && correction.isNone do throw (IO.userError "last draw block")
        correction := some xs
      pending := none
    | _ => throw (IO.userError "action type")
  unless transition && rest.isEmpty && commits == 400 && pairs == 342 && fresh == 5 do
    throw (IO.userError "incomplete transcript")
  IO.println s!"PASS {commits} seeded calls, {pairs} recorded digest pairs, {fresh} fresh calls, {rows} blocks"
  IO.println "PASS 248 reconstructed words, fresh reply and sixth 19-bit launch seed"

open App.DenseJobClock (ticks)

private def payload (m : App.DenseResume.Mark) : Nat :=
  match m.1.kind with
  | .batch => 0
  | .fold => 18
  | .outside => 128
  | .queries => if m.2 then 6 else 12

-- The logged seeds, answers and timestamps are comparison targets only.
-- Advance from the GKR boundary with the transmitted payloads and nonces.
private def tailRun (g : App.DenseGkr.State) (jobs : List Job)
    (rows : List (Nat × Words)) : Option (Nat × Nat) := do
  let first :: js := jobs | none
  guard (g.rest.prior == 50 && js.length == App.DenseResume.schedule.length)
  let mut s := g.layer.seed
  let mut t := ticks first
  let mut prior := g.rest.prior
  let mut actions := g.rest.actions
  let mut reads := g.rest.reads
  let mut advances : List (Nat × Words) := []
  let mut data := 0
  for (m,j) in App.DenseResume.schedule.zip js do
    let n := payload m
    if n > 0 then
      let xs := (actions.drop 11).take n
      let frame := [0,BitVec.ofNat 32 prior,BitVec.ofNat 32 n] ++ List.ofFn s ++ xs
      guard (xs.length == n && actions.take (11+n) == frame)
      s := seeded s xs
      data := data+n
      actions := actions.drop (11+n)
    let (lo,hi) := (j.key.lo,j.key.hi)
    let d := ordinary (List.ofFn s ++ [lo,hi])
    let bits := m.1.bits
    guard (List.ofFn s == j.key.pre && j.key.bits == bits && List.ofFn d == j.digest &&
      HashRead.passes (d 0) bits)
    let header := [0] ++ List.ofFn s ++ [lo,hi,BitVec.ofNat 32 bits] ++ List.ofFn d
    guard (reads.take 20 == header)
    reads := reads.drop 20
    t := t + ticks j
    prior := prior + 1
    s := d
    for i in [:m.1.blocks] do
      if i > 0 then
        advances := (t,List.ofFn s) :: advances
        s := ordinary (List.ofFn s)
      guard (reads.take 11 ==
        [1,BitVec.ofNat 32 i,BitVec.ofNat 32 m.1.blocks] ++ List.ofFn s)
      reads := reads.drop 11
      prior := prior + 1
    if m.2 then
      let k := List.ofFn s
      advances := (t,k) :: advances
      s := ordinary k
      guard (actions.take 19 == [2,BitVec.ofNat 32 prior,8] ++ k ++ List.ofFn s &&
        reads.take 11 == [1,0,1] ++ List.ofFn s)
      actions := actions.drop 19
      reads := reads.drop 11
      prior := prior + 1
  guard (actions.isEmpty && reads.isEmpty && prior == 173 &&
    advances.length == 53 && advances.reverse == rows)
  return (t,data)

private def crosscheck (g : App.DenseGkr.State) (jobs : List Job)
    (all : App.DenseDrawOrder.Advances) : IO Unit := do
  let tail := all.drop 24
  let some (ticks,data) := tailRun g jobs tail | throw (IO.userError "WHIR replay")
  IO.println s!"PASS 35 WHIR launches, {data} payload words, 53 timed advances, {ticks} worker observations"
  for (a,i) in tail.zipIdx do
    unless (tailRun g jobs (tail.set i (a.1+1,a.2))).isNone do
      throw (IO.userError "changed worker offset")
  for (j,i) in jobs.zipIdx do
    if i > 0 then
      let changed := {j with key := {j.key with lo := j.key.lo+1}}
      unless (tailRun g (jobs.set i changed) tail).isNone do throw (IO.userError "changed nonce")
  IO.println "PASS 53 shifted worker offsets and 35 changed nonces rejected"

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
  let frames ← readWords (dir/"advances.le32") (77*17)
  let some (expected,all) := App.DenseJobClock.check f tape starts events frames
    | throw (IO.userError "work trace and draw clock")
  IO.println "PASS all 77 offsets and digest pairs against the lane reports and draw plan"
  IO.println s!"PASS {expected.length} expected searches from full standalone replay"
  (← IO.getStdout).flush
  unless expected.length == 36 do throw (IO.userError "unexpected work count")
  let some fifth := expected[4]? | throw (IO.userError "fifth search")
  let some sixth := expected[5]? | throw (IO.userError "sixth search")
  actionRows actions
  blocks actions fifth sixth
  let some front := App.DenseWhir.front v e xs tape calls reads actions
    | throw (IO.userError "GKR boundary")
  crosscheck front expected all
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
