import NativeWorkAppDensePhysicalStream

set_option autoImplicit false

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePhysicalStream

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Observed (Observation Op)
open DenseWorkers (Job Pool State Holds)
open DenseDispatch (Command input concrete forget)
open DensePhysicalPrefix (Arbiter permit enabled authorize throughJoin)
open DenseParallelFifth (rows fifthRows)
open DenseBatchPosting (Returns Arrival)
open DenseFifthDelivery (baseView)

/-! Pinned inspector sizes and LE32 decoder. Optional records go to stdout. -/

def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError s!"wrong word count in {file}")
  let some result := NC4.Sparse.wordsOf (ArchiveReader.bytes raw)
    | throw (IO.userError s!"word alignment in {file}")
  return result

def sources (app products dir : System.FilePath) : IO Sources := do
  let owner ← readWords (app/"owner.le32") 1589
  let appStarts ← readWords (app/"starts.le32") 13
  let appEvents ← readWords (app/"events.le32") 47
  let challenges ← readWords (app/"challenges.le32") 42
  let reduced ← readWords products 2112
  let tape ← readWords (dir/"proof.le32") 141692
  let calls ← readWords (dir/"requests.le32") 5110
  let reads ← readWords (dir/"reads.le32") 2227
  let actions ← readWords (dir/"actions.le32") 18509
  let starts ← readWords (dir/"starts.le32") 468
  let events ← readWords (dir/"events.le32") 1220
  let advances ← readWords (dir/"advances.le32") (77*17)
  return ⟨owner,appStarts,appEvents,challenges,reduced,tape,calls,reads,actions,
    starts,events,advances⟩

def nameCommand : Command → String
  | .poll i => s!"poll({i})"
  | .publish i => s!"publish({i})"
  | .issue i => s!"issue({i.toNat})"
  | .complete i => s!"complete({i})"

def nameObservation : Observation → String
  | .start i => s!"start({i})"
  | .work op => nameCommand (forget op)
  | .event i => s!"event({i})"
  | .digest i _ => s!"digest({i})"

def printDecision (arb : Arbiter) (d : Decision) : IO Unit := do
  let menu := String.intercalate "," (d.menu.map nameCommand)
  let desired := DenseParallelFifth.turn (arb d.tick d.menu) d.menu
  let expected := match desired with
    | .worker c => nameCommand c
    | _ => "no-worker"
  IO.println (s!"race tick={d.tick} menu=[{menu}] actual={nameCommand d.actual}" ++
    s!" expected={expected} agrees={agrees arb d}")

def summary (a : Audit) : String :=
  s!"records={a.worker.tick} reports={a.worker.sid} probes={a.worker.issued}" ++
  s!" passing={a.worker.passed} pending={(DenseWorkers.live a.worker).length}" ++
  s!" races={a.races} agreedSoFar={a.agreed}"

inductive Detail where
  | quiet
  | races
  | commands

/-- Only accepted worker moves are printed. No comparison changes the fold. -/
def transfer (arb : Arbiter) (detail : Detail) (r : ObservationWire.Stream) (a : Audit)
    (bytes : List NC4.Sparse.Byte) : IO (Option (ObservationWire.Stream × Audit)) := do
  let some ⟨batch,next,b,log⟩ := process arb r a bytes | return none
  match detail with
  | .quiet =>
    if a.agreed && !b.agreed then
      if let some d := log.find? (fun d => !(agrees arb d)) then printDecision arb d
  | .races => for d in log do printDecision arb d
  | .commands =>
    for (o,i) in batch.zipIdx do IO.println s!"record tick={r.count+i} {nameObservation o}"
    for d in log do printDecision arb d
  return some (next,b)

/-- On malformed input, replay the rejected buffer in byte order to
retain all complete transitions before the first failure. -/
def diagnose (arb : Arbiter) (detail : Detail) (start : ObservationWire.Stream) (init : Audit)
    (pos : Nat) (bytes : List NC4.Sparse.Byte) : IO Unit := do
  let mut r := start
  let mut a := init
  for (byte,i) in bytes.zipIdx do
    let some (next,b) ← transfer arb detail r a [byte] | do
      let reason := if (ObservationWire.feed r [byte]).isNone then "decoder" else "worker"
      throw (IO.userError s!"{reason} rejected at byte {pos+i}, checked prefix {summary a}")
    r := next
    a := b
  throw (IO.userError s!"inconsistent buffer at {pos}, checked prefix {summary a}")

def scanFile (arb : Arbiter) (detail : Detail) (jobs : List Job) (path : System.FilePath) :
    IO (ObservationWire.Stream × Audit) := do
  let size := (← path.metadata).byteSize.toNat
  IO.FS.withFile path .read fun handle => do
    let mut r := ObservationWire.initial
    let mut a := beginAudit jobs
    let mut pos := 0
    for _ in [:size+1] do
      let data ← handle.read 32749
      if data.isEmpty then
        unless pos == size do throw (IO.userError s!"short file, checked prefix {summary a}")
        return (r,a)
      let bytes := ArchiveReader.bytes data
      if size < pos+data.size then throw (IO.userError s!"file grew, checked prefix {summary a}")
      let some (next,b) ← transfer arb detail r a bytes | do
        diagnose arb detail r a pos bytes
        throw (IO.userError "buffer rejected")
      r := next
      a := b
      pos := pos + data.size
    throw (IO.userError "observation reader exhausted")

/-- Supply an independently specified public function here for a custom
arbiter. A CLI policy name alone only specifies a comparison. -/
def runFiles (arb : Arbiter) (detail : Detail) (app products dir : System.FilePath) :
    IO UInt32 := do
  let appClosed ← (app/"complete").pathExists
  let workerClosed ← (dir/"complete").pathExists
  unless appClosed && workerClosed do
    IO.println "INCOMPLETE marker missing, attempting prefix diagnostics only"
  let src ← sources app products dir
  let some (jobs,draws) := readPlan src
    | throw (IO.userError "standalone reader, worker plan or advances rejected")
  let some job := jobs[4]? | throw (IO.userError "missing fifth job")
  IO.println s!"plan jobs={jobs.length} advances={draws.length}"
  for (j,k) in (jobs.take 5).zipIdx do
    IO.println (s!"plan slot={k} startIndex={base jobs k} work={DenseJobClock.work j}" ++
      s!" joinCount={joinCount jobs k j} reportCount={joinCount jobs k j + 2}")
  (← IO.getStdout).flush
  let (r,a) ← scanFile arb detail jobs (dir/"observations.le32")
  IO.println (summary a)
  unless appClosed && workerClosed && ObservationWire.finish r &&
      DenseWorkers.done a.worker r.count do
    IO.println s!"INCOMPLETE carryBytes={r.carry.length} no full verdict"
    return 2
  IO.println (s!"COMPLETE discarded={a.worker.issued-a.worker.sid}" ++
    s!" fifthJoinCount={joinCount jobs 4 job}")
  if a.agreed then
    IO.println "MATCH under supplied arbiter"
    return 0
  IO.println "MISMATCH under supplied arbiter"
  return 1

def policy : String → Option Arbiter
  | "first" => some (fun _ _ => none)
  | "last" => some (fun _ menu => menu.getLast?)
  | "alternate" => some (fun i menu => if i % 2 = 0 then none else menu.getLast?)
  | _ => none

def cli (args : List String) : IO UInt32 := do
  let app :: products :: dir :: choice :: extra := args
    | throw (IO.userError "expected APP PRODUCTS_FILE COMPONENT POLICY [--rows|--commands]")
  let some arb := policy choice
    | throw (IO.userError "expected prior policy first, last or alternate")
  let detail ← match extra with
    | [] => pure Detail.quiet
    | ["--rows"] => pure Detail.races
    | ["--commands"] => pure Detail.commands
    | _ => throw (IO.userError "expected --rows or --commands")
  IO.println s!"comparison policy={choice}"
  runFiles arb detail app products dir

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePhysicalStream

def main (args : List String) : IO UInt32 := do
  try
    Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePhysicalStream.cli args
  catch err =>
    IO.eprintln s!"ERROR {err}"
    return 3
