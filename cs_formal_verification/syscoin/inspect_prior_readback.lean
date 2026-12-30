import NativeWorkAppDensePriorReadback

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorReadback

open RetainedEpilogue RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open NC4.Sparse (bytesOf)
open Blocks.Concrete CPU.Bridge.Sequence
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open Observed (Observation Op)
open DenseWorkers (Job State Pool)
open DenseWhir (Fold Term)
open DenseDispatch (Input input concrete key Command Oracle)
open DenseReceived (Session Verified)
open DensePhysicalStream (Audit Trace readChunks beginAudit)
open DensePhysicalPrefix (Arbiter authorize)
open DenseRegisteredPrior (Capture Checked Review Opened)
open DenseFifthDelivery (baseView)
open DenseWinners (winner)
open DenseVectors (Col)
open Ext (Elem)
/-! Read-only standalone driver.

lean -j1 -s524288 --run inspect_prior_readback.lean APP PRODUCTS COMPONENT POLICY [GENERATED|- [EVALUATIONS]]

The first three arguments and the policy names follow inspect_physical_stream.
GENERATED is the directory used by inspect_app_standalone_generated.
EVALUATIONS is a separate 3960-word LE32 file in the order specified by
DensePriorReadback.evaluationFile. Use --files-only in place of POLICY
to check the component and optional files without reading worker observations.
Use '-' for an absent generated directory. The two extra channels
are independent. Neither is synthesized from the submitted proof.

0 all supplied comparisons complete and matching, both channels present
1 a completed comparison disagrees
2 completion marker, EOF carry or terminal job state missing
3 input error or worker transition failure
4 an independent channel is absent or unusable
5 both files matched in --files-only mode, worker stream unchecked

These are comparison results only. The IO loop assumes stable files.
-/

private def fileBytes (path : System.FilePath) (count : Nat) : IO ActionReadback.Bytes := do
  let raw ← IO.FS.readBinFile path
  unless raw.size == 4*count do throw (IO.userError s!"wrong byte count in {path}")
  return ArchiveReader.bytes raw

def loadFiles (app products dir : System.FilePath) : IO ActionReadback.Raw := do
  let owner ← fileBytes (app/"owner.le32") 1589
  let ms ← fileBytes (app/"starts.le32") 13
  let me ← fileBytes (app/"events.le32") 47
  let ch ← fileBytes (app/"challenges.le32") 42
  let xs ← fileBytes products 2112
  let tape ← fileBytes (dir/"proof.le32") 141692
  let req ← fileBytes (dir/"requests.le32") 5110
  let reads ← fileBytes (dir/"reads.le32") 2227
  let actions ← fileBytes (dir/"actions.le32") 18509
  let starts ← fileBytes (dir/"starts.le32") 468
  let events ← fileBytes (dir/"events.le32") 1220
  let advances ← fileBytes (dir/"advances.le32") (77*17)
  return ⟨owner,ms,me,ch,xs,tape,req,reads,actions,starts,events,advances⟩

private def readWords (path : System.FilePath) (count : Nat) : IO Words := do
  let some ws := NC4.Sparse.wordsOf (← fileBytes path count)
    | throw (IO.userError s!"unaligned words in {path}")
  return ws

def loadArchive (dir : System.FilePath) : IO Archive := do
  let gkr ← readWords (dir/"gkr.le32") 9294
  let foldInput ← readWords (dir/"fold-input.le32") 36
  let outside ← readWords (dir/"outside.le32") 9452
  let paths ← readWords (dir/"base-paths.le32") (328*224)
  return ⟨gkr,foldInput,outside,paths⟩

private def summary (a : Audit) : String :=
  s!"observations={a.worker.tick} reports={a.worker.sid} issues={a.worker.issued}" ++
  s!" passing={a.worker.passed} races={a.races} agreedSoFar={a.agreed}"

private def diagnose (arb : Arbiter) (r : ObservationWire.Stream) (a : Audit)
    (pos : Nat) (bytes : ActionReadback.Bytes) : IO Unit := do
  let mut wire := r
  let mut state := a
  for (v,i) in bytes.zipIdx do
    let some out := DensePhysicalStream.process arb wire state [v] | do
      let reason := if (ObservationWire.feed wire [v]).isNone then "decoder" else "worker"
      throw (IO.userError s!"{reason} rejected at byte {pos+i}, checked prefix {summary state}")
    wire := out.reader
    state := out.audit
  throw (IO.userError s!"inconsistent chunk at byte {pos}")

def streamFile (arb : Arbiter) (js : List Job) (path : System.FilePath) :
    IO (ObservationWire.Stream × Audit) := do
  let size := (← path.metadata).byteSize.toNat
  IO.FS.withFile path .read fun handle => do
    let mut wire := ObservationWire.initial
    let mut state := beginAudit js
    let mut pos := 0
    for _ in [:size+1] do
      let data ← handle.read 32749
      if data.isEmpty then
        unless pos == size do throw (IO.userError s!"short worker file, {summary state}")
        return (wire,state)
      if size < pos+data.size then throw (IO.userError s!"worker file grew, {summary state}")
      let bytes := ArchiveReader.bytes data
      let some out := DensePhysicalStream.process arb wire state bytes | do
        diagnose arb wire state pos bytes
        throw (IO.userError "worker chunk rejected")
      wire := out.reader
      state := out.audit
      pos := pos + data.size
    throw (IO.userError s!"worker EOF missing, {summary state}")

def inspectArchive (x : ActionReadback.Data) (d : Four)
    (dir : Option System.FilePath) : IO (Option Bool) := do
  let some root := dir | do
    IO.println "BASE unavailable, no generated directory"
    return none
  unless (← (root/"complete").pathExists) do
    IO.println "BASE unavailable, generated completion marker missing"
    return none
  let g ← loadArchive root
  let v := App.parse x.owner
  let some ws := rebuild g d v x.challenges | do
    let inputs := compatible g d (receipt g d v x.challenges)
    let paths := DenseSupply.check (g.view v).init (query d).order g.full
    IO.println s!"BASE reconstruction rejected, jobInputs={inputs} fullPaths={paths}"
    return none
  let ok := content v (g.view v) x.proof ws
  IO.println s!"BASE reconstructed words={ws.length} comparedToSubmission={ok}"
  return some ok

def inspectEvaluations (x : ActionReadback.Data) (file : Option System.FilePath) :
    IO (Option Bool) := do
  let some path := file | do
    IO.println "SIXTH unavailable, missing 330 ordered Ext6 evaluation pairs"
    return none
  let ws ← readWords path 3960
  let some cs := predict x ws | do
    IO.println "SIXTH base cut or row count rejected"
    return none
  let ok := decide (actionBody x = cs)
  IO.println s!"SIXTH evaluation rows=330 words={cs.length} comparedToAction={ok}"
  if !ok then
    IO.println s!"predicted={cs.map BitVec.toNat}"
    IO.println s!"opened={(actionBody x).map BitVec.toNat}"
  return some ok

def runFiles (arb : Option Arbiter) (app products dir : System.FilePath)
    (generated evaluations : Option System.FilePath) : IO UInt32 := do
  let ready ← (app/"complete").pathExists
  let finished ← (dir/"complete").pathExists
  let some data := ActionReadback.unpack (← loadFiles app products dir)
    | throw (IO.userError "LE32 alignment")
  let some plan := ActionReadback.prepare data
    | throw (IO.userError "registration, replay, EOF, action, worker plan or timed advance failed")
  let some four := locate plan.jobs | throw (IO.userError "missing worker slots")
  IO.println s!"plan jobs={plan.jobs.length} frames={plan.frames.length} advances={plan.draws.length}"
  (← IO.getStdout).flush
  let some policy := arb | do
    IO.println "FILES ONLY. Worker stream and schedule unchecked."
    unless ready && finished do
      IO.println "INCOMPLETE completion marker missing"
      return 2
    let same := observed data
    IO.println s!"RECEIVED tapeOffset={offset data} actionOffset=17159 words=18 agree={same}"
    IO.println "Producer provenance and capture authenticity remain external."
    let base ← inspectArchive data four generated
    let sixth ← inspectEvaluations data evaluations
    if !same || base == some false || sixth == some false then return 1
    if base.isNone || sixth.isNone then return 4
    return 5
  let (wire,state) ← streamFile policy plan.jobs (dir/"observations.le32")
  IO.println (summary state)
  unless ready && finished && ObservationWire.finish wire &&
      DenseWorkers.done state.worker wire.count do
    IO.println s!"INCOMPLETE carryBytes={wire.carry.length} no full verdict"
    return 2
  IO.println s!"COMPLETE discarded={state.worker.issued-state.worker.sid} schedule={state.agreed}"
  let same := observed data
  IO.println s!"RECEIVED tapeOffset={offset data} actionOffset=17159 words=18 agree={same}"
  IO.println "Producer provenance, capture authenticity and independent arbiter choice remain external."
  let base ← inspectArchive data four generated
  let sixth ← inspectEvaluations data evaluations
  if !same || !state.agreed || base == some false || sixth == some false then return 1
  if base.isNone || sixth.isNone then return 4
  return 0

def cli (args : List String) : IO UInt32 := do
  let app :: products :: dir :: choice :: extra := args
    | throw (IO.userError "expected APP PRODUCTS COMPONENT POLICY [GENERATED|- [EVALUATIONS]]")
  let arb : Option Arbiter ← match choice with
    | "--files-only" => pure none
    | "first" => pure (some fun _ _ => none)
    | "last" => pure (some fun _ menu => menu.getLast?)
    | "alternate" => pure (some fun i menu => if i % 2 = 0 then none else menu.getLast?)
    | _ => throw (IO.userError "expected policy first, last, alternate or --files-only")
  if extra.length > 2 then throw (IO.userError "too many paths")
  let generated : Option System.FilePath := match extra.head? with
    | some "-" | none => none
    | some name => some ⟨name⟩
  let evals : Option System.FilePath := extra[1]?.map (fun name => ⟨name⟩)
  runFiles arb app products dir generated evals

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorReadback

def main (args : List String) : IO UInt32 := do
  try
    Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePriorReadback.cli args
  catch err =>
    IO.eprintln s!"ERROR {err}"
    return 3
