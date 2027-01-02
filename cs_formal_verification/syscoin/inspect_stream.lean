import NativeWorkVisibleRecording

/-! Compare an independent full return and the NC4 reader. Settlement
provenance and the batch statement must be checked by the caller. -/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseStream
open V33.Guest (Buf)

private def bytes (file : String) : IO Buf := do
  let data ← IO.FS.readBinFile file
  return data.data.toList.map UInt8.toBitVec

private def compareReturn (mode input wireFile regs meter typed : String) (reader steps : Option String := none)
    (cpu : Option (String × String) := none) : IO Unit := do
  let full ← bytes input
  let wire ← bytes wireFile
  let f : Files := ⟨full, ← bytes regs, ← bytes meter, ← bytes typed⟩
  let d ← match reader with
    | none => do
      let some d := check wire f
        | throw (IO.userError "Full input, NC4, register, count or carrier comparison failed")
      if mode == "release" && !registered d then
        throw (IO.userError "Receipt uses a different program identity")
      pure d
    | some path => do
      let data ← IO.FS.readBinFile path
      unless data.size == 17676 do throw (IO.userError "Unexpected two-slot transcript size")
      let (r,draws) ← match steps with
        | none => do
          let some pair := Ledger.NativeAdaptiveOracle.Blocks.Concrete.TranscriptRead.run
              (mode == "release") wire f (data.data.toList.map UInt8.toBitVec)
            | throw (IO.userError "Return, identity, GKR or first WHIR shift mismatch")
          pure pair
        | some stepPath => do
          let ss ← IO.FS.readBinFile stepPath
          unless ss.size == 214792 do throw (IO.userError "Unexpected action file size")
          let same ← match cpu with
            | none => do
              let some t := Ledger.NativeAdaptiveOracle.Blocks.Concrete.TerminalChecks.validate
                  (mode == "release") wire f data ss
                | throw (IO.userError "Return, identity or ordered transcript mismatch")
              pure t
            | some (first,last) => do
              let starts ← IO.FS.readBinFile first
              let suffix ← IO.FS.readBinFile last
              unless starts.size > 0 && starts.size ≤ 1890*52 && suffix.size == 5732 do
                throw (IO.userError "Unexpected CPU log size")
              let some x := Ledger.NativeAdaptiveOracle.Blocks.Concrete.CursorEvidence.validate
                  (mode == "release") wire f data ss starts suffix
                | throw (IO.userError "CPU or verifier recording mismatch")
              let some _ := Ledger.NativeAdaptiveOracle.Blocks.Concrete.VisibleRecording.check
                  x data ss suffix | throw (IO.userError "GKR or WHIR request association mismatch")
              IO.println "PASS first GKR and WHIR windows, including the CPU work event for the query seed"
              IO.println s!"PASS {x.starts.length} starts and 68 terminal checks cover {x.window.total} event positions"
              pure x.terminal
          let c := same.cert
          IO.println s!"PASS {same.calls.length} recorded GKR commit and digest pairs"
          IO.println s!"PASS {same.phases.firstJobs.length} Unified and {same.phases.secondJobs.length} delegated WHIR continuation jobs"
          IO.println s!"PASS {c.actions.length} ordered actions on the same return"
          pure (c.report,c.draws)
      unless draws.raw.length == 160 && draws.delta.length == 8 &&
          draws.schedule.length == 201 do throw (IO.userError "First WHIR draw size")
      IO.println "PASS first Unified main GKR stage, 24 ordered coordinates"
      IO.println "PASS first WHIR shift, 3 work checks, 160 query words, 201 positions and delta block"
      pure r
  IO.println s!"PASS {mode} comparison, {full.length / 4} words, {wire.length} NC4 bytes, {d.rounds} Unified, {d.components} components, v33 identity match = {registered d}"

def main (args : List String) : IO Unit := do
  if let [mode,input,wire,regs,meter,typed,reader,steps,starts,suffix] := args then
    unless mode == "release" || mode == "archive" do
      throw (IO.userError "Unknown comparison mode")
    return ← compareReturn mode input wire regs meter typed (some reader) (some steps) (some (starts,suffix))
  if let [mode,input,wire,regs,meter,typed,reader,steps] := args then
    unless mode == "release" || mode == "archive" do
      throw (IO.userError "Unknown comparison mode")
    return ← compareReturn mode input wire regs meter typed (some reader) (some steps)
  if let [mode,input,wire,regs,meter,typed,reader] := args then
    unless mode == "release" || mode == "archive" do
      throw (IO.userError "Unknown comparison mode")
    return ← compareReturn mode input wire regs meter typed (some reader)
  unless args.length ≥ 6 && args.length % 6 == 0 do
    throw (IO.userError "Expected (release|archive LE32 NC4 REGISTERS COUNTS CARRIER)+")
  for i in [:args.length / 6] do
    let j := i * 6
    let mode := args[j]!
    unless mode == "release" || mode == "archive" do
      throw (IO.userError "Unknown comparison mode")
    compareReturn mode args[j+1]! args[j+2]! args[j+3]! args[j+4]! args[j+5]!
