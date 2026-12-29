import NativeWorkReleaseStream

/-! Compare an independent full return and the NC4 reader. Settlement
provenance and the batch statement must be checked by the caller. -/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReleaseStream
open V33.Guest (Buf)

private def bytes (file : String) : IO Buf := do
  let data ← IO.FS.readBinFile file
  return data.data.toList.map UInt8.toBitVec

private def compareReturn (mode input wireFile regs meter typed : String) : IO Unit := do
  let full ← bytes input
  let wire ← bytes wireFile
  let f : Files := ⟨full, ← bytes regs, ← bytes meter, ← bytes typed⟩
  let some d := check wire f
    | throw (IO.userError "Full input, NC4, register, count or carrier comparison failed")
  if mode == "release" && !registered d then
    throw (IO.userError "Receipt uses a different program identity")
  IO.println s!"PASS {mode} comparison, {full.length / 4} words, {wire.length} NC4 bytes, {d.rounds} Unified, {d.components} components, v33 identity match = {registered d}"

def main (args : List String) : IO Unit := do
  unless args.length ≥ 6 && args.length % 6 == 0 do
    throw (IO.userError "Expected (release|archive LE32 NC4 REGISTERS COUNTS CARRIER)+")
  for i in [:args.length / 6] do
    let j := i * 6
    let mode := args[j]!
    unless mode == "release" || mode == "archive" do
      throw (IO.userError "Unknown comparison mode")
    compareReturn mode args[j+1]! args[j+2]! args[j+3]! args[j+4]! args[j+5]!
