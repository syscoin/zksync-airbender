import NativeWorkHistoryFrames
import Lean.Data.Json

/-! Public history fields only. Parsing JSON does not prove that a file
is complete, was published atomically or belongs to a particular process. -/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Lean (Json)
open V33.Guest (Buf)

private def bytes (x : Json) : Except String Buf := do
  let ns ← x.getArr?
  ns.toList.mapM fun n => do
    let v ← n.getNat?
    if v < 256 then return BitVec.ofNat 8 v
    throw "Byte out of range"

private def inspect (mode : String) (x : Json) : Except String Nat := do
  let schema ← (← x.getObjVal? "schema").getStr?
  unless (mode == "work" && schema == "ff09-cpu-work-v1") ||
      (mode == "example" && schema == "ff09-history-shape-v1") do
    throw "Wrong history mode or schema"
  let id ← (← x.getObjVal? "batch_id").getNat?
  unless id < 2^64 do throw "Batch ID out of range"
  let h ← x.getObjVal? "history_le"
  let p : HistoryRead.Pipeline := ⟨← bytes (← h.getObjVal? "trusted_layers"),
    ← bytes (← h.getObjVal? "artifact_layers"), ← bytes (← h.getObjVal? "slots"),
    ← bytes (← h.getObjVal? "state")⟩
  let fs ← (← (← h.getObjVal? "frames").getArr?).toList.mapM bytes
  let inventory ← x.getObjVal? "inventory"
  let mem ← (← inventory.getObjVal? "memory").getArr?
  let ns ← mem.toList.mapM fun m => do (← m.getObjVal? "components").getNat?
  let meter ← bytes (← h.getObjVal? "meter")
  unless HistoryFrames.accept (BitVec.ofNat 64 id) p ns fs meter do
    throw "FF09 pipeline or inherited frame mismatch"
  return fs.length

def main (args : List String) : IO Unit := do
  let mode :: files := args | throw (IO.userError "Expected work or example, followed by files")
  if files.isEmpty then throw (IO.userError "Missing work file")
  for file in files do
    let raw ← IO.FS.readFile file
    match (Json.parse raw).bind (inspect mode) with
    | .ok n => IO.println s!"PASS {mode} FF09 history projection, {n} launches"
    | .error e => throw (IO.userError e)
