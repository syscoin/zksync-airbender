import NativeWorkDelegationExit

/-! Extra exit checks on the standalone delegation tests. Run in addition
to inspect_deliveries.lean, which checks every row in every chunk. -/

open Ledger.NativeAdaptiveOracle.WorkStops.Emission
open CommitmentBook ChunkEvidence
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open NC4.Sidecar (Words)
open NC4.Sparse (wordsOf)

def words (file : String) (size : Nat) : IO Words := do
  let b ← IO.FS.readBinFile file
  unless b.size == size * 4 do throw (IO.userError "wrong record length")
  let some v := wordsOf (ArchiveReader.bytes b) | throw (IO.userError "LE32")
  return v

def checkExit (dir : String) (used : Nat) : IO Unit := do
  let row ← words (dir ++ "/delivery.le32") 144
  let snapshot ← words (dir ++ "/owner.le32") 251
  let file ← IO.FS.Handle.mk (dir ++ "/packets.le32") .read
  let mut records : Array Packet := #[]
  for k in [:257] do
    let hdr ← file.read 40
    let n : Nat := if k < 256 then 4*225*4096 else 512
    let payload ← file.read n.toUSize
    unless hdr.size == 40 && payload.size == n do throw (IO.userError "missing packet")
    records := records.push ⟨ChunkEvidence.raw hdr,payload⟩
  unless (← file.read 1).size == 0 do throw (IO.userError "unexpected packet")
  let ps := records.toList
  let some s := Deliveries.checked 1 1 ps [row] | throw (IO.userError "wrong delivery")
  let [d] := s.jobs | throw (IO.userError "expected one receipt")
  unless s.standard && d.owner == 0 do throw (IO.userError "wrong scope")
  let some a := DelegationExit.recorded ps row snapshot | throw (IO.userError "wrong snapshot")
  unless a.used == used && DelegationExit.agrees a d snapshot do
    throw (IO.userError "exit and delivered tape disagree")
  if (Producer.decode 0 d.plan.batch ⟨0,0⟩ snapshot).isSome then
    throw (IO.userError "standalone snapshot accepted for Unified")
  if used > 0 then
    if DelegationExit.agrees a d (snapshot.set 10 0) then
      throw (IO.userError "missing x0 access timestamp accepted")
    IO.println "PASS zeroed x0 access timestamp rejected"
  for i in [:251] do
    let some w := snapshot[i]? | throw (IO.userError "missing word")
    if DelegationExit.agrees a d (snapshot.set i (w ^^^ 1)) then
      throw (IO.userError s!"changed snapshot accepted at {i}")
  IO.println s!"PASS {used} active rows, all 32 register endpoints, PC, time and eight cap groups"
  IO.println "PASS 251 altered owner words rejected and standalone owner excluded from Unified"

def main (args : List String) : IO Unit := do
  match args with
  | ["--empty",dir] => checkExit dir 0
  | ["--active",dir] => checkExit dir 10
  | _ => throw (IO.userError "expected --empty or --active and one fixture directory")
