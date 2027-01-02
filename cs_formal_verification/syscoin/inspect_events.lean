import NativeWorkArchiveReader

/-! Read the archive's actual cap slices. The claims here are about
a fresh probe prefix for the supplied inputs, independently of who
produced the archive or which candidate was selected on that run. -/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Worker
open RecordedRun
open ArchiveReader

private def u32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + 256 * b[i+1]!.toNat + 65536 * b[i+2]!.toNat + 16777216 * b[i+3]!.toNat

private def u64 (b : ByteArray) (i : Nat) : Nat := u32 b i + 4294967296 * u32 b (i+4)

private def parse (events packets : ByteArray) : IO (List Input) := do
  let mut out := #[]
  let mut issued := 0
  for i in [1:events.size / 32 - 3] do
    let j := i*32
    let w := u64 events (j+8)
    let a := u64 events (j+16)
    let b := u64 events (j+24)
    match u64 events j with
    | 1 => out := out.push (.quiet w (.poll w a b))
    | 2 =>
      unless b == issued && 20*(b+1) ≤ packets.size &&
          u32 packets (b*20) == w && u64 packets (b*20+4) == a do
        throw (IO.userError "Probe binding")
      out := out.push (.issue w a (u32 packets (b*20+12)))
      issued := issued+1
    | 3 =>
      unless w > 0 && w < i && u64 events (w*32) == 2 && a == 0 && b == 0 do
        throw (IO.userError "Completion ticket")
      let k := u64 events (w*32+24)
      let lane := u64 events (w*32+8)
      let flag := u32 packets (k*20+16)
      unless flag ≤ 1 do throw (IO.userError "Pass bit")
      out := out.push (.quiet lane (.complete w (u32 packets (k*20+12)) (flag == 1)))
    | 4 => out := out.push (.quiet w (.update w a b))
    | _ => throw (IO.userError "Unexpected event")
  unless issued * 20 == packets.size do throw (IO.userError "Trailing packets")
  return out.toList

def main (args : List String) : IO Unit := do
  let le :: role :: file :: dir :: more := args
    | throw (IO.userError "Expected LE32 ROLE PACKETS DIRECTORY [READER]")
  unless more.length ≤ 1 do throw (IO.userError "Expected at most one verifier export")
  let some w := streamWords (← IO.FS.readBinFile le) | throw (IO.userError "LE32 length")
  let some src := source w role | throw (IO.userError "Unknown role")
  let packets ← IO.FS.readBinFile file
  let events ← IO.FS.readBinFile (dir ++ "/events.bin")
  let verify ← IO.FS.readBinFile (dir ++ "/verification.bin")
  unless events.size ≥ 128 && events.size % 32 == 0 && verify.size == 76 do
    throw (IO.userError "Record lengths")
  let cores := u64 events 16
  let det := u64 events 24
  unless u64 events 0 == 0 && u64 events 8 == src.width && 0 < cores &&
      cores ≤ 192 && det ≤ 1 do throw (IO.userError "Header")
  let i := events.size - 96
  let winner := u64 verify 32
  unless u32 verify 40 == src.width && u64 events i == 5 && u64 events (i+8) == winner &&
      u64 events (i+32) == 6 && u64 events (i+64) == 7 && u64 events (i+72) == winner do
    throw (IO.userError "Verification and report")
  for off in [16,24,40,48,56,80,88] do
    unless u64 events (i+off) == 0 do throw (IO.userError "Padding")
  let verification := verify.data.toList.map UInt8.toBitVec
  let some row := FinalizeRead.decode verification | throw (IO.userError "Verification row")
  let pool : Pool := ⟨RetainedEpilogue.Unified.Statement.digest src.seed,cores,det == 1,fun _ => 0⟩
  let c := pool.search src.slot (if role == "memory" then 2 else 0)
  let mut prefixes := Array.replicate c.size 0
  let mut ps := #[]
  for pos in [:packets.size / 20] do
    let shift := 20*pos
    let lane := u32 packets shift
    unless lane < c.size do throw (IO.userError "Worker index")
    prefixes := prefixes.modify lane (· + 1)
    let word := fun i => BitVec.ofNat 32 (u32 packets (shift+i))
    ps := ps.push (⟨word 0, word 4, word 8, word 12, u32 packets (shift+16) == 1⟩ : ProbePacket.Packet)
  let launch : ProbePacket.Launch := ⟨src,row.seed,row.bits.toNat,cores⟩
  let getWords := fun (file : String) => do
    let data ← IO.FS.readBinFile (dir ++ "/" ++ file)
    let some ws := NC4.Sparse.wordsOf (data.data.toList.map UInt8.toBitVec)
      | throw (IO.userError "Partial challenge word")
    pure ws
  let padded ← getWords "draw.bin"
  let reduced ← getWords "reduced.bin"
  let last ← getWords "last.bin"
  unless last.length == 8 do throw (IO.userError "Invalid retained digest")
  let xs ← parse events packets
  let ok := RecordedRun.finish c launch prefixes.toList ps.toList
    (packets.data.toList.map UInt8.toBitVec) xs (UInt64.ofNat winner)
    verification padded reduced (fun j => last[j.val]!)
  unless ok.isSome do throw (IO.userError "Worker replay, packet, finalizer or host draw mismatch")
  if let [reader] := more then
    let data ← IO.FS.readBinFile reader
    unless data.size ≤ 2^21 do throw (IO.userError "Record size outside this fixture checker")
    let some (es,mem) := ArchiveReader.decode data | throw (IO.userError "Reader wire or schedule")
    let some (index,offset) := location w role | throw (IO.userError "Role")
    let some e := (es ++ [mem])[index]? | throw (IO.userError "Missing observation")
    let n := UInt64.ofNat (RetainedEpilogue.Unified.Statement.packedNonce w[offset]! w[offset+1]!)
    unless n.toNat == winner && e.row.bytes == verification do
      throw (IO.userError "Reader and search selected different work")
    let some a := checkEntry src w n e | throw (IO.userError "Source, nonce, count or header")
    let calls := [ReaderReplay.call launch e a n]
    unless (RepeatReads.replay launch prefixes.toList calls e.row.bytes).isSome &&
        a.padded == padded && a.reduced == reduced && List.ofFn a.last == last do
      throw (IO.userError "Verifier reread or caller challenge mismatch")
    IO.println s!"PASS {role} winner, verifier record {index}, draw and retained state"
  IO.println s!"PASS {role} {events.size / 32} events, {packets.size / 20} probes, winner {winner}"
