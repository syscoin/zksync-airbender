import NativeWorkProbePacket

/-! Read the archive's actual cap slices. The claims here are about
a fresh probe prefix for the supplied inputs, independently of who
produced the archive or which candidate was selected on that run. -/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open ProbePacket
open NC4.Sidecar (Words Word)

private def streamWords (file : String) : IO Words := do
  let data ← IO.FS.readBinFile file
  unless data.size == 351541 * 4 do throw (IO.userError "LE32 length")
  let mut out : Array Word := #[]
  for i in [:data.size / 4] do
    let j := i * 4
    out := out.push (BitVec.ofNat 32 (data[j]!.toNat + 256 * data[j+1]!.toNat +
      65536 * data[j+2]!.toNat + 16777216 * data[j+3]!.toNat))
  return out.toList

private def source (w : Words) (role : String) : Option HashRead.Source :=
  let segment := fun i j => (w.drop i).take j
  let hdr := w.take 271
  match role with
  | "unified" => some (.lookup .unified_reduced_machine
      ⟨segment 271 2, segment 273 128, segment 401 128, segment 529 128⟩ hdr)
  | "blake" => some (.lookup .blake2_with_extended_control
      ⟨[], segment 186146 128, segment 186274 128, segment 186402 128⟩ hdr)
  | "memory" => some (.memory hdr 1
      ([128] ++ segment 271 2 ++ List.replicate 13 0 ++ segment 401 128) (segment 186274 128))
  | _ => none

def main (args : List String) : IO Unit := do
  let [le, path, role, lengths] := args
    | throw (IO.userError "Expected LE32 PACKETS ROLE PREFIXES")
  let some src := source (← streamWords le) role | throw (IO.userError "Unknown search")
  let some ns := (lengths.splitOn ",").mapM String.toNat?
    | throw (IO.userError "Expected comma-separated prefix lengths")
  let raw ← IO.FS.readBinFile path
  unless ns.sum > 0 && raw.size == ns.sum * 20 do throw (IO.userError "Packet count mismatch")
  let launch : Launch := ⟨src,src.seed.get,src.width,ns.length⟩
  unless audit launch ns (raw.data.toList.map UInt8.toBitVec) do
    throw (IO.userError "Rejected packets")
  IO.println s!"PASS {role} {ns.sum} probes from {ns.length} workers"
