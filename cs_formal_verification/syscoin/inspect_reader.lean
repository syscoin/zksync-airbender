import NativeWorkVerifierReads

/-! Native observations for an archive of the 320-transfer shape. The
three work sources come from the input. Other seed origins remain open. -/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open VerifierReads RetainedEpilogue.Unified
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

private def u32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + 256 * b[i+1]!.toNat + 65536 * b[i+2]!.toNat + 16777216 * b[i+3]!.toNat

private def parseReader (data : ByteArray) : IO (List Entry × Entry) := do
  let mut pos := 0
  let mut es := #[]
  for i in [:68] do
    unless pos+80 ≤ data.size && u32 data pos == 0 do throw (IO.userError "Verification tag")
    let some r := FinalizeRead.decode ((data.extract (pos+4) (pos+80)).data.toList.map UInt8.toBitVec)
      | throw (IO.userError "Verification words")
    pos := pos + 80
    if i == 67 then
      unless pos + 43 * 40 == data.size do throw (IO.userError "Memory iterator length")
      return (es.toList,⟨r,6,[]⟩)
    let mut first := 0
    let mut rest := #[]
    for _ in [:data.size / 44] do
      if pos+44 > data.size || u32 data pos != 1 then break
      let n := u32 data (pos+8)
      unless n > 0 && pos+44*n ≤ data.size do throw (IO.userError "Raw draw size")
      if first == 0 then
        first := n
      else
        let base := pos+12
        let b : HashRead.Block := fun j => BitVec.ofNat 32 (u32 data (base + 4*j.val))
        rest := rest.push (⟨n,b⟩ : Extra)
      pos := pos + 44*n
    es := es.push (⟨r,first,rest.toList⟩ : Entry)
  throw (IO.userError "Missing memory check")

def main (args : List String) : IO Unit := do
  let [le,file] := args | throw (IO.userError "Expected archive LE32 and native read records")
  let w ← streamWords le
  let data ← IO.FS.readBinFile file
  unless data.size ≤ 2^21 do throw (IO.userError "Record size outside this fixture checker")
  let (es,mem) ← parseReader data
  unless VerifierReads.audit es mem (data.data.toList.map UInt8.toBitVec) do
    throw (IO.userError "Work schedule, digest, pass, draw or record framing mismatch")
  for (role,index,offset) in [("unified",0,657),("blake",34,186530),("memory",67,w.length-66)] do
    let some src := source w role | throw (IO.userError "Source")
    let some e := (es ++ [mem])[index]? | throw (IO.userError "Missing observation")
    let n := UInt64.ofNat (Statement.packedNonce w[offset]! w[offset+1]!)
    unless e.first == (if src.isMemory then 6 else 2) do throw (IO.userError "Block count")
    let some a := VerifierReads.sample src n e.row | throw (IO.userError "Source or nonce mismatch")
    if src.isMemory then
      unless externalWords (w.take 271) == a.reduced do throw (IO.userError "Header mismatch")
    IO.println s!"PASS {role}, {a.reduced.length} coefficients, {a.padded.length} padded words"
  IO.println "PASS 68 work checks with their following draws, all remaining recorded blocks and all memory iterator reads"
