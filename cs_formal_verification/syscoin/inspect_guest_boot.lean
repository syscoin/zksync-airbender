import GuestMetadataCut
import NativeWorkHistoryProjection

/- SYSCOIN. This executable check starts from the unchanged ROM at PC zero.
For each input, continue through the guest's 256 eight-word reads. -/
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open RV V33.Guest.Metadata V33.Guest.Boot V33.Guest.Exit

def main (args : List String) : IO Unit := do
  let imagePath :: tapes := args | throw <| IO.userError "supply app.bin and optional tapes"
  let image ← IO.FS.readBinFile imagePath
  unless metadataOK image do throw <| IO.userError "unexpected ROM layout"
  IO.println s!"PASS image {image.size} bytes, {preludeCode.length} pre-read and {headerCode.length} header instructions"
  unless HistoryProjection.imageOK image do throw <| IO.userError "unexpected input or return code"
  IO.println "PASS guest input loop and terminal return instructions"
  for file in tapes do
    let raw := (← IO.FS.readBinFile file).data.toList.map UInt8.toBitVec
    let some rest := V33.Guest.JobTape.splitInput raw | throw <| IO.userError "bad header or incomplete input"
    let tape := batchHeader ++ rest
    let some t := V33.Guest.Exit.run initSteps (boot image tape) | throw <| IO.userError "incomplete boot"
    unless t.pc == 0x11d0bc && NC4.Sparse.bytesOf t.input == raw do
      throw <| IO.userError "incorrect relocation"
    let some s := V33.Guest.Exit.run 326 t | throw <| IO.userError "incomplete prelude"
    unless addressesOK s && s.input == tape do throw <| IO.userError "wrong initial read state"
    let some a := V33.Group4.Execution.step (2^30) s | throw <| IO.userError "no read"
    unless a.pc == 0x2eb50 && a.getReg 12 == 1 && a.input == tape.drop 1 do
      throw <| IO.userError "wrong block count"
    let some b := V33.Group4.Execution.step (2^30) a | throw <| IO.userError "no store"
    unless b.pc == 0x2eb54 && read b.mem countAddress 4 == 1 && b.input == tape.drop 1 do
      throw <| IO.userError "wrong count in RAM"
    let some v := V33.Guest.Exit.run 50 b | throw <| IO.userError "no configuration"
    unless decodedHeader v && v.input == rest &&
        NC4.Sparse.bytesOf v.input == raw.drop 40 && machineConfig v == V33.Guest.config do
      throw <| IO.userError "wrong configuration or suffix"
    IO.println s!"PASS {tape.length} words, step 76024 pc={s.pc}, step 76025 x12={(a.getReg 12).toNat} left={a.input.length}, step 76026 RAM[{countAddress}]={(read b.mem countAddress 4).toNat}"
    IO.println s!"PASS step 76076 pc={v.pc} words left={v.input.length} config bytes={(machineConfig v).length} equal, complete suffix equal"
    (← IO.getStdout).flush
    let some q := V33.Guest.Exit.run 318 v | throw <| IO.userError "missing block query"
    unless query q && q.input == rest do throw <| IO.userError "wrong query or input"
    let some m := V33.Guest.Exit.run 144 q | throw <| IO.userError "no metadata fields"
    let fields := rest.drop 1 |>.take 37
    unless rest.take 39 == 2102 :: (fields ++ [0]) && fields.length == 37 &&
        readFields m == (0x2f154,2102,0,fields) &&
        m.input == rest.drop 39 && NC4.Sparse.bytesOf m.input == raw.drop 196 do
      throw <| IO.userError "wrong first block metadata or remaining bytes"
    let value := fun a => (read m.mem a 4).toNat
    IO.println s!"PASS query={q.getReg 10} length={q.getReg 19} step 76538 pc={m.pc} left={m.input.length} 37 RAM words and padding equal, complete suffix equal"
    IO.println s!"PASS low base fee={value 0x22f8d60} height={value 0x22f8d74} time={value 0x22f8d6c}"
    (← IO.getStdout).flush
    let some (_,body) := HistoryProjection.inspect image raw
      | throw <| IO.userError "incomplete guest buffer input"
    let some u := V33.Guest.Exit.run 10170 m | throw <| IO.userError "buffer copy failed"
    unless u.pc == 0x2f24c && u.input == body.drop 2048 && NC4.Sparse.bytesOf u.input == raw.drop 8388 do
      throw <| IO.userError "incorrect guest buffer boundary"
    for i in [:2048] do
      unless some (read u.mem (BitVec.ofNat 32 (0x2379600 + 4*i)) 4) == body[i]? do
        throw <| IO.userError s!"guest input word {i} differs"
    IO.println s!"PASS step 86708 pc={u.pc} left={u.input.length}, 2048 buffer words and complete suffix equal"
