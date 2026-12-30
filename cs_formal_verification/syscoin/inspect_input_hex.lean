import NativeWorkInputHex

/-!
Compare trimmed hex bytes with a separately supplied LE32 input. The third
argument is optional and contains tagged, little-endian results of the
single-byte parser checks. This client only reads files. It does not
authenticate either input or infer how a producer obtained it.
-/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open V33.Guest (Buf)
open NC4.Sparse (bytesOf)

private def readBuf (path : System.FilePath) : IO Buf := do
  return (← IO.FS.readBinFile path).data.toList.map UInt8.toBitVec

private def controls : Buf :=
  (List.range 8).flatMap fun i =>
    (List.range 128).flatMap fun n =>
      let bs : Buf := [49,50,51,52,53,54,55,56]
      match InputHex.decode (bs.set i (BitVec.ofNat 8 n)) with
      | none => [0,0,0,0,0]
      | some ws => 1 :: bytesOf ws

def main (args : List String) : IO Unit := do
  let hex :: le :: rest := args
    | throw (IO.userError "expected TRIMMED_HEX INPUT_LE32 [ASCII_RESULTS]")
  let bs ← readBuf hex
  let original ← readBuf le
  let some ws := InputHex.decode bs | throw (IO.userError "invalid hex input")
  unless bytesOf ws == original && ReleaseStream.le32 original == some ws &&
      InputHex.decode (InputHex.encode ws) == some ws do
    throw (IO.userError "hex and LE32 inputs differ")
  IO.println s!"PASS {bs.length} trimmed bytes, {ws.length} words, {original.length} guest bytes"
  match rest with
  | [] => pure ()
  | [file] =>
    let reference ← readBuf file
    unless reference.length == 5120 && controls == reference do
      throw (IO.userError "ASCII conversion table differs")
    IO.println "PASS all 1024 position and ASCII controls"
  | _ => throw (IO.userError "unexpected arguments")
