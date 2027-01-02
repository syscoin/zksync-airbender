import NativeWorkGuestCoverage
import NativeWorkSampleCrosscheck

/-! Bind a replay of the registered 5757 sample to the separately specified
batch. No synthetic registration record or Core return is supplied. -/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open V33.Guest

private def read (file : System.FilePath) : IO Buf := do
  return (← IO.FS.readBinFile file).data.toList.map UInt8.toBitVec

def main (args : List String) : IO Unit := do
  let [image, text, dir] := args
    | throw (IO.userError "Expected app.bin, app.text and sample directory")
  let image ← IO.FS.readBinFile image
  let text ← IO.FS.readBinFile text
  unless V33.Group4.Guest.accepts image text do throw (IO.userError "Guest image or text mismatch")
  let d : System.FilePath := dir
  let data : GuestSample.Input := ⟨← read (d / "words.le32"),← read (d / "preimage.bin"),
    ← read (d / "packed.bin"),← read (d / "public-input.bin"),← read (d / "registers.bin")⟩
  let limit := 677131
  let some run := GuestCoverage.certify image text limit data
    | throw (IO.userError "Guest certificate failed")
  let b := SampleCrosscheck.batch
  let ok := GuestCoverage.sameInput run
  unless run.cycles = limit && ok image text data.tape limit b do
    throw (IO.userError "Cycle count or independent sample mismatch")
  if ok (image.push 0) text data.tape limit b ||
      ok image (text.push 0) data.tape limit b ||
      ok image text (0 :: data.tape) limit b ||
      ok image text data.tape (limit - 1) b ||
      ok image text data.tape limit { b with countL2 := b.countL2 + 1 } then
    throw (IO.userError "Accepted a changed guest input")
  IO.println s!"PASS 5757 guest certificate and independently specified batch at {run.cycles} cycles"
  IO.println "PASS changed image, text, tape, limit and batch rejected"
