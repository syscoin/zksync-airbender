import NativeWorkGuestCycles

/-! Interpret a one-block input against a registered image, the
independently serialized statement fields and the eight RV result words. -/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open V33.Guest

private def read (file : System.FilePath) : IO Buf := do
  return (← IO.FS.readBinFile file).data.toList.map UInt8.toBitVec

def main (args : List String) : IO Unit := do
  let image :: text :: dir :: bound := args
    | throw (IO.userError "Expected app.bin, app.text and sample directory")
  let image ← IO.FS.readBinFile image
  let text ← IO.FS.readBinFile text
  unless V33.Group4.Guest.accepts image text do throw (IO.userError "Guest image or text mismatch")
  let d : System.FilePath := dir
  let data : GuestSample.Input := ⟨← read (d / "words.le32"),← read (d / "preimage.bin"),
    ← read (d / "packed.bin"),← read (d / "public-input.bin"),← read (d / "registers.bin")⟩
  let r ← match bound with
    | [] => do
      let some r := GuestSample.check image data | throw (IO.userError "Guest input or statement mismatch")
      pure r
    | [limit] => do
      let some n := limit.toNat? | throw (IO.userError "Expected a natural cycle limit")
      let some (cycles,r) := GuestCycles.execute (GuestRun.compile image) text n data
        | throw (IO.userError "Guest execution, input consumption or statement mismatch")
      IO.println s!"PASS first stationary PC at cycle {cycles}, all 16 result words and no unread input"
      pure r
    | _ => throw (IO.userError "Unexpected guest sample arguments")
  IO.println s!"PASS 128 preimage bytes, 304 output bytes, host hash and eight result words"
  IO.println s!"PASS time {r.b.firstTime.toNat} on both boundaries, {r.b.countL1.toNat} L1 and {r.b.countL2.toNat} L2 transactions"
  IO.println s!"Input has {data.tape.length / 4} words with {r.rest.length - 2048} unread at the buffer checkpoint"
