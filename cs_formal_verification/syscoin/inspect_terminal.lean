import NativeWorkTerminalReturn

/-! A standalone historical control. Pass the four terminal companions and
a separate directory containing wire.nc4, counts.bin and computed-carrier.bin.
This checks the historical identity and refusal at the release gate. -/
set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open V33.Guest (Buf)

private def readBuf (f : System.FilePath) : IO Buf := do
  return (← IO.FS.readBinFile f).data.toList.map UInt8.toBitVec

private def requireResult (ok : Bool) (label : String) : IO Unit := do
  unless ok do throw <| IO.userError ("unexpected terminal result for " ++ label)
  IO.println ("PASS " ++ label)

def main (args : List String) : IO Unit := do
  let [dir, raw] := args | throw <| IO.userError "expected terminal directory and proof directory"
  let some q ← TerminalReturn.readFour dir | throw <| IO.userError "missing terminal companions"
  let root : System.FilePath := raw
  let wire ← readBuf (root / "wire.nc4")
  let receipt ← readBuf (root / "computed-carrier.bin")
  let meter ← readBuf (root / "counts.bin")
  let out ← readBuf (root / "registers.bin")
  requireResult (q.reply == out ++ meter) "same 20 words"
  requireResult (TerminalReturn.transport q meter).isSome "transport"
  requireResult (TerminalReturn.transport {q with reply := q.reply.drop 1} meter).isNone
    "refuse short return"
  requireResult (TerminalReturn.transport {q with reply := q.reply ++ [0]} meter).isNone
    "refuse long return"
  requireResult (TerminalReturn.unpack (q.parts ++ q.parts)).isNone "refuse duplicate bundle"
  let changed := meter.set 0 (meter.headD 0 ^^^ 1)
  requireResult (TerminalReturn.inspect false wire receipt changed q).isNone "refuse changed meter"
  let some c := TerminalReturn.inspect false wire receipt meter q |
    throw <| IO.userError "archive verification failed"
  requireResult (c.actions.length == 1894) "historical transcript and 1894 actions"
  requireResult (TerminalReturn.inspect true wire receipt meter q).isNone "refuse archive as release"
  let bad := receipt.set 32 (receipt.getLast?.getD 0 ^^^ 1)
  requireResult (TerminalReturn.inspect false wire bad meter q).isNone "refuse incorrect carrier"
