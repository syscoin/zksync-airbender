import NativeWorkSuffixWire

set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.Blocks.Concrete

def main (args : List String) : IO Unit := do
  let [reader, suffix] := args | throw (IO.userError "Expected reader and CPU suffix")
  let rs ← IO.FS.readBinFile reader
  let w ← IO.FS.readBinFile suffix
  unless rs.size == 17676 && w.size == 5732 do throw (IO.userError "Unexpected recorder size")
  let some (view,_,_) := SuffixWire.check rs w | throw (IO.userError "CPU suffix mismatch")
  IO.println s!"PASS 68 work verifications and 136 observations, terminal cursor {view.total}"
