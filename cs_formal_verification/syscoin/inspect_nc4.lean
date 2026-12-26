import NativeRelease

/-!
SYSCOIN. Exercise the machine-width reader from the original NC4 bytes.
The reference registers are x10–x25 in little-endian order. The reference
carrier is a separate 33-byte file, including the discriminator. Neither
file supplies an opening, a setup cache or a decoder trace.
-/
set_option autoImplicit false

open V33.NativeRoute V33.Guest
open NativeChain.Boundary

private def bytes (file : String) : IO Buf := do
  let data ← IO.FS.readBinFile file
  return data.data.toList.map UInt8.toBitVec

private def replay (mode file registers carrier : String) : IO Unit := do
  let wire ← bytes file
  let raw ← bytes registers
  let expected ← bytes carrier
  unless raw.length == 64 && expected.length == 33 do
    throw (IO.userError "Expected 16 result registers and one typed carrier")
  let some value := Release.output 64 (fun _ => 0) wire
    | throw (IO.userError "NC4 reader rejected the supplied bytes")
  unless value == raw.drop 32 ++ raw.take 32 do
    throw (IO.userError "Reader result differs from the recorded registers")
  unless typed (keccak value) == expected do
    throw (IO.userError "Typed carrier mismatch")
  let registered := value.take 32 == List.ofFn key
  if mode == "release" && !registered then
    throw (IO.userError "Receipt uses a different program identity")
  IO.println s!"PASS {mode} replay, {wire.length} bytes, 16 registers, typed carrier, v33 identity match = {registered}"

def main (args : List String) : IO Unit := do
  unless args.length ≥ 4 && args.length % 4 == 0 do
    throw (IO.userError "Expected (release|archive WIRE REGISTERS CARRIER)+")
  for i in [0:args.length/4] do
    let j := i * 4
    let mode := args[j]!
    unless mode == "release" || mode == "archive" do
      throw (IO.userError "Unknown proof replay mode")
    replay mode args[j+1]! args[j+2]! args[j+3]!
