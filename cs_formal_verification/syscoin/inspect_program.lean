import GuestArray
import CountStore
import SHA4Guest

/-! Byte-level host registration check for actual binaries. The caller supplies the
unpadded user pair or one of the three ROM-padded verifier images. The exit PC is metadata
checked against the same binary, and is not an extra field in the hash. -/
set_option autoImplicit false
open V33.Guest

private def le64 (n : Nat) : ByteArray :=
  ⟨(Array.range 8).map (fun i => UInt8.ofNat (n >>> (i * 8)))⟩

private def wordsLE (ns : List Nat) : ByteArray :=
  ns.foldl (fun bytes n => bytes ++ (le64 n).extract 0 4) ByteArray.empty

private def tailBytes := wordsLE [0x93,0x113,0x193,0x213,0x293,0x313,0x393,0x413,0x493,
    0xf13,0xf93,0x6f]

private def exitPC (bin : ByteArray) : Option Nat := Id.run do
  let mut answer := none
  for i in [0:bin.size:4] do
    if bin[i]! == 0x93 && bin.extract i (i + tailBytes.size) == tailBytes then
      if answer.isSome then return none
      answer := some (i + tailBytes.size - 4)
  return answer

private def hexHash (v : Vector (BitVec 8) 32) : String :=
  String.ofList (v.toList.flatMap fun b => (Nat.toDigits 16 (256 + b.toNat)).drop 1)

private def buffer (a : ByteArray) : Buf := Id.run do
  let mut out := []
  for i in [0:a.size] do
    out := BitVec.ofNat 8 a[a.size-1-i]!.toNat :: out
  return out

open V33.Counter.Image (Program)

private def checkCounter (p : Program) (bin text : ByteArray) : IO Unit := do
  let loaded := fun (b : ByteArray) =>
    let rom := V33.Group4.Guest.rom b
    p.loaded rom && p.storeLoaded rom
  unless loaded text && loaded bin do
    throw (IO.userError "unexpected counter code or trap")
  for pc in [p.start, p.bad, p.stop, p.stop + 16] do
    let i := pc.toNat
    let changed := bin.set! i (bin[i]! ^^^ 1)
    if loaded changed then
      throw (IO.userError "counter mutation was accepted")
  IO.println s!"PASS counter {p.start} to {p.stop + 20}, {p.ops.length + 5} instructions, trap {p.bad} and four mutation controls"

def main (args : List String) : IO Unit := do
  let [image, code, expectedPC, expectedHash, role] := args
    | throw (IO.userError "expected binary, text, decimal PC, hex digest and role")
  let bin ← IO.FS.readBinFile image
  let text ← IO.FS.readBinFile code
  unless bin.size > 0 && text.size > 0 && bin.size % 4 == 0 && text.size % 4 == 0 &&
    bin.size ≤ 4194304 && text.size ≤ bin.size do throw (IO.userError "invalid word lengths")
  let some pc := exitPC bin | throw (IO.userError "expected one word-aligned exit tail")
  unless expectedPC.toNat? == some pc && pc < text.size do throw (IO.userError "exit PC mismatch")
  let bytes := le64 (bin.size / 4) ++ le64 (text.size / 4) ++ bin ++ text
  -- Feed the whole app through the original function. For the larger ROMs,
  -- hashBytes_eq justifies avoiding the temporary list of 8 million entries.
  let hash := hexHash (if bytes.size ≤ 3145728 then hashVector (buffer bytes)
                       else hashArray (byteView bytes))
  unless hash == expectedHash do throw (IO.userError s!"registration digest mismatch: {hash}")
  match role with
  | "Unified" => checkCounter .unified bin text
  | "Bridge" => checkCounter .bridge bin text
  | "App" | "Unrolled" => pure ()
  | _ => throw (IO.userError "unknown registration role")
  IO.println s!"{hash} pc={pc} bin_words={bin.size / 4} text_words={text.size / 4}"
