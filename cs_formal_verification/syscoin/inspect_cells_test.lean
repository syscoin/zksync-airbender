import NativeWorkChunkEvidence

set_option autoImplicit false
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.ChunkEvidence

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "Expected the test memory record directory")
  let d : System.FilePath := dir
  for i in [:3] do
    let read := fun (name : String) => do
      return splitPacket (← IO.FS.readBinFile (d / s!"{i}-{name}.bin"))
    let a ← read "0-0"
    let b ← read "0-4096"
    let c ← read "1-0"
    let id := if i == 1 then 1 else 0
    let plan : Plan := ⟨⟨19,0⟩, word id, word i, i != 1, 2⟩
    let some part := plan.read [a,b,c] | throw (IO.userError "Memory frame mismatch")
    unless part.tape.used == 8191 && part.cap.length == 128 &&
        part.cap.all (· == word id) do throw (IO.userError "Memory layout or cap mismatch")
    for xs in [[b,a,c],[a,b,c,c],[b,c],[a,a,c],[a,b],[a,c,b],
          [a,b,{c with payload := c.payload.extract 0 511}],
          [{a with header := a.header.set 16 5},b,c]] do
      if (plan.read xs).isSome then throw (IO.userError "Accepted altered frame sequence")
    IO.println s!"PASS CPU memory test occurrence {i}, 8191 active rows, 128 cap words and eight rejection controls"
