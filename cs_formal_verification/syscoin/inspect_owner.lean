import NativeWorkProducer
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.Producer
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open NC4.Sparse (wordsOf)
open NC4.Sidecar (Words Word)
open RetainedEpilogue.Unified

/-! A deliberately constructed CPU result. The last ten words are the
Rust seed and low/high memory nonce. This test has no witness tape. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected one CPU ownership sample")
  let data ← IO.FS.readBinFile path
  unless data.size == 1600 do throw (IO.userError "Wrong sample size")
  let some w := wordsOf (ArchiveReader.bytes data) | throw (IO.userError "LE32")
  let raw := w.take 390
  let read := decode 0 ⟨0x55667788,0x11223344⟩ ⟨7,0⟩
  let some x := read raw | throw (IO.userError "Invalid CPU registration")
  let seed := digest x
  unless seed == (w.drop 390).take 8 && (payload x).length == 400 do
    throw (IO.userError "Memory preimage or seed mismatch")
  let out := (Blake.hashes.hash (seed ++ w.drop 398)).get
  unless (out 0).toNat < 8192 do throw (IO.userError "19-bit work predicate")
  IO.println "PASS 390 CPU snapshot words, 400 memory message words, 8 seed lanes and 19-bit work"
  for i in [:390] do
    let some v := raw[i]? | throw (IO.userError "truncated test input")
    if read (raw.set i (v ^^^ 1)) == some x then throw (IO.userError s!"unchanged at {i}")
    if (read (raw.take i)).isSome then throw (IO.userError s!"truncation at {i}")
  for i in [:33] do
    if (read (raw.set (11+3*i) 64)).isSome then throw (IO.userError "timestamp accepted")
  if (read (raw ++ [0])).isSome then throw (IO.userError "trailing data accepted")
  IO.println "PASS 390 one-word changes rejected or decoded differently, 390 truncations, 33 high timestamps and trailing data rejected"
