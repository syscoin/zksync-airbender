import NativeWorkAppMasks

/-! Inspect opt-in CPU captures in private storage, one family at a time.
Block lengths are fixed by the pinned layout. Reject trailing bytes. -/

open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open App.Masks
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open NC4.Sidecar (Word Words)
open NC4.Sparse (wordsOf)
open App.Cells (Slot)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError "wrong word count")
  let some ws := wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  return ws


private def at32 (b : ByteArray) (k : Nat) : Word :=
  BitVec.ofNat 32 (b[k]!.toNat + 256*b[k+1]!.toNat + 65536*b[k+2]!.toNat +
    16777216*b[k+3]!.toNat)

private def parseJob (b : ByteArray) (i : Slot) : IO Job := do
  let size := if i = 6 then 149 else 141
  if b.size < size*4 then throw (IO.userError "short header")
  let hdr := (List.range size).map (fun j => at32 b (4*j))
  let mut p := size*4
  let mut cols := #[]
  for c in [:App.Witness.width i] do
    unless p+4 ≤ b.size && (at32 b p).toNat == c do throw (IO.userError "column order")
    p := p+4
    let mut blocks := #[]
    for _ in [:App.Cells.rows i / 4096] do
      if p+4 > b.size then throw (IO.userError "short block")
      let v := at32 b p
      p := p+4
      if v == 0xffffffff then
        if p+16384 > b.size then throw (IO.userError "short literal")
        let mut xs := Array.emptyWithCapacity 4096
        for _ in [:4096] do
          xs := xs.push (at32 b p)
          p := p+4
        blocks := blocks.push (Stripe.literal xs)
      else blocks := blocks.push (Stripe.fill v)
    cols := cols.push blocks
  unless p == b.size do throw (IO.userError "trailing bytes")
  return ⟨hdr,(at32 b 48).toNat,cols⟩

private def moveBit (job : Job) (i : Slot) (r : Nat) (v : Word) : Job :=
  let c := selector i
  let k := r / 4096
  let old := job.chunk c k
  let xs := Array.ofFn fun j : Fin 4096 => old.get j.val
  let next := Stripe.literal (xs.set! (r % 4096) v)
  {job with cols := job.cols.set! c ((job.col c).set! k next)}

private def controls (j : Job) (i : Slot) (ws tops : Words) : IO Unit := do
  if ({j with used := j.used+1} : Job).shape ws tops i ||
      ({j with cols := j.cols.pop} : Job).shape ws tops i then
    throw (IO.userError "edited length or dropped column accepted")
  if i = 6 then
    if j.shape ws (tops.set 7 ((tops[7]?.getD 0) ^^^ 1)) i then
      throw (IO.userError "changed standalone assignment")
  else
    unless 0 < j.used && j.used < App.Cells.rows i do throw (IO.userError "need both row classes")
    let swap := moveBit (moveBit j i (j.used-1) 0) i j.used one
    if swap.shape ws tops i || (moveBit j i (j.used-1) 2013265921).shape ws tops i then
      throw (IO.userError "selector edit accepted")
    if i = 0 && j.shape ws tops 1 then throw (IO.userError "wrong family accepted")

def main (args : List String) : IO Unit := do
  let [path,file,dir] := args | throw (IO.userError "expected original directory, full replay and columns")
  let original : System.FilePath := path
  let data : System.FilePath := dir
  unless (← (original/"complete").pathExists) && (← (data/"complete").pathExists) do
    throw (IO.userError "incomplete capture")
  let owner ← readWords (original/"owner.le32") 1589
  let some v := App.decode owner | throw (IO.userError "original owner")
  let ws ← readWords file 3085
  unless App.Witness.check owner ws && TopOK v.tops && distinct v.tops do throw (IO.userError "witness file or tops")
  for i in List.finRange 11 do
    let tag := (App.Witness.tag i).toNat
    let job ← parseJob (← IO.FS.readBinFile (data/s!"{tag}.le32")) i
    unless checkSlot ws v.tops i job do throw (IO.userError s!"invalid columns for {tag}")
    controls job i ws v.tops
    IO.println s!"PASS checked {tag} used {job.used}"
    (← IO.getStdout).flush
  IO.println "PASS all eleven jobs and selector edits, 137198300 positions per side from checked lengths"
