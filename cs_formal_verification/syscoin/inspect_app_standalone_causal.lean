import NativeWorkAppDenseWindow

/-! Regenerate eight product layers from the two 4096-element checkpoint
columns. Compare the component proof only after generating the prefix. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open App.Masks (Job Stripe)
open App.Cells (Slot)
open App.DenseDispatch (Oracle concrete)
open CPU.Bridge.Sequence
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError s!"wrong word count in {file.fileName.getD ""}")
  let some ws := NC4.Sparse.wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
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

private def column (xs : Array Word) (side j : Nat) : Ext.Elem :=
  if j < 4096 then Ext.packed fun i => xs[6*(4096*side+j)+i.val]?.getD 0
  else Ext.one

private def controls (v : App.View) (e : Words) : IO Unit := do
  let x := fun i => if i % 3 == 0 then Ext.one else Ext.zero
  let y := fun i => if i % 5 == 1 then Ext.zero else Ext.one
  let r := App.DenseCausal.run x y 0 v e concrete
  let .ready z := r.value.status | throw (IO.userError "one-layer control failed")
  unless r.value.sent.length == 450 && z.point.length == 5 && r.log.length == 8 do
    throw (IO.userError "control width")
  let zero : Oracle := fun _ _ => 0
  let s := App.DenseCausal.run x y 0 v e zero
  let .stopped 1 .coordinate := s.value.status | throw (IO.userError "zero coordinate")
  unless s.value.sent.length == 378 && s.log.length == 7 &&
    r.value.sent.take 330 == s.value.sent.take 330 &&
    r.value.sent.take 378 != s.value.sent do throw (IO.userError "adaptive prefix")
  let u := App.DenseSteps.generate Blake.hashes Ext.one [Ext.zero]
    z.seed ⟨Ext.one,Ext.zero⟩ (App.DenseChildren.children x y 0)
  let .stopped .weight := u.result | throw (IO.userError "zero weight")
  unless u.sent.isEmpty && u.draws.isEmpty do throw (IO.userError "unexpected draw")
  IO.println "PASS same inputs, changed ordinary answers, stop before third packet"
  IO.println "PASS weight has priority and stops without a draw"

def main (args : List String) : IO Unit := do
  let [a,file,c,b,t] := args | throw (IO.userError "expected application, caps, columns, checkpoint and component")
  let app : System.FilePath := a
  let dir : System.FilePath := t
  unless (← (dir/"complete").pathExists) && (← (app/"complete").pathExists) do
    throw (IO.userError "missing completion")
  let owner ← readWords (app/"owner.le32") 1589
  let some v := App.decode owner
    | throw (IO.userError "owner")
  let st := NC4.Sparse.bytesOf (← readWords (app/"starts.le32") 13)
  let ev := NC4.Sparse.bytesOf (← readWords (app/"events.le32") 47)
  let some r := App.readRun st ev | throw (IO.userError "memory report")
  let e ← readWords (app/"challenges.le32") 42
  unless App.checkedDraw (App.seed v) r st ev e do throw (IO.userError "external challenges")
  controls v e
  let xs := (← readWords b 49152).toArray
  unless xs.all canonical do throw (IO.userError "noncanonical checkpoint")
  let ws ← readWords file 3085
  unless App.Witness.check owner ws && App.Masks.TopOK v.tops && App.Masks.distinct v.tops do
    throw (IO.userError "assignment")
  let job ← parseJob (← IO.FS.readBinFile c) 6
  unless App.Masks.checkSlot ws v.tops 6 job do throw (IO.userError "job")
  for j in [0,3,4,75,3967,4095] do
    for wr in [false,true] do
      let raw := App.DenseWindow.column job v.tops e wr
      unless Ext.equal (App.Reduction.collapse raw 12 j) (column xs wr.toNat j) do
        throw (IO.userError s!"block {j}, write {wr}")
    IO.println s!"PASS block {j}, both checkpoint values from physical rows"
    (← IO.getStdout).flush
  let out := App.DenseCausal.run (column xs 0) (column xs 1) 7 v e concrete
  let .ready z := out.value.status | throw (IO.userError "unexpected stop")
  unless out.value.sent.length == 1962 && z.point.length == 12 && out.log.length == 15 do
    throw (IO.userError "product width")
  IO.println "PASS generated 1962 words with 15 ordinary observations"
  let tape ← readWords (dir/"proof.le32") 141692
  unless out.value.sent == tape.take 1962 do throw (IO.userError "product mismatch")
  IO.println "PASS eight generated layers match standalone prefix"
