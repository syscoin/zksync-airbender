import NativeWorkAppWeighted

/-! Consume the two memory slices only, in application family order.
The controls use independent test frames for the full-width checker. -/
open Ledger.NativeAdaptiveOracle.WorkStops
open Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.Blocks.Concrete
open App.Reduction
open RetainedEpilogue.Unified
open NC4.Sidecar (Words)

private def readWords (file : System.FilePath) (n : Nat) : IO Words := do
  let raw ← IO.FS.readBinFile file
  unless raw.size == 4*n do throw (IO.userError "wrong word count")
  let some ws := NC4.Sparse.wordsOf (ArchiveReader.bytes raw) | throw (IO.userError "alignment")
  return ws

private def inspectBasis (v : Words) (wr : Bool) : IO Unit := do
  for j in List.finRange 16 do
    unless Ext.equal (claim v wr (App.Weighted.basis j)) (element v wr j) do
      throw (IO.userError "incorrect basis selection")

private def controls : IO Unit := do
  for i in List.finRange 11 do
    let v : Words := (List.range (96 * width i)).map fun k => BitVec.ofNat 32 (k+1)
    for wr in [false,true] do
      inspectBasis v wr
      let j := if wr then 96 else 0
      let ref := fun q : Fin 16 => Ext.packed fun c => BitVec.ofNat 32 (j+6*q.val+c.val+1)
      unless check v i wr ref do throw (IO.userError "valid frame")
      let swap := v.take j ++ (v.drop (j+6)).take 6 ++ (v.drop j).take 6 ++ v.drop (j+12)
      unless Ext.equal (Gkr.rangeProduct swap (offset wr)) (Gkr.rangeProduct v (offset wr)) do
        throw (IO.userError "swap changed the product")
      if check swap i wr ref || check (v.set (j+5) 0) i wr ref ||
          check (v.take (v.length-1)) i wr ref || check (v ++ [0]) i wr ref ||
          check v i (!wr) ref || check (v.set (j+95) 2013265921) i wr ref then
        throw (IO.userError "accepted edited frame")
  IO.println "PASS all 22 ordered controls including product-preserving swaps"

def main (args : List String) : IO Unit := do
  controls
  if args == ["--controls"] then return
  let [dir,prod] := args | throw (IO.userError "expected application directory and products")
  let owner ← readWords (System.FilePath.mk dir / "owner.le32") 1589
  let some _ := App.decode owner | throw (IO.userError "owner")
  let e ← readWords (System.FilePath.mk dir / "challenges.le32") 42
  let all ← readWords prod (192*11)
  let blocks := fun i : App.Cells.Slot => (all.drop (192*i.val)).take 192
  for i in List.finRange 11 do
    for wr in [false,true] do
      inspectBasis (blocks i) wr
  IO.println "PASS all 352 basis selections on the supplied memory slices"
  unless balance e blocks do throw (IO.userError "unequal memory products")
  IO.println "PASS 352 memory inputs to two aggregate products including register and PC factors"
  for i in List.finRange 11 do
    for k in [0,96] do
      let edit := fun j => if j == i then
        (blocks j).set (k+95) (if (blocks j)[k+95]? == some 0 then 1 else 0)
        else blocks j
      if balance e edit then throw (IO.userError "accepted altered product")
  IO.println "PASS rejected last-limb edits in each of 22 memory slices"
