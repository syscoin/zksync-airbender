import NativeAnchorCaps

open V33.Pinned.Anchors NC4.Sidecar.Setup
open NC4.Sidecar (Byte)
set_option autoImplicit false

def verify (root : String) (c : Component) (name : String) : IO Unit := do
  let src ← IO.FS.readBinFile (root ++ "/" ++ name ++ ".anchor")
  unless src.size == WIDTH*32 do throw (IO.userError "wrong byte length")
  let s := text c
  unless s.size == 2*src.size do throw (IO.userError "wrong hex length")
  for k in [:src.size] do
    let x := src[k]!.toNat
    unless (s[2*k]!).toNat == numeral (x/16) && (s[2*k+1]!).toNat == numeral (x%16) &&
      (raw c k).toNat == x do throw (IO.userError s!"anchor mismatch at {k}")
  IO.println s!"PASS {name} {src.size} raw bytes / {s.size} lower-case hex chars"

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected native_sidecar path")
  verify root .machine "unified"
  verify root .delegation "blake"
  unless checkedCaps do throw (IO.userError "computed caps differ")
  IO.println "PASS checkedCaps=true, 2 x 65520 upper nodes, both 128-word arrays agree"
