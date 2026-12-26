import SHA4Fields

/-! Each field export covers only the first complete compression of a
semantic replay. IO and executable evaluation are outside the Lean kernel. -/
set_option autoImplicit false
open V33.Group4.Fields

def main (args : List String) : IO Unit := do
  let [rowFile, fieldFile] := args | throw (IO.userError "Pass semantic rows and a field block")
  let sem := (← IO.FS.readBinFile rowFile).extract 0 7040
  let fields ← IO.FS.readBinFile fieldFile
  unless accepts sem fields do throw (IO.userError s!"Rejected projected block {fieldFile}")
  IO.println s!"PASS {fieldFile} against {rowFile}, rows 0..15, 16 x 51 words"
