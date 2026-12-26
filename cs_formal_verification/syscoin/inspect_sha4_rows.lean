import SHA4Replay

/-! The file IO and interpreter run outside the kernel. Fixture hashes are
checked separately, since a stream of whole blocks has no length header. -/
set_option autoImplicit false
open V33.Group4.Replay

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "Pass at least one SHA4 row file")
  for file in args do
    let data ← IO.FS.readBinFile file
    unless accepts data do throw (IO.userError s!"Rejected SHA4 rows in {file}")
    IO.println s!"PASS {file}: {data.size / 440} rows, {data.size / 7040} compressions"
