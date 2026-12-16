import LeanChecker

/- Use the pinned checker's per-module entry point. Its command-line resolver
enumerates every olean on the Lake search path for each prefix, even when all
the modules are known and freshly built in one directory. -/
open Lean
#eval show IO Unit from do
  let some target ← IO.getEnv "SYSCOIN_REPLAY_MODULE" | throw (IO.userError "missing module")
  let file : System.FilePath := target
  let some stem := file.fileStem | throw (IO.userError "missing olean name")
  let name := stem.toName
  let resolved ← findOLean name
  unless (← IO.FS.realPath resolved) == (← IO.FS.realPath file) do
    throw (IO.userError s!"unexpected olean for {name}: {resolved}")
  replayFromImports name
  IO.println s!"replayed {name}"
